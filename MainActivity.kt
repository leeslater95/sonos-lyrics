package com.sonoslyrics.app

import android.app.Activity
import android.app.AlertDialog
import android.content.Context
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.wifi.WifiManager
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.SystemClock
import android.text.InputType
import android.text.TextUtils
import android.view.Gravity
import android.view.View
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedReader
import java.io.InputStreamReader
import java.io.OutputStreamWriter
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.HttpURLConnection
import java.net.InetAddress
import java.net.URL
import java.net.URLEncoder
import java.util.concurrent.Executors
import java.util.regex.Pattern

/**
 * Sonos Lyrics — Full-Screen Synchronized Lyrics for Sonos Speakers.
 *
 * Features:
 * 1. Auto-discovers Sonos speakers on local Wi-Fi (SSDP + ZoneGroupTopology).
 * 2. Automatically follows group coordinators if speakers are grouped together.
 * 3. Manual speaker IP entry as a reliable fallback.
 * 4. Fetches timestamped lyrics from LRCLIB (free, no API key required).
 * 5. Smooth 100ms local clock interpolation for beat-accurate auto-scrolling.
 * 6. Full-screen immersive display with keep-screen-on and sync offset controls.
 */
class MainActivity : Activity() {

    // Data models
    data class SonosSpeaker(
        val name: String,
        val ip: String,
        val uuid: String = "",
        val coordinatorIp: String = ip
    )

    data class TrackInfo(
        val title: String,
        val artist: String,
        val album: String,
        val durationSec: Int,
        val positionMs: Long,
        val isPlaying: Boolean
    )

    data class LyricLine(
        val timeMs: Long,
        val text: String
    )

    // Background threads & UI handler
    private val networkExecutor = Executors.newSingleThreadExecutor()
    private val lyricsExecutor = Executors.newSingleThreadExecutor()
    private val uiHandler = Handler(Looper.getMainLooper())

    // App state
    private val speakers = mutableListOf<SonosSpeaker>()
    private var selectedSpeaker: SonosSpeaker? = null
    private var currentTrackKey: String = ""
    private var lyricLines: List<LyricLine> = emptyList()
    private var lyricViews: MutableList<TextView> = mutableListOf()
    private var isSyncedLyrics: Boolean = false
    private var activeLineIndex: Int = -1

    // Local playback clock for smooth scrolling between 2-second Sonos polls
    private var isCurrentlyPlaying: Boolean = false
    private var syncedPositionMs: Long = 0L
    private var syncedAtRealtimeMs: Long = 0L
    private var manualOffsetMs: Long = 0L
    private var controlsVisible: Boolean = true

    // UI elements
    private lateinit var rootLayout: FrameLayout
    private lateinit var topBar: LinearLayout
    private lateinit var songTitleView: TextView
    private lateinit var artistRoomView: TextView
    private lateinit var statusMessageView: TextView
    private lateinit var lyricsScrollView: ScrollView
    private lateinit var lyricsContainer: LinearLayout
    private lateinit var controlsBar: LinearLayout
    private lateinit var offsetLabel: TextView

    // Preferences
    private val prefs by lazy { getSharedPreferences("sonos_lyrics_prefs", Context.MODE_PRIVATE) }

    // Periodic runnables
    private val sonosPollRunnable = object : Runnable {
        override fun run() {
            pollSelectedSpeaker()
            uiHandler.postDelayed(this, 2000L)
        }
    }

    private val lyricTickRunnable = object : Runnable {
        override fun run() {
            updateHighlightedLyric()
            uiHandler.postDelayed(this, 100L)
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        try {
            // Keep screen awake while viewing lyrics
            window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

            manualOffsetMs = prefs.getLong("sync_offset_ms", 0L)

            buildUserInterface()

            // Enable full-screen safely AFTER the screen has been attached
            window.decorView.post { enableFullScreen() }

            // Restore last saved speaker if available, then scan network
            val savedIp = prefs.getString("speaker_ip", null)
            val savedName = prefs.getString("speaker_name", "Sonos")
            if (!savedIp.isNullOrBlank()) {
                selectedSpeaker = SonosSpeaker(name = savedName ?: "Sonos", ip = savedIp)
                artistRoomView.text = "Connecting to $savedName..."
            }

            discoverSonosSpeakers(showPickerAfter = false)
        } catch (t: Throwable) {
            // Safety net: display any unexpected error on screen instead of closing
            val errView = TextView(this).apply {
                text = "Startup error:\n\n${t.javaClass.simpleName}: ${t.message}"
                textSize = 16f
                setTextColor(Color.WHITE)
                setBackgroundColor(Color.parseColor("#1A0B0B"))
                setPadding(40, 80, 40, 40)
            }
            setContentView(errView)
        }
    }

    override fun onResume() {
        super.onResume()
        window.decorView.post { enableFullScreen() }
        uiHandler.removeCallbacks(sonosPollRunnable)
        uiHandler.removeCallbacks(lyricTickRunnable)
        uiHandler.post(sonosPollRunnable)
        uiHandler.post(lyricTickRunnable)
    }

    override fun onPause() {
        super.onPause()
        uiHandler.removeCallbacks(sonosPollRunnable)
        uiHandler.removeCallbacks(lyricTickRunnable)
    }

    override fun onDestroy() {
        super.onDestroy()
        networkExecutor.shutdownNow()
        lyricsExecutor.shutdownNow()
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus) window.decorView.post { enableFullScreen() }
    }

    /**
     * Enables true full-screen immersive mode (hides Android status & navigation bars).
     */
    private fun enableFullScreen() {
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                window.insetsController?.let { controller ->
                    controller.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                    controller.systemBarsBehavior =
                        WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
                }
            } else {
                @Suppress("DEPRECATION")
                window.decorView.systemUiVisibility = (
                    View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                        or View.SYSTEM_UI_FLAG_FULLSCREEN
                        or View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                        or View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                        or View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
                        or View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                )
            }
        } catch (_: Throwable) {
            // Ignore full-screen errors on devices with custom system bars
        }
    }

    /**
     * Builds the dark, full-screen typography-focused UI programmatically.
     */
    private fun buildUserInterface() {
        val dp = resources.displayMetrics.density
        fun Int.dp(): Int = (this * dp).toInt()

        rootLayout = FrameLayout(this).apply {
            background = GradientDrawable(
                GradientDrawable.Orientation.TOP_BOTTOM,
                intArrayOf(Color.parseColor("#0B0F1A"), Color.parseColor("#05060A"))
            )
        }

        // Main vertical container
        val mainColumn = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        // Subtle Header (Song Title + Artist / Room)
        topBar = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(24.dp(), 28.dp(), 24.dp(), 14.dp())
            setBackgroundColor(Color.parseColor("#66000000"))
        }

        songTitleView = TextView(this).apply {
            text = "Sonos Lyrics"
            textSize = 20f
            setTypeface(null, Typeface.BOLD)
            setTextColor(Color.WHITE)
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
            gravity = Gravity.CENTER_HORIZONTAL
        }

        artistRoomView = TextView(this).apply {
            text = "Searching your Wi-Fi for Sonos speakers..."
            textSize = 14f
            setTextColor(Color.parseColor("#A0AEC0"))
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
            gravity = Gravity.CENTER_HORIZONTAL
            setPadding(0, 4.dp(), 0, 0)
        }

        topBar.addView(songTitleView)
        topBar.addView(artistRoomView)

        // Tap-to-toggle Controls Bar (Speaker picker, Manual IP, Sync Offset)
        controlsBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
            setPadding(12.dp(), 10.dp(), 12.dp(), 6.dp())
        }

        val speakersBtn = makePillButton("Rooms") {
            discoverSonosSpeakers(showPickerAfter = true)
        }

        val ipBtn = makePillButton("Enter IP") {
            showManualIpDialog()
        }

        val minusBtn = makePillButton("-0.5s") {
            adjustOffset(-500L)
        }

        offsetLabel = TextView(this).apply {
            text = formatOffset(manualOffsetMs)
            textSize = 12f
            setTextColor(Color.parseColor("#CBD5E1"))
            setPadding(8.dp(), 0, 8.dp(), 0)
        }

        val plusBtn = makePillButton("+0.5s") {
            adjustOffset(500L)
        }

        controlsBar.addView(speakersBtn)
        controlsBar.addView(ipBtn)
        controlsBar.addView(minusBtn)
        controlsBar.addView(offsetLabel)
        controlsBar.addView(plusBtn)
        topBar.addView(controlsBar)

        mainColumn.addView(topBar)

        // Center Lyrics Area
        val centerFrame = FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
        }

        lyricsScrollView = ScrollView(this).apply {
            isVerticalScrollBarEnabled = false
            overScrollMode = View.OVER_SCROLL_NEVER
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        val screenHeight = resources.displayMetrics.heightPixels
        val verticalPad = (screenHeight * 0.38f).toInt()

        lyricsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
            setPadding(28.dp(), verticalPad, 28.dp(), verticalPad)
            setOnClickListener { toggleControlsVisibility() }
        }

        lyricsScrollView.addView(lyricsContainer)

        // Status / Fallback Message (when searching, paused, or no lyrics found)
        statusMessageView = TextView(this).apply {
            text = "Looking for Sonos on your Wi-Fi...\n\nMake sure your phone is on the same Wi-Fi as your Sonos speakers."
            textSize = 18f
            setTextColor(Color.parseColor("#94A3B8"))
            gravity = Gravity.CENTER
            setPadding(36.dp(), 36.dp(), 36.dp(), 36.dp())
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
            setOnClickListener { toggleControlsVisibility() }
        }

        centerFrame.addView(lyricsScrollView)
        centerFrame.addView(statusMessageView)
        mainColumn.addView(centerFrame)
        rootLayout.addView(mainColumn)

        setContentView(rootLayout)
    }

    private fun makePillButton(label: String, onClick: () -> Unit): TextView {
        val dp = resources.displayMetrics.density
        return TextView(this).apply {
            text = label
            textSize = 12f
            setTypeface(null, Typeface.BOLD)
            setTextColor(Color.WHITE)
            setPadding((12 * dp).toInt(), (7 * dp).toInt(), (12 * dp).toInt(), (7 * dp).toInt())
            background = GradientDrawable().apply {
                setColor(Color.parseColor("#243044"))
                cornerRadius = 20 * dp
                setStroke((1 * dp).toInt(), Color.parseColor("#3B4D6B"))
            }
            val lp = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
            lp.setMargins((4 * dp).toInt(), 0, (4 * dp).toInt(), 0)
            layoutParams = lp
            setOnClickListener { onClick() }
        }
    }

    private fun toggleControlsVisibility() {
        controlsVisible = !controlsVisible
        controlsBar.visibility = if (controlsVisible) View.VISIBLE else View.GONE
        enableFullScreen()
    }

    private fun adjustOffset(deltaMs: Long) {
        manualOffsetMs += deltaMs
        prefs.edit().putLong("sync_offset_ms", manualOffsetMs).apply()
        offsetLabel.text = formatOffset(manualOffsetMs)
        updateHighlightedLyric()
    }

    private fun formatOffset(ms: Long): String {
        val sec = ms / 1000.0
        return if (ms >= 0) String.format("+%.1fs", sec) else String.format("%.1fs", sec)
    }

    /**
     * Discovers Sonos speakers using SSDP multicast, then fetches full room & group topology.
     */
    private fun discoverSonosSpeakers(showPickerAfter: Boolean) {
        if (showPickerAfter) {
            artistRoomView.text = "Scanning Wi-Fi for Sonos rooms..."
        }

        networkExecutor.execute {
            val foundIps = linkedSetOf<String>()
            val wifiManager = applicationContext.getSystemService(Context.WIFI_SERVICE) as? WifiManager
            val multicastLock = wifiManager?.createMulticastLock("SonosDiscoveryLock")

            try {
                multicastLock?.setReferenceCounted(true)
                multicastLock?.acquire()

                val searchRequest =
                    "M-SEARCH * HTTP/1.1\r\n" +
                    "HOST: 239.255.255.250:1900\r\n" +
                    "MAN: \"ssdp:discover\"\r\n" +
                    "MX: 2\r\n" +
                    "ST: urn:schemas-upnp-org:device:ZonePlayer:1\r\n\r\n"

                val socket = DatagramSocket()
                socket.soTimeout = 600
                val group = InetAddress.getByName("239.255.255.250")
                val sendBytes = searchRequest.toByteArray(Charsets.UTF_8)

                // Send twice for reliability on Wi-Fi
                repeat(2) {
                    socket.send(DatagramPacket(sendBytes, sendBytes.size, group, 1900))
                }

                val endTime = SystemClock.elapsedRealtime() + 2400L
                val buffer = ByteArray(2048)
                while (SystemClock.elapsedRealtime() < endTime) {
                    try {
                        val packet = DatagramPacket(buffer, buffer.size)
                        socket.receive(packet)
                        val response = String(packet.data, 0, packet.length, Charsets.UTF_8)
                        if (response.contains("Sonos", ignoreCase = true) ||
                            response.contains("ZonePlayer", ignoreCase = true)
                        ) {
                            val ip = extractIpFromLocation(response) ?: packet.address.hostAddress
                            if (!ip.isNullOrBlank()) foundIps.add(ip)
                        }
                    } catch (_: Exception) {
                        // Timeout slice finished, continue until endTime
                    }
                }
                socket.close()
            } catch (_: Exception) {
                // Ignore multicast failures; user can still enter IP manually
            } finally {
                try {
                    if (multicastLock?.isHeld == true) multicastLock.release()
                } catch (_: Exception) {
                }
            }

            // Include saved speaker IP in case multicast is blocked by router
            prefs.getString("speaker_ip", null)?.let { if (it.isNotBlank()) foundIps.add(it) }

            val discovered = mutableListOf<SonosSpeaker>()
            if (foundIps.isNotEmpty()) {
                // Try ZoneGroupTopology on the first responsive speaker to get ALL rooms & group coordinators
                for (ip in foundIps) {
                    val topologySpeakers = fetchTopologySpeakers(ip)
                    if (topologySpeakers.isNotEmpty()) {
                        discovered.addAll(topologySpeakers)
                        break
                    }
                }

                // Fallback: query each speaker's device_description.xml directly
                if (discovered.isEmpty()) {
                    for (ip in foundIps) {
                        val room = fetchRoomName(ip) ?: "Sonos ($ip)"
                        discovered.add(SonosSpeaker(name = room, ip = ip, coordinatorIp = ip))
                    }
                }
            }

            uiHandler.post {
                if (discovered.isNotEmpty()) {
                    speakers.clear()
                    speakers.addAll(discovered.sortedBy { it.name })

                    // Update selected speaker with latest coordinator IP, or auto-pick first
                    val currentIp = selectedSpeaker?.ip
                    val match = speakers.find { it.ip == currentIp }
                    if (match != null) {
                        selectedSpeaker = match
                    } else if (selectedSpeaker == null) {
                        selectSpeaker(speakers.first())
                    }

                    if (showPickerAfter) {
                        showSpeakerPickerDialog()
                    }
                } else {
                    if (selectedSpeaker == null) {
                        artistRoomView.text = "No Sonos found automatically"
                        statusMessageView.visibility = View.VISIBLE
                        statusMessageView.text =
                            "Couldn't auto-discover Sonos.\n\nTap 'Enter IP' at the top and type your speaker's IP address (found in Sonos App → Settings → About My System)."
                    }
                    if (showPickerAfter) {
                        showManualIpDialog()
                    }
                }
            }
        }
    }

    private fun extractIpFromLocation(ssdpResponse: String): String? {
        val matcher = Pattern.compile("http://([0-9]+\\.[0-9]+\\.[0-9]+\\.[0-9]+):1400", Pattern.CASE_INSENSITIVE)
            .matcher(ssdpResponse)
        return if (matcher.find()) matcher.group(1) else null
    }

    /**
     * Queries Sonos ZoneGroupTopology so we know every room name AND which speaker is the group coordinator.
     */
    private fun fetchTopologySpeakers(anySonosIp: String): List<SonosSpeaker> {
        return try {
            val soapBody =
                """<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">""" +
                """<s:Body><u:GetZoneGroupState xmlns:u="urn:schemas-upnp-org:service:ZoneGroupTopology:1"/></s:Body></s:Envelope>"""

            val response = sendSoapRequest(
                ip = anySonosIp,
                path = "/ZoneGroupTopology/Control",
                soapAction = "\"urn:schemas-upnp-org:service:ZoneGroupTopology:1#GetZoneGroupState\"",
                body = soapBody
            ) ?: return emptyList()

            val rawState = extractXmlTag(response, "ZoneGroupState") ?: return emptyList()
            val stateXml = unescapeXml(rawState)

            val result = mutableListOf<SonosSpeaker>()
            val groupPattern = Pattern.compile("<ZoneGroup\\s+([^>]+)>(.*?)</ZoneGroup>", Pattern.DOTALL)
            val memberPattern = Pattern.compile("<ZoneGroupMember\\s+([^/>]+)")

            val groupMatcher = groupPattern.matcher(stateXml)
            while (groupMatcher.find()) {
                val groupAttrs = groupMatcher.group(1) ?: ""
                val groupBody = groupMatcher.group(2) ?: ""
                val coordinatorUuid = extractAttribute(groupAttrs, "Coordinator") ?: ""

                // First pass: collect all members in this group
                val groupMembers = mutableListOf<Triple<String, String, String>>() // name, ip, uuid
                val memberMatcher = memberPattern.matcher(groupBody)
                while (memberMatcher.find()) {
                    val attrs = memberMatcher.group(1) ?: ""
                    val invisible = extractAttribute(attrs, "Invisible")
                    val name = unescapeXml(extractAttribute(attrs, "ZoneName") ?: "Sonos")
                    val uuid = extractAttribute(attrs, "UUID") ?: ""
                    val location = extractAttribute(attrs, "Location") ?: ""
                    val ip = extractIpFromLocation(location) ?: continue
                    if (invisible != "1") {
                        groupMembers.add(Triple(name, ip, uuid))
                    }
                }

                val coordIp = groupMembers.find { it.third == coordinatorUuid }?.second
                    ?: groupMembers.firstOrNull()?.second
                    ?: continue

                for ((name, ip, uuid) in groupMembers) {
                    result.add(SonosSpeaker(name = name, ip = ip, uuid = uuid, coordinatorIp = coordIp))
                }
            }
            result
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun fetchRoomName(ip: String): String? {
        return try {
            val conn = (URL("http://$ip:1400/xml/device_description.xml").openConnection() as HttpURLConnection).apply {
                connectTimeout = 2000
                readTimeout = 2000
            }
            val xml = conn.inputStream.bufferedReader().use { it.readText() }
            conn.disconnect()
            extractXmlTag(xml, "roomName")?.let { unescapeXml(it) }
        } catch (_: Exception) {
            null
        }
    }

    private fun selectSpeaker(speaker: SonosSpeaker) {
        selectedSpeaker = speaker
        currentTrackKey = ""
        prefs.edit()
            .putString("speaker_ip", speaker.ip)
            .putString("speaker_name", speaker.name)
            .apply()
        artistRoomView.text = "Connected to ${speaker.name}"
        pollSelectedSpeaker()
    }

    private fun showSpeakerPickerDialog() {
        val names = speakers.map { "${it.name} (${it.ip})" }.toTypedArray()
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Choose Sonos Room")
            .setItems(names) { _, which ->
                selectSpeaker(speakers[which])
            }
            .setNeutralButton("Enter IP Manually") { _, _ ->
                showManualIpDialog()
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun showManualIpDialog() {
        val input = EditText(this).apply {
            hint = "e.g. 192.168.1.45"
            setText(selectedSpeaker?.ip ?: "")
            inputType = InputType.TYPE_CLASS_PHONE
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
        }

        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Enter Sonos Speaker IP")
            .setMessage("Find this in the Sonos app under Settings → System → About My System.")
            .setView(input)
            .setPositiveButton("Connect") { _, _ ->
                val ip = input.text.toString().trim()
                if (ip.isNotEmpty()) {
                    selectSpeaker(SonosSpeaker(name = "Sonos ($ip)", ip = ip, coordinatorIp = ip))
                    discoverSonosSpeakers(showPickerAfter = false)
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    /**
     * Polls the selected Sonos speaker (or its group coordinator) for current song & timestamp.
     */
    private fun pollSelectedSpeaker() {
        val speaker = selectedSpeaker ?: return

        networkExecutor.execute {
            try {
                val targetIp = speaker.coordinatorIp.ifBlank { speaker.ip }

                // 1. Get Transport State (PLAYING / PAUSED_PLAYBACK / STOPPED)
                val transportSoap =
                    """<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">""" +
                    """<s:Body><u:GetTransportInfo xmlns:u="urn:schemas-upnp-org:service:AVTransport:1"><InstanceID>0</InstanceID></u:GetTransportInfo></s:Body></s:Envelope>"""

                val transportResp = sendSoapRequest(
                    ip = targetIp,
                    path = "/MediaRenderer/AVTransport/Control",
                    soapAction = "\"urn:schemas-upnp-org:service:AVTransport:1#GetTransportInfo\"",
                    body = transportSoap
                )
                val transportState = extractXmlTag(transportResp ?: "", "CurrentTransportState") ?: "STOPPED"
                val playing = transportState == "PLAYING"

                // 2. Get Position & Track Metadata
                val posSoap =
                    """<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">""" +
                    """<s:Body><u:GetPositionInfo xmlns:u="urn:schemas-upnp-org:service:AVTransport:1"><InstanceID>0</InstanceID></u:GetPositionInfo></s:Body></s:Envelope>"""

                val posResp = sendSoapRequest(
                    ip = targetIp,
                    path = "/MediaRenderer/AVTransport/Control",
                    soapAction = "\"urn:schemas-upnp-org:service:AVTransport:1#GetPositionInfo\"",
                    body = posSoap
                ) ?: return@execute

                // If speaker was recently grouped and is no longer coordinator, refresh topology
                val trackUri = extractXmlTag(posResp, "TrackURI") ?: ""
                if (trackUri.startsWith("x-rincon:")) {
                    val refreshed = fetchTopologySpeakers(speaker.ip)
                    val updated = refreshed.find { it.ip == speaker.ip }
                    if (updated != null && updated.coordinatorIp != targetIp) {
                        selectedSpeaker = updated
                        return@execute
                    }
                }

                val relTimeStr = extractXmlTag(posResp, "RelTime") ?: "0:00:00"
                val durationStr = extractXmlTag(posResp, "TrackDuration") ?: "0:00:00"
                val rawMeta = extractXmlTag(posResp, "TrackMetaData") ?: ""
                val didlXml = unescapeXml(rawMeta)

                var title = unescapeXml(extractXmlTag(didlXml, "dc:title") ?: "")
                var artist = unescapeXml(extractXmlTag(didlXml, "dc:creator") ?: "")
                val album = unescapeXml(extractXmlTag(didlXml, "upnp:album") ?: "")

                // Handle live radio streamContent fallback (e.g. "Artist - Song Title")
                if (artist.isBlank()) {
                    val streamContent = unescapeXml(extractXmlTag(didlXml, "r:streamContent") ?: "")
                    if (streamContent.contains(" - ")) {
                        val parts = streamContent.split(" - ", limit = 2)
                        artist = parts[0].trim()
                        title = parts[1].trim()
                    }
                }

                val info = TrackInfo(
                    title = title.trim(),
                    artist = artist.trim(),
                    album = album.trim(),
                    durationSec = (parseTimeToMs(durationStr) / 1000L).toInt(),
                    positionMs = parseTimeToMs(relTimeStr),
                    isPlaying = playing
                )

                uiHandler.post { handleTrackUpdate(speaker.name, info) }
            } catch (_: Exception) {
                // Keep trying silently on transient Wi-Fi blips
            }
        }
    }

    private fun handleTrackUpdate(roomName: String, info: TrackInfo) {
        isCurrentlyPlaying = info.isPlaying

        if (info.title.isBlank()) {
            songTitleView.text = "Nothing Playing"
            artistRoomView.text = roomName
            statusMessageView.visibility = View.VISIBLE
            statusMessageView.text = "Play a song on $roomName to see synchronized lyrics."
            lyricsContainer.removeAllViews()
            lyricLines = emptyList()
            currentTrackKey = ""
            return
        }

        // Smoothly sync local clock to Sonos position
        val now = SystemClock.elapsedRealtime()
        val estimatedPos = if (isCurrentlyPlaying) {
            syncedPositionMs + (now - syncedAtRealtimeMs)
        } else {
            syncedPositionMs
        }

        val trackKey = "${info.artist}|${info.title}".lowercase()
        val trackChanged = trackKey != currentTrackKey

        if (trackChanged || kotlin.math.abs(info.positionMs - estimatedPos) > 1200L) {
            syncedPositionMs = info.positionMs
            syncedAtRealtimeMs = now
        }

        val statusDot = if (info.isPlaying) "●" else "❚❚"
        songTitleView.text = info.title
        artistRoomView.text = if (info.artist.isNotBlank()) {
            "$statusDot  ${info.artist}  •  $roomName"
        } else {
            "$statusDot  $roomName"
        }

        if (trackChanged) {
            currentTrackKey = trackKey
            activeLineIndex = -1
            lyricLines = emptyList()
            lyricsContainer.removeAllViews()
            statusMessageView.visibility = View.VISIBLE
            statusMessageView.text = "Finding lyrics for\n“${info.title}”..."
            fetchLyricsFromLrclib(info, trackKey)
        }
    }

    /**
     * Fetches synchronized LRC lyrics from LRCLIB (with smart cleaned-title search fallback).
     */
    private fun fetchLyricsFromLrclib(info: TrackInfo, expectedTrackKey: String) {
        lyricsExecutor.execute {
            try {
                // Attempt 1: Exact match endpoint
                val exactUrl = buildString {
                    append("https://lrclib.net/api/get?")
                    append("artist_name=").append(URLEncoder.encode(info.artist, "UTF-8"))
                    append("&track_name=").append(URLEncoder.encode(info.title, "UTF-8"))
                    if (info.album.isNotBlank()) {
                        append("&album_name=").append(URLEncoder.encode(info.album, "UTF-8"))
                    }
                    if (info.durationSec > 0) {
                        append("&duration=").append(info.durationSec)
                    }
                }

                var resultObj = httpGetJsonObject(exactUrl)

                // Attempt 2: Cleaned search fallback (handles "Remastered", "(feat. ...)", etc.)
                if (resultObj == null || (resultObj.optString("syncedLyrics").isBlank() && resultObj.optString("plainLyrics").isBlank())) {
                    val cleanTitle = cleanTrackTitle(info.title)
                    val query = URLEncoder.encode("${info.artist} $cleanTitle".trim(), "UTF-8")
                    val searchArr = httpGetJsonArray("https://lrclib.net/api/search?q=$query")
                    if (searchArr != null && searchArr.length() > 0) {
                        // Prefer first result that actually has synced lyrics
                        for (i in 0 until searchArr.length()) {
                            val candidate = searchArr.optJSONObject(i) ?: continue
                            if (candidate.optString("syncedLyrics").isNotBlank()) {
                                resultObj = candidate
                                break
                            }
                        }
                        if (resultObj == null) {
                            resultObj = searchArr.optJSONObject(0)
                        }
                    }
                }

                val synced = resultObj?.optString("syncedLyrics")?.trim().orEmpty()
                val plain = resultObj?.optString("plainLyrics")?.trim().orEmpty()
                val instrumental = resultObj?.optBoolean("instrumental", false) == true

                uiHandler.post {
                    if (currentTrackKey != expectedTrackKey) return@post

                    when {
                        synced.isNotBlank() && synced != "null" -> {
                            isSyncedLyrics = true
                            lyricLines = parseLrc(synced)
                            renderLyricsViews()
                        }
                        plain.isNotBlank() && plain != "null" -> {
                            isSyncedLyrics = false
                            lyricLines = plain.lines().filter { it.isNotBlank() }.map { LyricLine(0L, it.trim()) }
                            renderLyricsViews()
                        }
                        instrumental -> {
                            statusMessageView.visibility = View.VISIBLE
                            statusMessageView.text = "♪  Instrumental Track  ♪"
                        }
                        else -> {
                            statusMessageView.visibility = View.VISIBLE
                            statusMessageView.text = "No lyrics found for\n“${info.title}”"
                        }
                    }
                }
            } catch (_: Exception) {
                uiHandler.post {
                    if (currentTrackKey == expectedTrackKey) {
                        statusMessageView.visibility = View.VISIBLE
                        statusMessageView.text = "Couldn't reach lyrics server.\nCheck your internet connection."
                    }
                }
            }
        }
    }

    private fun cleanTrackTitle(title: String): String {
        return title
            .replace(Regex("\\s*\\([^)]*(remaster|live|feat|ft\\.|version|edit|mix|deluxe)[^)]*\\)", RegexOption.IGNORE_CASE), "")
            .replace(Regex("\\s*\\[[^]]*\\]"), "")
            .replace(Regex("\\s*-\\s*(remaster|live|radio edit|single version).*$", RegexOption.IGNORE_CASE), "")
            .trim()
    }

    /**
     * Parses standard LRC timestamped lyrics into sorted (timeMs, text) pairs.
     */
    private fun parseLrc(lrcText: String): List<LyricLine> {
        val lines = mutableListOf<LyricLine>()
        val timePattern = Pattern.compile("\\[(\\d{1,2}):(\\d{2})(?:\\.(\\d{1,3}))?\\]")

        for (rawLine in lrcText.lines()) {
            val matcher = timePattern.matcher(rawLine)
            val timestamps = mutableListOf<Long>()
            var lastMatchEnd = 0

            while (matcher.find()) {
                val min = matcher.group(1)?.toLongOrNull() ?: 0L
                val sec = matcher.group(2)?.toLongOrNull() ?: 0L
                val fracStr = matcher.group(3) ?: "0"
                val millis = when (fracStr.length) {
                    1 -> fracStr.toLong() * 100L
                    2 -> fracStr.toLong() * 10L
                    else -> fracStr.take(3).toLongOrNull() ?: 0L
                }
                timestamps.add(min * 60_000L + sec * 1_000L + millis)
                lastMatchEnd = matcher.end()
            }

            val lyricText = rawLine.substring(lastMatchEnd).trim()
            if (timestamps.isNotEmpty() && lyricText.isNotEmpty()) {
                for (ts in timestamps) {
                    lines.add(LyricLine(ts, lyricText))
                }
            }
        }

        return lines.sortedBy { it.timeMs }
    }

    /**
     * Renders all lyric lines into the scrollable container.
     */
    private fun renderLyricsViews() {
        val dp = resources.displayMetrics.density
        lyricsContainer.removeAllViews()
        lyricViews.clear()
        activeLineIndex = -1

        if (lyricLines.isEmpty()) {
            statusMessageView.visibility = View.VISIBLE
            statusMessageView.text = "No lyrics available."
            return
        }

        statusMessageView.visibility = View.GONE

        for (line in lyricLines) {
            val tv = TextView(this).apply {
                text = line.text
                textSize = if (isSyncedLyrics) 22f else 21f
                setTextColor(if (isSyncedLyrics) Color.parseColor("#88FFFFFF") else Color.parseColor("#E2E8F0"))
                gravity = Gravity.CENTER_HORIZONTAL
                setLineSpacing(6 * dp, 1.0f)
                setPadding(0, (14 * dp).toInt(), 0, (14 * dp).toInt())
                setOnClickListener { toggleControlsVisibility() }
            }
            lyricViews.add(tv)
            lyricsContainer.addView(tv)
        }

        lyricsScrollView.scrollTo(0, 0)
        updateHighlightedLyric()
    }

    /**
     * Highlights the currently sung line and smoothly centers it on screen.
     */
    private fun updateHighlightedLyric() {
        if (!isSyncedLyrics || lyricLines.isEmpty() || lyricViews.isEmpty()) return

        val now = SystemClock.elapsedRealtime()
        val currentPosMs = (if (isCurrentlyPlaying) {
            syncedPositionMs + (now - syncedAtRealtimeMs)
        } else {
            syncedPositionMs
        }) + manualOffsetMs

        // Find the latest line whose timestamp is <= current playback time
        var newIndex = -1
        for (i in lyricLines.indices) {
            if (lyricLines[i].timeMs <= currentPosMs) {
                newIndex = i
            } else {
                break
            }
        }

        if (newIndex == activeLineIndex) return
        activeLineIndex = newIndex

        for (i in lyricViews.indices) {
            val tv = lyricViews[i]
            when {
                i == activeLineIndex -> {
                    tv.setTextColor(Color.WHITE)
                    tv.textSize = 30f
                    tv.setTypeface(null, Typeface.BOLD)
                }
                i < activeLineIndex -> {
                    tv.setTextColor(Color.parseColor("#4DFFFFFF"))
                    tv.textSize = 21f
                    tv.setTypeface(null, Typeface.NORMAL)
                }
                else -> {
                    tv.setTextColor(Color.parseColor("#99FFFFFF"))
                    tv.textSize = 22f
                    tv.setTypeface(null, Typeface.NORMAL)
                }
            }
        }

        // Center the active line smoothly in the ScrollView
        if (activeLineIndex in lyricViews.indices) {
            val activeView = lyricViews[activeLineIndex]
            activeView.post {
                val targetY = (activeView.top + activeView.height / 2) - (lyricsScrollView.height / 2)
                lyricsScrollView.smoothScrollTo(0, targetY.coerceAtLeast(0))
            }
        }
    }

    // --- Network & XML Helpers ---

    private fun sendSoapRequest(ip: String, path: String, soapAction: String, body: String): String? {
        return try {
            val conn = (URL("http://$ip:1400$path").openConnection() as HttpURLConnection).apply {
                requestMethod = "POST"
                connectTimeout = 2500
                readTimeout = 2500
                doOutput = true
                setRequestProperty("Content-Type", "text/xml; charset=\"utf-8\"")
                setRequestProperty("SOAPACTION", soapAction)
            }
            OutputStreamWriter(conn.outputStream, Charsets.UTF_8).use { it.write(body) }
            val stream = if (conn.responseCode in 200..299) conn.inputStream else conn.errorStream
            val result = stream?.bufferedReader()?.use { it.readText() }
            conn.disconnect()
            result
        } catch (_: Exception) {
            null
        }
    }

    private fun httpGetJsonObject(urlStr: String): JSONObject? {
        val text = httpGetText(urlStr) ?: return null
        return try { JSONObject(text) } catch (_: Exception) { null }
    }

    private fun httpGetJsonArray(urlStr: String): JSONArray? {
        val text = httpGetText(urlStr) ?: return null
        return try { JSONArray(text) } catch (_: Exception) { null }
    }

    private fun httpGetText(urlStr: String): String? {
        return try {
            val conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 5000
                readTimeout = 5000
                setRequestProperty("User-Agent", "SonosLyricsAndroid/1.0")
            }
            if (conn.responseCode !in 200..299) {
                conn.disconnect()
                return null
            }
            val text = BufferedReader(InputStreamReader(conn.inputStream, Charsets.UTF_8)).use { it.readText() }
            conn.disconnect()
            text
        } catch (_: Exception) {
            null
        }
    }

    private fun extractXmlTag(xml: String, tag: String): String? {
        val startTag = "<$tag"
        val startIdx = xml.indexOf(startTag)
        if (startIdx == -1) return null
        val contentStart = xml.indexOf('>', startIdx)
        if (contentStart == -1) return null
        val endTag = "</$tag>"
        val endIdx = xml.indexOf(endTag, contentStart + 1)
        if (endIdx == -1) return null
        return xml.substring(contentStart + 1, endIdx)
    }

    private fun extractAttribute(attrs: String, name: String): String? {
        val matcher = Pattern.compile("$name=\"([^\"]*)\"").matcher(attrs)
        return if (matcher.find()) matcher.group(1) else null
    }

    private fun unescapeXml(text: String): String {
        return text
            .replace("&lt;", "<")
            .replace("&gt;", ">")
            .replace("&quot;", "\"")
            .replace("&apos;", "'")
            .replace("&amp;", "&")
    }

    private fun parseTimeToMs(timeStr: String): Long {
        val parts = timeStr.trim().split(":")
        if (parts.size != 3) return 0L
        val h = parts[0].toLongOrNull() ?: 0L
        val m = parts[1].toLongOrNull() ?: 0L
        val s = parts[2].toDoubleOrNull() ?: 0.0
        return ((h * 3600 + m * 60 + s) * 1000).toLong()
    }
}
