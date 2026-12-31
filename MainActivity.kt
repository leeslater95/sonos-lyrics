package com.sonoslyrics.app

import android.app.Activity
import android.app.AlertDialog
import android.content.Context
import android.content.res.Configuration
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Outline
import android.graphics.Paint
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
import android.view.ViewGroup
import android.view.ViewOutlineProvider
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.view.animation.DecelerateInterpolator
import android.view.animation.OvershootInterpolator
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.ImageView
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
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sin

/**
 * Sonos Lyrics — Ambient Full-Screen Synchronized Lyrics for Sonos.
 *
 * Features:
 * - Adaptive ambient gradient & ink colors extracted live from the current album artwork.
 * - Landscape side-by-side layout (Apple TV style) & Portrait stacked layout.
 * - Word-by-word lyric highlighting (uses Enhanced LRC timestamps when present,
 *   or smart syllable-weighted pacing for standard synced lyrics).
 * - Soft bounce & luminous glow on active and emphasized/held words.
 * - Animated mini equalizer bars next to the track title.
 * - Tap anywhere to fade the Rooms / IP / Sync Offset controls in or out.
 */
class MainActivity : Activity() {

    // --- Data Models ---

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
        val albumArtUri: String,
        val durationSec: Int,
        val positionMs: Long,
        val isPlaying: Boolean
    )

    data class LyricWord(
        val text: String,
        val startMs: Long,
        val endMs: Long,
        val isEmphasized: Boolean
    )

    data class LyricLine(
        val timeMs: Long,
        val text: String,
        val words: List<LyricWord>
    )

    data class AmbientTheme(
        val bgTop: Int,
        val bgBottom: Int,
        val activeText: Int,
        val inactiveText: Int,
        val pastText: Int,
        val subText: Int,
        val glowColor: Int,
        val isLight: Boolean
    )

    private enum class WordState { UNPLAYED, ACTIVE, SUNG }

    private class LineViewHolder(
        val root: LinearLayout,
        val container: WordWrapLayout,
        val translationView: TextView,
        val wordViews: List<TextView>,
        val wordStates: MutableList<WordState>
    )

    // --- Background Executors & UI Handler ---

    private val networkExecutor = Executors.newSingleThreadExecutor()
    private val lyricsExecutor = Executors.newSingleThreadExecutor()
    private val artExecutor = Executors.newSingleThreadExecutor()
    private val translateExecutor = Executors.newSingleThreadExecutor()
    private val uiHandler = Handler(Looper.getMainLooper())

    // --- App State ---

    private val speakers = mutableListOf<SonosSpeaker>()
    private var selectedSpeaker: SonosSpeaker? = null
    private var currentTrackKey: String = ""
    private var currentArtKey: String = ""
    private var lyricLines: List<LyricLine> = emptyList()
    private val lineHolders = mutableListOf<LineViewHolder>()
    private var isSyncedLyrics: Boolean = false
    private var activeLineIndex: Int = -1
    private var isLandscape: Boolean = false

    // Playback timing
    private var isCurrentlyPlaying: Boolean = false
    private var syncedPositionMs: Long = 0L
    private var syncedAtRealtimeMs: Long = 0L
    private var currentTrackDurationMs: Long = 0L
    private var manualOffsetMs: Long = 0L
    private var autoTranslateEnabled: Boolean = true
    private var controlsVisible: Boolean = false
    private var idlePollCount: Int = 0

    // Current adaptive color theme (defaults to a soft dark slate before artwork loads)
    private var theme = AmbientTheme(
        bgTop = Color.parseColor("#181C26"),
        bgBottom = Color.parseColor("#0B0D12"),
        activeText = Color.parseColor("#F8FAFC"),
        inactiveText = Color.parseColor("#59F8FAFC"),
        pastText = Color.parseColor("#30F8FAFC"),
        subText = Color.parseColor("#A6F8FAFC"),
        glowColor = Color.parseColor("#99FFFFFF"),
        isLight = false
    )

    // --- UI Elements ---

    private lateinit var rootLayout: FrameLayout
    private lateinit var albumArtView: ImageView
    private lateinit var albumArtCard: FrameLayout
    private lateinit var equalizerView: EqualizerView
    private lateinit var songTitleView: TextView
    private lateinit var artistView: TextView
    private lateinit var roomBadgeView: TextView
    private lateinit var statusMessageView: TextView
    private lateinit var lyricsScrollView: ScrollView
    private lateinit var lyricsContainer: LinearLayout
    private lateinit var controlsOverlay: LinearLayout
    private lateinit var offsetLabel: TextView
    private lateinit var translateBtn: TextView

    private val prefs by lazy { getSharedPreferences("sonos_lyrics_prefs", Context.MODE_PRIVATE) }

    // --- Periodic Runnables ---

    private val sonosPollRunnable = object : Runnable {
        override fun run() {
            pollSelectedSpeaker()
            uiHandler.postDelayed(this, 2000L)
        }
    }

    // 50ms tick (20Hz) for crisp word-by-word transitions
    private val lyricTickRunnable = object : Runnable {
        override fun run() {
            updateHighlightedLyrics()
            uiHandler.postDelayed(this, 50L)
        }
    }

    private val autoHideControlsRunnable = Runnable {
        if (controlsVisible && selectedSpeaker != null) {
            setControlsVisible(false)
        }
    }

    // --- Lifecycle ---

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        try {
            window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
            manualOffsetMs = prefs.getLong("sync_offset_ms", 0L)
            autoTranslateEnabled = prefs.getBoolean("auto_translate", true)
            isLandscape = resources.configuration.orientation == Configuration.ORIENTATION_LANDSCAPE

            buildUserInterface()
            applyTheme(theme)
            window.decorView.post { enableFullScreen() }

            val savedIp = prefs.getString("speaker_ip", null)
            val savedName = prefs.getString("speaker_name", "Sonos")
            if (!savedIp.isNullOrBlank()) {
                selectedSpeaker = SonosSpeaker(name = savedName ?: "Sonos", ip = savedIp)
                artistView.text = "Connecting to $savedName..."
                setControlsVisible(false)
            } else {
                setControlsVisible(true)
            }

            discoverSonosSpeakers(showPickerAfter = false)
        } catch (t: Throwable) {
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
        uiHandler.removeCallbacks(autoHideControlsRunnable)
        equalizerView.setPlaying(false)
    }

    override fun onDestroy() {
        super.onDestroy()
        networkExecutor.shutdownNow()
        lyricsExecutor.shutdownNow()
        artExecutor.shutdownNow()
        translateExecutor.shutdownNow()
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus) window.decorView.post { enableFullScreen() }
    }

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
        }
    }

    // --- UI Construction ---

    private fun buildUserInterface() {
        val dp = resources.displayMetrics.density
        val screenW = resources.displayMetrics.widthPixels
        val screenH = resources.displayMetrics.heightPixels
        fun Int.dp(): Int = (this * dp).toInt()

        rootLayout = FrameLayout(this).apply {
            clipChildren = false
            clipToPadding = false
        }

        val mainContainer = LinearLayout(this).apply {
            orientation = if (isLandscape) LinearLayout.HORIZONTAL else LinearLayout.VERTICAL
            clipChildren = false
            clipToPadding = false
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        // 1. Album Art + Track Info Panel
        val artPanel = LinearLayout(this).apply {
            orientation = if (isLandscape) LinearLayout.VERTICAL else LinearLayout.HORIZONTAL
            gravity = if (isLandscape) Gravity.CENTER else Gravity.CENTER_VERTICAL
            clipChildren = false
            clipToPadding = false
            if (isLandscape) {
                layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.MATCH_PARENT, 0.40f)
                setPadding(36.dp(), 24.dp(), 20.dp(), 24.dp())
            } else {
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
                setPadding(24.dp(), 40.dp(), 24.dp(), 16.dp())
            }
            setOnClickListener { toggleControlsVisibility() }
        }

        val artSize = if (isLandscape) {
            min((screenH * 0.56f).toInt(), (screenW * 0.30f).toInt())
        } else {
            72.dp()
        }

        // Floating rounded artwork card with soft shadow (matches Apple TV screenshot)
        albumArtCard = FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(artSize, artSize).apply {
                if (isLandscape) {
                    bottomMargin = 16.dp()
                } else {
                    rightMargin = 16.dp()
                }
            }
            elevation = if (isLandscape) 18 * dp else 10 * dp
            outlineProvider = object : ViewOutlineProvider() {
                override fun getOutline(view: View, outline: Outline) {
                    outline.setRoundRect(0, 0, view.width, view.height, (if (isLandscape) 10 else 12) * dp)
                }
            }
            clipToOutline = true
            setBackgroundColor(Color.parseColor("#22FFFFFF"))
        }

        albumArtView = ImageView(this).apply {
            scaleType = ImageView.ScaleType.CENTER_CROP
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }
        albumArtCard.addView(albumArtView)
        artPanel.addView(albumArtCard)

        // Track title (with animated equalizer) + Artist + subtle Room label
        val metaColumn = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = if (isLandscape) Gravity.CENTER_HORIZONTAL else Gravity.START
            layoutParams = if (isLandscape) {
                LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
            } else {
                LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
            }
        }

        val titleRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        }

        equalizerView = EqualizerView(this).apply {
            layoutParams = LinearLayout.LayoutParams(16.dp(), 14.dp()).apply {
                rightMargin = 7.dp()
            }
        }

        songTitleView = TextView(this).apply {
            text = "Sonos Lyrics"
            textSize = if (isLandscape) 16f else 18f
            setTypeface(Typeface.create("sans-serif-medium", Typeface.BOLD))
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
        }

        titleRow.addView(equalizerView)
        titleRow.addView(songTitleView)

        artistView = TextView(this).apply {
            text = "Searching your Wi-Fi for Sonos..."
            textSize = if (isLandscape) 14f else 14f
            setTypeface(Typeface.create("sans-serif", Typeface.NORMAL))
            gravity = if (isLandscape) Gravity.CENTER_HORIZONTAL else Gravity.START
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
            setPadding(0, 4.dp(), 0, 0)
        }

        roomBadgeView = TextView(this).apply {
            text = ""
            textSize = 11f
            alpha = 0.65f
            gravity = if (isLandscape) Gravity.CENTER_HORIZONTAL else Gravity.START
            maxLines = 1
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
            setPadding(0, 3.dp(), 0, 0)
        }

        metaColumn.addView(titleRow)
        metaColumn.addView(artistView)
        metaColumn.addView(roomBadgeView)
        artPanel.addView(metaColumn)

        // 2. Lyrics Area (Right column in landscape, main body in portrait)
        val lyricsFrame = FrameLayout(this).apply {
            clipChildren = false
            clipToPadding = false
            layoutParams = if (isLandscape) {
                LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.MATCH_PARENT, 0.60f)
            } else {
                LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
            }
        }

        lyricsScrollView = ScrollView(this).apply {
            isVerticalScrollBarEnabled = false
            overScrollMode = View.OVER_SCROLL_NEVER
            clipChildren = false
            clipToPadding = false
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        val topPad = (screenH * (if (isLandscape) 0.34f else 0.24f)).toInt()
        val bottomPad = (screenH * 0.48f).toInt()
        val sidePadLeft = if (isLandscape) 24.dp() else 26.dp()
        val sidePadRight = if (isLandscape) 44.dp() else 26.dp()

        lyricsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.START
            clipChildren = false
            clipToPadding = false
            setPadding(sidePadLeft, topPad, sidePadRight, bottomPad)
            setOnClickListener { toggleControlsVisibility() }
        }
        lyricsScrollView.addView(lyricsContainer)

        statusMessageView = TextView(this).apply {
            text = "Looking for Sonos on your Wi-Fi...\n\nTap anywhere for Rooms or IP setup."
            textSize = if (isLandscape) 24f else 20f
            setTypeface(Typeface.create("sans-serif-medium", Typeface.BOLD))
            gravity = Gravity.START or Gravity.CENTER_VERTICAL
            setPadding(sidePadLeft, 32.dp(), sidePadRight, 32.dp())
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
            setOnClickListener { toggleControlsVisibility() }
        }

        lyricsFrame.addView(lyricsScrollView)
        lyricsFrame.addView(statusMessageView)

        mainContainer.addView(artPanel)
        mainContainer.addView(lyricsFrame)
        rootLayout.addView(mainContainer)

        // 3. Floating Tap-to-Show Controls Pill Bar (stays out of sight when enjoying lyrics)
        controlsOverlay = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
            setPadding(12.dp(), 10.dp(), 12.dp(), 10.dp())
            background = GradientDrawable().apply {
                setColor(Color.parseColor("#CC141820"))
                cornerRadius = 28 * dp
                setStroke(1.dp(), Color.parseColor("#33FFFFFF"))
            }
            elevation = 12 * dp
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            ).apply {
                bottomMargin = 24.dp()
            }
        }

        val roomsBtn = makePillButton("Rooms") {
            resetAutoHideTimer()
            discoverSonosSpeakers(showPickerAfter = true)
        }
        val ipBtn = makePillButton("IP") {
            resetAutoHideTimer()
            showManualIpDialog()
        }
        val minusBtn = makePillButton("-0.5s") {
            resetAutoHideTimer()
            adjustOffset(-500L)
        }
        offsetLabel = TextView(this).apply {
            text = formatOffset(manualOffsetMs)
            textSize = 12f
            setTextColor(Color.WHITE)
            setPadding(8.dp(), 0, 8.dp(), 0)
        }
        val plusBtn = makePillButton("+0.5s") {
            resetAutoHideTimer()
            adjustOffset(500L)
        }
        translateBtn = makePillButton(if (autoTranslateEnabled) "Trans: ON" else "Trans: OFF") {
            resetAutoHideTimer()
            toggleAutoTranslate()
        }

        controlsOverlay.addView(roomsBtn)
        controlsOverlay.addView(ipBtn)
        controlsOverlay.addView(minusBtn)
        controlsOverlay.addView(offsetLabel)
        controlsOverlay.addView(plusBtn)
        controlsOverlay.addView(translateBtn)

        rootLayout.addView(controlsOverlay)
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
                setColor(Color.parseColor("#2AFFFFFF"))
                cornerRadius = 18 * dp
            }
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply {
                setMargins((4 * dp).toInt(), 0, (4 * dp).toInt(), 0)
            }
            setOnClickListener { onClick() }
        }
    }

    private fun toggleControlsVisibility() {
        setControlsVisible(!controlsVisible)
        enableFullScreen()
    }

    private fun setControlsVisible(visible: Boolean) {
        controlsVisible = visible
        uiHandler.removeCallbacks(autoHideControlsRunnable)
        if (visible) {
            controlsOverlay.visibility = View.VISIBLE
            controlsOverlay.animate().alpha(1f).translationY(0f).setDuration(220L).start()
            resetAutoHideTimer()
        } else {
            controlsOverlay.animate()
                .alpha(0f)
                .translationY(20f)
                .setDuration(220L)
                .withEndAction {
                    if (!controlsVisible) controlsOverlay.visibility = View.GONE
                }
                .start()
        }
    }

    private fun resetAutoHideTimer() {
        uiHandler.removeCallbacks(autoHideControlsRunnable)
        uiHandler.postDelayed(autoHideControlsRunnable, 4500L)
    }

    private fun adjustOffset(deltaMs: Long) {
        manualOffsetMs += deltaMs
        prefs.edit().putLong("sync_offset_ms", manualOffsetMs).apply()
        offsetLabel.text = formatOffset(manualOffsetMs)
        updateHighlightedLyrics(forceRefresh = true)
    }

    private fun formatOffset(ms: Long): String {
        val sec = ms / 1000.0
        return if (ms >= 0) String.format("+%.1fs", sec) else String.format("%.1fs", sec)
    }

    private fun toggleAutoTranslate() {
        autoTranslateEnabled = !autoTranslateEnabled
        prefs.edit().putBoolean("auto_translate", autoTranslateEnabled).apply()
        translateBtn.text = if (autoTranslateEnabled) "Trans: ON" else "Trans: OFF"
        if (!autoTranslateEnabled) {
            for (holder in lineHolders) {
                holder.translationView.visibility = View.GONE
            }
        } else if (lyricLines.isNotEmpty() && currentTrackKey.isNotBlank()) {
            fetchTranslationsForCurrentLyrics(currentTrackKey)
        }
    }

    // --- Adaptive Ambient Theme ---

    private fun applyTheme(newTheme: AmbientTheme) {
        theme = newTheme
        rootLayout.background = GradientDrawable(
            GradientDrawable.Orientation.TL_BR,
            intArrayOf(theme.bgTop, theme.bgBottom)
        )
        songTitleView.setTextColor(theme.activeText)
        artistView.setTextColor(theme.subText)
        roomBadgeView.setTextColor(theme.subText)
        statusMessageView.setTextColor(theme.inactiveText)
        equalizerView.setBarColor(theme.subText)

        // Recolor existing lyric lines seamlessly
        for (i in lineHolders.indices) {
            val holder = lineHolders[i]
            val lineColor = when {
                !isSyncedLyrics -> theme.activeText
                i == activeLineIndex -> theme.activeText
                i < activeLineIndex -> theme.pastText
                else -> theme.inactiveText
            }
            for (j in holder.wordViews.indices) {
                val tv = holder.wordViews[j]
                if (i == activeLineIndex && isSyncedLyrics) {
                    val state = holder.wordStates[j]
                    tv.setTextColor(if (state == WordState.UNPLAYED) theme.inactiveText else theme.activeText)
                } else {
                    tv.setTextColor(lineColor)
                }
            }
            val transColor = when {
                !isSyncedLyrics -> theme.subText
                i == activeLineIndex -> theme.subText
                i < activeLineIndex -> theme.pastText
                else -> theme.inactiveText
            }
            holder.translationView.setTextColor(transColor)
        }
    }

    private fun extractAmbientTheme(bitmap: Bitmap): AmbientTheme {
        val w = bitmap.width
        val h = bitmap.height
        if (w <= 0 || h <= 0) return theme

        fun sampleRegion(yStart: Int, yEnd: Int): Int {
            var rSum = 0L
            var gSum = 0L
            var bSum = 0L
            var count = 0L
            val stepX = max(1, w / 12)
            val stepY = max(1, (yEnd - yStart) / 6)
            var y = yStart
            while (y < yEnd) {
                var x = 0
                while (x < w) {
                    val p = bitmap.getPixel(x, y)
                    rSum += Color.red(p)
                    gSum += Color.green(p)
                    bSum += Color.blue(p)
                    count++
                    x += stepX
                }
                y += stepY
            }
            if (count == 0L) return Color.DKGRAY
            return Color.rgb((rSum / count).toInt(), (gSum / count).toInt(), (bSum / count).toInt())
        }

        val topRaw = sampleRegion(0, h / 2)
        val botRaw = sampleRegion(h / 2, h)
        val avgR = (Color.red(topRaw) + Color.red(botRaw)) / 2.0
        val avgG = (Color.green(topRaw) + Color.green(botRaw)) / 2.0
        val avgB = (Color.blue(topRaw) + Color.blue(botRaw)) / 2.0
        val luminance = (0.299 * avgR + 0.587 * avgG + 0.114 * avgB) / 255.0

        return if (luminance > 0.52) {
            // Soft pastel Apple TV / "Lover" style wash with deep tinted charcoal/plum ink
            val bgTop = blendColors(topRaw, Color.parseColor("#FAF6FA"), 0.68f)
            val bgBottom = blendColors(botRaw, Color.parseColor("#F5EEF6"), 0.62f)
            val deepInk = blendColors(botRaw, Color.parseColor("#2A222C"), 0.80f)
            AmbientTheme(
                bgTop = bgTop,
                bgBottom = bgBottom,
                activeText = withAlpha(deepInk, 0.88f),
                inactiveText = withAlpha(deepInk, 0.34f),
                pastText = withAlpha(deepInk, 0.22f),
                subText = withAlpha(deepInk, 0.72f),
                glowColor = withAlpha(Color.WHITE, 0.90f),
                isLight = true
            )
        } else {
            // Rich moody Apple Music dark ambient wash with luminous white ink
            val bgTop = blendColors(topRaw, Color.parseColor("#0E1118"), 0.52f)
            val bgBottom = blendColors(botRaw, Color.parseColor("#07080D"), 0.68f)
            AmbientTheme(
                bgTop = bgTop,
                bgBottom = bgBottom,
                activeText = Color.parseColor("#FFFFFFFF"),
                inactiveText = Color.parseColor("#59FFFFFF"),
                pastText = Color.parseColor("#2EFFFFFF"),
                subText = Color.parseColor("#B3FFFFFF"),
                glowColor = Color.parseColor("#AAFFFFFF"),
                isLight = false
            )
        }
    }

    private fun blendColors(c1: Int, c2: Int, ratioC2: Float): Int {
        val r1 = 1f - ratioC2
        val r = (Color.red(c1) * r1 + Color.red(c2) * ratioC2).toInt().coerceIn(0, 255)
        val g = (Color.green(c1) * r1 + Color.green(c2) * ratioC2).toInt().coerceIn(0, 255)
        val b = (Color.blue(c1) * r1 + Color.blue(c2) * ratioC2).toInt().coerceIn(0, 255)
        return Color.rgb(r, g, b)
    }

    private fun withAlpha(color: Int, alphaFraction: Float): Int {
        val a = (alphaFraction * 255).toInt().coerceIn(0, 255)
        return Color.argb(a, Color.red(color), Color.green(color), Color.blue(color))
    }

    // --- Sonos Discovery & Polling ---

    private fun discoverSonosSpeakers(showPickerAfter: Boolean) {
        if (showPickerAfter) {
            artistView.text = "Scanning Wi-Fi for Sonos rooms..."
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
                    }
                }
                socket.close()
            } catch (_: Exception) {
            } finally {
                try {
                    if (multicastLock?.isHeld == true) multicastLock.release()
                } catch (_: Exception) {
                }
            }

            prefs.getString("speaker_ip", null)?.let { if (it.isNotBlank()) foundIps.add(it) }

            val discovered = mutableListOf<SonosSpeaker>()
            if (foundIps.isNotEmpty()) {
                for (ip in foundIps) {
                    val topologySpeakers = fetchTopologySpeakers(ip)
                    if (topologySpeakers.isNotEmpty()) {
                        discovered.addAll(topologySpeakers)
                        break
                    }
                }
                if (discovered.isEmpty()) {
                    for (ip in foundIps) {
                        val room = fetchRoomName(ip) ?: "Sonos ($ip)"
                        discovered.add(SonosSpeaker(name = room, ip = ip, coordinatorIp = ip))
                    }
                }
            }

            // Check if any discovered room is actively playing right now
            val playingRoom = discovered
                .distinctBy { it.coordinatorIp }
                .firstOrNull { isSpeakerPlaying(it.coordinatorIp) }

            uiHandler.post {
                if (discovered.isNotEmpty()) {
                    speakers.clear()
                    speakers.addAll(discovered.sortedBy { it.name })

                    val currentIp = selectedSpeaker?.ip
                    val currentName = selectedSpeaker?.name
                    val match = speakers.find { it.ip == currentIp }
                        ?: speakers.find { it.name.equals(currentName, ignoreCase = true) }

                    when {
                        playingRoom != null && (match == null || !isCurrentlyPlaying) -> {
                            selectSpeaker(playingRoom)
                        }
                        match != null -> {
                            selectedSpeaker = match
                            prefs.edit()
                                .putString("speaker_ip", match.ip)
                                .putString("speaker_name", match.name)
                                .apply()
                        }
                        else -> {
                            selectSpeaker(speakers.first())
                        }
                    }

                    if (showPickerAfter) showSpeakerPickerDialog()
                } else {
                    if (selectedSpeaker == null) {
                        artistView.text = "No Sonos found automatically"
                        statusMessageView.visibility = View.VISIBLE
                        statusMessageView.text =
                            "Couldn't auto-discover Sonos.\n\nTap 'IP' below and enter your speaker's IP address."
                        setControlsVisible(true)
                    }
                    if (showPickerAfter) showManualIpDialog()
                }
            }
        }
    }

    private fun extractIpFromLocation(ssdpResponse: String): String? {
        val matcher = Pattern.compile("http://([0-9]+\\.[0-9]+\\.[0-9]+\\.[0-9]+):1400", Pattern.CASE_INSENSITIVE)
            .matcher(ssdpResponse)
        return if (matcher.find()) matcher.group(1) else null
    }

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
            // Use [^>]+ so forward slashes inside Location="http://..." do not cut off the match
            val memberPattern = Pattern.compile("<ZoneGroupMember\\s+([^>]+)>")

            val groupMatcher = groupPattern.matcher(stateXml)
            while (groupMatcher.find()) {
                val groupAttrs = groupMatcher.group(1) ?: ""
                val groupBody = groupMatcher.group(2) ?: ""
                val coordinatorUuid = extractAttribute(groupAttrs, "Coordinator") ?: ""

                val allMembersByUuid = mutableMapOf<String, String>()
                val visibleMembers = mutableListOf<Triple<String, String, String>>()
                val memberMatcher = memberPattern.matcher(groupBody)
                while (memberMatcher.find()) {
                    val attrs = memberMatcher.group(1) ?: ""
                    val invisible = extractAttribute(attrs, "Invisible")
                    val name = unescapeXml(extractAttribute(attrs, "ZoneName") ?: "Sonos")
                    val uuid = extractAttribute(attrs, "UUID") ?: ""
                    val location = extractAttribute(attrs, "Location") ?: ""
                    val ip = extractIpFromLocation(location) ?: continue
                    if (uuid.isNotBlank()) {
                        allMembersByUuid[uuid] = ip
                    }
                    if (invisible != "1") {
                        visibleMembers.add(Triple(name, ip, uuid))
                    }
                }

                val coordIp = allMembersByUuid[coordinatorUuid]
                    ?: visibleMembers.firstOrNull()?.second
                    ?: continue

                for ((name, ip, uuid) in visibleMembers) {
                    result.add(SonosSpeaker(name = name, ip = ip, uuid = uuid, coordinatorIp = coordIp))
                }
            }
            result
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun isSpeakerPlaying(ip: String): Boolean {
        val transportSoap =
            """<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">""" +
            """<s:Body><u:GetTransportInfo xmlns:u="urn:schemas-upnp-org:service:AVTransport:1"><InstanceID>0</InstanceID></u:GetTransportInfo></s:Body></s:Envelope>"""
        val resp = sendSoapRequest(
            ip = ip,
            path = "/MediaRenderer/AVTransport/Control",
            soapAction = "\"urn:schemas-upnp-org:service:AVTransport:1#GetTransportInfo\"",
            body = transportSoap
        ) ?: return false
        val state = extractXmlTag(resp, "CurrentTransportState") ?: ""
        return state == "PLAYING" || state == "TRANSITIONING"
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
        currentArtKey = ""
        prefs.edit()
            .putString("speaker_ip", speaker.ip)
            .putString("speaker_name", speaker.name)
            .apply()
        roomBadgeView.text = speaker.name
        setControlsVisible(false)
        pollSelectedSpeaker()
    }

    private fun showSpeakerPickerDialog() {
        val names = speakers.map { "${it.name} (${it.ip})" }.toTypedArray()
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Choose Sonos Room")
            .setItems(names) { _, which -> selectSpeaker(speakers[which]) }
            .setNeutralButton("Enter IP Manually") { _, _ -> showManualIpDialog() }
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

    private fun pollSelectedSpeaker() {
        val speaker = selectedSpeaker ?: return

        networkExecutor.execute {
            try {
                val targetIp = speaker.coordinatorIp.ifBlank { speaker.ip }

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
                val playing = transportState == "PLAYING" || transportState == "TRANSITIONING"

                val posSoap =
                    """<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">""" +
                    """<s:Body><u:GetPositionInfo xmlns:u="urn:schemas-upnp-org:service:AVTransport:1"><InstanceID>0</InstanceID></u:GetPositionInfo></s:Body></s:Envelope>"""

                val posResp = sendSoapRequest(
                    ip = targetIp,
                    path = "/MediaRenderer/AVTransport/Control",
                    soapAction = "\"urn:schemas-upnp-org:service:AVTransport:1#GetPositionInfo\"",
                    body = posSoap
                ) ?: return@execute

                val trackUri = extractXmlTag(posResp, "TrackURI") ?: ""
                if (trackUri.startsWith("x-rincon:")) {
                    val refreshed = fetchTopologySpeakers(speaker.ip)
                    val updated = refreshed.find { it.ip == speaker.ip }
                        ?: refreshed.find { it.name.equals(speaker.name, ignoreCase = true) }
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
                var artUri = unescapeXml(extractXmlTag(didlXml, "upnp:albumArtURI") ?: "").trim()

                if (artist.isBlank()) {
                    val streamContent = unescapeXml(extractXmlTag(didlXml, "r:streamContent") ?: "")
                    if (streamContent.contains(" - ")) {
                        val parts = streamContent.split(" - ", limit = 2)
                        artist = parts[0].trim()
                        title = parts[1].trim()
                    } else if (streamContent.isNotBlank() && title.isBlank()) {
                        title = streamContent.trim()
                    }
                }

                // Fallback to GetMediaInfo for streams/radio/AirPlay that store metadata there
                if (title.isBlank()) {
                    val mediaSoap =
                        """<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">""" +
                        """<s:Body><u:GetMediaInfo xmlns:u="urn:schemas-upnp-org:service:AVTransport:1"><InstanceID>0</InstanceID></u:GetMediaInfo></s:Body></s:Envelope>"""
                    val mediaResp = sendSoapRequest(
                        ip = targetIp,
                        path = "/MediaRenderer/AVTransport/Control",
                        soapAction = "\"urn:schemas-upnp-org:service:AVTransport:1#GetMediaInfo\"",
                        body = mediaSoap
                    )
                    if (!mediaResp.isNullOrBlank()) {
                        val mediaDidl = unescapeXml(extractXmlTag(mediaResp, "CurrentURIMetaData") ?: "")
                        if (title.isBlank()) title = unescapeXml(extractXmlTag(mediaDidl, "dc:title") ?: "")
                        if (artist.isBlank()) artist = unescapeXml(extractXmlTag(mediaDidl, "dc:creator") ?: "")
                        if (artUri.isBlank()) artUri = unescapeXml(extractXmlTag(mediaDidl, "upnp:albumArtURI") ?: "").trim()
                    }
                }

                if (artUri.startsWith("/")) {
                    artUri = "http://$targetIp:1400$artUri"
                }

                // If this room is completely idle, check if another room in the house is actively playing
                if (!playing && title.isBlank()) {
                    idlePollCount++
                    if (idlePollCount % 3 == 1) {
                        val refreshed = fetchTopologySpeakers(speaker.ip)
                        val candidates = if (refreshed.isNotEmpty()) refreshed else speakers.toList()
                        val activeOther = candidates
                            .distinctBy { it.coordinatorIp }
                            .firstOrNull { it.coordinatorIp != targetIp && isSpeakerPlaying(it.coordinatorIp) }
                        if (activeOther != null) {
                            uiHandler.post {
                                if (refreshed.isNotEmpty()) {
                                    speakers.clear()
                                    speakers.addAll(refreshed.sortedBy { it.name })
                                }
                                selectSpeaker(activeOther)
                            }
                            return@execute
                        }
                    }
                } else {
                    idlePollCount = 0
                }

                val info = TrackInfo(
                    title = title.trim(),
                    artist = artist.trim(),
                    album = album.trim(),
                    albumArtUri = artUri,
                    durationSec = (parseTimeToMs(durationStr) / 1000L).toInt(),
                    positionMs = parseTimeToMs(relTimeStr),
                    isPlaying = playing
                )

                uiHandler.post { handleTrackUpdate(speaker.name, info) }
            } catch (_: Exception) {
            }
        }
    }

    private fun handleTrackUpdate(roomName: String, info: TrackInfo) {
        isCurrentlyPlaying = info.isPlaying
        equalizerView.setPlaying(info.isPlaying)
        roomBadgeView.text = roomName

        if (info.title.isBlank()) {
            songTitleView.text = "Nothing Playing"
            artistView.text = "Waiting for music..."
            statusMessageView.visibility = View.VISIBLE
            statusMessageView.text = "Play a song on $roomName to see synchronized lyrics."
            lyricsContainer.removeAllViews()
            lineHolders.clear()
            lyricLines = emptyList()
            currentTrackKey = ""
            return
        }

        val now = SystemClock.elapsedRealtime()
        val estimatedPos = if (isCurrentlyPlaying) {
            syncedPositionMs + (now - syncedAtRealtimeMs)
        } else {
            syncedPositionMs
        }

        val trackKey = "${info.artist}|${info.title}".lowercase()
        val trackChanged = trackKey != currentTrackKey

        if (info.durationSec > 0) {
            currentTrackDurationMs = info.durationSec * 1000L
        } else if (trackChanged) {
            currentTrackDurationMs = 0L
        }

        if (trackChanged || abs(info.positionMs - estimatedPos) > 1200L) {
            syncedPositionMs = info.positionMs
            syncedAtRealtimeMs = now
        }

        songTitleView.text = info.title
        artistView.text = info.artist.ifBlank { roomName }

        if (trackChanged) {
            currentTrackKey = trackKey
            activeLineIndex = -1
            lyricLines = emptyList()
            lineHolders.clear()
            lyricsContainer.removeAllViews()
            statusMessageView.visibility = View.VISIBLE
            statusMessageView.text = "Finding lyrics..."
            fetchLyricsFromLrclib(info, trackKey)
            fetchAlbumArtwork(info, trackKey)
        }
    }

    // --- Album Artwork Fetching (Sonos Direct + High-Res iTunes Fallback) ---

    private fun fetchAlbumArtwork(info: TrackInfo, expectedTrackKey: String) {
        val artKey = "${info.albumArtUri}|${info.artist}|${info.title}"
        if (artKey == currentArtKey) return
        currentArtKey = artKey

        artExecutor.execute {
            var bmp: Bitmap? = null

            // 1. Try direct Sonos albumArtURI first
            if (info.albumArtUri.isNotBlank()) {
                bmp = downloadBitmap(info.albumArtUri)
            }

            // 2. Fallback to high-res iTunes Search artwork
            if (bmp == null && info.title.isNotBlank()) {
                try {
                    val q = URLEncoder.encode("${info.artist} ${cleanTrackTitle(info.title)}".trim(), "UTF-8")
                    val json = httpGetJsonObject("https://itunes.apple.com/search?term=$q&entity=song&limit=1")
                    val results = json?.optJSONArray("results")
                    if (results != null && results.length() > 0) {
                        val art100 = results.optJSONObject(0)?.optString("artworkUrl100").orEmpty()
                        if (art100.isNotBlank()) {
                            bmp = downloadBitmap(art100.replace("100x100bb", "600x600bb"))
                        }
                    }
                } catch (_: Exception) {
                }
            }

            if (bmp != null) {
                val extractedTheme = extractAmbientTheme(bmp)
                uiHandler.post {
                    if (currentTrackKey != expectedTrackKey) return@post
                    albumArtView.alpha = 0f
                    albumArtView.setImageBitmap(bmp)
                    albumArtView.animate().alpha(1f).setDuration(420L).start()
                    applyTheme(extractedTheme)
                }
            }
        }
    }

    private fun downloadBitmap(urlStr: String): Bitmap? {
        return try {
            val conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                connectTimeout = 4000
                readTimeout = 4000
                instanceFollowRedirects = true
            }
            if (conn.responseCode !in 200..299) {
                conn.disconnect()
                return null
            }
            val bmp = BitmapFactory.decodeStream(conn.inputStream)
            conn.disconnect()
            bmp
        } catch (_: Exception) {
            null
        }
    }

    // --- Lyrics Fetching & Word-by-Word Parsing ---

    private fun JSONObject?.getCleanString(key: String): String {
        if (this == null || isNull(key)) return ""
        val value = optString(key, "").trim()
        return if (value.equals("null", ignoreCase = true)) "" else value
    }

    private fun pickBestSyncedCandidate(arr: JSONArray?, durationSec: Int): JSONObject? {
        if (arr == null || arr.length() == 0) return null
        var best: JSONObject? = null
        var bestDiff = Int.MAX_VALUE
        for (i in 0 until arr.length()) {
            val candidate = arr.optJSONObject(i) ?: continue
            if (candidate.getCleanString("syncedLyrics").isBlank()) continue
            if (durationSec <= 0) return candidate
            val candDur = candidate.optDouble("duration", -1.0).toInt()
            val diff = if (candDur > 0) abs(candDur - durationSec) else 999
            if (diff < bestDiff) {
                bestDiff = diff
                best = candidate
            }
        }
        return best
    }

    private fun fetchLyricsFromLrclib(info: TrackInfo, expectedTrackKey: String) {
        lyricsExecutor.execute {
            try {
                val cleanTitle = cleanTrackTitle(info.title)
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

                // If exact match is missing or has no synced lyrics, search for a synced version
                if (resultObj.getCleanString("syncedLyrics").isBlank()) {
                    var fallbackPlain: JSONObject? =
                        if (resultObj.getCleanString("plainLyrics").isNotBlank()) resultObj else null

                    val searchUrls = buildList {
                        if (info.artist.isNotBlank() && cleanTitle.isNotBlank()) {
                            add(
                                "https://lrclib.net/api/search?track_name=" +
                                    URLEncoder.encode(cleanTitle, "UTF-8") +
                                    "&artist_name=" +
                                    URLEncoder.encode(info.artist, "UTF-8")
                            )
                        }
                        val query = URLEncoder.encode("${info.artist} $cleanTitle".trim(), "UTF-8")
                        if (query.isNotBlank()) {
                            add("https://lrclib.net/api/search?q=$query")
                        }
                    }

                    for (url in searchUrls) {
                        val searchArr = httpGetJsonArray(url) ?: continue
                        val syncedCandidate = pickBestSyncedCandidate(searchArr, info.durationSec)
                        if (syncedCandidate != null) {
                            resultObj = syncedCandidate
                            break
                        }
                        if (fallbackPlain == null && searchArr.length() > 0) {
                            for (i in 0 until searchArr.length()) {
                                val cand = searchArr.optJSONObject(i) ?: continue
                                if (cand.getCleanString("plainLyrics").isNotBlank()) {
                                    fallbackPlain = cand
                                    break
                                }
                            }
                        }
                    }

                    if (resultObj.getCleanString("syncedLyrics").isBlank() && fallbackPlain != null) {
                        resultObj = fallbackPlain
                    }
                }

                val synced = resultObj.getCleanString("syncedLyrics")
                val plain = resultObj.getCleanString("plainLyrics")
                val instrumental = resultObj?.optBoolean("instrumental", false) == true

                uiHandler.post {
                    if (currentTrackKey != expectedTrackKey) return@post

                    when {
                        synced.isNotBlank() && synced != "null" -> {
                            isSyncedLyrics = true
                            lyricLines = parseLrcWithWords(synced)
                            renderLyricsViews()
                            if (autoTranslateEnabled) {
                                fetchTranslationsForCurrentLyrics(expectedTrackKey)
                            }
                        }
                        plain.isNotBlank() && plain != "null" -> {
                            isSyncedLyrics = false
                            lyricLines = plain.lines().filter { it.isNotBlank() }.map { raw ->
                                val t = raw.trim()
                                LyricLine(0L, t, t.split(Regex("\\s+")).map { LyricWord(it, 0L, 0L, false) })
                            }
                            renderLyricsViews()
                            if (autoTranslateEnabled) {
                                fetchTranslationsForCurrentLyrics(expectedTrackKey)
                            }
                        }
                        instrumental -> {
                            statusMessageView.visibility = View.VISIBLE
                            statusMessageView.text = "♪  Instrumental"
                        }
                        else -> {
                            statusMessageView.visibility = View.VISIBLE
                            statusMessageView.text = "No lyrics found for “${info.title}”."
                        }
                    }
                }
            } catch (_: Exception) {
                uiHandler.post {
                    if (currentTrackKey == expectedTrackKey) {
                        statusMessageView.visibility = View.VISIBLE
                        statusMessageView.text = "Couldn't reach lyrics server."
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
     * Parses both Enhanced LRC (<mm:ss.xx> word-level timestamps) and standard LRC
     * (computing natural syllable-weighted word timings so every synced song flows word-by-word).
     */
    private fun parseLrcWithWords(lrcText: String): List<LyricLine> {
        val rawEntries = mutableListOf<Pair<Long, String>>()
        val lineTimePattern = Pattern.compile("\\[(\\d{1,2}):(\\d{2})(?:\\.(\\d{1,3}))?\\]")

        for (rawLine in lrcText.lines()) {
            val matcher = lineTimePattern.matcher(rawLine)
            val timestamps = mutableListOf<Long>()
            var lastEnd = 0
            while (matcher.find()) {
                timestamps.add(parseTimestampMatch(matcher.group(1), matcher.group(2), matcher.group(3)))
                lastEnd = matcher.end()
            }
            val content = rawLine.substring(lastEnd).trim()
            if (timestamps.isNotEmpty() && content.isNotEmpty()) {
                for (ts in timestamps) {
                    rawEntries.add(ts to content)
                }
            }
        }

        val sorted = rawEntries.sortedBy { it.first }
        val wordTagPattern = Pattern.compile("<(\\d{1,2}):(\\d{2})(?:\\.(\\d{1,3}))?>([^<]+)")
        val result = mutableListOf<LyricLine>()

        for (i in sorted.indices) {
            val (lineStartMs, rawContent) = sorted[i]
            val nextLineStartMs = if (i + 1 < sorted.size) sorted[i + 1].first else lineStartMs + 4500L
            val gapMs = max(800L, nextLineStartMs - lineStartMs)

            // Check if this line uses Enhanced LRC word tags
            val wordMatcher = wordTagPattern.matcher(rawContent)
            val enhancedTokens = mutableListOf<Pair<Long, String>>()
            while (wordMatcher.find()) {
                val wTs = parseTimestampMatch(wordMatcher.group(1), wordMatcher.group(2), wordMatcher.group(3))
                val wText = wordMatcher.group(4)?.trim().orEmpty()
                if (wText.isNotEmpty()) {
                    for (sub in wText.split(Regex("\\s+"))) {
                        if (sub.isNotEmpty()) enhancedTokens.add(wTs to sub)
                    }
                }
            }

            if (enhancedTokens.isNotEmpty()) {
                val words = mutableListOf<LyricWord>()
                for (wIdx in enhancedTokens.indices) {
                    val (wStart, wText) = enhancedTokens[wIdx]
                    val wEnd = if (wIdx + 1 < enhancedTokens.size) {
                        max(wStart + 160L, enhancedTokens[wIdx + 1].first)
                    } else {
                        min(nextLineStartMs, wStart + 900L)
                    }
                    val dur = wEnd - wStart
                    val emphasized = dur >= 520L || wText.endsWith("!") || (wIdx == enhancedTokens.lastIndex && dur >= 420L)
                    words.add(LyricWord(wText, wStart, wEnd, emphasized))
                }
                val cleanText = enhancedTokens.joinToString(" ") { it.second }
                result.add(LyricLine(lineStartMs, cleanText, words))
            } else {
                // Standard LRC: distribute vocal duration smoothly across words by syllable weight
                val tokens = rawContent.split(Regex("\\s+")).filter { it.isNotBlank() }
                if (tokens.isEmpty()) continue

                val usableDuration = min(gapMs - 100L, max(1400L, tokens.size * 480L)).coerceAtLeast(600L)
                val weights = tokens.mapIndexed { idx, token ->
                    var w = estimateSyllables(token).toDouble()
                    if (token.endsWith(",") || token.endsWith(";") || token.endsWith("...")) w += 0.7
                    if (token.endsWith("!") || token.endsWith("?")) w += 0.9
                    if (idx == tokens.lastIndex) w += 0.85 // Singers naturally hold the final word
                    w
                }
                val totalWeight = weights.sum().coerceAtLeast(1.0)

                val words = mutableListOf<LyricWord>()
                var cursorMs = lineStartMs.toDouble()
                for (idx in tokens.indices) {
                    val wDur = (usableDuration * (weights[idx] / totalWeight)).toLong().coerceAtLeast(140L)
                    val wStart = cursorMs.toLong()
                    val wEnd = wStart + wDur
                    val token = tokens[idx]
                    val emphasized = wDur >= 540L ||
                        token.endsWith("!") ||
                        (idx == tokens.lastIndex && wDur >= 440L) ||
                        (token.length >= 3 && token == token.uppercase() && token.any { it.isLetter() })
                    words.add(LyricWord(token, wStart, wEnd, emphasized))
                    cursorMs += wDur
                }
                result.add(LyricLine(lineStartMs, rawContent, words))
            }
        }

        return result
    }

    private fun estimateSyllables(word: String): Int {
        val clean = word.lowercase().replace(Regex("[^a-z]"), "")
        if (clean.length <= 3) return 1
        var count = 0
        var prevVowel = false
        for (ch in clean) {
            val isVowel = ch in "aeiouy"
            if (isVowel && !prevVowel) count++
            prevVowel = isVowel
        }
        if (clean.endsWith("e") && count > 1) count--
        return max(1, count)
    }

    private fun parseTimestampMatch(minStr: String?, secStr: String?, fracStr: String?): Long {
        val min = minStr?.toLongOrNull() ?: 0L
        val sec = secStr?.toLongOrNull() ?: 0L
        val frac = fracStr ?: "0"
        val millis = when (frac.length) {
            1 -> frac.toLong() * 100L
            2 -> frac.toLong() * 10L
            else -> frac.take(3).toLongOrNull() ?: 0L
        }
        return min * 60_000L + sec * 1_000L + millis
    }

    // --- Automatic English Lyrics Translation ---

    private fun fetchTranslationsForCurrentLyrics(expectedTrackKey: String) {
        val snapshot = lyricLines.map { it.text }
        if (snapshot.isEmpty()) return

        translateExecutor.execute {
            try {
                // Sample up to 6 lines first to detect if the song is already in English
                val sampleText = snapshot.filter { it.length >= 6 }.take(6).joinToString("\n")
                if (sampleText.isBlank()) return@execute

                val detectResult = translateBatchToEnglish(listOf(sampleText)) ?: return@execute
                val detectedLang = detectResult.first
                if (detectedLang.equals("en", ignoreCase = true) || detectedLang.startsWith("en-")) {
                    return@execute
                }

                // Translate in clean batches so line-by-line order stays aligned
                val batchSize = 14
                var startIdx = 0
                while (startIdx < snapshot.size) {
                    if (currentTrackKey != expectedTrackKey || !autoTranslateEnabled) return@execute
                    val endIdx = min(startIdx + batchSize, snapshot.size)
                    val batch = snapshot.subList(startIdx, endIdx)
                    val batchResp = translateBatchToEnglish(batch)

                    if (batchResp != null) {
                        val translatedLines = batchResp.second
                        val offset = startIdx
                        uiHandler.post {
                            if (currentTrackKey != expectedTrackKey || !autoTranslateEnabled) return@post
                            for (i in translatedLines.indices) {
                                val lineIndex = offset + i
                                if (lineIndex !in lineHolders.indices) continue
                                val orig = snapshot[lineIndex].trim()
                                val trans = translatedLines[i].trim()
                                if (trans.isNotBlank() && !isEffectivelySame(orig, trans)) {
                                    val tv = lineHolders[lineIndex].translationView
                                    tv.text = trans
                                    if (tv.visibility != View.VISIBLE) {
                                        tv.alpha = 0f
                                        tv.visibility = View.VISIBLE
                                        tv.animate().alpha(1f).setDuration(300L).start()
                                    }
                                }
                            }
                        }
                    }
                    startIdx = endIdx
                }
            } catch (_: Exception) {
            }
        }
    }

    private fun translateBatchToEnglish(lines: List<String>): Pair<String, List<String>>? {
        return try {
            val joined = lines.joinToString("\n")
            val body = "q=" + URLEncoder.encode(joined, "UTF-8")
            val conn = (URL("https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=en&dt=t")
                .openConnection() as HttpURLConnection).apply {
                requestMethod = "POST"
                connectTimeout = 5000
                readTimeout = 5000
                doOutput = true
                setRequestProperty("Content-Type", "application/x-www-form-urlencoded; charset=UTF-8")
                setRequestProperty("User-Agent", "Mozilla/5.0")
            }
            OutputStreamWriter(conn.outputStream, Charsets.UTF_8).use { it.write(body) }
            if (conn.responseCode !in 200..299) {
                conn.disconnect()
                return null
            }
            val raw = BufferedReader(InputStreamReader(conn.inputStream, Charsets.UTF_8)).use { it.readText() }
            conn.disconnect()

            val rootArr = JSONArray(raw)
            val detectedLang = rootArr.optString(2, "")
            val segments = rootArr.optJSONArray(0) ?: return null
            val sb = StringBuilder()
            for (i in 0 until segments.length()) {
                val seg = segments.optJSONArray(i) ?: continue
                sb.append(seg.optString(0, ""))
            }
            val splitLines = sb.toString().split("\n")
            detectedLang to splitLines
        } catch (_: Exception) {
            null
        }
    }

    private fun isEffectivelySame(a: String, b: String): Boolean {
        val normA = a.lowercase().replace(Regex("[^a-z0-9]"), "")
        val normB = b.lowercase().replace(Regex("[^a-z0-9]"), "")
        return normA == normB
    }

    // --- Rendering Word-by-Word Lyrics ---

    private fun renderLyricsViews() {
        val dp = resources.displayMetrics.density
        lyricsContainer.removeAllViews()
        lineHolders.clear()
        activeLineIndex = -1

        if (lyricLines.isEmpty()) {
            statusMessageView.visibility = View.VISIBLE
            statusMessageView.text = "No lyrics available."
            return
        }

        statusMessageView.visibility = View.GONE

        val fontSize = if (isLandscape) 34f else 28f
        val transFontSize = if (isLandscape) 17f else 15f
        val wordGap = (if (isLandscape) 10 else 8) * dp
        val lineGap = (if (isLandscape) 8 else 6) * dp

        for (line in lyricLines) {
            val lineWrapper = LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                gravity = Gravity.START
                clipChildren = false
                clipToPadding = false
                setPadding((4 * dp).toInt(), (16 * dp).toInt(), (4 * dp).toInt(), (18 * dp).toInt())
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
                setOnClickListener { toggleControlsVisibility() }
            }

            val wrapLayout = WordWrapLayout(this, wordGap.toInt(), lineGap.toInt()).apply {
                clipChildren = false
                clipToPadding = false
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
                setOnClickListener { toggleControlsVisibility() }
            }

            val wordViews = mutableListOf<TextView>()
            val wordStates = mutableListOf<WordState>()

            for (word in line.words) {
                val tv = TextView(this).apply {
                    text = word.text
                    textSize = fontSize
                    setTypeface(Typeface.create("sans-serif-black", Typeface.BOLD))
                    setTextColor(if (isSyncedLyrics) theme.inactiveText else theme.activeText)
                    includeFontPadding = false
                    setOnClickListener { toggleControlsVisibility() }
                }
                wordViews.add(tv)
                wordStates.add(WordState.UNPLAYED)
                wrapLayout.addView(tv)
            }

            val translationView = TextView(this).apply {
                text = ""
                textSize = transFontSize
                setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL))
                setTextColor(if (isSyncedLyrics) theme.inactiveText else theme.subText)
                visibility = View.GONE
                setPadding(0, (6 * dp).toInt(), 0, 0)
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
                setOnClickListener { toggleControlsVisibility() }
            }

            lineWrapper.addView(wrapLayout)
            lineWrapper.addView(translationView)

            lineHolders.add(LineViewHolder(lineWrapper, wrapLayout, translationView, wordViews, wordStates))
            lyricsContainer.addView(lineWrapper)
        }

        lyricsScrollView.scrollTo(0, 0)
        updateHighlightedLyrics(forceRefresh = true)
    }

    /**
     * Updates active line scrolling + individual word bounce & soft glow in real time.
     */
    private fun updateHighlightedLyrics(forceRefresh: Boolean = false) {
        if (lyricLines.isEmpty() || lineHolders.isEmpty()) return

        val dp = resources.displayMetrics.density
        val now = SystemClock.elapsedRealtime()
        val currentPosMs = (if (isCurrentlyPlaying) {
            syncedPositionMs + (now - syncedAtRealtimeMs)
        } else {
            syncedPositionMs
        }) + manualOffsetMs

        // Smooth proportional auto-scroll when a track only has plain (non-timestamped) lyrics
        if (!isSyncedLyrics) {
            if (isCurrentlyPlaying && currentTrackDurationMs > 0L) {
                val maxScroll = (lyricsContainer.height - lyricsScrollView.height).coerceAtLeast(0)
                if (maxScroll > 0) {
                    val rawProgress = currentPosMs.toFloat() / currentTrackDurationMs.toFloat()
                    val adjusted = ((rawProgress - 0.05f) / 0.87f).coerceIn(0f, 1f)
                    val targetY = (maxScroll * adjusted).toInt()
                    if (abs(lyricsScrollView.scrollY - targetY) > 2) {
                        lyricsScrollView.scrollTo(0, targetY)
                    }
                }
            }
            return
        }

        var newLineIndex = -1
        for (i in lyricLines.indices) {
            if (lyricLines[i].timeMs <= currentPosMs) {
                newLineIndex = i
            } else {
                break
            }
        }

        val lineChanged = newLineIndex != activeLineIndex || forceRefresh
        if (lineChanged) {
            val prevIndex = activeLineIndex
            activeLineIndex = newLineIndex

            // Reset & recolor non-active lines smoothly
            for (i in lineHolders.indices) {
                val holder = lineHolders[i]
                if (i != activeLineIndex) {
                    val targetColor = if (i < activeLineIndex) theme.pastText else theme.inactiveText
                    val targetScale = if (i < activeLineIndex) 0.96f else 0.98f
                    holder.root.animate()
                        .scaleX(targetScale)
                        .scaleY(targetScale)
                        .setDuration(320L)
                        .setInterpolator(DecelerateInterpolator())
                        .start()
                    holder.translationView.setTextColor(targetColor)

                    for (w in holder.wordViews.indices) {
                        val tv = holder.wordViews[w]
                        tv.setTextColor(targetColor)
                        tv.setShadowLayer(0f, 0f, 0f, Color.TRANSPARENT)
                        if (holder.wordStates[w] != WordState.UNPLAYED || i == prevIndex) {
                            tv.animate().translationY(0f).scaleX(1f).scaleY(1f).setDuration(240L).start()
                            holder.wordStates[w] = WordState.UNPLAYED
                        }
                    }
                } else {
                    holder.root.animate()
                        .scaleX(1f)
                        .scaleY(1f)
                        .setDuration(300L)
                        .setInterpolator(DecelerateInterpolator())
                        .start()
                    holder.translationView.setTextColor(theme.subText)
                }
            }

            // Smoothly scroll so the active line sits gracefully in the upper-middle sweet spot
            if (activeLineIndex in lineHolders.indices) {
                val activeView = lineHolders[activeLineIndex].root
                activeView.post {
                    val anchorRatio = if (isLandscape) 0.36f else 0.30f
                    val targetY = activeView.top - (lyricsScrollView.height * anchorRatio).toInt()
                    lyricsScrollView.smoothScrollTo(0, targetY.coerceAtLeast(0))
                }
            }
        }

        // Word-by-word emphasis bounce & soft glow on the active line
        if (activeLineIndex in lineHolders.indices) {
            val line = lyricLines[activeLineIndex]
            val holder = lineHolders[activeLineIndex]

            for (wIdx in line.words.indices) {
                val word = line.words[wIdx]
                val tv = holder.wordViews[wIdx]

                val newState = when {
                    currentPosMs < word.startMs -> WordState.UNPLAYED
                    currentPosMs <= word.endMs -> WordState.ACTIVE
                    else -> WordState.SUNG
                }

                if (newState != holder.wordStates[wIdx] || forceRefresh) {
                    holder.wordStates[wIdx] = newState
                    when (newState) {
                        WordState.UNPLAYED -> {
                            tv.setTextColor(theme.inactiveText)
                            tv.setShadowLayer(0f, 0f, 0f, Color.TRANSPARENT)
                            tv.animate().translationY(0f).scaleX(1f).scaleY(1f).setDuration(150L).start()
                        }
                        WordState.ACTIVE -> {
                            tv.setTextColor(theme.activeText)
                            if (word.isEmphasized) {
                                // Expressive float, gentle overshoot bounce & soft luminous glow
                                tv.setShadowLayer(16f * dp / 2f, 0f, 0f, theme.glowColor)
                                tv.animate()
                                    .translationY(-4.5f * dp)
                                    .scaleX(1.07f)
                                    .scaleY(1.07f)
                                    .setDuration(260L)
                                    .setInterpolator(OvershootInterpolator(1.7f))
                                    .start()
                            } else {
                                // Subtle crisp lift & soft glow
                                tv.setShadowLayer(8f * dp / 2f, 0f, 0f, theme.glowColor)
                                tv.animate()
                                    .translationY(-2.0f * dp)
                                    .scaleX(1.03f)
                                    .scaleY(1.03f)
                                    .setDuration(180L)
                                    .setInterpolator(DecelerateInterpolator())
                                    .start()
                            }
                        }
                        WordState.SUNG -> {
                            tv.setTextColor(theme.activeText)
                            tv.setShadowLayer(0f, 0f, 0f, Color.TRANSPARENT)
                            tv.animate()
                                .translationY(0f)
                                .scaleX(1f)
                                .scaleY(1f)
                                .setDuration(240L)
                                .setInterpolator(DecelerateInterpolator())
                                .start()
                        }
                    }
                }
            }
        }
    }

    // --- Custom Views: WordWrapLayout & Mini Equalizer ---

    /**
     * Lightweight FlowLayout so each word in a lyric line can bounce & glow independently
     * while wrapping naturally across lines.
     */
    private class WordWrapLayout(
        context: Context,
        private val horizontalGap: Int,
        private val verticalGap: Int
    ) : ViewGroup(context) {

        override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
            val maxWidth = max(1, MeasureSpec.getSize(widthMeasureSpec) - paddingLeft - paddingRight)
            var lineWidth = 0
            var lineHeight = 0
            var totalHeight = paddingTop + paddingBottom

            for (i in 0 until childCount) {
                val child = getChildAt(i)
                if (child.visibility == View.GONE) continue
                child.measure(
                    MeasureSpec.makeMeasureSpec(maxWidth, MeasureSpec.AT_MOST),
                    MeasureSpec.makeMeasureSpec(0, MeasureSpec.UNSPECIFIED)
                )
                val cw = child.measuredWidth
                val ch = child.measuredHeight

                if (lineWidth > 0 && lineWidth + cw > maxWidth) {
                    totalHeight += lineHeight + verticalGap
                    lineWidth = cw + horizontalGap
                    lineHeight = ch
                } else {
                    lineWidth += cw + horizontalGap
                    lineHeight = max(lineHeight, ch)
                }
            }
            totalHeight += lineHeight
            setMeasuredDimension(MeasureSpec.getSize(widthMeasureSpec), totalHeight)
        }

        override fun onLayout(changed: Boolean, l: Int, t: Int, r: Int, b: Int) {
            val maxWidth = max(1, (r - l) - paddingLeft - paddingRight)
            var x = paddingLeft
            var y = paddingTop
            var lineHeight = 0

            for (i in 0 until childCount) {
                val child = getChildAt(i)
                if (child.visibility == View.GONE) continue
                val cw = child.measuredWidth
                val ch = child.measuredHeight

                if (x > paddingLeft && (x - paddingLeft) + cw > maxWidth) {
                    x = paddingLeft
                    y += lineHeight + verticalGap
                    lineHeight = 0
                }
                child.layout(x, y, x + cw, y + ch)
                x += cw + horizontalGap
                lineHeight = max(lineHeight, ch)
            }
        }
    }

    /**
     * Minimal 3-bar animated equalizer icon (matches the little bars next to "Lover").
     */
    private class EqualizerView(context: Context) : View(context) {
        private val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            style = Paint.Style.FILL
        }
        private var playing = false
        private var phase = 0f

        private val animator = object : Runnable {
            override fun run() {
                if (!playing) return
                phase += 0.25f
                invalidate()
                postDelayed(this, 60L)
            }
        }

        fun setBarColor(color: Int) {
            paint.color = color
            invalidate()
        }

        fun setPlaying(isPlaying: Boolean) {
            if (playing == isPlaying) return
            playing = isPlaying
            removeCallbacks(animator)
            if (playing) post(animator) else invalidate()
        }

        override fun onDraw(canvas: Canvas) {
            super.onDraw(canvas)
            val w = width.toFloat()
            val h = height.toFloat()
            if (w <= 0f || h <= 0f) return

            val barW = w / 5f
            val gap = barW * 0.7f
            val offsets = floatArrayOf(0f, 1.8f, 3.4f)

            for (i in 0 until 3) {
                val frac = if (playing) {
                    (0.28f + 0.72f * ((sin((phase + offsets[i]).toDouble()) + 1.0) / 2.0)).toFloat()
                } else {
                    0.28f + i * 0.12f
                }
                val left = i * (barW + gap)
                val top = h * (1f - frac)
                canvas.drawRoundRect(left, top, left + barW, h, barW / 2f, barW / 2f, paint)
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
                setRequestProperty("User-Agent", "SonosLyricsAndroid/2.0")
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
