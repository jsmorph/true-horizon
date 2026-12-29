package org.truehorizon.app

import org.truehorizon.app.gpu.Batch
import org.truehorizon.app.link.Craft
import org.truehorizon.app.link.CraftFlag
import org.truehorizon.app.link.Traffic
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt
import kotlin.math.sin

/**
 * Other aircraft, as the panel's ADS-B receiver hears them and the panel judges them (the Traffic message;
 * firmware/panel/TrafficView.h and TrafficScreen.h). Which one is near, which one comes too close and how near it will
 * pass are the panel's to say. Here is only what the outside view, the maps and the Traffic page share: the words for
 * one, its colour, and where it is by now. The panel's arrowhead and diamond are here too, for the display's own drawing.
 */
internal object AirTraffic {
    /** Cyan, the panel's trafficInk: never taken for our own aircraft, which is white. */
    val CYAN = 0xFF7DEBFF.toInt()
    val AMBER = 0xFFFFB224.toInt()
    private val NIGHT = 0xFF04070C.toInt()
    /** craft.altitudeFt when the aircraft has sent none. */
    const val NO_ALTITUDE = Int.MIN_VALUE
    const val NO_SQUAWK = 65535
    const val NO_RATE = -32768

    fun has(c: Craft, flag: Int) = c.flags and flag != 0
    fun colour(c: Craft) = if (has(c, CraftFlag.Alerted)) AMBER else CYAN
    /** Its symbol is filled: near, or too close. */
    fun filled(c: Craft) = has(c, CraftFlag.Near or CraftFlag.Alerted)
    /** Near enough our height to matter now. The rest step back. */
    fun level(c: Craft) = has(c, CraftFlag.Level or CraftFlag.Alerted)
    fun trend(c: Craft) = if (has(c, CraftFlag.Climbing)) 1 else if (has(c, CraftFlag.Descending)) -1 else 0

    /** The aircraft the panel sent, by its address; null when it is not among them. */
    fun find(t: Traffic, icao: Long): Craft? {
        for (i in 0 until min(t.count, t.craft.size)) if (t.craft[i].icao == icao) return t.craft[i]
        return null
    }

    /** Seconds since the panel worked out where they are: the places in the message are moved on by it, at most two seconds. */
    fun age(t: Traffic): Float {
        val l = Session.link
        return if (l.clockKnown) ((l.panelNow() - t.panelMs) / 1000f).coerceIn(0f, 2f) else 0f
    }
    /** How far one goes in `seconds` along its track: degrees of latitude, and degrees of longitude at its place. */
    private fun moved(c: Craft, seconds: Float) = if (c.track < 0 || c.speedKt <= 0 || !has(c, CraftFlag.Airborne)) 0.0 else c.speedKt * seconds / 3600.0 / 60
    fun latitude(c: Craft, seconds: Float) = c.latitude * 1e-7 + moved(c, seconds) * cos(Math.toRadians(c.track.toDouble()))
    fun longitude(c: Craft, seconds: Float) =
        c.longitude * 1e-7 + moved(c, seconds) * sin(Math.toRadians(c.track.toDouble())) / max(.05, cos(Math.toRadians(c.latitude * 1e-7)))

    // ---- Words, the panel's own ------------------------------------------------------------------------------
    fun name(c: Craft): String = if (c.call.isNotEmpty()) c.call else address(c)
    fun address(c: Craft): String = hex(c.icao)
    private fun hex(v: Long): String {
        val s = (v and 0xffffff).toString(16).uppercase()
        return "000000".substring(s.length) + s
    }
    fun squawk(c: Craft): String {
        if (c.squawk == NO_SQUAWK) return DASHES
        val s = c.squawk.toString(8)
        return if (s.length < 4) "0000".substring(s.length) + s else s
    }
    /** What the three codes set aside for trouble say (squawkMeaning, Traffic.h). */
    fun trouble(c: Craft): String? = when (squawk(c)) { "7500" -> "Hijack"; "7600" -> "Radio failure"; "7700" -> "Emergency"; else -> null }
    private val KINDS = arrayOf("", "Light aircraft", "Small aircraft", "Large aircraft", "Large, strong wake", "Heavy aircraft",
        "High performance", "Helicopter", "", "Glider", "Balloon or airship", "Parachutist", "Ultralight", "", "Drone", "Spacecraft", "",
        "Emergency vehicle", "Service vehicle", "Obstacle", "Obstacle", "Obstacle")
    /** What it is (kindName, Traffic.h). */
    fun kind(c: Craft): String = (if (c.category in KINDS.indices) KINDS[c.category] else "").ifEmpty { "Type not given" }

    fun thousands(v: Int): String {
        val s = abs(v).toString()
        val b = StringBuilder(if (v < 0) "−" else "")
        for (i in s.indices) { if (i > 0 && (s.length - i) % 3 == 0) b.append(','); b.append(s[i]) }
        return b.toString()
    }
    /** Its height against ours in hundreds of feet, as beside a symbol: +05, −12, 00. Its own altitude when ours is not known. */
    fun hundreds(c: Craft): String {
        if (!c.relativeFt.isFinite()) return if (c.altitudeFt == NO_ALTITUDE) "" else thousands((c.altitudeFt / 100f).roundToInt() * 100) + " ft"
        val h = (c.relativeFt / 100).roundToInt()
        if (h == 0) return "00"
        return (if (h < 0) "−" else "+") + (if (abs(h) < 10) "0" else "") + abs(h)
    }
    /** The same in feet, for a list: +1,300 ft. */
    fun height(c: Craft): String {
        if (c.altitudeFt == NO_ALTITUDE) return DASHES
        if (!c.relativeFt.isFinite()) return thousands(c.altitudeFt) + " ft"
        val ft = (c.relativeFt / 100).roundToInt() * 100
        return if (ft == 0) "Level" else (if (ft > 0) "+" else "") + thousands(ft) + " ft"
    }
    /** 0.4, 7.5, 21.9, 146: as the panel writes miles. */
    fun miles(nm: Float): String {
        if (!nm.isFinite()) return DASHES
        if (nm >= 99.95f) return nm.roundToInt().toString()
        val t = (nm * 10).roundToInt()
        return "${t / 10}.${t % 10}"
    }
    /** How near it will come, both going on as they are now; empty when that cannot be said (passWords, TrafficScreen.h). */
    fun pass(c: Craft): String = when (c.passS) {
        65535 -> ""
        65534 -> "Keeping its distance"
        65533 -> "Passes in over 20 min"
        0 -> "Going away"
        else -> "Passes ${miles(c.passNm10 / 10f)} NM away, in ${c.passS / 60}:${if (c.passS % 60 < 10) "0" else ""}${c.passS % 60}"
    }
    /** It is about to pass, in ink; the rest of what [pass] says is quiet. */
    fun passing(c: Craft) = c.passS in 1..65532
    const val DASHES = "– –"

    // ---- The symbol ------------------------------------------------------------------------------------------
    private val ARROW = floatArrayOf(0f, -1.25f, .95f, 1f, 0f, .5f, -.95f, 1f)
    private val DIAMOND = floatArrayOf(0f, -1f, .8f, 0f, 0f, 1f, -.8f, 0f)
    private val q = FloatArray(8)

    /**
     * An arrowhead the way it goes, `angle` degrees clockwise from up, or a diamond when that is not a number; `size` its
     * half height. Filled when it is near, else its outline, in a dark edge that holds it on snow and on the map.
     */
    fun symbol(b: Batch, x: Float, y: Float, size: Float, angle: Float, filled: Boolean, colour: Int, alpha: Float, line: Float) {
        val turned = angle.isFinite()
        val shape = if (turned) ARROW else DIAMOND
        val a = if (turned) Math.toRadians(angle.toDouble()) else 0.0
        val co = cos(a).toFloat(); val si = sin(a).toFloat()
        fun place(grow: Float) {
            for (i in 0 until 4) {
                val px = shape[2 * i] * size * grow; val py = shape[2 * i + 1] * size * grow
                q[2 * i] = x + px * co - py * si; q[2 * i + 1] = y + px * si + py * co
            }
        }
        // The arrowhead's notch makes it two triangles.
        fun solid(c: Int) { b.triangle(q[0], q[1], q[2], q[3], q[4], q[5], c); b.triangle(q[0], q[1], q[4], q[5], q[6], q[7], c) }
        place(1.35f); solid(with(NIGHT, alpha * .75f))
        place(1f)
        if (filled) solid(with(colour, alpha)) else b.path(q, 4, line, with(colour, alpha), closed = true)
    }
    /** The arrow after a height, its middle at x: up for a climb. */
    fun trendArrow(b: Batch, x: Float, y: Float, way: Int, colour: Int, d: Float) {
        if (way == 0) return
        val tip = y - way * 5 * d; val foot = y + way * 4 * d; val barb = tip + way * 3.5f * d
        for (pass in 0..1) {
            val w = (if (pass == 0) 3.2f else 1.3f) * d; val c = if (pass == 0) with(NIGHT, .8f) else colour
            b.line(x, foot, x, tip, w, c); b.line(x, tip, x - 3 * d, barb, w, c); b.line(x, tip, x + 3 * d, barb, w, c)
        }
    }
    fun with(colour: Int, alpha: Float): Int = (colour and 0xffffff) or ((((colour ushr 24) and 0xff) * alpha.coerceIn(0f, 1f)).roundToInt() shl 24)
}
