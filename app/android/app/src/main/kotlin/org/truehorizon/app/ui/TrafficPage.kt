package org.truehorizon.app.ui

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ColumnScope
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableLongStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.unit.dp
import org.truehorizon.app.AirTraffic
import org.truehorizon.app.Instruments
import org.truehorizon.app.Session
import org.truehorizon.app.link.Craft
import org.truehorizon.app.link.CraftFlag
import org.truehorizon.app.link.State
import org.truehorizon.app.link.Tone as PanelTone
import org.truehorizon.app.link.TrafficFlag
import org.truehorizon.app.link.Valid
import kotlin.math.cos
import kotlin.math.min
import kotlin.math.sin

/**
 * The aircraft the panel's receiver hears, as the panel's own Traffic page has them (firmware/panel/TrafficScreen.h): the
 * list at the left, the nearest first, and the chosen one's card at the right. Opened by the traffic chip, by Settings,
 * or by a touch on an aircraft on the outside view or a map, which is then the one chosen. One that sends no position is
 * on no map and cannot be warned of: this is the one place it is seen, under the rest.
 */
@Composable
fun TrafficPage() {
    beat()
    val t = Session.traffic
    val have = ready() && Session.haveTraffic
    val count = if (have) min(t.count, t.craft.size) else 0
    var chosen by remember { mutableLongStateOf(Instruments.Gutters.trafficAsked) }
    var sends by remember { mutableStateOf(false) }
    // The order is made again every three seconds, or when TRAFFIC comes or goes, so a row holds still under a finger.
    var order by remember { mutableStateOf(emptyList<Long>()) }
    val turn = Session.link.now() / 3000
    LaunchedEffect(turn, t.alertIcao, count == 0) {
        val now = (0 until count).map { t.craft[it] }.sortedBy { if (AirTraffic.has(it, CraftFlag.Alerted)) 0 else 1 }.map { it.icao }
        order = now
        // The nearest to begin with. After that the one chosen stays, though it is heard no more.
        if (chosen == 0L && now.isNotEmpty()) chosen = now[0]
    }
    val sim = ready() && has(Session.flight.state, State.Sim)
    val answers = has(t.flags, TrafficFlag.Answers)
    val about = when {
        !have -> waitingWords()
        !answers -> if (t.chipTone == PanelTone.Amber) "The receiver has stopped" else "No receiver answers"
        t.heard == 0 -> "Listening"
        else -> (if (sim) "Simulated · " else "") + "${t.heard} heard, nearest first" + if (t.unplaced > 0) " · ${t.unplaced} with no position" else ""
    }
    PageFrame("Traffic", about, detailColor = if (have && !answers) Ink.amber else Ink.dim) {
        if (!have) { Waiting(); return@PageFrame }
        Row(Modifier.fillMaxSize()) {
            Box(Modifier.weight(.56f).fillMaxHeight()) {
                val rows = order.mapNotNull { AirTraffic.find(t, it) }
                if (rows.isEmpty()) Waiting("No aircraft heard", "One without ADS-B is never heard. Look outside.")
                else {
                    val list = rememberLazyListState()
                    // Opened on one of them: its row is brought into sight.
                    LaunchedEffect(order.isEmpty()) { val at = order.indexOf(chosen); if (at > 3) list.scrollToItem(at) }
                    ScrollList(Modifier.fillMaxSize(), list) {
                        items(rows, key = { it.icao }) { c -> TrafficRow(c, c.icao == chosen) { chosen = c.icao } }
                        if (t.heard > count) item { Say("${t.heard - count} more, farther away", 13, Ink.dim, Running, Modifier.padding(16.dp)) }
                    }
                }
            }
            Column(Modifier.weight(.44f).fillMaxHeight().lines(start = true)) { Card(AirTraffic.find(t, chosen), chosen != 0L, sends) { sends = !sends } }
        }
    }
}

private fun ink(c: Craft) = if (AirTraffic.has(c, CraftFlag.Alerted)) Ink.amber else Ink.traffic

/** The way the aircraft's nose points, degrees true; its track without a heading. Not a number without either. */
private fun nose(): Float {
    val f = Session.flight
    return if (has(f.valid, Valid.TrueHeading)) f.trueHeading else if (has(f.valid, Valid.Track)) f.track else Float.NaN
}
/** Where to look: by the clock from the nose; its bearing without one. */
private fun where(c: Craft): String = if (c.clock in 1..12) "${c.clock} o'clock" else if (c.bearing.isFinite()) bearing(c.bearing) else "We have none"

@Composable
private fun TrafficRow(c: Craft, chosen: Boolean, onPick: () -> Unit) {
    beat()
    val held = remember { mutableStateOf(false) }
    val placed = AirTraffic.has(c, CraftFlag.Placed)
    val words = if (AirTraffic.has(c, CraftFlag.Alerted)) Ink.amber else Ink.ink
    Row(Modifier.fillMaxWidth().height(58.dp).rowLook(if (chosen) Tone.Selected else Tone.Plain, held = held.value).tap(held = held, onTap = onPick).padding(horizontal = 14.dp),
        verticalAlignment = Alignment.CenterVertically) {
        BearingDial(if (placed && c.bearing.isFinite()) c.bearing - (nose().takeIf { it.isFinite() } ?: 0f) else Float.NaN, ink(c))
        Spacer(Modifier.width(12.dp))
        Column(Modifier.weight(1f)) {
            Say(AirTraffic.name(c), 19, words, Numbers)
            val trouble = AirTraffic.trouble(c)
            Say(trouble ?: AirTraffic.kind(c), 13, if (trouble != null) Ink.amber else Ink.dim, Running)
        }
        Spacer(Modifier.width(8.dp))
        Column(horizontalAlignment = Alignment.End) {
            Row(verticalAlignment = Alignment.CenterVertically) {
                Say(AirTraffic.height(c), 17, if (c.altitudeFt == AirTraffic.NO_ALTITUDE) Ink.faint else words, Numbers)
                Trend(AirTraffic.trend(c), words)
            }
            val airborne = AirTraffic.has(c, CraftFlag.Airborne)
            Say(if (!airborne) "On the ground" else if (c.altitudeFt != AirTraffic.NO_ALTITUDE && c.relativeFt.isFinite()) AirTraffic.thousands(c.altitudeFt) + " ft" else "",
                13, Ink.dim, Running, Modifier.padding(end = 12.dp))
        }
        Column(Modifier.width(84.dp), horizontalAlignment = Alignment.End) {
            Row(verticalAlignment = Alignment.Bottom) {
                Say(AirTraffic.miles(c.nm), 19, if (c.nm.isFinite()) words else Ink.faint, Numbers)
                if (c.nm.isFinite()) Label("NM", Modifier.padding(start = 4.dp, bottom = 3.dp))
            }
            Say(if (placed) where(c) else "No position", 13, if (placed && c.bearing.isFinite()) Ink.dim else Ink.faint, Running)
        }
    }
}

/** Climbing or descending, after a height: an arrow in a place as wide whether it is there or not. */
@Composable
private fun Trend(way: Int, colour: Color) {
    Canvas(Modifier.size(12.dp, 14.dp)) {
        if (way == 0) return@Canvas
        val x = size.width / 2 + 1.dp.toPx(); val y = size.height / 2; val k = 1.dp.toPx() * way
        for ((a, b) in listOf(Offset(x, y + 4 * k) to Offset(x, y - 5 * k), Offset(x, y - 5 * k) to Offset(x - 3.dp.toPx(), y - 1.5f * k), Offset(x, y - 5 * k) to Offset(x + 3.dp.toPx(), y - 1.5f * k)))
            drawLine(colour, a, b, 1.4f.dp.toPx(), StrokeCap.Round)
    }
}

/** A ring with an arrow the way something lies from the nose, `turn` degrees right of it; the ring alone when that is not known. */
@Composable
internal fun BearingDial(turn: Float, colour: Color) {
    Canvas(Modifier.size(34.dp)) {
        drawCircle(Ink.line, size.minDimension / 2 - 1, style = Stroke(1.dp.toPx()))
        if (turn.isFinite()) arrowhead(center, 8.dp.toPx(), turn, colour, true)
    }
}

/** The panel's arrowhead, `angle` degrees clockwise from up; a diamond when that is not a number. Filled, or its outline. */
internal fun DrawScope.arrowhead(at: Offset, s: Float, angle: Float, colour: Color, filled: Boolean) {
    val shape = if (angle.isFinite()) floatArrayOf(0f, -1.25f, .95f, 1f, 0f, .5f, -.95f, 1f) else floatArrayOf(0f, -1f, .8f, 0f, 0f, 1f, -.8f, 0f)
    val a = if (angle.isFinite()) Math.toRadians(angle.toDouble()) else 0.0
    val co = cos(a).toFloat(); val si = sin(a).toFloat()
    fun path(grow: Float) = Path().apply {
        for (i in 0 until 4) {
            val x = shape[2 * i] * s * grow; val y = shape[2 * i + 1] * s * grow
            val px = at.x + x * co - y * si; val py = at.y + x * si + y * co
            if (i == 0) moveTo(px, py) else lineTo(px, py)
        }
        close()
    }
    drawPath(path(1.35f), Ink.night.copy(alpha = .75f * colour.alpha))
    if (filled) drawPath(path(1f), colour) else drawPath(path(1f), colour, style = Stroke(1.4f.dp.toPx()))
}

@Composable
private fun ColumnScope.Card(c: Craft?, asked: Boolean, sends: Boolean, onSends: () -> Unit) {
    beat()
    if (c == null) {
        Box(Modifier.weight(1f).fillMaxWidth()) { if (asked) Waiting("No longer heard") }
        return
    }
    val placed = AirTraffic.has(c, CraftFlag.Placed) && c.nm.isFinite()
    val alerted = AirTraffic.has(c, CraftFlag.Alerted)
    Row(Modifier.fillMaxWidth().height(62.dp).lines(bottom = true).padding(horizontal = 16.dp), verticalAlignment = Alignment.CenterVertically) {
        Column(Modifier.weight(1f)) {
            Say(AirTraffic.kind(c), 13, Ink.dim, Running)
            Say(AirTraffic.name(c), 25, if (alerted) Ink.amber else Ink.ink, Numbers)
        }
        Column(horizontalAlignment = Alignment.End) {
            val state = if (alerted) "TRAFFIC" else if (!AirTraffic.has(c, CraftFlag.Airborne)) "On the ground" else ""
            if (state.isNotEmpty()) Say(state, 14, if (alerted) Ink.amber else Ink.dim, Running)
            AirTraffic.trouble(c)?.let { Say(it, 14, Ink.amber, Running) }
        }
    }
    ScrollColumn(Modifier.weight(1f).fillMaxWidth()) {
        fun feetOr(v: Int, none: Boolean) = if (none) DASH else AirTraffic.thousands(v) + " ft"
        val squawk = AirTraffic.squawk(c).let { if (it == AirTraffic.DASHES) DASH else it }
        val trouble = AirTraffic.trouble(c) != null
        if (sends) {
            Fact("ICAO address", AirTraffic.address(c))
            Fact("Squawk", squawk, color = if (trouble) Ink.amber else Ink.ink)
            Fact("Position", if (AirTraffic.has(c, CraftFlag.Placed)) latLon(c.latitude * 1e-7, c.longitude * 1e-7) else DASH)
            Fact("Position accuracy", if (c.accuracyM == 0) DASH else if (c.accuracyM >= 1852) "${(c.accuracyM / 1852f).toInt()} NM" else "${c.accuracyM} m")
            Fact("Position age", if (AirTraffic.has(c, CraftFlag.Placed)) "${c.placedS} s" else DASH)
            Fact("GPS altitude", feetOr(c.gpsAltitude25 * 25, c.gpsAltitude25 == -32768))
            Fact("Last heard", if (c.heardS < 2) "Now" else "${c.heardS} s ago")
            Fact("Signal", if (c.signalDbm == 0) DASH else "−${-c.signalDbm} dBm · ${c.frames} a second")
            Fact("ADS-B version", if (c.version == 255) DASH else "${c.version}")
            val also = if (AirTraffic.has(c, CraftFlag.Resolution)) "TCAS climb or descent" else if (AirTraffic.has(c, CraftFlag.Ident)) "Ident" else if (AirTraffic.has(c, CraftFlag.Military)) "Military" else ""
            if (also.isNotEmpty()) Fact("Also", also)
        } else {
            if (placed) Column(Modifier.fillMaxWidth().lines(bottom = true).padding(horizontal = 16.dp, vertical = 10.dp)) {
                Row(verticalAlignment = Alignment.CenterVertically) {
                    Plot(c)
                    Spacer(Modifier.width(18.dp))
                    Column(verticalArrangement = Arrangement.spacedBy(3.dp)) {
                        Figure("Look", where(c))
                        Figure("Distance", AirTraffic.miles(c.nm) + " NM")
                        if (c.altitudeFt != AirTraffic.NO_ALTITUDE) Figure(if (c.relativeFt.isFinite()) "Height from ours" else "Altitude", AirTraffic.height(c), AirTraffic.trend(c))
                    }
                }
                val pass = AirTraffic.pass(c)
                if (pass.isNotEmpty()) Say(pass, 15, if (AirTraffic.passing(c)) Ink.ink else Ink.dim, Running, Modifier.padding(top = 6.dp))
            } else Column(Modifier.fillMaxWidth().lines(bottom = true).padding(horizontal = 16.dp, vertical = 12.dp), verticalArrangement = Arrangement.spacedBy(6.dp)) {
                val sent = AirTraffic.has(c, CraftFlag.Placed)
                Say(if (sent) "We have no position" else "It sends no position", 16, Ink.ink, Running)
                Say("It is not on the map or the outside view, and TRAFFIC cannot warn of it.", 14, Ink.dim, Running, lines = 3)
                if (c.altitudeFt != AirTraffic.NO_ALTITUDE) Figure(if (c.relativeFt.isFinite()) "Height from ours" else "Altitude", AirTraffic.height(c), AirTraffic.trend(c))
            }
            Fact("Altitude", feetOr(c.altitudeFt, c.altitudeFt == AirTraffic.NO_ALTITUDE))
            Fact("Vertical speed", if (c.rateFpm == AirTraffic.NO_RATE) DASH else (if (c.rateFpm > 0) "+" else "") + AirTraffic.thousands(c.rateFpm) + " fpm")
            Fact("Track", if (c.track < 0) DASH else bearing(c.track.toFloat()))
            Fact("Groundspeed", if (c.speedKt < 0) DASH else "${c.speedKt} kt")
            Fact("Squawk", squawk, color = if (trouble) Ink.amber else Ink.ink)
        }
    }
    Cells(Modifier.fillMaxWidth().height(52.dp).lines(top = true), frame = false) {
        Key("All it sends", Modifier.weight(1f), if (sends) Tone.Selected else Tone.Plain, minWidth = 0.dp, onPress = onSends)
        Key("Show on map", Modifier.weight(1f), enabled = placed, minWidth = 0.dp) { showTrafficOnMap(c) }
    }
}

@Composable
private fun Figure(name: String, value: String, trend: Int = 0) {
    Column {
        Label(name, size = 11)
        Row(verticalAlignment = Alignment.CenterVertically) { Say(value, 20, Ink.ink, Numbers); Trend(trend, Ink.ink) }
    }
}

private val RINGS = intArrayOf(1, 2, 5, 10, 20, 40, 80, 160, 320)

/** Where it is and the way it goes, from above, the nose up: ourselves in the middle, and the ring's distance at its foot. */
@Composable
private fun Plot(c: Craft) {
    val ring = RINGS.firstOrNull { it >= c.nm } ?: RINGS.last()
    val nose = nose()
    Column(horizontalAlignment = Alignment.CenterHorizontally) {
        Canvas(Modifier.size(116.dp)) {
            val r = size.minDimension / 2 - 4.dp.toPx(); val m = center
            drawCircle(Ink.ink.copy(alpha = .2f), r, m, style = Stroke(1.dp.toPx()))
            drawCircle(Ink.ink.copy(alpha = .11f), r / 2, m, style = Stroke(1.dp.toPx()))
            for (k in 0 until 12) {
                val a = Math.toRadians(k * 30.0); val s = sin(a).toFloat(); val co = cos(a).toFloat()
                val inner = r - (if (k % 3 == 0) 6 else 3).dp.toPx()
                drawLine(Ink.ink.copy(alpha = if (k % 3 == 0) .5f else .28f), Offset(m.x + inner * s, m.y - inner * co), Offset(m.x + r * s, m.y - r * co), 1.dp.toPx())
            }
            arrowhead(m, 6.dp.toPx(), 0f, if (nose.isFinite()) Ink.ink else Ink.dim, true)
            val up = if (nose.isFinite()) nose else 0f
            val b = Math.toRadians((c.bearing - up).toDouble()); val scale = r / ring
            val at = Offset(m.x + sin(b).toFloat() * c.nm * scale, m.y - cos(b).toFloat() * c.nm * scale)
            val way = if (c.track >= 0) c.track - up else Float.NaN
            val minute = if (c.speedKt > 0) c.speedKt / 60f * scale else 0f
            if (way.isFinite() && minute > 9.dp.toPx()) {
                val w = Math.toRadians(way.toDouble()); val reach = min(minute, r * .8f)
                drawLine(ink(c).copy(alpha = .56f), at, Offset(at.x + sin(w).toFloat() * reach, at.y - cos(w).toFloat() * reach), 1.2f.dp.toPx())
            }
            arrowhead(at, 7.dp.toPx(), way, ink(c), AirTraffic.filled(c))
        }
        Label(if (nose.isFinite()) "$ring NM" else "$ring NM · north up", size = 11, color = Ink.faint)
    }
}
