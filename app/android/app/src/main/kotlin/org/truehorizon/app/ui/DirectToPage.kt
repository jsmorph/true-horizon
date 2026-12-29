package org.truehorizon.app.ui

import android.content.Context
import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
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
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.dp
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.withContext
import org.truehorizon.app.Instruments
import org.truehorizon.app.Page
import org.truehorizon.app.Session
import org.truehorizon.app.link.Cmd
import org.truehorizon.app.link.GlideFlag
import org.truehorizon.app.link.Leg
import org.truehorizon.app.link.PlanPoint
import org.truehorizon.app.link.State
import org.truehorizon.app.link.Valid
import org.truehorizon.app.nat.Native
import java.util.Locale
import kotlin.math.min
import kotlin.math.roundToInt

/** The page's lists, as the panel's Direct-to has them: what was typed, the nearest places, those chosen before, the flight plan. */
private enum class Tab { Search, Nearest, Recent, Plan }

/** The kinds a list can be kept to, and their bits as Native.nearestOf takes them: 1 shl the kind of place. */
private val KINDS = listOf("All" to 0xE, "Airports" to 0x2, "Navaids" to 0x4, "Waypoints" to 0x8)

/** The most a plan holds (planCapacity, Navigation.h). */
private const val PLAN_MOST = 12

/** The last few places chosen on this phone, the newest first, kept between runs. The panel keeps its own, which the link does not carry. */
private object Recents {
    private const val MOST = 12
    private fun store() = Session.context.getSharedPreferences("true-horizon", Context.MODE_PRIVATE)
    fun list(): List<Place> = Place.list(store().getString("recents", "") ?: "")
    fun remember(p: Place) {
        val kept = (listOf(p) + list().filter { it.ident != p.ident || it.kind != p.kind || distanceNm(it.latitude, it.longitude, p.latitude, p.longitude) > 2 }).take(MOST)
        store().edit().putString("recents", kept.joinToString("\n") { "${it.kind}\t${it.ident}\t${it.name}\t${it.latitude}\t${it.longitude}\t${it.elevationFt}\t0\t${it.figure}\t${it.figureWord}" }).apply()
    }
}

/**
 * Direct-to, as the panel's own page (DirectScreen.h): a search line and three lists at the left, Nearest, Recent and the
 * flight plan, and at the right the card of the place chosen, with what to do with it: fly direct to it, or put it in the
 * plan. Typing takes the right side for the keyboard, under a short card of the best match, so Fly direct follows the last
 * letter. The leg being flown is under the title, in magenta, and the key that ends it at the line's end.
 */
@Composable
fun DirectToPage() {
    beat()
    val finder = remember { FinderState() }
    val ready = ready()
    val nav = Session.nav
    val leg = readyNav() && has(nav.leg, Leg.Active)
    val asked = remember { Instruments.Gutters.directAsked.also { Instruments.Gutters.directAsked = "" } }
    // Opened with a plan being flown, on the plan; from one of the bar's aerodromes, on the nearest.
    var tab by remember { mutableStateOf(if (asked.isEmpty() && leg && nav.planIndex >= 0) Tab.Plan else Tab.Nearest) }
    var kinds by remember { mutableIntStateOf(1) }  // The aerodromes to begin with, as the panel's.
    var chosen by remember { mutableStateOf<Place?>(null) }
    var picked by remember { mutableIntStateOf(if (leg) nav.planIndex else -1) }
    var insertAt by remember { mutableIntStateOf(-1) }
    val planCount = if (readyNav()) nav.planCount.coerceIn(0, nav.plan.size) else 0
    if (picked >= planCount) picked = -1

    val have = havePlace()
    val cell = if (have) (placeLatitude() * 20).roundToInt() * 100000 + (placeLongitude() * 20).roundToInt() else Int.MIN_VALUE
    val query = finder.query.trim()
    var near by remember { mutableStateOf<List<Place>?>(null) }
    var recent by remember { mutableStateOf(Recents.list()) }
    LaunchedEffect(cell, kinds, have) {
        val lat = placeLatitude(); val lon = placeLongitude()
        val list = if (have) withContext(Dispatchers.Default) { Place.list(Native.nearestOf(lat, lon, KINDS[kinds].second, 40)) } else emptyList()
        near = list
        // The card beside the list is never empty without a reason: the place flown to, the one asked for, else the nearest.
        val want = asked.ifEmpty { if (leg) nav.toIdent else "" }
        if (chosen == null && tab == Tab.Nearest) chosen = list.firstOrNull { want.isNotEmpty() && it.ident == want } ?: list.take(5).firstOrNull { it.kind == Place.AIRPORT && it.figure.isNotEmpty() } ?: list.firstOrNull()
    }
    LaunchedEffect(query, have) {
        val lat = placeLatitude(); val lon = placeLongitude()
        val list = if (query.isEmpty()) emptyList() else withContext(Dispatchers.Default) { Place.list(Native.search(query, have, lat, lon)) }
        finder.found = list
        finder.answered = query
        if (query.isNotEmpty()) { chosen = list.firstOrNull(); finder.list.scrollToItem(0) }
    }

    fun fly(p: Place) {
        Recents.remember(p); recent = Recents.list()
        Session.send(Cmd.DirectTo, a = p.kind, latitude = p.latitude, longitude = p.longitude, text = p.ident)
        Session.open(Page.Flight)
    }
    fun add(p: Place) {
        Recents.remember(p); recent = Recents.list()
        Session.send(Cmd.PlanAdd, a = p.kind, b = insertAt, latitude = p.latitude, longitude = p.longitude, text = p.ident)
        if (insertAt >= 0) insertAt++
        finder.used = true
    }
    fun show(t: Tab) {
        if (t == Tab.Plan) { insertAt = -1; picked = if (leg) nav.planIndex else -1 }
        if (t == Tab.Nearest && chosen == null) chosen = near?.firstOrNull()
        tab = t
        rearm()
    }

    val detail = when {
        !ready -> waitingWords()
        insertAt >= 0 -> "Adding before ${if (insertAt < planCount) nav.plan[insertAt].ident else "the end"}"
        leg -> "Flying to ${nav.toIdent.ifEmpty { "the point" }}" + if (has(nav.leg, Leg.Valid)) " · ${miles(nav.nm)}" else ""
        else -> "Choose where to fly"
    }
    PageFrame(if (tab == Tab.Plan) "Flight plan" else "Direct-to", detail, detailColor = if (ready && leg && insertAt < 0) Ink.magenta else Ink.dim, actions = {
        if (leg) ConfirmKey("End route", "Confirm end", minWidth = 0.dp) { Session.send(Cmd.EndRoute) }
    }) {
        BoxWithConstraints(Modifier.fillMaxSize()) {
            val pageHeight = maxHeight
            Row(Modifier.fillMaxSize()) {
                Column(Modifier.weight(1f).fillMaxHeight()) {
                    Row(Modifier.fillMaxWidth().height(52.dp).lines(bottom = true)) {
                        val held = remember { mutableStateOf(false) }
                        Box(Modifier.weight(1f).fillMaxHeight().rowLook(if (tab == Tab.Search) Tone.Selected else Tone.Plain, held = held.value)
                            .tap(tab != Tab.Search, held) { show(Tab.Search) }) {
                            SearchLine(finder, if (query.isNotEmpty() && finder.answered == query) finder.found.size else null, Modifier.fillMaxWidth(), mark = tab == Tab.Search, hint = "Search")
                        }
                        Cells(Modifier.fillMaxHeight(), frame = false) {
                            Chip("Nearest", tab == Tab.Nearest) { show(Tab.Nearest) }
                            Chip("Recent", tab == Tab.Recent) { show(Tab.Recent) }
                            Chip("Plan", tab == Tab.Plan, count = planCount) { show(Tab.Plan) }
                        }
                    }
                    if (tab == Tab.Nearest) Cells(Modifier.fillMaxWidth().height(44.dp).lines(bottom = true), frame = false) {
                        KINDS.forEachIndexed { i, k -> Chip(k.first, kinds == i, Modifier.weight(3.4f + k.first.length)) { kinds = i } }
                    }
                    Box(Modifier.weight(1f).fillMaxWidth()) {
                        when (tab) {
                            Tab.Plan -> PlanList(planCount, picked, leg) { picked = if (picked == it) -1 else it }
                            Tab.Nearest -> when {
                                !have -> Waiting("No position yet", "Type to search")
                                near == null -> Waiting("Searching")
                                near!!.isEmpty() -> Waiting("None within reach", "Type to search")
                                else -> PlaceRows(near!!, chosen) { chosen = it }
                            }
                            Tab.Recent -> if (recent.isEmpty()) Waiting("Nothing chosen yet", "Places flown to or planned are kept here") else PlaceRows(recent, chosen) { chosen = it }
                            Tab.Search -> when {
                                query.isEmpty() -> if (recent.isEmpty()) Waiting("Type an ident or a name") else PlaceRows(recent, chosen) { chosen = it }
                                finder.answered != query -> Waiting("Searching")
                                finder.found.isEmpty() -> Waiting("Nothing matches $query")
                                else -> PlaceRows(finder.found, chosen, finder) { chosen = it }
                            }
                        }
                    }
                }
                Column(Modifier.weight(1f).fillMaxHeight().lines(start = true)) {
                    val room = planCount < PLAN_MOST
                    when (tab) {
                        Tab.Plan -> PlanCard(planCount, picked, leg, ready, onPick = { picked = it },
                            onInsert = { insertAt = it; finder.clear(); chosen = null; tab = Tab.Search; rearm() },
                            onAdd = { insertAt = -1; finder.clear(); chosen = null; tab = Tab.Search; rearm() })
                        Tab.Search -> {
                            // As the panel's: the short card over the keys, which keep a finger's height on any phone.
                            val keyHeight = ((pageHeight - 124.dp) / 4).coerceIn(42.dp, 92.dp)
                            ShortCard(chosen, Modifier.weight(1f))
                            PlaceKeys(chosen, ready, room, insertAt >= 0, ::add, ::fly)
                            Keyboard(Modifier.fillMaxWidth(), keyHeight, finder.query.isNotEmpty(), onType = { finder.type(it) }, onDelete = { finder.delete() })
                        }
                        else -> {
                            PlaceCard(chosen)
                            PlaceKeys(chosen, ready, room, insertAt >= 0, ::add, ::fly)
                        }
                    }
                }
            }
        }
    }
}

/** The place flown to is magenta wherever it is written, and nothing else is. */
private fun flownTo(p: Place): Boolean = readyNav() && has(Session.nav.leg, Leg.Active) && Session.nav.toIdent == p.ident && Session.nav.toKind == p.kind

/** The way the aircraft goes over the ground, for an arrow turned from it; not a number without one. */
private fun course(): Float { val f = Session.flight; return if (ready() && has(f.valid, Valid.Track)) f.track else Float.NaN }

@Composable
private fun PlaceRows(list: List<Place>, chosen: Place?, finder: FinderState? = null, onPick: (Place) -> Unit) {
    ScrollList(Modifier.fillMaxSize(), finder?.list ?: rememberLazyListState()) {
        itemsIndexed(list) { _, p -> PlaceRow(p, chosen != null && p.ident == chosen.ident && p.kind == chosen.kind && p.latitude == chosen.latitude) { onPick(p) } }
    }
}

/** One place of a list, as the panel's row: which way it lies, its ident over its name, the figure of its kind, how far and which way. */
@Composable
private fun PlaceRow(p: Place, chosen: Boolean, onPick: () -> Unit) {
    beat()
    val held = remember { mutableStateOf(false) }
    val flown = flownTo(p)
    val known = havePlace()
    val lat = placeLatitude(); val lon = placeLongitude()
    val way = if (known) bearingTrue(lat, lon, p.latitude, p.longitude) else Float.NaN
    Row(Modifier.fillMaxWidth().height(58.dp).rowLook(if (chosen) Tone.Selected else Tone.Plain, held = held.value).tap(held = held, onTap = onPick).padding(horizontal = 12.dp),
        verticalAlignment = Alignment.CenterVertically) {
        BearingDial(way - course(), if (flown) Ink.magenta else Ink.ink)
        Spacer(Modifier.width(12.dp))
        Column(Modifier.weight(1f)) {
            Say(p.ident, 19, if (flown) Ink.magenta else Ink.ink, Numbers)
            Say(p.words, 13, Ink.dim, Running)
        }
        Spacer(Modifier.width(8.dp))
        Column(horizontalAlignment = Alignment.End) {
            if (p.figure.isNotEmpty()) Say(p.figure, 15, Ink.ink, Numbers)
            if (p.figureWord.isNotEmpty()) Say(p.figureWord, 13, Ink.dim, Running)
        }
        Column(Modifier.width(76.dp), horizontalAlignment = Alignment.End) {
            Row(verticalAlignment = Alignment.Bottom) {
                Say(if (known) milesBare(distanceNm(lat, lon, p.latitude, p.longitude)) else DASH, 19, if (known) Ink.ink else Ink.faint, Numbers)
                if (known) Label("NM", Modifier.padding(start = 4.dp, bottom = 3.dp))
            }
            if (known) Say(bearing(way), 13, Ink.dim, Numbers)
        }
    }
}

private fun kindOf(p: Place) = when (p.kind) { 1 -> "Airport"; 2 -> "Navaid"; 3 -> "Waypoint"; else -> "Point" }

/** How long to go `nm` at the speed over the ground now, minutes; not a number under 20 kt, as on the panel. */
private fun minutesFor(nm: Float): Float { val f = Session.flight; return if (ready() && has(f.valid, Valid.Gs) && f.gsKt >= 20) nm / f.gsKt * 60 else Float.NaN }
/** When that is by the panel's clock: 15:02Z. Empty without the time. */
private fun arrival(minutes: Float): String {
    val f = Session.flight
    if (!minutes.isFinite() || !has(f.valid, Valid.Clock)) return ""
    val at = ((f.hour * 60 + f.minute + f.second / 60f + minutes).roundToInt()) % 1440
    return String.format(Locale.US, "%02d:%02dZ", at / 60, at % 60)
}

/** The leg from here to a place: how far, which way, how long, and when that is. */
@Composable
private fun LegFigures(latitude: Double, longitude: Double) {
    val known = havePlace()
    val lat = placeLatitude(); val lon = placeLongitude()
    val nm = if (known) distanceNm(lat, lon, latitude, longitude) else Float.NaN
    val time = minutesFor(nm); val eta = arrival(time)
    Row(Modifier.fillMaxWidth().height(56.dp).lines(bottom = true).padding(horizontal = 16.dp), verticalAlignment = Alignment.CenterVertically) {
        Column(Modifier.weight(1f)) {
            Row(verticalAlignment = Alignment.Bottom) {
                Say(milesBare(nm), 21, if (known) Ink.ink else Ink.faint, Numbers)
                if (known) { Label("NM", Modifier.padding(start = 4.dp, bottom = 4.dp, end = 14.dp)); Say(bearing(bearingTrue(lat, lon, latitude, longitude)), 21, Ink.ink, Numbers) }
            }
            Label(if (known) "From here" else "No position", size = 11, color = if (known) Ink.dim else Ink.amber)
        }
        Column(horizontalAlignment = Alignment.End) {
            Say(duration(time), 21, if (time.isFinite()) Ink.ink else Ink.faint, Numbers)
            Label(if (eta.isEmpty()) "ETE" else "ETA $eta", size = 11)
        }
    }
}

/** What the panel's database says of a place, as its card has it: the line under its ident first, then names and values. */
@Composable
private fun factsOf(kind: Int, ident: String, name: String, latitude: Double, longitude: Double, elevationFt: Int): List<Pair<String, String>> {
    var facts by remember(kind, ident, latitude, longitude) { mutableStateOf(emptyList<Pair<String, String>>()) }
    LaunchedEffect(kind, ident, latitude, longitude) {
        facts = withContext(Dispatchers.Default) {
            Native.placeFacts(kind, ident, name, latitude, longitude, elevationFt).lineSequence().filter { '\t' in it }.map { it.substringBefore('\t') to it.substringAfter('\t') }.toList()
        }
    }
    return facts
}

@Composable
private fun CardHead(over: String, ident: String, line: String, colour: Color, simPlace: Place?) {
    Row(Modifier.fillMaxWidth().height(72.dp).lines(bottom = true).padding(start = 16.dp), verticalAlignment = Alignment.CenterVertically) {
        Column(Modifier.weight(1f)) {
            Label(over, size = 11, color = if (colour == Ink.magenta) Ink.magenta else Ink.dim)
            Say(ident, 24, colour, Numbers)
            Say(line, 13, Ink.dim, Running)
        }
        // The simulator can be put there, as from the panel's card. Never on an aircraft's own sensors.
        if (simPlace != null && ready() && has(Session.flight.state, State.Sim)) Cells(Modifier.fillMaxHeight(), frame = false) {
            fun put(near: Int) { Session.send(Cmd.SimPlace, a = near, b = simPlace.kind, latitude = simPlace.latitude, longitude = simPlace.longitude, text = simPlace.ident); Session.open(Page.Flight) }
            if (simPlace.kind == Place.AIRPORT) Key("Near", detail = "Sim", minWidth = 0.dp) { put(1) }
            Key("Jump", detail = "Sim", minWidth = 0.dp) { put(0) }
        }
    }
}

/** The chosen place, down the right of the page: what it is, the leg to it, and what is known of it. */
@Composable
private fun ColumnScope.PlaceCard(p: Place?) {
    beat()
    if (p == null) { Box(Modifier.weight(1f).fillMaxWidth()) { Waiting("Choose a place") }; return }
    val flown = flownTo(p)
    val facts = factsOf(p.kind, p.ident, p.name, p.latitude, p.longitude, p.elevationFt)
    CardHead(if (flown) "Destination" else kindOf(p), p.ident.ifEmpty { "Point" }, facts.firstOrNull()?.second ?: p.words, if (flown) Ink.magenta else Ink.ink, p)
    ScrollColumn(Modifier.weight(1f).fillMaxWidth()) {
        LegFigures(p.latitude, p.longitude)
        for ((name, value) in facts.drop(1)) Fact(name, value)
        Fact("Position", latLon(p.latitude, p.longitude))
        // Whether a glide reaches it, where the panel has judged that field.
        val g = Session.glide
        val judged = if (p.kind == Place.AIRPORT && ready() && Session.haveGlide && has(g.flags, GlideFlag.Known))
            (listOf(g.best[0], g.to[0]) + g.offers.take(g.offerCount.coerceIn(0, g.offers.size))).firstOrNull { it.ident == p.ident && it.spareFt.isFinite() } else null
        if (judged != null) { val (feet, words) = glideSpare(judged.spareFt); Fact("Engine-out glide", "$feet $words", color = if (judged.spareFt >= 0) Ink.green else Ink.dim) }
    }
}

/** The same in the short room over the keyboard. */
@Composable
private fun ShortCard(p: Place?, modifier: Modifier) {
    beat()
    Column(modifier.fillMaxWidth().padding(horizontal = 16.dp), verticalArrangement = Arrangement.Center) {
        if (p == null) { Say("The best match is chosen as you type", 15, Ink.dim, Running); return@Column }
        val flown = flownTo(p)
        val (far, way) = fromHere(p)
        val time = if (havePlace()) minutesFor(distanceNm(placeLatitude(), placeLongitude(), p.latitude, p.longitude)) else Float.NaN
        Row(verticalAlignment = Alignment.Bottom) {
            Say(p.ident, 23, if (flown) Ink.magenta else Ink.ink, Numbers)
            Say(listOf(far, way, if (time.isFinite()) duration(time) else "").filter { it.isNotEmpty() && it != DASH }.joinToString(" · "), 16, Ink.ink, Numbers, Modifier.padding(start = 12.dp, bottom = 2.dp))
        }
        Say(listOf(p.words, p.figure).filter { it.isNotEmpty() }.joinToString(" · "), 14, Ink.dim, Running)
    }
}

/** What to do with a place: see it on the map, put it in the plan, fly to it. */
@Composable
private fun PlaceKeys(p: Place?, ready: Boolean, room: Boolean, inserting: Boolean, onAdd: (Place) -> Unit, onFly: (Place) -> Unit) {
    Cells(Modifier.fillMaxWidth().height(54.dp).lines(top = true), frame = false) {
        Key("Map", enabled = p != null, minWidth = 0.dp) { if (p != null) showPlaceOnMap(p) }
        Key(if (!room) "Plan full" else if (inserting) "Insert" else "Add to plan", Modifier.weight(1f), enabled = p != null && ready && room, minWidth = 0.dp) { if (p != null) onAdd(p) }
        Key("Fly direct", Modifier.weight(1.2f), enabled = p != null && ready, minWidth = 0.dp, main = true) { if (p != null) onFly(p) }
    }
}

// ---- The flight plan --------------------------------------------------------------------------
/** A waypoint's name. The link carries 19 letters of it: one that fills them says that there was more. */
private fun planName(w: PlanPoint): String = if (w.name.length >= 18) w.name.trimEnd() + "…" else w.name
private fun legNm(i: Int) = Session.nav.plan[i].legNm10 / 10f
private fun courseOf(a: PlanPoint, b: PlanPoint) = bearingTrue(a.latitude * 1e-7, a.longitude * 1e-7, b.latitude * 1e-7, b.longitude * 1e-7)

/** The plan's waypoints in order: each its number (an arrow on the one flown to), its ident over its name, the distance so far, and the leg that reaches it. */
@Composable
private fun PlanList(count: Int, picked: Int, leg: Boolean, onPick: (Int) -> Unit) {
    beat()
    if (count == 0) { Waiting("No flight plan", "Up to twelve waypoints, flown in order"); return }
    val nav = Session.nav
    ScrollList(Modifier.fillMaxSize()) {
        itemsIndexed(List(count) { it }) { i, _ ->
            val w = nav.plan[i]
            val flying = leg && nav.planIndex == i
            val held = remember { mutableStateOf(false) }
            val colour = if (flying) Ink.magenta else Ink.ink
            Row(Modifier.fillMaxWidth().height(58.dp).rowLook(if (picked == i) Tone.Selected else Tone.Plain, held = held.value).tap(held = held) { onPick(i) }.padding(horizontal = 12.dp),
                verticalAlignment = Alignment.CenterVertically) {
                Box(Modifier.size(34.dp), contentAlignment = Alignment.Center) {
                    if (flying) BearingDial(90f, Ink.magenta) else { Canvas(Modifier.fillMaxSize()) { drawCircle(Ink.line, style = androidx.compose.ui.graphics.drawscope.Stroke(1.dp.toPx())) }; Say("${i + 1}", 16, Ink.dim, Numbers) }
                }
                Spacer(Modifier.width(12.dp))
                Column(Modifier.weight(1f)) { Say(w.ident, 19, colour, Numbers); Say(planName(w), 13, Ink.dim, Running) }
                if (i == 0) Say("Start", 14, Ink.dim, Running)
                else {
                    var sofar = 0f
                    for (k in 1..i) sofar += legNm(k)
                    Column(horizontalAlignment = Alignment.End) { Say(miles(sofar), 15, Ink.ink, Numbers); Say("Total", 12, Ink.faint, Running) }
                    Column(Modifier.width(76.dp), horizontalAlignment = Alignment.End) {
                        Row(verticalAlignment = Alignment.Bottom) { Say(milesBare(legNm(i)), 19, Ink.ink, Numbers); Label("NM", Modifier.padding(start = 4.dp, bottom = 3.dp)) }
                        Say(bearing(courseOf(nav.plan[i - 1], w)), 13, Ink.dim, Numbers)
                    }
                }
            }
        }
    }
}

/** The whole route with what to do with it, or the chosen waypoint with the keys that move it. */
@Composable
private fun ColumnScope.PlanCard(count: Int, picked: Int, leg: Boolean, ready: Boolean, onPick: (Int) -> Unit, onInsert: (Int) -> Unit, onAdd: () -> Unit) {
    beat()
    val nav = Session.nav
    if (count == 0) {
        Box(Modifier.weight(1f).fillMaxWidth()) { Waiting("The plan is empty") }
        Cells(Modifier.fillMaxWidth().height(54.dp).lines(top = true), frame = false) { Key("Add waypoint", Modifier.weight(1f), onPress = onAdd) }
        return
    }
    if (picked in 0 until count) {
        val w = nav.plan[picked]
        val latitude = w.latitude * 1e-7; val longitude = w.longitude * 1e-7
        val flying = leg && nav.planIndex == picked
        val facts = factsOf(w.kind, w.ident, w.name, latitude, longitude, 0)
        CardHead("Waypoint ${picked + 1} of $count", w.ident, facts.firstOrNull()?.second ?: planName(w), if (flying) Ink.magenta else Ink.ink, Place(w.kind, w.ident, w.name, latitude, longitude, 0))
        ScrollColumn(Modifier.weight(1f).fillMaxWidth()) {
            LegFigures(latitude, longitude)
            if (picked > 0) Fact("Leg from ${nav.plan[picked - 1].ident}", "${miles(legNm(picked))} · ${bearing(courseOf(nav.plan[picked - 1], w))}")
            if (picked + 1 < count) Fact("Next leg to ${nav.plan[picked + 1].ident}", "${miles(legNm(picked + 1))} · ${bearing(courseOf(w, nav.plan[picked + 1]))}")
            for ((name, value) in facts.drop(1)) Fact(name, value)
            Fact("Position", latLon(latitude, longitude))
        }
        Cells(Modifier.fillMaxWidth().height(50.dp).lines(top = true), frame = false) {
            GlyphKey(Glyph.Up, enabled = ready && picked > 0, size = 58.dp) { Session.send(Cmd.PlanMove, a = picked, b = -1, text = w.ident); onPick(picked - 1) }
            GlyphKey(Glyph.Down, enabled = ready && picked + 1 < count, size = 58.dp) { Session.send(Cmd.PlanMove, a = picked, b = 1, text = w.ident); onPick(picked + 1) }
            Key("Insert", Modifier.weight(1f), enabled = ready && count < PLAN_MOST, minWidth = 0.dp) { onInsert(picked) }
            Key("Remove", Modifier.weight(1f), enabled = ready, minWidth = 0.dp) { Session.send(Cmd.PlanRemove, a = picked, text = w.ident); onPick(-1) }
        }
        Cells(Modifier.fillMaxWidth().height(54.dp).lines(top = true), frame = false) {
            Key("Fly direct", Modifier.weight(1f), enabled = ready, main = true) { Session.send(Cmd.PlanDirect, a = picked, text = w.ident); Session.open(Page.Flight) }
        }
        return
    }
    var total = 0f
    for (i in 1 until count) total += legNm(i)
    val time = minutesFor(total)
    Column(Modifier.fillMaxWidth().height(72.dp).lines(bottom = true).padding(horizontal = 16.dp), verticalArrangement = Arrangement.Center) {
        Say("${nav.plan[0].ident} – ${nav.plan[count - 1].ident}", 24, Ink.ink, Numbers)
        Say("$count waypoint${if (count == 1) "" else "s"}", 13, Ink.dim, Running)
    }
    ScrollColumn(Modifier.weight(1f).fillMaxWidth()) {
        Fact("Distance", miles(total))
        Fact(if (time.isFinite()) "Time at ${Session.flight.gsKt.roundToInt()} kt" else "Time", duration(time))
        if (leg && nav.planIndex in 0 until count && has(nav.leg, Leg.Valid)) {
            var left = nav.nm
            for (i in nav.planIndex + 1 until count) left += legNm(i)
            val to = minutesFor(left)
            Fact("Flying to ${nav.toIdent}", miles(left) + if (to.isFinite()) " · ${duration(to)}" else "", color = Ink.magenta)
            val at = arrival(to)
            if (at.isNotEmpty()) Fact("Arrival at ${nav.plan[count - 1].ident}", at)
        } else if (havePlace()) {
            val lat = placeLatitude(); val lon = placeLongitude(); val s = nav.plan[0]
            Fact("To the start, ${s.ident}", "${miles(distanceNm(lat, lon, s.latitude * 1e-7, s.longitude * 1e-7))} · ${bearing(bearingTrue(lat, lon, s.latitude * 1e-7, s.longitude * 1e-7))}")
        }
    }
    Cells(Modifier.fillMaxWidth().height(50.dp).lines(top = true), frame = false) {
        ConfirmKey("Clear plan", "Confirm clear", Modifier.weight(1f), enabled = ready, minWidth = 0.dp) { Session.send(Cmd.PlanClear) }
        Key("Reverse", Modifier.weight(1f), enabled = ready && count > 1, minWidth = 0.dp) { Session.send(Cmd.PlanReverse) }
        Key(if (count < PLAN_MOST) "Add waypoint" else "Plan full", Modifier.weight(1.2f), enabled = ready && count < PLAN_MOST, minWidth = 0.dp, onPress = onAdd)
    }
    Cells(Modifier.fillMaxWidth().height(54.dp).lines(top = true), frame = false) {
        Key("Fly plan", Modifier.weight(1f), enabled = ready, main = true) { Session.send(Cmd.PlanFly); Session.open(Page.Flight) }
    }
}
