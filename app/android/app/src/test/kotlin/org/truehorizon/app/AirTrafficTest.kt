package org.truehorizon.app

import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertNull
import org.junit.Assert.assertTrue
import org.junit.Test
import org.truehorizon.app.link.Craft
import org.truehorizon.app.link.CraftFlag
import org.truehorizon.app.link.Traffic
import java.io.File
import java.nio.ByteBuffer
import java.nio.ByteOrder

/**
 * What the app writes of another aircraft, against the panel's own words (TrafficScreen.h, TrafficView.h), and where it
 * draws one between two of the panel's messages. The aircraft are made up.
 */
class AirTrafficTest {
    private fun craft(set: Craft.() -> Unit) = Craft().apply {
        icao = 0xABC123; altitudeFt = 5000; relativeFt = 400f; nm = 3f; bearing = 90f; track = 90; speedKt = 120; rateFpm = 0; squawk = 65535
        passS = 65535; flags = CraftFlag.Placed or CraftFlag.Airborne
        set()
    }

    @Test
    fun itsNameIsItsCallSignOrItsAddress() {
        assertEquals("SIM101", AirTraffic.name(craft { call = "SIM101" }))
        assertEquals("ABC123", AirTraffic.name(craft { call = "" }))
        assertEquals("Leading noughts are kept", "00000A", AirTraffic.name(craft { call = ""; icao = 10 }))
    }

    @Test
    fun itsHeightIsWrittenAgainstOurs() {
        assertEquals("+04", AirTraffic.hundreds(craft { }))
        assertEquals("\u221209", AirTraffic.hundreds(craft { relativeFt = -900f }))
        assertEquals("+4,000 ft", AirTraffic.height(craft { relativeFt = 4000f }))
        // Heard with no altitude, no height is made up for it.
        assertFalse(AirTraffic.height(craft { altitudeFt = AirTraffic.NO_ALTITUDE; relativeFt = Float.NaN }).any { it.isDigit() })
        assertFalse(AirTraffic.hundreds(craft { altitudeFt = AirTraffic.NO_ALTITUDE; relativeFt = Float.NaN }).any { it.isDigit() })
    }

    @Test
    fun theThreeSquawksOfTroubleAreSaidInWords() {
        fun of(code: Int) = AirTraffic.trouble(craft { squawk = code })
        val octal = listOf(7500, 7600, 7700).map { n -> n.toString().toInt(8) }
        // As the link carries it: read back as it is written on the panel.
        val told = (0..65534).mapNotNull { v -> of(v)?.let { AirTraffic.squawk(craft { squawk = v }) to it } }
        assertEquals(mapOf("7500" to "Hijack", "7600" to "Radio failure", "7700" to "Emergency"), told.toMap())
        assertEquals("one value for each", octal.size, told.size)
        assertNull(of(65535))
        assertEquals(AirTraffic.DASHES, AirTraffic.squawk(craft { }))
    }

    @Test
    fun oneThatIsTooCloseIsAmberAndFilled() {
        val far = craft { }; val near = craft { flags = flags or CraftFlag.Near }; val alerted = craft { flags = flags or CraftFlag.Alerted }
        assertEquals(AirTraffic.colour(far), AirTraffic.colour(near))
        assertTrue(AirTraffic.colour(alerted) != AirTraffic.colour(near))
        assertFalse(AirTraffic.filled(far)); assertTrue(AirTraffic.filled(near)); assertTrue(AirTraffic.filled(alerted))
    }

    @Test
    fun betweenMessagesItGoesOnAlongItsTrack() {
        // 120 kt due north for two seconds: a fifteenth of a mile, and no farther east.
        val c = craft { latitude = 450000000; longitude = -750000000; track = 0 }
        assertEquals(45 + 120 * 2 / 3600.0 / 60, AirTraffic.latitude(c, 2f), 1e-9)
        assertEquals(-75.0, AirTraffic.longitude(c, 2f), 1e-9)
        // With no track, or standing on the ground, it stays where it said it was.
        assertEquals(45.0, AirTraffic.latitude(craft { latitude = 450000000; track = -1 }, 2f), 1e-9)
        assertEquals(45.0, AirTraffic.latitude(craft { latitude = 450000000; track = 0; flags = CraftFlag.Placed }, 2f), 1e-9)
    }

    @Test
    fun thePanelsExampleIsFoundByAddress() {
        val t = Traffic().apply { read(ByteBuffer.wrap(File("../../../tests/data/phone/traffic.bin").readBytes()).order(ByteOrder.LITTLE_ENDIAN), 0) }
        assertEquals(4, t.count)
        for (i in 0 until t.count) assertEquals(t.craft[i], AirTraffic.find(t, t.craft[i].icao))
        assertNull(AirTraffic.find(t, 0xFFFFFFL))
    }
}
