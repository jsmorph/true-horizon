#pragma once
// Whole tables from the card into PSRAM. The card's driver moves a buffer in PSRAM one sector a command (TerrainCard.h,
// sectors); read so, the obstacles took 14 s of the start and the airspace 9, and the terrain, its alerts and the
// recording waited for both: 28 s after a restart in flight. Through the 4 KB of internal memory the terrain's chunks
// are read with, eight sectors go in a command.
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>
namespace cardread {
inline uint8_t* through = nullptr;  // Set once the card is mounted (TerrainCard.h). None on the desk.
inline size_t room = 0;
// `n` bytes from the file's place, `at` bytes in. As many as could be read.
inline size_t read(int fd, void* to, size_t n, size_t at) {
  char* p = static_cast<char*>(to);
  size_t got = 0;
  while (got < n) {
    // Up to a sector's edge first: only from there does the file system hand whole sectors to the driver.
    size_t edge = (at + got) % 512, left = n - got;
    bool direct = !through || edge;
    size_t want = !through ? left : edge ? (left < 512 - edge ? left : 512 - edge) : left < room ? left : room;
    long r = long(::read(fd, direct ? p + got : reinterpret_cast<char*>(through), unsigned(want)));
    if (r <= 0) break;
    if (!direct) memcpy(p + got, through, size_t(r));
    got += size_t(r);
  }
  return got;
}
}  // namespace cardread
