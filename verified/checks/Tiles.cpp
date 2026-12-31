#include <cstdint>
#include <cstdio>
#include <cmath>
#include <initializer_list>

static uint32_t tick;
uint32_t millis() { return tick; }
#include "../build/TileFixture.h"
} // namespace terrain

namespace terrainpack { enum Result { Failed }; }
static void failure(terrain::Chunk* c) {
  switch (terrainpack::Failed) {
#include "../build/FailedRead.h"
  }
}

static uint32_t pattern;
static int16_t heights[65536];
static void fetchSample(terrain::Chunk* c) {
  c->heights=heights;
  c->state = (pattern>>(2*c->level)) & 3;
  printf(" %d %ld %ld %d",c->level,c->row,c->col,c->state);
}

static void clearCache() {
  using namespace terrain;
  for (auto& c : cache) c = Chunk{};
  for (auto& c : lastChunk) c = nullptr;
  cacheClock = chunkRequests = 0;
  missing=false;
}

int main() {
  using namespace terrain;
  for (uint32_t origin : {0u,1u,1000u,1001u,0xfffffff0u,0xffffffffu}) {
    for (unsigned dt : {0,1,1999,2000,2001,3000}) {
      clearCache();
      tick=origin;
      fetch=failure;
      Chunk* c=chunkAt(0,0,0);
      uint32_t stamp=c->failedAt;
      tick+=dt;
      chunkAt(0,0,0);
      printf("retry %u %u %u %u\n",origin,dt,stamp,chunkRequests);
    }
  }
  for (int i=0;i<65536;i++) heights[i]=int16_t(i%30000-15000);
  fetch=fetchSample;
  for (int n=0;n<4096;++n) {
    clearCache();
    pattern = n<8 ? (0x5555u & ((1u<<(2*n))-1)) | (2u<<(2*n)) : (n*15173u)&65535;
    int row = (n*367)%216000;
    int col = n%2 ? -(n*7489)%432000 : 432000+(n*373)%432000;
    printf("sample %d %d",row,col);
    const int16_t y=sample(0,row,col);
    printf(" %d %d\n",y,missing);
  }
}
