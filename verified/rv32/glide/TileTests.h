// Test oracles use independent host arithmetic using binary64 and widened integers.
Pair glide_quant(U bits,U k,U bias) {
  float x;
  memcpy(&x,&bits,4);
  assert(isfinite(x) && fabsf(x) < 262144 && k > 0 && k <= 10000);
  double z = double(x)*k;
  return record("quant",{bits,k,bias},bias+U(int64_t(floor(z))),bias+U(int64_t(ceil(z))));
}
U glide_horizonEnd(U a,U v) {
  U d = a < 6513600 ? 0 : U(uint64_t(a-6513600)*10/v);
  return record("horizonEnd",{a,v},std::min(80000u,d+1));
}
Pair glide_cell(U i,U j,U r,U c,U w) {
  int64_t y = int64_t(i)+r-65536;
  int64_t z = int64_t(j)+c-65536;
  return record("cell",{i,j,r,c,w},y < 0 || y >= w/2 ? UINT32_MAX : U(y),(z%w+w)%w);
}
Pair glide_vertex(U i,U j,U w,U k) {
  U y = i+(k>>1), x = (j+(k&1))%w;
  return record("vertex",{i,j,w,k},((y>>8)<<16)|(x>>8),((y&255)<<8)|(x&255));
}
Pair glide_peak(U a,U b,U c,U d) {
  U t = std::max({a,b,c,d}) & ~1u;
  U result = t >= 65536 || t < 12956 ? gap :
    U(6553600+int64_t(ceil((int64_t(t)-32768)*125000./381)));
  return record("peak",{a,b,c,d},result,t);
}
void sampleCases() {
  for (U e=0;e<=144;++e) for (U sign : {0u,0x80000000u}) {
    U bits = sign|(e<<23)|((e*141721u)&0x7fffff);
    glide_quant(bits,10000,0);
    glide_quant(sign|(e<<23)|0x7fffff,125,6553600);
  }
  for (float a : {-65536.f,-400.f,-.01f,-0.f,0.f,1.f,80.f,500.f,2000.f,134464.f}) {
    for (float y : {nextafterf(a,-INFINITY),a,nextafterf(a,INFINITY)}) {
      for (U k : {1,10,16,100,1000,2000,10000}) bounds(y,k,6553600);
    }
  }
  for (U n : {0,1,6513599,6513600,6513601,20000000})
    for (U v : {1,500,50000}) glide_horizonEnd(n,v);
  for (U w : {1,360,432000,1296000})
    for (U a : {0,65535,65536,65537,131071}) glide_cell(w/2,w,a,a,w);
  for (U m : {0,12955,12956,32767,32768,32769,65534,65535,65536})
    glide_peak(m,0,m,0);
  // Cell at row and column 255 crosses both chunk boundaries, with SE
  // in the first slot of the next tile. A gap must override a valid peak.
  U seen = 0;
  auto tile = [&seen](U r,U c,U offset) -> U {
    assert(r < 2 && c < 2 && offset == (1-r)*65280+(1-c)*255);
    seen |= 1u << (r*2+c);
    return 32768+2*(r*2+c)+1;
  };
  assert(terrainCode(256,256,-.125f,-.375f,432000,tile) == 6555569);
  assert(seen == 15);
  for (U missing = 0; missing < 4; ++missing)
    assert(terrainCode(255,255,0,0,432000,[missing](U r,U c,U) {
      return 2*r+c == missing ? 65536u : 33000u;
    }) == gap);
  U edge = 0;
  assert(terrainCode(1,0,-.5f,-.25f,432000,[&edge](U,U c,U k) {
    U column = 256*c+k%256;
    assert(column == 431999 || column == 0);
    edge |= column ? 1u : 2u;
    return 32769u;
  }) == 6553600 && edge == 3);
  assert(terrainCode(0,0,-.001f,0,432000,tile) == gap);
  assert(terrainCode(0,0,NAN,0,432000,tile) == gap);
}

// Exercise the compiled caller interfaces. Record a separate, complete
// frame in addition to each leaf comparison.
void packetCases() {
  for (float dr : {-65536.f,-1.001f,-.001f,-0.f,0.999f,1.f,256.f,65535.5f})
    for (float dc : {-65536.f,-.001f,0.f,1.f,65535.5f})
      for (U width : {1024u,1296000u}) {
        U w[18] = {255,width-1,binary32(dr),binary32(dc),width};
        horizon_grid(w);
        std::printf("grid");
        for (U x : w) std::printf(" %u",x);
        std::puts("");
        unsigned calls = 0;
        U height = terrainCode(255,width-1,dr,dc,width,[&](U i,U j,U k) {
          assert(calls < 4 && i == w[6+3*calls] && j == w[7+3*calls] && k == w[8+3*calls]);
          ++calls;
          return 32768u;
        });
        assert(calls == (w[5]==UINT32_MAX ? 0u : 4u));
        assert(height == (calls ? 6553600u : gap));
      }
  for (U length : {0u,1u,2u,5u,20u})
    for (U bad : {0u,1u,4u,19u,20u})
      for (U value : {0u,6553600u,6903600u,gap}) {
        U words[20] = {};
        for (U i=0;i<length;++i) words[i] = i==bad ? value : 6453600;
        const U end = length*200+1;
        U ray[6] = {6513600+50*(end-1),500,400,200,end};
        U field[9] = {6853600,500,400,200,end,end+250,6553600};
        horizon_ray(ray,length ? words : nullptr);
        horizon_field(field,length ? words : nullptr);
        if (bad<length && value==gap) assert(field[7]==0 && ray[5]<=bad*200);
        if (bad>=length) assert(ray[5]==length*200);
        std::printf("ray");
        for (U x : ray) std::printf(" %u",x);
        for (U i=0;i<length;++i) std::printf(" %u",words[i]);
        std::printf("\nfield");
        for (U x : field) std::printf(" %u",x);
        for (U i=0;i<length;++i) std::printf(" %u",words[i]);
        std::puts("");
      }
}
