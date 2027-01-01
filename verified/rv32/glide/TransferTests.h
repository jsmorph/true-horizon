// Included inside the desktop comparison harness. Emit the entire observed
// input and output so the linked instruction replay starts before admission.
void portCases() {
  // Characterize the earlier screen predicate separately from the gate.
  // With binary32 rounding, eight distinct positive ticks above the
  // screening limit still display exactly -90000 ft.
  for (U ticks = 0; ticks <= 10; ++ticks) {
    staged::Field f;
    f.spare.code = 1820000000u + ticks;
    f.spare.ft = feet(f.spare.code);
    Watch w;
    assert((f.spare.ft > -90000.f) == (ticks >= 9));
    assert(staged::horizon_target(&w,&f,45) && w.margin == f.spare.code);
  }
  // The stock chooser can retain an unjudged field as its only entry.
  // The display still has a separate validity check.
  glide::Result missing;
  missing.fieldCount = 1;
  missing.field[0].airport = 0;
  assert(missing.field[0].spare.ft < -90000.f);
  assert(glide::Chooser{}.update(missing,100) == 0);
  staged::Result empty;
  empty.fieldCount = 1;
  empty.field[0].airport = 0;
  assert(staged::Chooser{}.update(empty,100) == -1);
  std::fprintf(stderr,"Unavailable sole field: stock index 0, staged -1. Float guard ties at ticks 1 through 8.\n");
  for (U middle=0; middle<3; ++middle) for (U flag : {0u,4u}) {
    for (U owner=0;owner<3;++owner) if (owner!=middle) {
      U token = middle|flag;
      auto next = staged::horizon_publish(&token,owner);
      assert(next==middle && token==(owner|4));
      std::printf("publish %u %u %u %u\n",middle|flag,owner,next,token);
      token = middle|flag;
      auto result = staged::horizon_take(&token,owner);
      assert(result==(flag ? middle|4 : 0) && token==(flag ? owner : middle));
      std::printf("take %u %u %u %u\n",middle|flag,owner,result,token);
    }
  }
  for (U score : {0u,1800000124u,1800000125u,1999999999u,2000000000u,2400000000u,2400000001u,UINT32_MAX})
    for (U seconds : {0u,239u,240u,241u,UINT32_MAX}) {
      staged::Field field;
      field.spare.code = score;
      field.spare.ft = NAN;
      Watch w;
      w.margin = w.seconds = 0xabc;
      U ok = staged::horizon_target(&w,&field,seconds);
      std::printf("target %u %u %u %u %u\n",score,seconds,ok,w.margin,w.seconds);
    }
  for (int n=-1;n<=13;++n) for (U round=0;round<14;++round) {
    staged::Result r;
    r.fieldCount=n;
    Selection packet;
    auto& w = packet.w;
    for (U& x:w) x=0xf1234567;
    for (U& x:packet.keys) x=0xf1234567;
    for (U i=0;i<12;++i) {
      auto& f=r.field[i];
      f.spare.ft = (i&1) ? NAN : 0.0f;
      f.airport=i;
      f.spare.code=2000000000u;
      f.surface=i%3;
      f.length=i%4;
      switch ((round+i)%14) {
        case 0: f.airport=65535;break;
        case 1: f.spare.code=0;break;
        case 2: f.spare.code=1820000000u;break;
        case 3: f.spare.code=1820000001u;break;
        case 4: f.spare.code=2400000000u;break;
        case 5: f.spare.code=2400000001u;break;
        case 6: f.spare.code=1999999999u;break;
        case 7: f.length=4;break;
        case 8: f.surface=3;break;
        case 9: f.airport=65534;break;
        case 10: f.airport=65536;break;
        case 11: f.airport=0;break;
      }
    }
    staged::prepareSelection(packet,r,2,0,65534,UINT32_MAX-500,100);
    assert(w[0]==(n<0||n>12 ? 0u:U(n)));
    std::printf("fill %u 2 0 65534 %u 100",U(n),UINT32_MAX-500);
    for (auto& f:r.field) std::printf(" %u %u %u %u",f.airport,f.spare.code,f.surface,f.length);
    for (U x:w) std::printf(" %u",x);
    for (U x:packet.keys) std::printf(" %u",x);
    std::puts("");
  }
}

// Real single-producer, single-consumer stress. The producer may overwrite
// an unread result, never a frame held by the reader.
void threadedPublication() {
  struct Payload { U serial=0; U content[64]{}; } data[3];
  constexpr U last=60000;
  U middle=2;
  std::thread writer([&] {
    U back=0;
    for (U n=1;n<=last;++n) {
      data[back].serial=n;
      for (U i=0;i<64;++i) data[back].content[i]=n*7919+i;
      back=staged::horizon_publish(&middle,back);
      assert(back<3);
    }
  });
  U front=1, seen=0;
  auto deadline=std::chrono::steady_clock::now()+std::chrono::seconds(20);
  while (seen!=last) {
    U token=staged::horizon_take(&middle,front);
    if (!token) {
      assert(std::chrono::steady_clock::now()<deadline);
      std::this_thread::yield();
      continue;
    }
    front=token&3;
    assert(front<3 && data[front].serial>seen);
    seen=data[front].serial;
    for (U i=0;i<64;++i) assert(data[front].content[i]==seen*7919+i);
  }
  writer.join();
  assert(!staged::horizon_take(&middle,front));
  std::fprintf(stderr,"Concurrent publication: %u posts, last received, no torn frames\n",last);
}
