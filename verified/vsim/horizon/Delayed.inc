  // Suspend the actual VGC worker between field and radial passes.
  // Revoke A, recover to the same numeric height and offer B while A runs.
  {
    static bool tested=false;
    if (!tested) {
      tested=true;
      struct Flat : glide::NoGround {
        bool known() const { return true; }
        float operator()(float,float) const { return 0; }
      } flat;
      vsimHeight::Monitor gate{};
      gate.observe(true,1,100,100,4000,VSIM_PASS,100000);
      gate.observe(true,2,300,300,4000,VSIM_PASS,300000);
      assert(gate.submit);
      glide::Ask a{};
      a.want=a.reach=true;
      a.at=300;
      a.latitude=47.642;
      a.longitude=-122.300;
      a.altitudeFt=4000;
      a.height=gate.latest;
      glide::Sweep worker{};
      glide::Result delayed{};
      assert(!worker.step(a,flat,1,delayed) && worker.running);
      gate.observe(true,2,300,300,4000,VSIM_FAIL,301000);
      assert(!gate.submit);
      gate.observe(true,3,310,310,4000,VSIM_PASS,310000);
      gate.observe(true,4,510,510,4000,VSIM_PASS,510000);
      assert(gate.submit);
      auto b=a;
      b.at=510;
      b.height=gate.latest;
      assert(worker.step(b,flat,glide::radials,delayed) && delayed.valid);
      assert(delayed.at==a.at && delayed.height.receipt.generation==a.height.receipt.generation);
      assert(delayed.height.receipt.generation!=b.height.receipt.generation);
      assert(!gate.use(delayed.height,delayed.altitudeFt,510000,VSIM_PASS));
      glide::Sweep replacement{};
      glide::Result fresh{};
      b.reach=false;
      assert(replacement.step(b,flat,0,fresh));
      assert(gate.use(fresh.height,fresh.altitudeFt,510000,VSIM_PASS));
      fprintf(stderr,"DELAYED A withheld, B permitted\n");
    }
  }
