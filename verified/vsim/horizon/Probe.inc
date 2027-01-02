  {
    const auto& m=vsimHeight::monitor;
    auto& r=*glide::result;
    bool high=simSensors.faults.gpsHigh;
    bool doubt=gpsAltitudeCheck.failing();
    static uint32_t seen=0;
    assert(!doubt || !m.usable);
    bool wrong=shown.gpsAlt && fabs(shown.gpsAltFt-flight.altitude/flight.foot)>200;
    bool disagree=isfinite(gpsAltitudeCheck.differenceFt) &&
      fabsf(gpsAltitudeCheck.differenceFt)>=fmaxf(50.f,2*gps.verticalAccuracyFt);
    assert(!disagree || !m.usable);
    if (m.usable) {
      assert(glide::panel->known && r.height.ft==r.altitudeFt && r.height.receipt.generation);
      assert(r.height.receipt.generation==m.state.w[VSIM_GENERATION]);
    }
    fprintf(stderr,"VSIM %u %d %d %d %d %d %d %d %u %u %u %llu %d %d\n",frameNow,high,doubt,
      glide::ask.want,glide::panel->known,m.submit,m.usable,m.evidence,m.state.w[VSIM_MODE],
      m.state.w[VSIM_REASONS],m.state.w[VSIM_LOCKED],(unsigned long long)vgcSim::calls,wrong,disagree);
    if (high && doubt && glide::panel->known && r.valid && seen!=r.at) {
      seen=r.at;
      if (r.at==glide::sweep->job.at && !r.partial && r.terrain) {
        auto job=glide::sweep->job;
        terrain::GlideGround g1,g2;
        glide::Sweep first{},second{};
        glide::Result original{},lower{};
        first.step(job,g1,0,original);
        job.altitudeFt-=400.f;
        second.step(job,g2,0,lower);
        if (!original.partial && !lower.partial && original.terrain && lower.terrain &&
            r.fieldCount==original.fieldCount && r.fieldCount==lower.fieldCount)
          for (int i=0;i<r.fieldCount;i++) {
            auto& f=r.field[i];
            auto& h=original.field[i];
            auto& l=lower.field[i];
            if (f.airport==h.airport && f.airport==l.airport && glide::panel->inReach &&
                glide::panel->best.airport==f.airport && f.spare.ft==h.spare.ft &&
                f.spare.ft>=0 && l.spare.ft<0 && l.spare.ft> -90000)
              fprintf(stderr,"FLIP %u %s %.2f %.2f\n",r.at,airportIdent(f.airport),f.spare.ft,l.spare.ft);
          }
      }
    }
  }
