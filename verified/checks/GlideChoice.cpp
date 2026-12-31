// Produce synthetic frames for a comparison with the verified chooser.
// The firmware supplies its margins and a separate history for the baseline.
#include "Glide.h"
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <cstdlib>

namespace {
using namespace glide;

void require(bool ok, const char *why) {
    if (!ok) {
        std::fprintf(stderr, "Input or interface changed (%s)\n", why);
        std::exit(2);
    }
}

uint16_t number(const char *name) {
    for (unsigned n=0; n<navdata::airportCount; ++n)
        if (!std::strcmp(navdata::airports[n].ident,name)) return uint16_t(n);
    std::fprintf(stderr, "No airport named %s\n", name);
    std::exit(2);
}

const char *nameOf(uint16_t id) {
    return id==noAirport ? "-" : navdata::airports[id].ident;
}

struct Trial {
    const char *name;
    bool vectors;
    Chooser choice{};
    int observations=0, violations=0;

    void sample(const Result &r, uint32_t t, uint16_t omit=noAirport) {
        require(r.valid && r.fieldCount>=0 && r.fieldCount<=fieldCapacity, "field list");
        const Chooser previous=choice;
        // This call is the proposed replacement point. Replays should carry the
        // candidate implementation's own state through each complete trial.
        const int hit=choice.update(r,t,omit);
        require(hit>=-1 && hit<r.fieldCount, "selected index");
        int highest=-1;
        for(int j=0;j<r.fieldCount;++j) {
            const auto &f=r.field[j];
            if(f.airport==omit) continue;
            require(std::isfinite(f.spare.ft),"finite model margin");
            if(highest<0 || f.spare.ft>r.field[highest].spare.ft) highest=j;
        }
        require((hit<0) == (highest<0),"empty result");
        require(hit<0 || (r.field[hit].airport!=omit && r.field[hit].airport==choice.airport),"selection and exclusion");
        // Only test membership of the nonnegative set. The field with most
        // height is a witness. Another nonnegative field can be preferable.
        const bool available=highest>=0 && r.field[highest].spare.ft>=0;
        const bool selected=hit>=0 && r.field[hit].spare.ft>=0;
        const bool violation=available && !selected;
        ++observations;
        violations+=violation;
        if(vectors) {
            for(int j=0;j<r.fieldCount;++j) {
                const auto &f=r.field[j];
                std::printf("%s,%u,%s,%s,%s,%u,%d,%u,%s,%.9g,%d,%d,%u,%d,%s,%s,%u,%d,%d\n",
                    name,t,nameOf(omit),nameOf(previous.airport),nameOf(previous.rival),previous.rivalSince,
                    j,unsigned(f.airport),nameOf(f.airport),f.spare.ft,surfaceRank(f.airport),lengthRank(f.airport),
                    unsigned(r.terrain),hit,nameOf(choice.airport),nameOf(choice.rival),choice.rivalSince,
                    int(available),int(violation));
            }
        } else {
            std::printf("%-10s %5u ms   selected %-5s %+8.2f   max margin %-5s %+8.2f ft   %s\n",
                name,t,nameOf(choice.airport),hit<0?NAN:r.field[hit].spare.ft,
                highest<0?"-":nameOf(r.field[highest].airport),highest<0?NAN:r.field[highest].spare.ft,
                violation?"MISSED":"ok");
        }
    }
};

int run(bool vectors) {
    if(vectors) std::puts("trial,ms,exclude,prior,prior_rival,prior_since_ms,index,id,ident,margin_ft,surface_rank,length_rank,terrain,chosen_index,chosen,rival,rival_since_ms,any_nonnegative,missed");
    Trial pair{"pair",vectors}, reverse{"reversed",vectors}, exclude{"exclusion",vectors}, sweep{"sweep",vectors};
    // A smaller case using the same metadata and synthetic margins. Test
    // both input orders. Also test omission of the positive alternative.
    Result r{};
    r.valid=true;
    r.fieldCount=2;
    const auto a=number("CYXX"), b=number("CYNJ");
    for(uint32_t t: {1000u,2000u,5000u,10000u}) {
        r.at=t;
        r.field[0].airport=a; r.field[0].spare.ft=t==1000 ? 600 : -50;
        r.field[1].airport=b; r.field[1].spare.ft=t==1000 ? 400 : 100;
        pair.sample(r,t);
        exclude.sample(r,t,b);
        std::swap(r.field[0],r.field[1]);
        reverse.sample(r,t);
    }
    // Real firmware nearest-airport search and margin calculation. A synthetic
    // trajectory in the mode used when the panel has no terrain store.
    Ask q{};
    q.want=true; q.reach=true;
    q.trackDeg=0; q.indicatedKt=q.glideKt=88;
    q.ratio=9.7f; q.arriveFt=1000;
    q.windNorthKt=q.windEastKt=0;
    NoGround none;
    Sweep worker;
    for(int i=0;i<=20;++i) {
        q.at=1000u*(i+1);
        q.latitude=47.36+88.0*i/(3600.0*60.0); q.longitude=-122.55;
        q.altitudeFt=5500.0f-10.0f*i;
        require(worker.step(q,none,24),"fresh sweep");
        require(!worker.out.terrain && worker.out.fieldCount==12,"no-terrain candidate set");
        sweep.sample(worker.out,q.at);
    }
    int missed=0;
    for(const auto *t: {&pair,&reverse,&exclude,&sweep}) {
        std::fprintf(stderr,"%s, %d of %d frames missed a nonnegative alternative\n",t->name,t->violations,t->observations);
        missed+=t->violations;
    }
    return missed;
}
}

int main(int argc,char **argv) {
    bool vectors=false, check=false;
    for(int i=1;i<argc;i++) {
        if(!std::strcmp(argv[i],"--vectors")) vectors=true;
        else if(!std::strcmp(argv[i],"--check")) check=true;
        else {std::fprintf(stderr,"Usage  GlideChoice [--vectors] [--check]\n");return 2;}
    }
    int missed=run(vectors);
    return check && missed ? 1 : 0;
}
