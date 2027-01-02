// The Horizon renderer and fixtures are the real staged panel sources.
// No panel graphics or glide equations are reimplemented here.
#define main runScreens
#include "tests/RenderScreens.cpp"
#undef main
#ifndef VGC_STOCK_COMPARISON
#include "VgcImage.h"
#endif
#include <iostream>
#include <sstream>

namespace demo {
void frames(unsigned n) {
  if (!live) {
    flySim(n*250);
    drawPage();
    return;
  }
  for (unsigned i=0;i<n;++i) {
    hostMillis+=250;
    keepLive();
    show();
  }
}
void clearTerrain() {
  terrain::fetch=nullptr;
  for (auto& c:terrain::cache) c.state=terrain::Empty,c.level=-1,c.failedAt=0;
  for (auto& c:terrain::lastChunk) c=nullptr;
  if (terrain::ground) for (auto& w:terrain::ground->window) w.row=-1,w.complete=false,w.wantingAt=0;
}
void reset() {
  clearTerrain();
  fixtureReadings=true;
  liveCruise();
  resetNavigation();
  *glide::panel=glide::Panel();
  *glide::sweep=glide::Sweep();
#ifndef VGC_STOCK_COMPARISON
  chooserShadow::core.resetOffers();
  dwell::words={};
#endif
  gps.latitude=43.680;
  gps.longitude=-79.440;
  gps.altitudeFt=9540;
  altitudeTape.value=9500-baroOffsetFt;
  page=Instrument;
  frames(12);
}
// Synthetic training terrain, not a depiction of actual Toronto elevations.
void ridgeTerrain() {
  reset();
  terrain::fetch=[](terrain::Chunk* c) {
    double per=3600/(terrain::base*double(1<<c->level));
    for (int i=0;i<terrain::chunkSide;++i)
      for (int j=0;j<terrain::chunkSide;++j) {
        double lat=90-(c->row*terrain::chunkSide+i)/per;
        double lon=(c->col*terrain::chunkSide+j)/per-180;
        double n=(lat-43.655)*111195, e=(lon+79.425)*111195*cos(43.655*DEG_TO_RAD);
        double h=80+1800*exp(-(n*n+e*e)/(2*700.*700.));
        c->heights[i*terrain::chunkSide+j]=int16_t(lround(h/2)*2);
      }
    terrain::settle(c,true);
  };
  frames(60);
}
void simulatedFlight() {
  reset();
  startSim(43.680,-79.440,9500,250);
  flight.setWind(270,15);
  for (int i=0;i<150&&!gps.hasFix();++i) flySim(20);
  flySim(20000);
  drawPage();
}
void openEmergency() {
  if (page==Emergency) return;
  if (page!=Instrument) page=Instrument;
  show();
  menuTo(menuEmergency);
  frames(2);
}
void declareGlide() {
  if (glide::panel->active) return;
  openEmergency();
  if (targetFor(GlideTo,0)<0) throw std::runtime_error("no offered field");
  press(GlideTo,0);
  frames(8);
}
void lower() {
  declareGlide();
  auto& p=*glide::panel;
  if (!live || !p.judged || !isfinite(p.now.spare.ft) || p.now.spare.ft<=0) return;
  const float loss=p.now.spare.ft+400;
  altitudeTape.value-=loss;
  gps.altitudeFt-=loss;
  frames(1);
}
void check() {
#ifndef VGC_STOCK_COMPARISON
  if (!chooserShadow::core.running || chooserShadow::core.faults ||
      dwell::reference.differences) throw std::runtime_error("WAMR reference fault/dwell mismatch");
#endif
  checkGuards("VGC demo");
  if (failures) throw std::runtime_error("renderer check failed");
}
void capture(const std::string& file) {
  drawPage();
  check();
  FILE* f=fopen(file.c_str(),"wb");
  if (!f) throw std::runtime_error("cannot open framebuffer output");
  bool ok=fwrite(frame,sizeof(uint16_t),W*H,f)==size_t(W*H);
  if (fclose(f)!=0 || !ok) throw std::runtime_error("framebuffer write failed");
}
void status() {
  const auto& p=*glide::panel;
  // Only numeric/boolean data, no user strings. Stdout is line protocol.
#ifndef VGC_STOCK_COMPARISON
  std::cout<<"VGC_STATUS {"
    <<"\"width\":"<<W<<",\"height\":"<<H
    <<",\"calls\":"<<vgcSim::calls<<",\"instructions\":"<<vgcSim::instructions
    <<",\"altitude_ft\":"<<int(gps.altitudeFt)
    <<",\"synthetic_terrain\":"<<(terrain::fetch?"true":"false")
    <<",\"terrain_checked\":"<<(glide::result->terrain?"true":"false")
    <<",\"flight_model\":"<<(!live?"true":"false")
    <<",\"glide_active\":"<<(p.active?"true":"false")
    <<",\"judged\":"<<(p.judged?"true":"false")
    <<",\"margin_ft\":";
  if (p.judged&&isfinite(p.spareFt)) std::cout<<p.spareFt; else std::cout<<"null";
  std::cout<<",\"wamr_faults\":"<<chooserShadow::core.faults
           <<",\"dwell_differences\":"<<dwell::reference.differences
           <<",\"elf_sha256\":\""<<vgcSim::elfSha256<<"\"}"<<std::endl;
#else
  (void)p;
#endif
}
void scripted() {
  reset();
  auto& p=*glide::panel;
  assert(p.known&&p.inReach&&p.best.spare.ft>0);
  save("01-cruise");
  openEmergency();
  assert(page==Emergency&&!p.active&&p.offer[0]!=glide::noAirport);
  save("02-fields");
  declareGlide();
  assert(p.active&&p.judged&&p.spareFt>0&&director.vertical==FlightDirector::Glide);
  save("03-glide");
  lower();
  bool warning=false;
  for (unsigned i=0;i<80;++i) {
    frames(1);
    if (strstr(p.notice,"out of reach")) { warning=true; frames(1); break; }
  }
  assert(warning&&p.spareFt<0&&p.active);
  save("04-out-of-reach");
  reset();
  declareGlide();
  frames(60);
  act(OpenMap,0);
  frames(2);
  assert(page==MapPage&&p.active);
  save("05-map");
  ridgeTerrain();
  openEmergency();
  assert(glide::result->terrain);
  save("06-synthetic-terrain");
  simulatedFlight();
  assert(!live&&gps.hasFix());
  save("07-flight-model");
  flight.throttle=0;
  frames(16);
  assert(flight.throttle==0);
  save("08-flight-model-engine-idle");
  check();
#ifndef VGC_STOCK_COMPARISON
  assert(vgcSim::calls>0);
#endif
  status();
}
// Identical fixed fixture height, timing, terrain and touch actions for
// stock and VGC. Record raw outputs as well as the actual displayed frames.
void compareScenario() {
  auto record=[](const char* name) {
    const auto& p=*glide::panel;
    auto value=[](float v) { if (isfinite(v)) std::cout<<v; else std::cout<<"null"; };
    std::cout<<"COMPARE {\"scene\":\""<<name<<"\",\"terrain_checked\":"<<(glide::result->terrain?"true":"false")
             <<",\"best_airport\":"<<p.best.airport<<",\"best_margin_ft\":";
    value(p.best.spare.ft);
    std::cout<<",\"active\":"<<(p.active?"true":"false")<<",\"declared_margin_ft\":";
    if (p.active&&p.judged) value(p.spareFt); else std::cout<<"null";
    std::cout<<",\"target_margin_ft\":";
    if (p.active&&p.judged) value(p.now.spare.ft); else std::cout<<"null";
    std::cout<<"}"<<std::endl;
    save(name);
    check();
  };
  reset();
  openEmergency(); record("fields");
  declareGlide(); record("glide");
  altitudeTape.value=3510-baroOffsetFt; gps.altitudeFt=3550;
  frames(80); record("short");
  reset(); declareGlide(); frames(60); act(OpenMap,0); frames(2); record("map");
  ridgeTerrain(); openEmergency(); record("ridge");
}
} // namespace demo

int main(int argc,char** argv) {
  if (argc!=3) { fprintf(stderr,"Usage: vgc-demo --scripted folder | --interactive framebuffer.rgb565\n"); return 2; }
  checkFonts();
  for (int i=0;i<guard;++i) memory[i]=memory[guard+W*H+i]=0xdead;
  frame=memory+guard;
  loadPanelSettings();
  frameRate=42;
#ifndef VGC_STOCK_COMPARISON
  if (!chooserShadow::core.start()) return 3;
#endif
  try {
    if (std::string(argv[1])=="--compare") {
      folder=argv[2];
      demo::compareScenario();
    } else if (std::string(argv[1])=="--scripted") {
      folder=argv[2];
      demo::scripted();
    } else if (std::string(argv[1])=="--interactive") {
      demo::reset();
      demo::capture(argv[2]);
      demo::status();
      std::string line;
      while (std::getline(std::cin,line)) {
        std::istringstream cmd(line);
        std::string op; cmd>>op;
        if (op=="quit") break;
        if (op=="reset") demo::reset();
        else if (op=="terrain") demo::ridgeTerrain();
        else if (op=="flight") demo::simulatedFlight();
        else if (op=="poweroff") { if (!live) flight.throttle=0; demo::frames(4); }
        else if (op=="fields") demo::openEmergency();
        else if (op=="glide") demo::declareGlide();
        else if (op=="short") {
          demo::lower();
          auto& p=*glide::panel;
          for (unsigned i=0;i<80;++i) {
            demo::frames(1);
            if (strstr(p.notice,"out of reach")&&isfinite(p.spareFt)&&p.spareFt<0) {
              demo::frames(1); break;
            }
          }
        }
        else if (op=="map") { act(OpenMap,0); demo::frames(2); }
        else if (op=="tick") demo::frames(4);
        else if (op=="tap") {
          int x,y;
          if (!(cmd>>x>>y)||x<0||y<0||x>=W||y>=H) return 4;
          tap(x,y); demo::frames(2);
        } else if (op=="altitude") {
          int ft;
          if (!(cmd>>ft)||ft<1500||ft>15000) return 4;
          if (live) {
            altitudeTape.value=ft-baroOffsetFt;
            gps.altitudeFt=ft+40;
            demo::frames(16);
          }
        } else return 4;
        demo::capture(argv[2]);
        demo::status();
      }
    } else return 2;
  } catch (const std::exception& ex) {
    fprintf(stderr,"Demo stopped: %s\n",ex.what());
    return 5;
  }
#ifndef VGC_STOCK_COMPARISON
  chooserShadow::engine.end();
#endif
  return failures?1:0;
}
