module
public import Horizon
public import Horizon.Chooser

@[expose] public section
namespace Horizon

structure Interface (m : Wasm.Module) : Prop extends ChooserABI m where
  altitude : Entry m "altitude" 7 6 3
    (fun (a,b,c,d,e,f) => Horizon.altitude a b c d e f)
  escape : Entry m "escape" 8 5 1
    (fun (a,b,c,d,e) => Horizon.escape a b c d e)
  profile : Entry m "profile" 9 14 1
    (fun (a,b,c,d,e,f,g,h,i,j,k,l,m,n) => Horizon.profile a b c d e f g h i j k l m n)
  interpolate : Entry m "interpolate" 10 5 1
    (fun (a,b,c,d,e) => Horizon.interpolate a b c d e)
  table : Entry m "table" 11 7 2
    (fun (a,b,c,d,e,f,g) => Horizon.table a b c d e f g)
  runway : Entry m "runway" 12 8 1
    (fun (a,b,c,d,e,f,g,h) => Horizon.runway a b c d e f g h)
  phase : Entry m "phase" 13 7 1
    (fun (a,b,c,d,e,f,g) => Horizon.phase a b c d e f g)
  margins : Entry m "margins" 14 3 3
    (fun (a,b,c) => Horizon.margins a b c)
  loss : Entry m "loss" 15 2 1
    (fun (a,b) => Horizon.loss a b)
  glideBudget : Entry m "glideBudget" 16 6 2
    (fun (a,b,c,d,e,f) => Horizon.glideBudget a b c d e f)
  corridor : Entry m "corridor" 17 5 1
    (fun (a,b,c,d,e) => Horizon.corridor a b c d e)
  costs : Entry m "costs" 18 6 3
    (fun (a,b,c,d,e,f) => Horizon.costs a b c d e f)
  windRate : Entry m "windRate" 19 6 2
    (fun (a,b,c,d,e,f) => Horizon.windRate a b c d e f)
  threat : Entry m "threat" 21 7 1
    (fun (a,b,c,d,e,f,g) => Horizon.threat a b c d e f g)
  live : Entry m "live" 22 4 1
    (fun (a,b,c,d) => Horizon.live a b c d)
  banner : Entry m "banner" 23 5 1
    (fun (a,b,c,d,e) => Horizon.banner a b c d e)
  permissions : Entry m "permissions" 24 4 4
    (fun (a,b,c,d) => Horizon.permissions a b c d)
  lateral : Entry m "lateral" 25 7 3
    (fun (a,b,c,d,e,f,g) => Horizon.lateral a b c d e f g)
  vertical : Entry m "vertical" 26 4 1
    (fun (a,b,c,d) => Horizon.vertical a b c d)
  sequenceLeg : Entry m "sequenceLeg" 27 6 1
    (fun (a,b,c,d,e,f) => Horizon.sequenceLeg a b c d e f)
  fixFloor : Entry m "fixFloor" 28 3 1
    (fun (a,b,c) => Horizon.fixFloor a b c)
  minimums : Entry m "minimums" 29 5 1
    (fun (a,b,c,d,e) => Horizon.minimums a b c d e)
  passage : Entry m "passage" 30 5 1
    (fun (a,b,c,d,e) => Horizon.passage a b c d e)
  attitude : Entry m "attitude" 31 4 1
    (fun (a,b,c,d) => Horizon.attitude a b c d)
  epoch : Entry m "epoch" 32 5 2
    (fun (a,b,c,d,e) => Horizon.epoch a b c d e)
  rotate : Entry m "rotate" 33 3 1
    (fun (a,b,c) => Horizon.rotate a b c)
  correctHeading : Entry m "correctHeading" 34 4 2
    (fun (a,b,c,d) => Horizon.correctHeading a b c d)
  project : Entry m "project" 35 4 2
    (fun (a,b,c,d) => Horizon.project a b c d)
  trafficLatch : Entry m "trafficLatch" 36 5 3
    (fun (a,b,c,d,e) => Horizon.trafficLatch a b c d e)
  pathCaution : Entry m "pathCaution" 37 11 3
    (fun (a,b,c,d,e,f,g,h,i,j,k) => Horizon.pathCaution a b c d e f g h i j k)
  cover : Entry m "cover" 38 8 2
    (fun (a,b,c,d,e,f,g,h) => Horizon.cover a b c d e f g h)
  finishCover : Entry m "finishCover" 39 3 1
    (fun (a,b,c) => Horizon.finishCover a b c)

end Horizon
