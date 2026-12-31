// Unverified adapter for final legs in the procedure's local plane.
// Inputs use [east, north] NM, true degrees, feet and knots. The angular
// conversions are host calculations. The calls follow checks/FinalPath.lean.
import {integer,openChooser} from "./chooser.mjs";

function finite(x) {
  if (!Number.isFinite(x)) throw new RangeError("Missing or non-finite input");
  return x;
}
function local([east,north],[x,y]) {
  const diff = (a,b) => integer(Math.round((finite(a)-finite(b))*1e6),-2e8,2e8);
  return [diff(east,x),diff(north,y)];
}
function direction([x,y]) {
  if (!x && !y) throw new RangeError("Direction undefined at origin");
  return Math.atan2(x,y);
}
function azimuth(vector) {
  return (Math.round(direction(vector)*180000/Math.PI)+360000)%360000;
}

export function openFinal(files) {
  const track = openChooser(files.track).call;
  const curve = openChooser(files.curve).call;
  const range = openChooser(files.radial).call;
  const vertical = openChooser(files.descent).call;

  function profile(legs,offset,{angle,groundKt,crossingFt}) {
    if (!(finite(angle)>0 && angle<90)) throw new RangeError("Invalid descent angle");
    const slope = integer(Math.round(Math.tan(angle*Math.PI/180)*6076.12e6),1,2e9);
    const kt = integer(Math.round(finite(groundKt)*1000),0,1e6);
    const crossing = integer(Math.round(finite(crossingFt)*1000)+65536000,0,2e8);
    const [d,h,v] = vertical("pathProfile",legs,offset,slope,kt,crossing);
    return {thresholdNm:(d-4e8)/1e6,pathAltitudeFt:h/1000-65536,pathFpm:-v/1000};
  }

  function project({aircraft,threshold,from,course}) {
    const [x,y] = local(aircraft,threshold);
    const theta = course == null ? direction(local(threshold,from)) : finite(course)*Math.PI/180;
    const unit = x => integer(Math.round(x*1e6)+1e6,0,2e6);
    const [cross,rem] = track("trackLine",x+2e8,y+2e8,unit(Math.sin(theta)),unit(Math.cos(theta)));
    return {crossTrackNm:(cross-4e14)/1e12,toGoNm:(rem-4e14)/1e12,rem};
  }

  function straight(input) {
    const {rem,...line} = project(input);
    return {...line,...profile(0,rem,input)};
  }

  function turn({aircraft,center,from,threshold,right}) {
    if (typeof right!=="boolean") throw new TypeError("Specify the turn direction");
    const start = local(from,center), end = local(threshold,center), p = local(aircraft,center);
    const distance = ([x,y]) => integer(range("planarRange",Math.abs(x),Math.abs(y)),1,2e8);
    const radius = distance(end);
    if (azimuth(start)===azimuth(end) || Math.abs(distance(start)-radius)>2)
      throw new RangeError("Supply distinct endpoints on a common circle");
    const [heading,cross,remaining] = curve("arcFrame",azimuth(start),azimuth(end),azimuth(p),
      +right,radius,distance(p));
    const d = curve("arcDistance",radius,remaining);
    return {desiredTrack:heading/1000,crossTrackNm:(cross-2e8)/1e6,
      remainingDeg:(remaining-360000)/1000,d};
  }

  function arc(input) {
    const {d,...circle} = turn(input);
    return {...circle,...profile(d,4e14,input)};
  }

  // Pass the active leg first. Use the same calculation for a future leg
  // and for the first sample of that leg at its entry fix.
  function route({from,legs,aircraft,threshold,finalCourse,...path}) {
    if (!Array.isArray(legs) || !legs.length) throw new RangeError("Missing final legs");
    const lengths = [];
    let current;
    for (const {to,center,right,course} of legs) {
      const point = lengths.length ? from : aircraft;
      if (center !== undefined) {
        if (course !== undefined) throw new TypeError("Conflicting leg definitions");
        const {d,...circle} = turn({aircraft:point,center,from,threshold:to,right});
        current ??= circle;
        lengths.push(d);
      } else {
        if (right !== undefined) throw new TypeError("Missing turn center");
        const {rem,...line} = project({aircraft:point,from,threshold:to,course});
        current ??= line;
        lengths.push(vertical("legLength",rem));
      }
      from = to;
    }
    const total = lengths.reduceRight((s,d) => vertical("appendLeg",d,s),0);
    if (total > 2e9) throw new RangeError("Route exceeds 2000 NM");
    const offset = local(threshold,from).some(x => x !== 0)
      ? project({aircraft:from,threshold,course:finite(finalCourse)}).rem : 4e14;
    return {...current,...profile(total,offset,path)};
  }
  return {straight,arc,route};
}
