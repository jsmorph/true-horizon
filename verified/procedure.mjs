// Unverified local-plane adapter. Distances in NM east/north, angles true
// clockwise degrees, whole feet and knots. See SEQUENCING.md for domains.
import {integer,openChooser} from "./chooser.mjs";
import {openFinal} from "./final.mjs";

export const procedureModules = ["track","radial","curve","turns","descent","approach",
  "junction","passage","stepper","vectors","readout"];
const kinds = ["fix","climb","intercept","manual","arc","hold"];
const terms = {PT:19,HA:20,HF:21,HM:22};
const commands = ["tick","start","stop","go","vectors"];
const missing = 360000;
const rad = a => a*Math.PI/180000;
const az = d => d==null ? missing : integer((Math.round(d*1000)%360000+360000)%360000,0,359999);
const alt = a => a==null ? 0 : integer(a+65536,1,200000);
const point = p => {
  if (!Array.isArray(p) || p.length!==2 || !p.every(Number.isFinite))
    throw new TypeError("Expected [east,north] in NM");
  return p;
};
const diff = (a,b) => point(a).map((v,i)=>integer(Math.round((v-point(b)[i])*1e6),-2e8,2e8));
function bearing(a,b) {
  const [x,y] = diff(b,a);
  return x || y ? az(Math.atan2(x,y)*180/Math.PI) : missing;
}
function unit(course) {
  integer(course,0,359999);
  return [Math.sin(rad(course)),Math.cos(rad(course))].map(x=>1e6+Math.round(x*1e6));
}

export function openProcedure(files,definition,observer) {
  const {track,radial,curve,turns,descent,approach,junction,passage,stepper,vectors,readout} =
    Object.fromEntries(procedureModules.map(k=>[k,openChooser(files[k],observer?.(k)).call]));
  const vertical = openFinal(files);
  const original = structuredClone(definition);
  const count = integer(original.steps.length,1,64);
  const ordinal = i => i==null ? 0 : integer(i+1,1,count);
  original.faf = ordinal(original.finalFix);
  original.map = ordinal(original.missedPoint);
  original.first = ordinal(original.missedFirst);
  const minimum = alt(original.minimumFt);
  if ((original.map && original.first && original.map>=original.first) ||
      (original.faf && original.map && original.faf>=original.map))
    throw new RangeError("Invalid final or missed ordering");
  for (const [i,s] of original.steps.entries()) {
    s.kind = integer(kinds.indexOf(s.type),0,5);
    if ([0,4,5].includes(s.kind)) point(s.to);
    if ([1,2,3].includes(s.kind) && az(s.course)===missing) throw new TypeError("Missing course");
    if (s.kind===4 && (typeof s.right!=="boolean" || !(i || s.from)))
      throw new TypeError("An arc needs an entry and turn direction");
    if (s.kind===5) integer(terms[s.term],19,22);
    if (i+1===original.map && ![0,4].includes(s.kind)) throw new TypeError("Expected a fix or arc MAP");
    alt(s.floorFt);
    alt(s.altitudeFt);
  }
  let route = original, id = 0, missed = 0, ended = 0, start;
  let phase = 0, lap = 0, low = 0, prior = 0;
  const distance = (a,b) => radial("planarRange",...diff(a,b).map(Math.abs));
  const project = (p,fix,c) => track("trackLine",...diff(p,fix).map(x=>x+2e8),...unit(c));
  const radius = s => integer(distance(s.to,s.center),1,2e8);
  const tangent = (s,at) => junction("legBearing",4,az(s.course),missing,bearing(s.center,at),+s.right);

  function nextCourse(s,next) {
    if (!next) return missing;
    const inferred = s.to && next.to ? bearing(s.to,next.to) : missing;
    return junction("legBearing",next.kind,az(next.course),inferred,
      next.kind===4 ? bearing(next.center,next.from??s.to) : missing,+(next.right??true));
  }
  function arcFrame(s,from,at) {
    const r = radius(s), first = bearing(s.center,from), last = bearing(s.center,s.to);
    if (Math.abs(distance(from,s.center)-r)>2 || first===last)
      throw new RangeError("Invalid arc endpoints");
    const [course,cross,left] = curve("arcFrame",first,last,
      integer(bearing(s.center,at),0,359999),+s.right,r,integer(distance(s.center,at),1,2e8));
    return {course,crossTrackNm:(cross-2e8)/1e6,left,d:curve("arcDistance",r,left)};
  }
  function length(s,from) {
    if (!from || !s) return 22000000; // twice the largest candidate lead
    if (s.kind===4) return arcFrame(s,s.from??from,s.from??from).d;
    return s.kind===0 ? distance(from,s.to) : 22000000;
  }
  function preview(course,out,s,next,from,speed,map) {
    const gap = junction("turnGap",course,out);
    const sine = Math.round(Math.abs(Math.sin(rad(gap)))*1e6);
    const den = 1e6+Math.round(Math.cos(rad(gap))*1e6);
    const raw = turns("turnLead",speed,sine,den);
    const lead = junction("leadWindow",gap,+(s.flyOver??false),map,raw,
      length(s,from),length(next,s.to));
    return {gap,sine,lead};
  }

  function vectorPlan(at,heading) {
    // Always work from the original rows, including on repeated commands.
    const p = structuredClone(original);
    const f = p.faf, fix = p.steps[f-1];
    if (f<=1 || !fix.to) throw new RangeError("No vectorable final fix");
    let choice = f;
    for (let j=f;j<p.map && heading!==missing;++j) {
      const a=p.steps[j-1], b=p.steps[j];
      if (a.kind!==0 || b.kind!==0) continue;
      const course=bearing(a.to,b.to);
      if (course===missing) continue;
      const [cross,remain]=project(at,b.to,course);
      const ahead=track("joinAhead",cross,remain,project(at,a.to,course)[1],
        distance(a.to,b.to),course,heading);
      choice=vectors("chooseJoin",choice,j+1,1,ahead);
    }
    let course=az(fix.course);
    if (course===missing) course=nextCourse(fix,p.steps[f]);
    if (course===missing) course=az(p.finalCourse);
    const angle=junction("turnGap",course,bearing(at,fix.to));
    const cross=course===missing ? 4e14 : project(at,fix.to,course)[0];
    const kind=vectors("joinKind",f,choice,count,course,distance(at,fix.to),angle,+(p.circuit??false),cross);
    if (kind) {
      const offset=vectors("joinOffset",kind,...unit(course));
      const to=fix.to.map((v,i)=>v+(offset[i]-4e6)/1e6);
      p.steps.splice(f-1,0,{type:"fix",kind:0,to,flyOver:true,floorFt:fix.floorFt});
      fix.course=course/1000;
      fix.lineFromPrevious=false;
      for (const key of ["faf","map","first"]) p[key]=vectors("shiftFix",f,p[key]);
    }
    return [p,choice];
  }

  function enter(at) {
    const s=route.steps[id-1], last=route.steps[id-2];
    start = s?.from ?? ((s?.lineFromPrevious || s?.kind===4) && last?.to ? last.to : at);
    [phase,lap,low]=stepper("legMemory",1,phase,lap,low);
    ended=0;
  }

  function evaluate(at,speed,height) {
    const s=route.steps[id-1], next=route.steps[id], map=+(id===route.map);
    let course=az(s.course), direct=s.to ? bearing(at,s.to) : missing;
    let action=0, crossTrackNm=0, lead=0, toGoNm=null;
    let inbound=missing, outbound=missing;
    const out=nextCourse(s,next);
    switch (s.kind) {
      case 0: {
        if (course===missing) course=bearing(start,s.to);
        if (course===missing) course=direct===missing ? 0 : direct;
        const [x,y]=project(at,s.to,course);
        lead=preview(course,out,s,next,start,speed,map).lead;
        action=passage("linePass",y,distance(at,s.to),lead,map);
        crossTrackNm=action===2 ? 0 : (x-4e14)/1e12;
        toGoNm=(y-4e14)/1e12;
        break;
      }
      case 1:
        action=passage("altitudePass",height,alt(s.altitudeFt),distance(at,start));
        break;
      case 2: {
        const g=preview(course,out,s,next,null,speed,0);
        const line=!!next?.to && out!==missing && next.kind!==4;
        const cross=line ? project(at,next.to,out)[0] : 4e14;
        lead=g.lead;
        action=passage("interceptPass",+!!next,+line,g.gap,cross,lead,g.sine);
        break;
      }
      case 3: break;
      case 4: {
        const frame=arcFrame(s,start,at);
        course=frame.course;
        crossTrackNm=frame.crossTrackNm;
        toGoNm=frame.d/1e6;
        lead=preview(tangent(s,s.to),out,s,next,start,speed,map).lead;
        action=passage("arcPass",frame.left,frame.d,lead,map);
        break;
      }
      case 5: {
        const approachCourse=bearing(start,s.to);
        inbound=course===missing ? approachCourse : course;
        if (inbound===missing) throw new RangeError("Missing hold inbound course");
        const [length,width]=turns("holdSize",speed,integer(Math.round((s.lengthNm??0)*1e6),0,2e8),
          integer(Math.round((s.minutes??1)*1000),0,12000));
        const [x,y]=project(at,s.to,inbound);
        const [reverse,ox,oy]=turns("holdOut",inbound,+(s.right??true),x,y,length,width);
        outbound=reverse;
        const rem=phase===0 && approachCourse!==missing ? project(at,s.to,approachCourse)[1] : y;
        const gates=passage("holdGates",distance(start,s.to),oy,turns("turnLead",speed,0,0),rem,distance(at,s.to));
        const rule=stepper("holdRule",terms[s.term],missed);
        [phase,lap,action]=approach("holdStep",phase,lap,...gates,rule,height,alt(s.altitudeFt));
        crossTrackNm=phase===1 ? (ox-8e14)/1e12 : phase===2 ? (x-4e14)/1e12 : 0;
        toGoNm=phase===1 ? (oy-8e14)/1e12 : ((phase===0 ? rem : y)-4e14)/1e12;
        break;
      }
    }
    course=readout("steering",s.kind,phase,action,course,direct,inbound,outbound);
    const [go,,bottom]=approach("missedPoint",missed,+(action===3),low,height,minimum);
    low=bottom;
    const after=stepper("moveLeg",id,route.steps.length,route.first,missed,ended,action,
      +(action===3 && !missed && go===1));
    return {after,action,course,crossTrackNm,toGoNm,leadNm:lead/1e6};
  }

  function update(sample,command="tick",first=0) {
    const op=integer(commands.indexOf(command),0,4);
    const at=op===2 ? null : [...point(sample.position)];
    const speed=op===2 ? 0 : integer(Math.round(sample.groundKt*1000),0,1e6);
    const height=op===2 ? 0 : alt(sample.altitudeFt);
    let requested=op===1 ? integer(first,0,count-1)+1 : 0;
    if (op===1 || op===2) route=original;
    if (op===4 && id) {
      // Translate the old cursor back before replacing an inserted row.
      const [plan,choice]=vectorPlan(at,az(sample.track));
      if (route.steps.length>count && id>=route.faf) --id;
      route=plan;
      requested=choice;
    }
    let reset;
    [id,missed,reset]=stepper("activate",op,id,route.steps.length,requested,route.first,missed);
    if (!id) return {valid:false};
    if (reset) {
      enter(at);
      if (op!==3) prior=0;
    } else [phase,lap,low]=stepper("legMemory",0,phase,lap,low);

    const visited=[];
    let frame;
    for (;;) {
      visited.push(id-1);
      frame=evaluate(at,speed,height);
      const old=id;
      [id,missed,ended]=frame.after;
      if (id===old) break;
      integer(id,old+1,route.steps.length);
      enter(at);
    }
    const s=route.steps[id-1], next=route.steps[id];
    const [final,past,holding]=readout("modeFlags",id,route.faf,route.map,missed,frame.action,phase);
    const floor=readout("turnFloor",s.kind,terms[s.term]??0,phase,alt(s.floorFt),alt(next?.floorFt));
    const highest=route.steps.slice(id-1).reduceRight((z,row)=>readout("higherFloor",alt(row.floorFt),z),0);
    const target=approach("approachTarget",missed,final,floor,minimum,highest,
      id===route.faf ? alt(route.inferredFt) : 0,prior);
    if (target) prior=target;
    const path = final && route.threshold && route.angle ? vertical.route({
      from:start,aircraft:at,threshold:route.threshold,finalCourse:route.finalCourse,
      legs:route.steps.slice(id-1,route.map).map(row=> {
        if (row.kind===4) return {to:row.to,center:row.center,right:row.right};
        if (row.kind!==0) throw new RangeError("Unsupported vertical path segment");
        return {to:row.to,course:row.course};
      }),groundKt:speed/1000,angle:route.angle,crossingFt:route.crossingFt
    }) : {};
    return {valid:true,step:id-1,count:route.steps.length,visited,phase,lap,missed:!!missed,
      ended:!!ended,holding:!!holding,onFinal:!!final,pastMissedPoint:!!past,
      belowMinimums:!!(final && descent("atMinimum",height,minimum,+(route.decision??false))),
      targetAltitudeFt:target ? target-65536 : null,
      desiredTrack:frame.course===missing ? null : frame.course/1000,
      crossTrackNm:frame.crossTrackNm,toGoNm:frame.toGoNm,leadNm:frame.leadNm,
      thresholdNm:path.thresholdNm,pathAltitudeFt:path.pathAltitudeFt,pathFpm:path.pathFpm};
  }
  return {update};
}
