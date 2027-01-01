import {record} from "../runtime/record.mjs";
import {readFileSync} from "node:fs";
import {openProcedure,procedureModules} from "../procedure.mjs";

const files=Object.fromEntries(procedureModules.map(name=>
  [name,readFileSync((process.argv[2]??"build")+"/"+name+".wasm")]));
export function controller(steps,metadata={}) {
  return openProcedure(files,{steps,...metadata},record).update;
}
export function sample(x,y,groundKt=90,altitudeFt=1000,track=null) {
  return {position:[x,y],groundKt,altitudeFt,track};
}
