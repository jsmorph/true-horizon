import {record} from "../runtime/record.mjs";
// Shared unverified Wasm adapter and synthetic reference runner.
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { openChooser } from "../chooser.mjs";

export function calls(name) {
  const dir = process.argv[2] ?? "build";
  return openChooser(readFileSync(`${dir}/${name}.wasm`), record(name)).call;
}

export function frames(name) {
  return execFileSync(`build/${name}`, {encoding:"utf8", maxBuffer: 4*1024*1024})
    .trim().split("\n");
}
