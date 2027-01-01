// Experimental adapter. All aircraft decisions are made in the Wasm module.
// This file and the input measurements are outside the Lean proof.
export function integer(n, lo = 0, hi = Number.MAX_SAFE_INTEGER) {
  if (!Number.isSafeInteger(n) || n < lo || n > hi)
    throw new RangeError(`Expected an integer in [${lo}, ${hi}], got ${n}`);
  return n;
}

export function openChooser(bytes, observe) {
  const mod = new WebAssembly.Module(bytes);
  const wasm = new WebAssembly.Instance(mod).exports;

  // Use only on the documented, bounded domains. This convenience method
  // rejects lossy conversions. It does not infer units or vector consistency.
  function call(name, ...words) {
    const fn = wasm[name];
    if (typeof fn !== "function" || words.length !== fn.length ||
        name === "alloc" || name === "release") throw new TypeError(name);
    const input = words.map(w => BigInt(integer(w)));
    const out = fn(...input);
    observe?.(name, input, out);
    const number = x => integer(Number(BigInt.asUintN(64, x)));
    return Array.isArray(out) ? out.map(number) : number(out);
  }

  // Nonzero stable field IDs. Keep independent state for each display.
  function choose(rows, now, previous = [0, 0, 0], exclude = 0) {
    integer(now);
    integer(exclude);
    if (previous.length !== 3) throw new TypeError("Expected chooser state");
    const [inc, rival, since] = previous.map(v => integer(v));
    const seen = new Set();
    let best = [0, 0, 0, 0], old = best;
    for (const {id, marginFt, surfaceRank, lengthRank} of rows) {
      integer(id, 1);
      if (seen.has(id)) throw new RangeError("Duplicate field");
      seen.add(id);
      if (!Number.isFinite(marginFt) || marginFt < -65536 || marginFt > 65536)
        throw new RangeError("Missing or out-of-range margin");
      const row = [id, 1048576 + Math.floor(marginFt * 16),
        integer(surfaceRank, 0, 2), integer(lengthRank, 0, 3)];
      if (id === inc && id !== exclude) old = row;
      if (call("offer", ...row, ...best, inc, exclude)) best = row;
    }
    return call("settle", best[0], best[1], old[0], old[1], rival, since, now);
  }

  return {call, choose};
}
