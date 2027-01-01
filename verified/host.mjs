// Additional adapters for the full module. The chooser uses the same ABI.
import {integer, openChooser} from "./chooser.mjs";

export function openCore(bytes, observe) {
  const {call,choose} = openChooser(bytes, observe);
  // Whole-foot rows ordered by pressure altitude. Negative altitudes use
  // a common bias in the adapter. Null marks an unavailable reading.
  function lookup(rows, altitude, landing) {
    if (altitude == null || rows.length < 2) return null;
    integer(altitude, -65536, 65536);
    let k = 1;
    for (let i = 0; i < rows.length; i++) {
      const [height, value] = rows[i];
      integer(height, -65536, 65536);
      integer(value, 0, 100000);
      if (i > 0 && height <= rows[i-1][0]) throw new RangeError("Unordered table");
      if (i < rows.length-1 && height < altitude) k = i+1;
    }
    const [lo, y] = rows[k-1], [hi, z] = rows[k];
    const [known, value] = call("table", 1, altitude+65536, lo+65536, hi+65536, y, z, +landing);
    return known ? value : null;
  }

  // Only the supplied coverage is judged. Do not assert clearance for an
  // empty interval, a gap, missing terrain, or unknown aircraft height.
  function clearance(samples) {
    if (!samples.length) return 0;
    return samples.reduce((state, sample) => {
      if (sample == null) return call("corridor", state, 0, 0, 0, 0);
      const {lower, upper, required} = sample;
      return call("corridor", state, 1, lower, upper, required);
    }, 1);
  }

  // Half-open distance intervals in a common integer unit. Missing intervals
  // and skipped prefixes prevent a clear result, even with good tile heights.
  function coverage(tiles, extent) {
    let state = 1, cursor = 0;
    for (const {first, last, sample} of tiles) {
      if (integer(last) <= integer(first)) throw new RangeError("Empty tile");
      const args = sample == null ? [0,0,0,0] :
        [1, sample.lower, sample.upper, sample.required];
      [state, cursor] = call("cover", state, cursor, first, last, ...args);
    }
    return call("finishCover", state, cursor, extent);
  }

  // Relative position in centi-NM and velocity in knots. Products here
  // are safe integers. Absolute vertical separation and closure are in ft
  // and ft/min. Null vertical separation means no reported height.
  function traffic(low, north, east, vn, ve, height, verticalRate) {
    integer(north, -10000, 10000);
    integer(east, -10000, 10000);
    integer(vn, -3000, 3000);
    integer(ve, -3000, 3000);
    if (height != null) {
      integer(height, -1000000, 1000000);
      integer(verticalRate, -1000000, 1000000);
    }
    const range2 = integer(north*north + east*east, 0, 100000000);
    const speed2 = integer(vn*vn + ve*ve, 0, 10000000);
    const closing = Math.max(0, -(north*vn + east*ve));
    const vertical = height == null ? 0 : Math.max(0, -Math.sign(height)*verticalRate);
    return call("threat", +low, +(height != null), range2, closing, speed2,
                Math.abs(height ?? 0), vertical);
  }
  return {call, choose, lookup, clearance, coverage, traffic};
}
