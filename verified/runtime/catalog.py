"""Build bindings, image checks and native proof goals from the same checked APIs."""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


@dataclass
class Module:
    name: str
    check: str
    namespace: str
    data: bytes
    exports: list


def modules(full):
    pins = {Path(path).stem: digest for digest, path in
            (line.split() for line in Path("runtime/modules.sha256").read_text().splitlines())}
    if set(pins) != {p.stem for p in Path("dist").glob("*.wasm")}:
        raise SystemExit("Review the module inventory")
    result = []
    for path in sorted(Path("checks").glob("*.lean")):
        text = path.read_text()
        file = re.search(r'file_theorems \w+ compiled "\.\./build/(\w+)\.wasm"', text)
        if not file or (not full and file[1] != "chooser"):
            continue
        name = file[1]
        data = Path(f"dist/{name}.wasm").read_bytes()
        if sha256(data).hexdigest() != pins[name]:
            raise SystemExit(f"Unexpected {name} bytes. Check the file proofs before updating pins.")
        ns = re.search(r"^namespace (Horizon[\w.]*)$", text, re.M)[1]
        if name in ("horizon", "chooser"):
            text = Path("Horizon/Chooser.lean").read_text()
            if name == "horizon":
                text += Path("Horizon/Interface.lean").read_text()
        exports = [(op, int(i), int(n), int(r)) for op, i, n, r in
                   re.findall(r'Entry m "(\w+)" (\d+) (\d+) (\d+)', text)]
        if not exports or len(exports) != len({e[0] for e in exports}):
            raise SystemExit(f"Invalid API for {name}")
        result.append(Module(name, path.stem, ns, data, exports))
    expected = set(pins) if full else {"chooser"}
    if len(result) != len(expected) or {m.name for m in result} != expected:
        raise SystemExit("Every module needs a unique checked API")
    return result


def bindings(mods, dest):
    entries = [(k, m.name, op, n, r) for k, m in enumerate(mods) for op, _, n, r in m.exports]
    with (dest / "Catalog.h").open("w") as h:
        print("#pragma once\n#include <stdint.h>\nnamespace chooserShadow {", file=h)
        print("enum class Op : unsigned {", file=h)
        for _, name, op, _, _ in entries:
            print(f"  {name}_{op},", file=h)
        print("};\nstruct Signature { unsigned module; const char* name; unsigned args, results; };", file=h)
        print("inline constexpr Signature signatures[] = {", file=h)
        for k, _, op, n, r in entries:
            print(f'  {{{k}, "{op}", {n}, {r}}},', file=h)
        print("};\ninline constexpr const char* moduleNames[] = {", file=h)
        for m in mods:
            print(f'  "{m.name}",', file=h)
        print("};", file=h)
        print(f"constexpr unsigned moduleCount = {len(mods)}, operationCount = {len(entries)};", file=h)
        print(f"constexpr unsigned maxArgs = {max(e[3] for e in entries)}, "
              f"maxResults = {max(e[4] for e in entries)};", file=h)
        print("}  // namespace chooserShadow", file=h)
    with (dest / "Images.inc").open("w") as h:
        for m in mods:
            print(f"static const uint8_t wasm_{m.name}[] = {{", file=h)
            for i in range(0, len(m.data), 16):
                print("  " + ", ".join(map(str, m.data[i:i+16])) + ",", file=h)
            print("};", file=h)
        print("constexpr struct { const uint8_t* data; uint32_t size; } images[] = {", file=h)
        for m in mods:
            print(f"  {{wasm_{m.name}, sizeof wasm_{m.name}}},", file=h)
        print("};", file=h)
    (dest / "operations.json").write_text(json.dumps(entries))


def native(mods, dest):
    # The printer uses identical global names in every translation. Isolate
    # these at preprocessing time, leaving the generated C files intact.
    with (dest / "Native.inc").open("w") as h:
        for m in mods:
            filename = f"{m.name}.inc" if len(mods) > 1 else "ChooserC.inc"
            symbols = sorted(set(re.findall(r"\blxf?_\w+", (dest / filename).read_text())))
            for sym in symbols:
                print(f"#define {sym} {m.name}_{sym}", file=h)
            print(f'#include "{filename}"', file=h)
            for sym in symbols:
                print(f"#undef {sym}", file=h)
        print("bool shadow_init(void) {", file=h)
        for m in mods:
            print(f"  {m.name}_lx_init(); if ({m.name}_lx_status) return false;", file=h)
        print("  return true;\n}", file=h)
        print("bool shadow_invoke(unsigned op, const uint64_t *a, uint64_t *out) {\n  switch (op) {", file=h)
        code = 0
        for m in mods:
            for op, _, n, r in m.exports:
                args = ", ".join(f"a[{i}]" for i in range(n))
                prefix = f"{m.name}_lx"
                check = f"if ({prefix}_status) return false;"
                print(f"  case {code}: {{\n    {check}", file=h)
                lhs = "uint64_t value = " if r == 1 else ""
                print(f"    {lhs}{prefix}f_{op}({args});\n    {check}", file=h)
                for j in range(r):
                    reg = "value" if r == 1 else f"{prefix}_r{j}_l"
                    print(f"    out[{j}] = {reg};", file=h)
                print("    return true;\n  }", file=h)
                code += 1
        print("  default: return false;\n  }\n}", file=h)


if __name__ == "__main__":
    action, scope, *rest = sys.argv[1:]
    if scope not in ("core", "runtime"):
        raise SystemExit("Expected core or runtime")
    dest = Path("build") / scope
    mods = modules(scope == "core")
    if action == "bind":
        dest.mkdir(exist_ok=True, parents=True)
        bindings(mods, dest)
    elif action == "native":
        native(mods, dest)
    elif action == "check":
        image, = rest
        data = Path(image).read_bytes()
        for m in mods:
            if data.count(m.data) != 1:
                raise SystemExit(f"Expected one intact {m.name} in {image}")
        print(f"Found all {len(mods)} exact Wasm images in {image}")
    else:
        raise SystemExit("Expected bind, native or check")
