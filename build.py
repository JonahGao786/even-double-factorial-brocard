"""Compile the source tree against the pinned Lake packages, without requiring
Lake to build unrelated targets. Python 3.10+, standard library only.
"""
import argparse
import concurrent.futures as futures
import ctypes
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
OUT = BASE / ".lake/build/lib/lean"
PKG = BASE / ".lake/packages"
INPUTS = ["OAI.NumberTheory.Beal." + suffix for suffix in
          ["Cyclic.DegreeSixBound", "Cyclic.Bridge", "Cyclic.LocalEstimate",
           "SpectralBound.Inequality"]]
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)

def env_for(*paths):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [*paths, *(p / ".lake/build/lib/lean"
                       for p in sorted(PKG.iterdir()) if p.is_dir())]))
    return env

def source(name):
    return Path(*name.split(".")).with_suffix(".lean")

def tree(targets):
    deps, keys = {}, {}
    key0 = (LEAN_REV.encode() + (BASE/"lake-manifest.json").read_bytes() +
            b" -DautoImplicit=false")
    def visit(name):
        if name in deps:
            return
        data = source(name).read_bytes()
        imports = IMPORT.findall(data.decode("utf-8"))
        ds = list(dict.fromkeys(i for i in imports if i == "Brocard" or
                                i.startswith(("OAI.", "Brocard."))))
        for d in ds:
            visit(d)
        keys[name] = hashlib.sha256(key0 + data +
            "".join(keys[d] for d in ds).encode()).hexdigest()
        deps[name] = ds
    for t in targets:
        visit(t)
    return deps, keys

def enough_memory(reserve_mib, active):
    if not reserve_mib or os.name != "nt":
        return True
    mem = (ctypes.c_ulonglong*8)()
    mem[0] = ctypes.sizeof(mem)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(mem)):
        raise OSError("GlobalMemoryStatusEx failed")
    return mem[4]//(1024*1024) >= reserve_mib + 2700 + active*850

def main():
    os.chdir(BASE)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=["Brocard"])
    parser.add_argument("--inputs", action="store_true", help="Only build the OAI dependencies")
    parser.add_argument("--clean-build", action="store_true", help="Ignore local build markers")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("-j", "--jobs", type=int, default=2)
    parser.add_argument("--reserve-mib", type=int, default=0, help="Extra free commit to reserve (Windows)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    targets = INPUTS if args.inputs else args.modules
    deps, keys = tree(targets)
    if args.list:
        for mod in deps:
            print(source(mod).as_posix())
        return
    OUT.mkdir(parents=True, exist_ok=True)
    env = env_for(OUT)
    version = subprocess.check_output(["lean","--version"], env=env, text=True).strip()
    print(version, flush=True)
    if LEAN_REV not in version:
        sys.exit("Use the Lean version in lean-toolchain.")
    print(f"{len(deps)} modules. Up to {args.jobs} concurrent jobs. "
          f"Force source compilation: {args.clean_build}.", flush=True)
    print("lean -j2 -s65536 -DautoImplicit=false -o <output.olean> <input.lean>", flush=True)
    def dest(m):
        return OUT / source(m).with_suffix(".olean")
    def stamp(m):
        return dest(m).with_suffix(".built")
    def cached(m):
        if args.clean_build or not dest(m).is_file() or not stamp(m).is_file():
            return False
        return stamp(m).read_text() == keys[m]
    def compile_one(m):
        out = dest(m)
        out.parent.mkdir(parents=True, exist_ok=True)
        stamp(m).unlink(missing_ok=True)
        cmd = ["lean", "-j2", "-s65536", "-DautoImplicit=false", "-o", str(out), str(source(m))]
        res = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        msg = res.stdout.decode("utf-8", errors="replace")
        if msg.strip():
            print(msg, flush=True)
        if res.returncode or any(bad in msg for bad in
           ["declaration uses 'sorry'", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]):
            raise RuntimeError(f"{m}: Lean returned {res.returncode}. Check output above.")
        stamp(m).write_text(keys[m])
    begin = time.monotonic()
    todo = dict(deps)
    done, running = set(), {}
    reused = 0
    next_launch = 0
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or running:
            ready = False
            for mod in list(todo):
                if len(running) >= args.jobs:
                    break
                if not all(d in done for d in todo[mod]):
                    continue
                ready = True
                if cached(mod):
                    done.add(mod)
                    del todo[mod]
                    reused += 1
                    if mod in targets:
                        print("Cached", mod, flush=True)
                    continue
                if args.reserve_mib and time.monotonic() < next_launch:
                    break
                if not enough_memory(args.reserve_mib, len(running)):
                    break
                running[pool.submit(compile_one, mod)] = mod
                next_launch = time.monotonic() + 1.5
                del todo[mod]
            if not running:
                if not todo:
                    break
                if not ready:
                    raise RuntimeError("Dependency cycle")
                time.sleep(3)
                continue
            finished, _ = futures.wait(running, timeout=2, return_when=futures.FIRST_COMPLETED)
            for fut in finished:
                mod = running.pop(fut)
                fut.result()
                done.add(mod)
                print(f"{len(done)}/{len(deps)} {time.monotonic()-begin:.2f}s OK {mod}", flush=True)
    print(f"Success. Compiled {len(done)-reused}, reused {reused}.", flush=True)

if __name__ == "__main__":
    main()
