"""Audit and replay the compiled result. Use after build.py, or pass
--precompiled-oai to reuse a source-matched local Family 385 build."""
import argparse
import datetime as dt
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time

from build import BASE, OUT, LEAN_REV, env_for, source, tree, enough_memory

EXPECTED = "double_factorial_brocard"
QUICK = BASE / "work/dev"
EXPORT = BASE / ".lake/build/brocard-proof.data"

def timestamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')

def stamp(path):
    with path.open("rb") as f:
        h = hashlib.sha256()
        while data := f.read(2**20):
            h.update(data)
        return h.hexdigest()

def local_cache(root):
    folder = root / ".lake/build/lib/lean"
    deps, _ = tree(["Brocard"])
    count = 0
    for name in deps:
        if not name.startswith("OAI."):
            continue
        src = source(name)
        if (root / src).read_bytes().replace(b"\r\n",b"\n") != src.read_bytes().replace(b"\r\n",b"\n"):
            sys.exit("Different source in precompiled project: " + str(src))
        obj = folder / src.with_suffix(".olean")
        if not obj.is_file():
            sys.exit("Missing compiled module: " + str(obj))
        count += 1
    print(f"Matched {count} OAI sources and located compiled files at {folder}", flush=True)
    return folder

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", nargs="+", choices=("quick-build","audit","export","check","fresh"))
    parser.add_argument("--precompiled-oai", type=Path, help="Path to an existing source project with OAI/ and .lake/build/lib/lean/OAI/")
    parser.add_argument("--reserve-mib", type=int, default=0)
    args = parser.parse_args()
    if args.precompiled_oai:
        args.precompiled_oai = args.precompiled_oai.resolve()
    if "quick-build" in args.steps and not args.precompiled_oai:
        parser.error("quick-build requires --precompiled-oai. For the regular build use python build.py")
    os.chdir(BASE)
    start = time.monotonic()
    print(f"Start UTC {timestamp()}", flush=True)
    if args.precompiled_oai:
        deps_dir = local_cache(args.precompiled_oai)
        out = QUICK
        env = env_for(out, deps_dir)
    else:
        out = OUT
        env = env_for(out)
    env["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output(["lean","--version"],env=env,text=True).strip()
    print(version, flush=True)
    if LEAN_REV not in version:
        sys.exit("Use the Lean version in lean-toolchain.")
    def run(command, needed=0):
        if args.reserve_mib:
            while not enough_memory(args.reserve_mib + needed,0):
                time.sleep(2)
        print(f"{timestamp()} $ {' '.join(str(t) for t in command)}", flush=True)
        before = time.monotonic()
        status = subprocess.run(command,env=env).returncode
        print(f"Exit code {status}, {time.monotonic()-before:.2f}s",flush=True)
        if status:
            sys.exit(1)
    for step in args.steps:
        if step == "quick-build":
            for name in tree(["Brocard"])[0]:
                if name.startswith("OAI."):
                    continue
                src = source(name)
                obj = out / src.with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                run(["lean","-j2","-s65536","-DautoImplicit=false","-o",obj,src])
            continue
        top = out / "Brocard.olean"
        if not top.is_file():
            sys.exit("Compile the project before this step.")
        print(f"Root {top}. SHA256 {stamp(top)}",flush=True)
        if step == "audit":
            run(["lean","-j1","-s65536","-DautoImplicit=false","Audit.lean"],2000)
        if step == "export":
            EXPORT.parent.mkdir(exist_ok=True,parents=True)
            run(["lean","-j1","-s65536","--run","tools/Replay.lean","export"],3000)
            print(f"Export bytes {EXPORT.stat().st_size}. SHA256 {stamp(EXPORT)}",flush=True)
        if step == "check":
            print(f"Input bytes {EXPORT.stat().st_size}. SHA256 {stamp(EXPORT)}",flush=True)
            run(["lean","-j1","-s65536","--run","tools/Replay.lean","check"],1100)
        if step == "fresh":
            run(["leanchecker","--fresh","-v","Brocard"],8000)
    print(f"Success. {timestamp()} UTC. Total wall time {time.monotonic()-start:.2f}s",flush=True)

if __name__ == "__main__":
    main()
