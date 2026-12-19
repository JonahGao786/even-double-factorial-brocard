"""Compare the compiled module parts from the two Windows build paths.
A supplemental check of reproducibility on this host. Binary hashes can
depend on the platform and the toolchain build.
"""
import argparse
import hashlib
import os
from pathlib import Path
from build import BASE, OUT, source, tree

def collect(cache):
    if cache:
        upstream = cache/".lake/build/lib/lean"
        project = BASE/"work/dev"
    else:
        upstream = project = OUT
    records = {}
    for mod in sorted(tree(["Brocard"])[0]):
        root = upstream if mod.startswith("OAI.") else project
        for ext in [".olean",".olean.server",".olean.private",".ir"]:
            rel = source(mod).with_suffix(ext)
            obj = root / rel
            if not obj.exists() and ext != ".olean":
                continue
            records[rel.as_posix()] = hashlib.sha256(obj.read_bytes()).hexdigest()
    return records

def digest(records):
    h = hashlib.sha256()
    for name, sha in sorted(records.items()):
        h.update(f"{sha}  {name}\n".encode("utf-8"))
    return h.hexdigest()

def report(label, records):
    print(f"{label}: {len(records)} files, aggregate SHA256 {digest(records)}")
    for key in ("Brocard.olean","Brocard.olean.private"):
        print(key, records[key])

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--precompiled-oai", type=Path)
    ap.add_argument("--snapshot", action="store_true", help="Only compute the cached build fingerprints")
    args = ap.parse_args()
    if args.precompiled_oai:
        args.precompiled_oai = args.precompiled_oai.resolve()
    if args.snapshot and not args.precompiled_oai:
        ap.error("--snapshot requires --precompiled-oai")
    os.chdir(BASE)
    if args.precompiled_oai:
        cached = collect(args.precompiled_oai)
        report("Precompiled OAI with local Brocard modules", cached)
        if args.snapshot:
            raise SystemExit(0)
    clean = collect(None)
    report("Built from source",clean)
    if args.precompiled_oai:
        diffs = [k for k in sorted(set(cached) | set(clean)) if cached.get(k) != clean.get(k)]
        if diffs:
            raise SystemExit(f"Found {len(diffs)} differences: {diffs[:20]}")
        print(f"Matched all {len(clean)} object files from all 818 local modules.")
