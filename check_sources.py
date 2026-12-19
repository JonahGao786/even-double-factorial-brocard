"""Check the packaged Lean sources, dependency pins and (optionally) upstream Git blobs.
These integrity checks supplement Lean compilation and kernel replay.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess

from build import BASE, PKG, LEAN_REV, source, tree

OAI_REV = "d8a83e95f2784780115951f4e26343f0de305676"
MATHLIB_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"

def require(test, msg):
    if not test:
        raise SystemExit(msg)

def git(repo, *args):
    return subprocess.check_output(["git","-C",str(repo),*args]).decode("utf-8").strip()

def check_source_list():
    deps, _ = tree(["Brocard"])
    names = {source(m).as_posix() for m in deps}
    actual = {"Brocard.lean"} | {p.as_posix() for r in ("OAI","Brocard") for p in Path(r).rglob("*.lean")}
    require(names == actual, "Source/import mismatch: " + str(names ^ actual))
    oai = sorted(f for f in names if f.startswith("OAI/"))
    require(len(oai)==806 and len(names)==818, "Unexpected module count")
    print(f"Import graph: {len(names)} local modules ({len(oai)} OAI, {len(names)-len(oai)} Brocard).")
    # A lexical hygiene check, independent of the axiom-closure check in Replay.lean.
    forbidden = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|trustCompiler|axiom)\b")
    for name in sorted(names | {"Audit.lean"}):
        code = Path(name).read_text(encoding="utf-8")
        # Remove line and block comments for this supplementary scan.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        hit = forbidden.search(code)
        require(not hit, f"Unexpected token in {name}: {hit}")
    print("No forbidden proof tokens in the Lean sources after comment removal.")
    return oai

def compare_oai(repo, oai):
    result = git(repo,"ls-tree","-r",OAI_REV,"--","lean/OAI","lean/LICENSE")
    blobs = {s.split("\t",1)[1]:s.split()[2] for s in result.splitlines()}
    changed = 0
    for f in oai+["LICENSE"]:
        def blob(x):
            return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
        content = Path(f).read_bytes()
        expected = blobs["lean/"+f]
        if blob(content) != expected:
            require(blob(content.replace(b"\r\n",b"\n")) == expected, "Upstream mismatch: "+f)
            changed += 1
    print(f"OpenAI math @ {OAI_REV}. Verified {len(oai)} Lean sources and LICENSE, {changed} required CRLF normalization.")

def verify_packages(check_git):
    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    require(Path("lean-toolchain").read_text(encoding="utf-8").strip()=="leanprover/lean4:v4.34.1",
            "Unexpected toolchain file")
    require(any(p["name"]=="mathlib" and p["rev"]==MATHLIB_REV for p in manifest["packages"]),
            "Unexpected mathlib pin")
    if check_git:
        version = subprocess.check_output(["lean","--version"]).decode().strip()
        print(version)
        require(LEAN_REV in version, "Wrong Lean revision")
        print(subprocess.check_output(["lake","--version"]).decode().strip())
        for p in manifest["packages"]:
            folder = PKG / p["name"]
            rev = git(folder,"rev-parse","HEAD")
            require(rev == p["rev"], "Package revision mismatch for " + p["name"])
            require(not git(folder, "diff", "--name-only", "HEAD", "--"),
                    "Modified tracked files in " + p["name"])
            print(p["name"], rev, "(tracked files clean)")

def verify_manifest():
    sums = Path("SHA256SUMS")
    seen = set()
    for line in sums.read_text(encoding="utf-8").splitlines():
        key, name = line.split("  ",1)
        path = Path(name)
        require(not path.is_absolute() and path.resolve().is_relative_to(BASE)
                and name == path.as_posix(), "Unexpected path in the manifest: " + name)
        require(name not in seen, "Duplicate file in the manifest: " + name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == key, "SHA256 mismatch: "+name)
        seen.add(name)
    expected = {source(n).as_posix() for n in tree(["Brocard"])[0]}
    expected.update(["Audit.lean", "tools/Replay.lean", "tools/certificate.py",
                     "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                     "README.md", "PROOF.md", "LICENSE", "NOTICE", "build.py",
                     "verify.py", "compare_outputs.py", "check_sources.py"])
    require(expected <= seen, "Missing manifest entries: " + str(expected-seen))
    print(f"Verified SHA256 for all {len(seen)} files in the manifest.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="Local Git checkout of openai/math")
    parser.add_argument("--packages", action="store_true", help="Also check Lean and all Lake package revisions")
    parser.add_argument("--manifest", action="store_true",help="Check the original distribution's SHA256SUMS")
    args = parser.parse_args()
    if args.upstream:
        args.upstream = args.upstream.resolve()
    os.chdir(BASE)
    names = check_source_list()
    verify_packages(args.packages)
    if args.upstream:
        compare_oai(args.upstream,names)
    if args.manifest:
        verify_manifest()
    print("Source checks passed.")
