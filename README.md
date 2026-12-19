# The even double factorial Brocard equation in Lean 4

**Mingze Gao** · [v1.0.1](https://github.com/JonahGao786/even-double-factorial-brocard/releases/tag/v1.0.1) · [Zenodo](https://doi.org/10.5281/zenodo.25406526)

The only natural-number solutions of $(2n)!!+1=m^2$ are **$(2,3)$ and $(3,7)$**. The theorem in [Brocard.lean](Brocard.lean) uses Mathlib’s `Nat.doubleFactorial` and places no additional conditions on either variable.

```lean
theorem double_factorial_brocard (n m : ℕ) :
    (2 * n)‼ + 1 = m ^ 2 ↔
      (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 7)
```

[The proof guide](PROOF.md) derives the numerical bounds and links each argument to its Lean implementation. The proof covers three disjoint ranges.

| Range | Argument | Lean theorem |
| --- | --- | --- |
| `n < 4` | Evaluate all four cases and determine the natural square roots. | [Brocard.small](Brocard/Reduction.lean) |
| `4 ≤ n < 18000` | Ten primes and 36 consecutive certificate blocks exclude all 17,996 indices. | [Brocard.Sieve.finite](Brocard/Finite.lean) |
| `18000 ≤ n` | Apply the sextic cyclic cover inequality in both directions with `q = 13/4`. A linear combination of six log factorials yields a contradiction. | [Brocard.large](Brocard/Large.lean) |

[Global.lean](OAI/NumberTheory/Beal/Cyclic/Global.lean) defines the proposition `Global`. [Brocard.spectral_input](Brocard/Large.lean) proves the required instance with `global_of_spectral @Spectral.inequality localBridge`. [Sieve.lean](Brocard/Sieve.lean) proves the soundness of the finite test. Lean checks primality, divisibility, exclusions and block boundaries with `norm_num` and `decide +kernel`. Python generates certificates and manages builds and file checks.

## Verification records

[Audit.lean](Audit.lean) checks the theorem both in the notation above and with `Nat.doubleFactorial` written explicitly. It runs `#print axioms` on ten intermediate results and the main theorem.

```text
'double_factorial_brocard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- [Source audit](logs/sources.log) covers 818 local proof modules and nine pinned Lake packages. The tracked package files were clean. The 806 OAI modules matched the upstream Git objects byte for byte.
- [Quick build](logs/quick.log) records compilation and audit of the 12 project modules against precompiled Family 385 modules. [Certificate generation](logs/certificate.log) lists the primes and the number of indices left after each step.
- [Upstream build](logs/inputs.log) compiled all 806 OAI modules from source. [Project build](logs/project.log) used those outputs to compile the remaining 12 modules. Both processes exited with code 0.
- [Output comparison](logs/compare.log) found all 3,272 files identical across both builds. The [axiom audit](logs/audit.log) and [Lake check](logs/lake.log) passed.
- [Full import replay](logs/fresh.log) ran `leanchecker --fresh -v Brocard` on the rebuilt module and its imports. It exited with code 0 after 631.10 seconds.
- The [cached build](logs/cached-replay.log) and [source build](logs/replay.log) each passed a separate replay of the main theorem’s dependency closure in an empty environment. Both runs checked 118,976 declarations, including 92,728 theorems. All types and the final proof term matched. The two exports were identical across all 760,139,480 bytes.

The proof and audit use no `sorry`, `admit`, custom axioms or `native_decide`. Some upstream comments use the English words “admit” and “axiom”. The replay tool names prohibited constants to reject them.

[Replay.lean](tools/Replay.lean) follows references in types and proofs, collects the declarations required by inductive types, checks the axiom allowlist and rejects unsafe or partial definitions. It exports the closure without imports. A separate Lean process starts with `mkEmptyEnvironment`, runs `Lean.Kernel.Environment.replay` and compares the results. The official `leanchecker --fresh` uses the same kernel mechanism and also checks imported declarations outside the closure.

## Pinned dependencies

| Component | Version or revision |
| --- | --- |
| Lean | [4.34.1](lean-toolchain) · `5045d0056413266e57c625dcd7c365b10e377c52` |
| Lake | `5.0.0-src+5045d00`, bundled with Lean |
| [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) | `d8a83e95f2784780115951f4e26343f0de305676`, required subset included |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Other Lake packages | Eight commits in [lake-manifest.json](lake-manifest.json) |
| Tools | Git and Python 3.10 or later, standard library only. Recorded runs used Python 3.14.7. |

## Recheck an existing build

For an existing build with all 818 modules and the pinned packages installed, adapt these PowerShell paths to your machine.

```powershell
Set-Location -LiteralPath D:\Maths\Brocard
$env:Path = "D:\Maths\tools\lean-4.34.1-windows\bin;$env:Path"
python check_sources.py --manifest --packages
lake env lean -j1 -s65536 -DautoImplicit=false Audit.lean
python verify.py fresh
```

To replay an existing export, run `lean -j1 -s65536 --run tools/Replay.lean check` in the project root. For a fresh checkout, follow the next section first.

## Reproduce from source

Run the commands below in the repository root or the extracted `Brocard` directory. Use a short path on Windows. Install Git, Python 3 and elan, or add the pinned Lean toolchain’s `bin` directory to `PATH`. Ensure `python` invokes Python 3.

```sh
python check_sources.py --manifest
lean --version
lake --version
lake exe cache get
python check_sources.py --packages
python build.py --clean-build -j 2
python verify.py audit
python verify.py export check
python verify.py fresh
```

- `lake exe cache get` downloads the pinned dependencies and Mathlib cache. Skip it if you already have matching packages and build caches. The archive excludes the Lean toolchain, Mathlib cache and binary proof exports.
- [build.py](build.py) orders modules by imports and invokes `lean -j2 -s65536 -DautoImplicit=false` using the local build and pinned package directories. Use `-j 1` to reduce memory use. Resume with `python build.py -j 2`. On Windows, `--reserve-mib 6500` delays launching new processes when available commit space runs low.
- [verify.py](verify.py) compiles the audit with `audit`. The `export check` steps use separate processes and write about 760 MB to `.lake/build/brocard-proof.data`. The `fresh` step runs `leanchecker --fresh -v Brocard` on the full import environment and may require more time and memory.
- To split the build, run `python build.py --inputs --clean-build -j 3` followed by `python build.py -j 2`. Omit `--clean-build` in the second command to reuse the 806 newly compiled OAI modules.

## Optional checks

```sh
python tools/certificate.py
python build.py --list
python check_sources.py --upstream ../research/openai --packages
```

[certificate.py](tools/certificate.py) checks the certificate by default. Add `--write` to regenerate [Finite.lean](Brocard/Finite.lean). The upstream comparison requires a local clone of `openai/math`. Adjust the path as needed.

For a faster build, replace `../ErdosWoods` below with a directory containing the matching `OAI/` sources and `.lake/build/lib/lean/OAI/` objects. Prepare the pinned Mathlib packages first.

```sh
python verify.py --precompiled-oai ../ErdosWoods quick-build audit export check
python compare_outputs.py --precompiled-oai ../ErdosWoods
```

The quick build writes to `work/dev`. The comparison requires both builds and checks the SHA-256 digests of their outputs. Binaries may differ across platforms. [SHA256SUMS](SHA256SUMS) covers the distribution files.

## License and attribution

Copyright 2026 Mingze Gao for the original contributions. The proof, documentation and tools are distributed under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for OpenAI source attribution and other acknowledgments.
