# Lean 4 证明 · 偶双阶乘 Brocard 方程

**全部自然数解恰为 `(n,m) = (2,3)` 和 `(3,7)`。** 主定理在 [Brocard.lean](Brocard.lean)，位于根命名空间。它使用 Mathlib 的 `Nat.doubleFactorial`，对两个自然数均无附加假设。

```lean
theorem double_factorial_brocard (n m : ℕ) :
    (2 * n)‼ + 1 = m ^ 2 ↔
      (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 7)
```

[证明说明](PROOF.md) 给出了数学推导、常数与代码的对应关系。三个范围首尾相接，覆盖所有自然数。

| 范围 | 证明 | Lean 入口 |
| --- | --- | --- |
| `n < 4` | 逐一处理 0、1、2、3，并求出对应的自然数平方根 | [Brocard.small](Brocard/Reduction.lean) |
| `4 ≤ n < 18000` | 10 个素数，36 个首尾相连的证书块，排除全部 17,996 个下标 | [Brocard.Sieve.finite](Brocard/Finite.lean) |
| `18000 ≤ n` | 对连续互素因子双向使用六次循环覆盖谱高不等式，取 `q = 13/4`，再用六个阶乘的对数线性组合给出矛盾 | [Brocard.large](Brocard/Large.lean) |

[上游 Global.lean](OAI/NumberTheory/Beal/Cyclic/Global.lean) 中的 `Global` 是命题的定义。[Brocard.spectral_input](Brocard/Large.lean) 用 `global_of_spectral @Spectral.inequality localBridge` 证明所需实例，最终定理没有谱不等式前提。[Sieve.lean](Brocard/Sieve.lean) 证明了有限检查的可靠性。Lean 用 `norm_num` 和 `decide +kernel` 核验素性、整除关系、每一步的排除和块末余数。Python 仅用于搜索、生成证书、组织构建及检查文件。

## 已完成的验证

[Audit.lean](Audit.lean) 同时以题面记号和显式 `Nat.doubleFactorial` 类型应用主定理，并对主定理和 10 条中间定理执行 `#print axioms`。主定理的结果为

```text
'double_factorial_brocard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- [源码与版本核对](logs/sources.log) 覆盖所有 818 个本地证明模块及 9 个 Lake 依赖的版本，并核对每个依赖的已跟踪文件未改动。806 个 OAI 模块与上游 Git 对象逐字节相同。
- [复用本地 Family 385 的编译和审计](logs/quick.log) 记录了 12 个本题模块的编译命令和输出。[证书复现](logs/certificate.log) 记录了素数选择和各轮剩余下标数。
- [OAI 源码编译](logs/inputs.log) 首先重编译 806 个模块，没有复用已有的 OAI 编译文件。[本题源码编译](logs/project.log) 随后复用这批新文件，重编译余下 12 个模块。两部分均以状态码 0 结束。
- [两组编译文件比对](logs/compare.log) 核对了 818 个模块的 3,272 个文件，全部相同。[公理审计](logs/audit.log) 及 [Lake 环境复核](logs/lake.log) 均通过。
- [官方全导入重放](logs/fresh.log) 运行 `leanchecker --fresh -v Brocard`，在 631.10 秒后以退出码 0 结束。输入为本地源码重编译得到的 `Brocard.olean` 及其完整导入环境。
- 主定理依赖的空环境重放做了两次，分别使用[复用缓存的结果](logs/cached-replay.log)和[从源码构建的结果](logs/replay.log)。每次均重放 118,976 条声明，含 92,728 条定理。所有声明的类型以及最终定理的证明项都与导出时一致。两份导出数据共用同一个 SHA-256，全部 760,139,480 字节逐一相同。

证明模块及审计文件没有 `sorry`、`admit`、自定义公理或 `native_decide`。上游两段英文注释中的 `admit` 和 `axiom` 是普通单词。重放程序中出现的禁用常量名仅供拒绝检查使用。

[重放程序](tools/Replay.lean) 从主定理递归收集类型和证明所引用的常量，包含归纳类型所需声明，检查公理白名单，拒绝不安全或部分定义，导出没有任何导入项的数据。另一个 Lean 进程从 `mkEmptyEnvironment` 开始，调用与 `leanchecker --fresh` 相同的 `Lean.Kernel.Environment.replay`，并逐项核对结果。官方 `leanchecker` 检查的范围还包含主定理没有引用的导入声明。两种方式均使用 Lean 内核。

## 固定依赖

| 项目 | 版本或提交 |
| --- | --- |
| Lean | [4.34.1](lean-toolchain) · `5045d0056413266e57c625dcd7c365b10e377c52` |
| Lake | `5.0.0-src+5045d00`，随上述 Lean 提供 |
| [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) | `d8a83e95f2784780115951f4e26343f0de305676`，所需子集已随包提供 |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| 其余 Lake 依赖 | [lake-manifest.json](lake-manifest.json) 中的 8 个固定提交 |
| 脚本 | Python 3.10 或以上，只用标准库。本机使用 Python 3.14.7 和 Git |

## 在本机直接复核

本机工作区已有匹配的 Lake 依赖和从源码构建的全部 818 个模块。在 PowerShell 中可直接执行

```powershell
Set-Location -LiteralPath D:\Maths\Brocard
$env:Path = "D:\Maths\tools\lean-4.34.1-windows\bin;$env:Path"
python check_sources.py --manifest --packages
lake env lean -j1 -s65536 -DautoImplicit=false Audit.lean
python verify.py fresh
```

若要用本机已有的导出数据再次重放，可在该目录运行 `lean -j1 -s65536 --run tools/Replay.lean check`。在解压后的新目录中应先按下节步骤生成编译结果及导出数据。

## 从源码复现

在解压出的 `Brocard` 目录中执行。Windows 建议使用较短的路径。安装 Git、Python 和 elan，或直接将上述 Lean 工具链的 `bin` 目录放入 `PATH`。下列命令中的 `python` 应指向 Python 3。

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

- 首次执行 `lake exe cache get` 需要网络和磁盘空间来获取清单中的依赖及 Mathlib 缓存。已有匹配的 `.lake/packages` 和编译缓存时可跳过。本机复现使用已安装的固定版本依赖。包内不含 Lean 工具链、Mathlib 缓存和本机的二进制证明导出文件。
- [build.py](build.py) 按导入关系直接调用 `lean -j2 -s65536 -DautoImplicit=false`。只使用本项目的 `.lake/build/lib/lean` 和固定依赖的编译目录。首次完整编译需要较长时间。内存紧张可改为 `-j 1`。中断后可执行 `python build.py -j 2` 复用已有成功标记。Windows 还可用 `--reserve-mib 6500` 在系统提交内存紧张时延后启动下一个进程。
- [verify.py](verify.py) 的 `audit` 步骤编译审计文件。`export check` 依次执行两个独立进程，临时文件 `.lake/build/brocard-proof.data` 在本机约 760 MB。`fresh` 步骤调用 `leanchecker --fresh -v Brocard`，覆盖整个导入环境，通常比仅重放主定理的依赖更耗时和内存。
- 可分别执行 `python build.py --inputs --clean-build -j 3` 和 `python build.py -j 2`，先从源码编译 806 个 OAI 模块，再编译本题的 12 个模块。第二条命令不加 `--clean-build` 才会复用第一阶段的结果。

## 可选复核

```sh
python tools/certificate.py
python build.py --list
python check_sources.py --upstream ../research/openai --packages
```

[certificate.py](tools/certificate.py) 默认只核对证书。若要重新生成 [Finite.lean](Brocard/Finite.lean)，可加 `--write`。最后一条命令需要本地 `openai/math` Git 仓库，路径可替换。普通构建无需此仓库。

若已有包含匹配 `OAI/` 源码及 `.lake/build/lib/lean/OAI/` 编译结果的目录，可用以下快速路径。在本机该目录是 `../ErdosWoods`。当前项目仍需准备前述 Mathlib 依赖。

```sh
python verify.py --precompiled-oai ../ErdosWoods quick-build audit export check
python compare_outputs.py --precompiled-oai ../ErdosWoods
```

快速构建将本题的编译结果写入 `work/dev`。第二条命令需要两种构建都完成，它核对两组本地编译结果的 SHA-256。其他平台的二进制文件可能不同。随包的 [SHA256SUMS](SHA256SUMS) 用于核对分发文件。上游来源及许可证见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
