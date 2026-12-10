# Computing Dirichlet's Primes: From Dirichlet's GRH to $N^{o(1)}$

## Project Status

- **Manuscript (`Paper/`):** **Complete.** The 31-page LaTeX manuscript (`Paper/main.tex`, `Paper/refs.bib`, `Paper/main.pdf`, and Figures 1–4) is finalized.
- **Pseudo Proofs (`Pseudo-Proofs/`):** **Complete.** The 6-module self-contained [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) blueprint and bibliography (`Pseudo-Proofs/references.md`) are aligned with the final manuscript and pass strict automated validation.
- **C++20 Benchmark (`Codes/`):** **Complete.** All 4,096 empirical runs across dyadic moduli from $2^8$ to $2^{1024}$ and the 3-panel scaling plots are recorded and reproduced.
- **Lean 4 Formalization (`Lean/`):** **Complete.** The standalone Lean 4 library `PrimeDirichletTM2` (199 files, 145,485 lines) formally verifies Theorems 1–3, Corollaries 4–6, and all four Section 2 multiplicative summatory bounds under their stated explicit interfaces on Mathlib's `Turing.FinTM2` model with zero `sorry` and an executable kernel axiom gate (`propext`, `Classical.choice`, `Quot.sound` only; clean build recorded in `Lean/logs/FullBuild.log`).

---

## Overview

Given an integer $N \ge 2$ of binary bit-length $M$ and an integer $1 \le k < N$ coprime to $N$, this project studies deterministic multitape Turing machine (MTM) algorithms for computing Dirichlet's least prime $p(N, k) \equiv k \pmod N$. We isolate Dirichlet's Generalized Riemann Hypothesis (**Oracle 1**) and OpenAI's quantitative linear-precision Boolean tensor contraction theorem (**Oracle 2**) as explicit mathematical hypotheses and track which oracle each construction invokes.

### Main Results

- **Theorem 1 (Linear-Space Deterministic GRH Scan):** Under **Oracle 1** (Dirichlet GRH) and linear-space deterministic integer multiplication, sequential Miller–Bach scanning with segmented sieving (Algorithms 1 and 2) computes $p(N, k)$ on a deterministic MTM in worst-case time at most $N^{1 + o(1)}$ bit operations and linear working space $O(M)$ bits.

- **Theorem 2 (Subexponential Least-Prime Search via BTN Contraction):** Under **Oracle 2** (linear-precision bipartite Boolean tensor contraction) alone—without Dirichlet GRH—Algorithm 3 computes $p(N, k)$ on a deterministic MTM in worst-case subexponential time $N^{o(1)}$ bit operations and working space $\mathrm{poly}(M)$ bits. The construction combines an unconditional FFT prime via Xylouris's Linnik constant, a linear-edge two-stage Cooley–Tukey FFT integer multiplication network, dyadic-boxed rotated Laplace–Cauchy quadrature, a Chinese Remainder Theorem (CRT) block-grouped integer matrix chain over linear modulus precision, the monotone 8-term prime-power filter, and unconditional CRT root counting to bound surviving prime-power skips.

### Empirical Benchmark (`Codes/`)

The directory `Codes/` contains an instrumented 64-bit word-packed C++20 schoolbook implementation of Algorithms 1 and 2 (`dirichlet_grh_limb.cpp`, `mtm_limb_tape.hpp`) benchmarked across 128 dyadic moduli from $2^8$ to $2^{1024}$ with 32 random odd residues per modulus (4,096 runs total, 713,279 earlier candidates verified composite or equal to $1$, maximum modeled visited work-array footprint 12,032 bits = 1.47 KiB at $N = 2^{1024}$).

## Repository Structure

```text
Prime-Dirichlet/
├── README.md                          # Project overview and status (this file)
├── Paper/                             # Complete LaTeX manuscript (31 pages)
│   ├── main.tex                       # Master LaTeX source
│   ├── main.pdf                       # Compiled PDF
│   ├── refs.bib                       # 49 verified references
│   ├── plainnat-clean.bst             # Bibliography style
│   └── figures/                       # Compiled PDFs (Figures 1–4) and TikZ sources (Figures 1, 3, and 4)
├── Lean/                              # Complete Lean 4 formalization (199 files, 145,485 lines)
│   ├── README.md                      # Lean library overview, statements, module table, build log summary
│   ├── lakefile.toml                  # Lake configuration (Lean v4.34.1, Mathlib v4.34.1)
│   ├── PrimeDirichletTM2.lean         # Package root importing all 15 modules and AxiomAudit
│   ├── PrimeDirichletTM2/             # Model, NumberTheory, StackMachine, TapeSubroutines, PrimalityTesting,
│   │                                  # IntegerMultiplication, BTNMath, QuadratureMath, ArithSubroutines, GRHSearch,
│   │                                  # BTNEngine, SubexpLeastPrime, MultSummatory, AffineCounting, MainTheorems, AxiomAudit
│   └── logs/FullBuild.log             # Clean from-scratch build and executable axiom-gate log
├── Pseudo-Proofs/                     # Validated modular Pseudo Proofs (6 modules + refs)
│   ├── README.md                      # Module dependency DAG, file overview, reading order
│   ├── references.md                  # Bibliography with pinpoint theorem/section locators
│   ├── mtm_btn.md                     # MTM model, M_Z(L), open-port BTNs, Oracle 2, gadgets, Bézout
│   ├── grh_ap.md                      # Oracle 1, segmented-sieve Miller–Bach certification, Theorem 1
│   ├── fft_mul_gadget.md              # Xylouris FFT prime, O(M)-edge FFT mul & powering gadgets
│   ├── quadrature_engine.md           # Rotated Laplace–Cauchy quadrature, CRT matrix chain, rounding
│   ├── least_prime_ap.md              # F_30 filter, Pi_j evaluation, CRT prime-power skip, Theorem 2
│   └── affine_counting.md             # Coupled r-form sums, Möbius inversion, exact counting extensions
└── Codes/                             # Instrumented C++20 benchmark for Algorithms 1–2
    ├── dirichlet_grh_limb.cpp         # 64-bit Montgomery / mulx-adcx-adox benchmark
    ├── mtm_limb_tape.hpp              # Modeled visited-bit and operation-count tape wrapper
    ├── run_full_sweep.py              # 16-way parallel sweep driver (4,096 runs)
    ├── plot_sweep_3panel.py           # 3-panel scaling figure generator (Figure 2)
    ├── sweep_alg1_2p8_to_2p1024.csv   # Raw data for all 4,096 runs
    ├── sweep_alg1_summary.csv         # Per-modulus summary statistics
    └── sweep_alg1_3panel.{pdf,png}    # Standalone 3-panel empirical scaling plot
```

---

# 计算狄利克雷素数：从 Dirichlet GRH 到 $N^{o(1)}$

## 项目状态

- **论文主体（`Paper/`）：** **已完成。** 31 页完整 LaTeX 论文（`Paper/main.tex`、`Paper/refs.bib`、`Paper/main.pdf` 及 Figures 1–4）已完成定稿与多轮交叉审阅。
- **结构化证明（`Pseudo-Proofs/`）：** **已完成。** 6 个证明模块与文献索引（`Pseudo-Proofs/references.md`）已与最终正文完全同步，并通过严格自动化校验（0 错误、0 警告）。
- **C++20 数值实验（`Codes/`）：** **已完成。** 覆盖 $2^8$ 到 $2^{1024}$ 共 4,096 组实测数据与三联标度图已完整复现。
- **Lean 4 形式化验证（`Lean/`）：** **已完成。** 独立 Lean 4 库 `PrimeDirichletTM2`（199 个文件、145,485 行）在 Mathlib 的 `Turing.FinTM2` 机器模型上、基于显式声明的前提接口形式化证明了 Theorems 1–3、Corollaries 4–6 以及 Section 2 全部四项乘性求和界，0 `sorry`、无自定义公理，并通过编译期可执行公理白名单门禁（完整从零构建日志见 `Lean/logs/FullBuild.log`）。

---

## 项目概述

给定二进制位长为 $M$ 的整数 $N \ge 2$ 及满足 $1 \le k < N$、$\gcd(N, k) = 1$ 的整数 $k$，本项目研究确定性多带图灵机（MTM）上计算 Dirichlet 最小素数 $p(N, k) \equiv k \pmod N$ 的算法。论文将 Dirichlet GRH（**Oracle 1**）与 OpenAI 的线性精度定量布尔张量收缩定理（**Oracle 2**）显式封装为独立假设，严格区分各定理所依赖的外部前提。

### 核心结论

- **定理 1（Dirichlet GRH 下的线性空间顺序扫描）：** 在 **Oracle 1**（Dirichlet GRH）与线性空间确定性整数乘法下，结合分段筛的 Miller–Bach 顺序扫描算法（Algorithms 1–2）在确定性 MTM 上以不超过 $N^{1 + o(1)}$ 比特操作的最坏情况时间与线性工作空间 $O(M)$ 比特计算 $p(N, k)$。

- **定理 2（基于布尔张量收缩的 $N^{o(1)}$ 最小素数算法）：** 仅在 **Oracle 2**（线性精度二部布尔张量收缩）下、**不依赖 Dirichlet GRH**，Algorithm 3 在确定性 MTM 上以最坏情况亚指数时间 $N^{o(1)}$ 比特操作与 $\mathrm{poly}(M)$ 比特工作空间求出 $p(N, k)$。证明综合了基于 Xylouris Linnik 常数的无条件 FFT 素数构造、线性边两阶段 Cooley–Tukey FFT 乘法网络、二进分箱旋转 Laplace–Cauchy 数值积分、线性精度下的 CRT 分块整数矩阵链、单调 8 项素数幂滤波器，以及无条件 CRT 根计数素数幂跳过引理。

### 数值实验（`Codes/`）

`Codes/` 目录提供了 Algorithms 1–2 的 64 位字打包 C++20 基准实现（`dirichlet_grh_limb.cpp`、`mtm_limb_tape.hpp`），在 $2^8$ 到 $2^{1024}$ 共 128 个二进模数上各随机采样 32 个奇数缩系元（总计 4,096 次运行，713,279 个前置候选数全部经验证为合数或 $1$，在 $N = 2^{1024}$ 时建模工作数组访问峰值仅 12,032 比特即 1.47 KiB）。

## 仓库结构

详见上方 **Repository Structure** 目录树，或直接查阅：
- 论文 PDF：[`Paper/main.pdf`](Paper/main.pdf)
- Lean 4 形式化说明与构建日志：[`Lean/README.md`](Lean/README.md)、[`Lean/logs/FullBuild.log`](Lean/logs/FullBuild.log)
- Pseudo Proofs 入口与依赖图：[`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md)
- 数值实验绘图脚本与原始数据：[`Codes/plot_sweep_3panel.py`](Codes/plot_sweep_3panel.py)、[`Codes/sweep_alg1_2p8_to_2p1024.csv`](Codes/sweep_alg1_2p8_to_2p1024.csv)
