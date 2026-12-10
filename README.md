# Computing Dirichlet's Primes: From Dirichlet's GRH to $N^{o(1)}$

## Overview

Given an integer $N \ge 2$ of binary bit-length $M$ and an integer $1 \le k < N$ coprime to $N$, this repository contains the paper, a self-contained modular [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) exposition (`Pseudo-Proofs/`), an instrumented C++20 benchmark (`Codes/`), and the accompanying Lean 4 formalization (`Lean/`) for computing Dirichlet's least prime $p(N, k) \equiv k \pmod N$ on a deterministic multitape Turing machine (MTM). Dirichlet's Generalized Riemann Hypothesis (**Oracle 1**) and OpenAI's quantitative linear-precision Boolean tensor contraction theorem (**Oracle 2**) are isolated as explicit mathematical hypotheses, and each construction tracks which oracle it invokes:

- **Theorem 1 (Linear-Space Deterministic GRH Scan):** Under **Oracle 1** (Dirichlet GRH) and linear-space deterministic integer multiplication, sequential Miller–Bach scanning with segmented sieving (Algorithms 1 and 2) computes $p(N, k)$ on a deterministic MTM in worst-case time at most $N^{1 + o(1)}$ bit operations and linear working space $O(M)$ bits.
- **Theorem 2 (Subexponential Least-Prime Search via BTN Contraction):** Under **Oracle 2** (linear-precision bipartite Boolean tensor contraction) alone—without Dirichlet GRH—Algorithm 3 computes $p(N, k)$ on a deterministic MTM in worst-case subexponential time $N^{o(1)}$ bit operations and working space $\mathrm{poly}(M)$ bits.

The subexponential construction combines an unconditional FFT prime via Xylouris's Linnik constant, a linear-edge two-stage Cooley–Tukey FFT integer multiplication network, dyadic-boxed rotated Laplace–Cauchy quadrature, a Chinese Remainder Theorem (CRT) block-grouped integer matrix chain over linear modulus precision, the monotone 8-term prime-power filter, and unconditional CRT root counting to bound surviving prime-power skips.

## Repository Structure

```text
Prime-Dirichlet/
├── README.md                      # Project overview (this file)
├── Paper/
│   ├── main.tex                   # Paper LaTeX source
│   ├── refs.bib                   # BibTeX bibliography
│   ├── plainnat-clean.bst         # Bibliography style
│   ├── main.pdf                   # Compiled PDF
│   └── figures/                   # PDFs for Figures 1–4 and TikZ sources for Figures 1, 3, and 4
├── Pseudo-Proofs/                 # Modular Pseudo Proofs exposition (6 modules + references)
│   ├── README.md                  # Module dependency DAG, file overview, and reading order
│   ├── references.md              # Literature references with pinpoint locations
│   ├── mtm_btn.md
│   ├── grh_ap.md
│   ├── fft_mul_gadget.md
│   ├── quadrature_engine.md
│   ├── least_prime_ap.md
│   └── affine_counting.md
├── Codes/                         # Instrumented C++20 benchmark for Algorithms 1 and 2
│   ├── dirichlet_grh_limb.cpp     # 64-bit word-packed Miller–Bach scan benchmark
│   ├── mtm_limb_tape.hpp          # Modeled visited-bit and operation-count tape wrapper
│   ├── run_full_sweep.py          # 16-way parallel sweep driver (4,096 runs)
│   ├── plot_sweep_3panel.py       # 3-panel scaling figure generator (Figure 2)
│   ├── sweep_alg1_2p8_to_2p1024.csv
│   ├── sweep_alg1_summary.csv
│   └── sweep_alg1_3panel.{pdf,png}
└── Lean/                          # Lean 4 library PrimeDirichletTM2 on Mathlib's Turing.FinTM2
    ├── README.md                  # Statements, machine model, module graph, build instructions
    ├── lean-toolchain             # leanprover/lean4:v4.34.1
    ├── lakefile.toml              # Lake project configuration (Mathlib and the multiplier)
    ├── PrimeDirichletTM2.lean     # Root file importing the 15 modules and AxiomAudit
    ├── PrimeDirichletTM2/         # 15 modules and AxiomAudit.lean
    └── logs/FullBuild.log         # Log of the full build
```

## Building the Paper

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Pseudo Proofs

The directory [`Pseudo-Proofs/`](Pseudo-Proofs/README.md) provides a self-contained modular proof written in the **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX format. It organizes the full argument into a strictly acyclic 6-module DAG with typed semantic anchors, explicit `<<` definition/assumption dependency lists for every statement, and cross-linked literature references. Start with [`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md) for the dependency graph and topological reading order.

## Empirical Benchmark

The directory `Codes/` contains an instrumented 64-bit word-packed C++20 schoolbook implementation of Algorithms 1 and 2 (`dirichlet_grh_limb.cpp`, `mtm_limb_tape.hpp`), benchmarked across 128 dyadic moduli from $2^8$ to $2^{1024}$ with 32 random odd residues per modulus (4,096 runs total, 713,279 earlier candidates verified composite or equal to $1$, maximum modeled visited work-array footprint 12,032 bits = 1.47 KiB at $N = 2^{1024}$), together with the raw sweep data and plotting script (`plot_sweep_3panel.py`) generating Figure 2.

## Verifying the Lean 4 Formalization

The standalone Lean 4 library [`Lean/`](Lean/README.md) (`PrimeDirichletTM2`, 145,485 lines across 199 files) is built under Lean `v4.34.1` with Mathlib `v4.34.1`. It constructs concrete machines in Mathlib's finite multi-stack Turing machine model `Turing.FinTM2` with a strict input and output discipline and proves Theorems 1–3, Corollaries 4–6, and all four multiplicative summatory bounds of Section 2 under their explicit interfaces. For Theorem 1, it imports the sub-$n \log n$ `FinTM2` integer multiplier of [`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean) and separately formalizes a time- and space-preserving simulation from the ported multi-tape specification of OpenAI's linear-space multiplier. Its [README](Lean/README.md) states the theorems, describes the machine model and explicit assumptions, and lists where internal subroutines specialize the paper.

The build ends with an executable kernel axiom check (`AxiomAudit.lean`) over all 18 exported declarations of `MainTheorems.lean`, allowing only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; a `sorry` or custom axiom fails the build. The log of a full clean build is [`Lean/logs/FullBuild.log`](Lean/logs/FullBuild.log). After cloning the pinned multiplier dependency as described in [`Lean/README.md`](Lean/README.md), rebuild from `Lean/` with:

```bash
lake build PrimeDirichletTM2
```

A full build needs about 30 GB of disk for its dependencies and takes about 6 minutes on a 32-core machine.

---

# 计算狄利克雷素数：从 Dirichlet GRH 到 $N^{o(1)}$

## 概述

给定二进制位长为 $M$ 的整数 $N \ge 2$ 及满足 $1 \le k < N$、$\gcd(N, k) = 1$ 的整数 $k$，本仓库包含相应的学术论文、基于 [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) 格式撰写的自包含模块化证明（`Pseudo-Proofs/`）、带插桩统计的 C++20 数值基准实现（`Codes/`）以及配套 Lean 4 形式化验证代码（`Lean/`），研究确定性多带图灵机（MTM）上计算 Dirichlet 最小素数 $p(N, k) \equiv k \pmod N$ 的算法。论文将 Dirichlet GRH（**Oracle 1**）与 OpenAI 的线性精度定量布尔张量收缩定理（**Oracle 2**）显式封装为独立假设，严格区分各定理所依赖的外部前提：

- **定理 1（Dirichlet GRH 下的线性空间顺序扫描）：** 在 **Oracle 1**（Dirichlet GRH）与线性空间确定性整数乘法下，结合分段筛的 Miller–Bach 顺序扫描算法（Algorithms 1–2）在确定性 MTM 上以不超过 $N^{1 + o(1)}$ 比特操作的最坏情况时间与线性工作空间 $O(M)$ 比特计算 $p(N, k)$。
- **定理 2（基于布尔张量收缩的 $N^{o(1)}$ 最小素数算法）：** 仅在 **Oracle 2**（线性精度二部布尔张量收缩）下、**不依赖 Dirichlet GRH**，Algorithm 3 在确定性 MTM 上以最坏情况亚指数时间 $N^{o(1)}$ 比特操作与 $\mathrm{poly}(M)$ 比特工作空间求出 $p(N, k)$。

亚指数算法综合了基于 Xylouris Linnik 常数的无条件 FFT 素数构造、线性边两阶段 Cooley–Tukey FFT 乘法网络、二进分箱旋转 Laplace–Cauchy 数值积分、线性精度下的 CRT 分块整数矩阵链、单调 8 项素数幂滤波器，以及无条件 CRT 根计数素数幂跳过引理。

## 仓库结构

```text
Prime-Dirichlet/
├── README.md                      # 项目总览（本文件）
├── Paper/
│   ├── main.tex                   # 论文 LaTeX 源码
│   ├── refs.bib                   # BibTeX 参考文献库
│   ├── plainnat-clean.bst         # 参考文献样式
│   ├── main.pdf                   # 编译后的 PDF 论文
│   └── figures/                   # Figures 1–4 的 PDF 与 Figures 1、3、4 的 TikZ 源码
├── Pseudo-Proofs/                 # Pseudo Proofs 模块化证明（6 个证明模块 + 文献表）
│   ├── README.md                  # 模块依赖 DAG、文件总览与拓扑阅读顺序
│   ├── references.md              # 带精确定位的文献索引
│   ├── mtm_btn.md
│   ├── grh_ap.md
│   ├── fft_mul_gadget.md
│   ├── quadrature_engine.md
│   ├── least_prime_ap.md
│   └── affine_counting.md
├── Codes/                         # Algorithms 1–2 的 C++20 数值基准实现
│   ├── dirichlet_grh_limb.cpp     # 64 位字打包 Miller–Bach 顺序扫描基准程序
│   ├── mtm_limb_tape.hpp          # 建模工作比特访问与操作计数封装
│   ├── run_full_sweep.py          # 16 路并行扫测驱动脚本（4,096 次运行）
│   ├── plot_sweep_3panel.py       # 三联标度图绘图脚本（Figure 2）
│   ├── sweep_alg1_2p8_to_2p1024.csv
│   ├── sweep_alg1_summary.csv
│   └── sweep_alg1_3panel.{pdf,png}
└── Lean/                          # Mathlib 的 Turing.FinTM2 上的 Lean 4 库 PrimeDirichletTM2
    ├── README.md                  # 定理陈述、机器模型、模块依赖图与编译说明
    ├── lean-toolchain             # leanprover/lean4:v4.34.1
    ├── lakefile.toml              # Lake 项目配置（Mathlib 与整数乘法库）
    ├── PrimeDirichletTM2.lean     # 导入 15 个模块与公理审计的根文件
    ├── PrimeDirichletTM2/         # 15 个模块与 AxiomAudit.lean
    └── logs/FullBuild.log         # 完整编译日志
```

## 编译论文

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Pseudo Proofs 结构化证明

[`Pseudo-Proofs/`](Pseudo-Proofs/README.md) 目录包含采用 **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX 规范撰写的完整自包含模块化证明。全证明组织为严格无环的 6 模块依赖有向无环图（DAG），提供语义锚点、显式 `<<` 定义/假设依赖链以及精确定位的文献引用。模块依赖图与拓扑阅读顺序见 [`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md)。

## 数值实验

`Codes/` 目录提供了 Algorithms 1–2 的 64 位字打包 C++20 基准实现（`dirichlet_grh_limb.cpp`、`mtm_limb_tape.hpp`），在 $2^8$ 到 $2^{1024}$ 共 128 个二进模数上各随机采样 32 个奇数缩系元（总计 4,096 次运行，713,279 个前置候选数全部经验证为合数或 $1$，在 $N = 2^{1024}$ 时建模工作数组访问峰值仅 12,032 比特即 1.47 KiB），并附带全部原始实测数据及生成 Figure 2 的绘图脚本（`plot_sweep_3panel.py`）。

## 验证 Lean 4 形式化证明

独立 Lean 4 库 [`Lean/`](Lean/README.md)（`PrimeDirichletTM2`，199 个文件、145,485 行）使用 Lean `v4.34.1` 与 Mathlib `v4.34.1` 构建。该库在 Mathlib 的有限多栈图灵机模型 `Turing.FinTM2` 上构造满足严格输入输出约束的具体机器，在显式声明的外部接口下形式化证明了 Theorems 1–3、Corollaries 4–6 以及 Section 2 全部四项乘性求和界。针对 Theorem 1，库中一方面直接引入 [`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean) 的 `FinTM2` 亚 $n \log n$ 整数乘法器，另一方面基于 OpenAI 线性空间乘法器的移植多带规格形式化了保持时间与空间的机器模拟。其 [README](Lean/README.md) 给出定理陈述、机器模型与显式假设说明，并列出内部子程序相较论文的特化之处。

编译的最后一步通过可执行内核公理检查（`AxiomAudit.lean`）审计 `MainTheorems.lean` 全部 18 个导出声明，仅允许 Lean 标准公理 `propext`、`Classical.choice` 与 `Quot.sound`；出现 `sorry` 或自定义公理则编译失败。完整从零编译日志见 [`Lean/logs/FullBuild.log`](Lean/logs/FullBuild.log)。按 [`Lean/README.md`](Lean/README.md) 拉取固定版本的乘法库依赖后，在 `Lean/` 目录下运行以下命令即可重新编译：

```bash
lake build PrimeDirichletTM2
```

完整编译需要约 30 GB 磁盘空间存放依赖，在 32 核机器上耗时约 6 分钟。
