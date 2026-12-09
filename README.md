# Computing Dirichlet's Primes: From Dirichlet's GRH to $N^{o(1)}$

## Project Status

- **Manuscript (`Paper/`):** **Complete.** The 29-page LaTeX manuscript (`Paper/main.tex`, `Paper/refs.bib`, `Paper/main.pdf`, and Figures 1–4) is finalized.
- **Pseudo Proofs (`Pseudo-Proofs/`):** **Complete.** The 6-module self-contained [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) blueprint and bibliography (`Pseudo-Proofs/references.md`) are aligned with the final manuscript and pass strict automated validation.
- **C++20 Benchmark (`Codes/`):** **Complete.** All 4,096 empirical runs across $N = 2^8, 2^{16}, \dots, 2^{1024}$ and the 3-panel scaling plots are recorded and reproduced.
- **Lean 4 Formalization:** **In Progress.** The repository is actively advancing the Lean 4 formalization of the main theorems on top of a machine-level multitape Turing machine (`FinTM2`) foundation (`Lean/` is currently excluded from Git tracking while under active development).

---

## Overview

Given coprime integers $1 \le k < N$ with binary bit-length $M := \lfloor \log_2 N \rfloor + 1$, this project studies deterministic multitape Turing machine (MTM) algorithms for computing Dirichlet's least prime $p(N, k) \equiv k \pmod N$, together with extensions to exact affine prime-pattern counting. We isolate Dirichlet GRH (**Oracle 1**) and OpenAI's quantitative linear-precision Boolean tensor contraction theorem (**Oracle 2**) as explicit mathematical hypotheses and track which oracle each construction invokes.

### Main Results

- **Theorem 1 (Linear-Space Deterministic GRH Scan):** Under **Oracle 1** (Dirichlet GRH) and linear-space MTM integer multiplication $M_{\mathbb{Z}}(L) = O_\kappa(L (\log L)^{1 - \kappa})$ for any fixed $0 \le \kappa < 1/2$, Algorithms 1 and 2 compute $p(N, k)$ for coprime integers $1 \le k < N$ ($N \ge 2$) on a deterministic MTM with worst-case cost

  $$\text{time } O\left(\frac{N M^5}{\log M} M_{\mathbb{Z}}(M)\right) = O_\kappa\left(\frac{N M^6}{(\log M)^\kappa}\right) \text{ bit operations}, \qquad \text{space } O(M) \text{ bits.}$$

  In particular, its worst-case bit time is $N^{1 + o(1)}$.

- **Theorem 2 (Subexponential Least-Prime Search via BTN Contraction):** Under **Oracle 2** (linear-precision bipartite Boolean tensor contraction over $\mathbb{Z} / 2^P \mathbb{Z}$ with $1 \le P \le C s$) alone—without Dirichlet GRH—Algorithm 3 computes $p(N, k)$ for coprime integers $1 \le k < N$ ($N \ge 2$) on a deterministic MTM with worst-case cost

  $$\text{time } 2^{O(M / \sqrt{\log M})} = N^{o(1)} \text{ bit operations}, \qquad \text{space } \mathrm{poly}(M) \text{ bits.}$$

  The construction combines an unconditional FFT prime via Xylouris's Linnik constant $L < 5$, a linear-edge two-stage Cooley–Tukey FFT integer multiplication BTN, dyadic-boxed rotated Laplace–Cauchy quadrature, a Chinese Remainder Theorem (CRT) block-grouped $2 \times 2$ integer matrix chain over linear modulus precision $P_{\mathrm{lin}} = O(s)$, the monotone $8$-term prime-power filter $F_{30}(T; N, k)$, and unconditional CRT root counting to bound surviving prime-power skips.

- **Theorem 3 (Subexponential Exact Affine Prime-Pattern Counting):** Under **Oracle 2**, for any fixed arity $r \ge 1$, integer $N \ge 1$, positive slopes $a \in \mathbb{Z}_{> 0}^r$, shifts $b \in \mathbb{Z}^r$, and bit-length bound $M \ge 3$ satisfying $\max_{1 \le i \le r} (a_i N + |b_i|) \le 2^M$, an $O(M)$-edge exact powering gadget (independent of the exponent $1 \le j \le M$) and full coordinatewise Möbius inversion compute $\pi_{a, b}(N) := |\{1 \le n \le N : a_1 n + b_1, \dots, a_r n + b_r \text{ are all prime}\}|$ and $\Pi_{a, b}^{(1, \dots, 1)}(N)$ on a deterministic MTM with worst-case cost

  $$\text{time } 2^{O(M / \sqrt{\log M})} = 2^{o(M)} \text{ bit operations}, \qquad \text{space } \mathrm{poly}(M) \text{ bits,}$$

  where implied constants depend only on $r$. Specializations include:
  - **Corollary 4 (Uniform arithmetic progressions):** Exact $\pi(N; q, k)$ in bit time $2^{O(M / \sqrt{\log M})} = \max(N, q)^{o(1)}$ and space $\mathrm{poly}(M)$ for $M := \max(3, \lfloor \log_2 \max(N, q) \rfloor + 1)$, yielding a second independent $N^{o(1)}$ least-prime search by doubling and binary search.
  - **Corollary 5 (Twin primes and prime $r$-tuples):** Exact counts $\pi_{a, b}(N)$ (including twin primes $\pi_2(N)$ and Sophie Germain primes) and dyadic search in $[N, 2 N]$ in bit time $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ and space $\mathrm{poly}(M)$.
  - **Corollary 6 (Goldbach partitions):** Exact prefix counts $G(N; N_0)$, full count $G(N)$, and lexicographically minimal prime pair $(p, q)$ in bit time $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ and space $\mathrm{poly}(M)$.
  - **Remark 1 (Classical multiplicative summatory functions):** Strict sub-networks compute $\sum_{d \le N} \mu(d)$, $\sum_{d^2 m \le N} \mu(d)$, $\sum_{d m \le N} 1$, and $\sum_{d \le N} \varphi(d)$ in bit time $2^{O(M / \sqrt{\log M})}$ and space $\mathrm{poly}(M)$.

### Empirical Benchmark (`Codes/`)

The directory `Codes/` contains an instrumented 64-bit word-packed C++20 schoolbook implementation of Algorithms 1 and 2 (`dirichlet_grh_limb.cpp`, `mtm_limb_tape.hpp`) benchmarked across 128 dyadic moduli $N = 2^8, 2^{16}, \dots, 2^{1024}$ with 32 random odd residues per modulus (4,096 runs total, 713,279 earlier candidates verified composite or equal to $1$, maximum modeled visited work-array footprint 12,032 bits = 1.47 KiB at $N = 2^{1024}$).

## Repository Structure

```text
Prime-Dirichlet/
├── README.md                          # Project overview and status (this file)
├── Paper/                             # Complete LaTeX manuscript (29 pages)
│   ├── main.tex                       # Master LaTeX source
│   ├── main.pdf                       # Compiled PDF
│   ├── refs.bib                       # 49 verified references
│   ├── plainnat-clean.bst             # Bibliography style
│   └── figures/                       # TikZ sources and compiled PDFs (Figures 1–4)
├── Pseudo-Proofs/                     # Validated modular Pseudo Proofs (6 modules + refs)
│   ├── README.md                      # Module dependency DAG, file overview, reading order
│   ├── references.md                  # Bibliography with pinpoint theorem/section locators
│   ├── mtm_btn.md                     # MTM model, M_Z(L), open-port BTNs, Oracle 2, gadgets, Bézout
│   ├── grh_ap.md                      # Oracle 1, segmented-sieve Miller–Bach certification, Theorem 1
│   ├── fft_mul_gadget.md              # Xylouris FFT prime, O(M)-edge FFT mul & powering gadgets
│   ├── quadrature_engine.md           # Rotated Laplace–Cauchy quadrature, CRT matrix chain, rounding
│   ├── least_prime_ap.md              # F_30 filter, Pi_j evaluation, CRT prime-power skip, Theorem 2
│   └── affine_counting.md             # Coupled r-form sums, Möbius inversion, Theorem 3 & Corollaries 4–6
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

- **论文主体（`Paper/`）：** **已完成。** 29 页完整 LaTeX 论文（`Paper/main.tex`、`Paper/refs.bib`、`Paper/main.pdf` 及 Figures 1–4）已完成定稿与多轮交叉审阅。
- **结构化证明（`Pseudo-Proofs/`）：** **已完成。** 6 个证明模块与文献索引（`Pseudo-Proofs/references.md`）已与最终正文完全同步，并通过严格自动化校验（0 错误、0 警告）。
- **C++20 数值实验（`Codes/`）：** **已完成。** 覆盖 $N = 2^8, 2^{16}, \dots, 2^{1024}$ 共 4,096 组实测数据与三联标度图已完整复现。
- **Lean 4 形式化验证：** **持续推进中。** 论文主体已经完成，目前项目正在继续推进基于底层多带图灵机（`FinTM2`）框架的 Lean 4 形式化验证工作（开发中的 `Lean/` 目录当前暂通过 `.gitignore` 隔离）。

---

## 项目概述

给定互素整数 $1 \le k < N$（二进制位长 $M := \lfloor \log_2 N \rfloor + 1$），本项目系统研究确定性多带图灵机（MTM）上计算 Dirichlet 最小素数 $p(N, k) \equiv k \pmod N$ 的算法，并将底层线性边张量与积分引擎推广至精确仿射素数模式计数。论文将 Dirichlet GRH（**Oracle 1**）与 OpenAI 的线性精度定量布尔张量收缩定理（**Oracle 2**）显式封装为独立假设，严格区分各定理所依赖的外部前提。

### 核心结论

- **定理 1（Dirichlet GRH 下的线性空间顺序扫描）：** 在 **Oracle 1** 与线性空间整数乘法 $M_{\mathbb{Z}}(L) = O_\kappa(L (\log L)^{1 - \kappa})$（任意固定 $0 \le \kappa < 1/2$）下，Algorithms 1–2 在确定性 MTM 上计算互素整数 $1 \le k < N$（$N \ge 2$）的 $p(N, k)$，其最坏情况代价为

  $$\text{时间 } O\left(\frac{N M^5}{\log M} M_{\mathbb{Z}}(M)\right) = O_\kappa\left(\frac{N M^6}{(\log M)^\kappa}\right) \text{ 比特操作}, \qquad \text{空间 } O(M) \text{ 比特。}$$

  特别地，其最坏情况比特时间为 $N^{1 + o(1)}$。

- **定理 2（基于布尔张量收缩的 $N^{o(1)}$ 最小素数算法）：** 仅在 **Oracle 2**（模 $2^P$ 线性精度 $1 \le P \le C s$ 的二部布尔张量收缩）下、**不依赖 Dirichlet GRH**，Algorithm 3 在确定性 MTM 上计算 $p(N, k)$，其最坏情况代价为

  $$\text{时间 } 2^{O(M / \sqrt{\log M})} = N^{o(1)} \text{ 比特操作}, \qquad \text{空间 } \mathrm{poly}(M) \text{ 比特。}$$

  证明综合了基于 Xylouris Linnik 常数 $L < 5$ 的无条件 FFT 素数构造、线性边两阶段 Cooley–Tukey FFT 乘法网络、二进分箱旋转 Laplace–Cauchy 数值积分、线性精度 $P_{\mathrm{lin}} = O(s)$ 下的 CRT 分块 $2 \times 2$ 整数矩阵链、单调 8 项素数幂滤波器 $F_{30}(T; N, k)$，以及无条件 CRT 根计数素数幂跳过引理。

- **定理 3（$2^{O(M / \sqrt{\log M})}$ 精确仿射素数模式计数）：** 在 **Oracle 2** 下，对固定元数 $r \ge 1$、$N \ge 1$、正斜率 $a \in \mathbb{Z}_{> 0}^r$、整数平移 $b \in \mathbb{Z}^r$ 及满足 $\max_{1 \le i \le r} (a_i N + |b_i|) \le 2^M$ 的位长界 $M \ge 3$，利用与指数 $1 \le j \le M$ 无关的 $O(M)$ 边精确幂次构件和全坐标 Möbius 反演，确定性 MTM 可精确计算 $\pi_{a, b}(N)$ 与 $\Pi_{a, b}^{(1, \dots, 1)}(N)$，其最坏情况代价为

  $$\text{时间 } 2^{O(M / \sqrt{\log M})} = 2^{o(M)} \text{ 比特操作}, \qquad \text{空间 } \mathrm{poly}(M) \text{ 比特，}$$

  其中隐含常数仅依赖于 $r$。直接推论包括：
  - **推论 4（一致等差数列素数计数）：** 以 $2^{O(M / \sqrt{\log M})} = \max(N, q)^{o(1)}$ 时间和 $\mathrm{poly}(M)$ 空间精确计算 $\pi(N; q, k)$（$M := \max(3, \lfloor \log_2 \max(N, q) \rfloor + 1)$），并顺带给出独立于 $F_{30}$ 的第二种 $N^{o(1)}$ 最小素数搜索算法；
  - **推论 5（孪生素数与素数 $r$-元组）：** 以 $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ 时间和 $\mathrm{poly}(M)$ 空间精确计算 $\pi_{a, b}(N)$（含孪生素数 $\pi_2(N)$ 与 Sophie Germain 素数）并在 $[N, 2 N]$ 内定位最小素数元组；
  - **推论 6（哥德巴赫分拆）：** 以 $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ 时间和 $\mathrm{poly}(M)$ 空间精确计算前缀计数 $G(N; N_0)$、总分拆数 $G(N)$ 及字典序最小素数对 $(p, q)$；
  - **注记 1（经典乘性求和函数）：** 严格子网络可在 $2^{O(M / \sqrt{\log M})}$ 时间与 $\mathrm{poly}(M)$ 空间内计算 Mertens 和 $\sum_{d \le N} \mu(d)$、无平方因子计数 $\sum_{d^2 m \le N} \mu(d)$、除数和 $\sum_{d m \le N} 1$ 与欧拉函数和 $\sum_{d \le N} \varphi(d)$。

### 数值实验（`Codes/`）

`Codes/` 目录提供了 Algorithms 1–2 的 64 位字打包 C++20 基准实现（`dirichlet_grh_limb.cpp`、`mtm_limb_tape.hpp`），在 $N = 2^8, 2^{16}, \dots, 2^{1024}$ 共 128 个二进模数上各随机采样 32 个奇数缩系元（总计 4,096 次运行，713,279 个前置候选数全部经验证为合数或 $1$，$N = 2^{1024}$ 时建模工作数组访问峰值仅 12,032 比特即 1.47 KiB）。

## 仓库结构

详见上方 **Repository Structure** 目录树，或直接查阅：
- 论文 PDF：[`Paper/main.pdf`](Paper/main.pdf)
- Pseudo Proofs 入口与依赖图：[`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md)
- 数值实验绘图脚本与原始数据：[`Codes/plot_sweep_3panel.py`](Codes/plot_sweep_3panel.py)、[`Codes/sweep_alg1_2p8_to_2p1024.csv`](Codes/sweep_alg1_2p8_to_2p1024.csv)
