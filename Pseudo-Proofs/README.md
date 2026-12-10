# Pseudo Proofs: Computing Dirichlet's Primes

Self-contained Pseudo Proofs (PP) formalization blueprint (relative to the explicitly declared oracles and imported analytic theorems in `references.md`) for *Computing Dirichlet's Primes: From Dirichlet's GRH to $N^{o(1)}$*, covering:

1. The linear-space deterministic MTM analysis of classical sequential Miller–Bach search under the [Dirichlet GRH Oracle](grh_ap.md#grh_ap::as::grh_oracle), proving worst-case bit time $O_\kappa(N M^6 / (\log M)^\kappa)$ (at most $N^{1 + o(1)}$) in working space $O(M)$ bits (while the paper's discussion of the classical $O(N^{1 - \delta})$ search barrier and C++ benchmark are expository commentary and numerical experiments rather than proof obligations);
2. The unconditional-on-GRH $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ least-prime algorithm in $\mathrm{poly}(M)$ working space under the [Linear-Precision BTN Contraction Oracle](mtm_btn.md#mtm_btn::as::btn_oracle) via linear-edge FFT multiplication, dyadic-boxed rotated Laplace–Cauchy quadrature, CRT block-grouped matrix chains over linear modulus $2^{P_{\mathrm{lin}}}$ ($P_{\mathrm{lin}} = O(s)$), the monotone $F_{30}$ prime-power filter, and CRT prime-power skipping;
3. The sharp $2^{O(M / \sqrt{\log M})} = 2^{o(M)}$ extension in $\mathrm{poly}(M)$ working space to exact affine prime-pattern counting $\pi_{a, b}(N)$ at height bound $\max_i (a_i N + |b_i|) \le 2^M$ via $O(M)$-edge exact powering and full coordinatewise Möbius inversion, including uniform $\pi(N; q, k)$ (with an independent doubling-and-binary-search least-prime algorithm), twin primes and prime $r$-tuples, Goldbach prefix counts with minimal-pair search, and four classical multiplicative summatory functions.

## Module Dependency Graph

Solid arrows denote YAML `imports`; dashed arrows denote bibliographic citations into `references.md`.

```mermaid
flowchart TD
    references["references.md"]
    mtm_btn["mtm_btn.md"]
    grh_ap["grh_ap.md"]
    fft_mul_gadget["fft_mul_gadget.md"]
    quadrature_engine["quadrature_engine.md"]
    least_prime_ap["least_prime_ap.md"]
    affine_counting["affine_counting.md"]

    mtm_btn --> grh_ap
    mtm_btn --> fft_mul_gadget
    mtm_btn --> quadrature_engine
    mtm_btn --> least_prime_ap
    fft_mul_gadget --> least_prime_ap
    quadrature_engine --> least_prime_ap
    mtm_btn --> affine_counting
    fft_mul_gadget --> affine_counting
    quadrature_engine --> affine_counting

    references -.-> mtm_btn
    references -.-> grh_ap
    references -.-> fft_mul_gadget
    references -.-> quadrature_engine
    references -.-> least_prime_ap
    references -.-> affine_counting
```

## File Overview

| File | Role | Key Tags |
| :--- | :--- | :--- |
| [references.md](references.md) | Literature and Lean 4 formalization bibliography with pinpoint locators | `ref::Xylouris_2018`, `ref::OpenAI_ETH_2026`, `ref::OpenAI_Tapes_2026`, `ref::GRH_Lean_2026`, `ref::Akshima_2026`, `ref::Ni_2026` |
| [mtm_btn.md](mtm_btn.md) | Deterministic MTM model, $M_{\mathbb{Z}}(L)$ interface, BTN model with open-port composition, Linear-Precision BTN Contraction Oracle, elementary gadgets, Bézout witness | `def::mtm`, `as::tape_mul`, `def::btn`, `as::btn_oracle`, `lem::basic_gadgets`, `lem::bezout_witness` |
| [grh_ap.md](grh_ap.md) | Dirichlet GRH Oracle, linear-space segmented-sieve Miller–Bach certification, $O_\kappa(N M^6 / (\log M)^\kappa)$ time and $O(M)$ space theorem | `as::grh_oracle`, `lem::miller_bach_cert`, `thm::grh_least_prime` |
| [fft_mul_gadget.md](fft_mul_gadget.md) | Unconditional Xylouris FFT prime, linear-edge $G_{\mathrm{mul}}(M)$, $O(M)$-edge exact powering & modular powering gadgets | `lem::fft_prime`, `prop::fft_mul`, `lem::power_gadget` |
| [quadrature_engine.md](quadrature_engine.md) | Dyadic-boxed rotated Laplace–Cauchy decomposition, linear-precision CRT block-grouped matrix chain, $L_M$-rounding | `def::quad_weight`, `lem::quad_decomp`, `lem::matrix_chain`, `lem::rounding` |
| [least_prime_ap.md](least_prime_ap.md) | $F_{30}$ filter monotonicity, $\Pi_j$ BTN evaluation, $O_A$ CRT prime-power skipping, $2^{O(M / \sqrt{\log M})}$ least-prime theorem | `def::F30_filter`, `lem::F30_monotone`, `lem::eval_Pi_j`, `lem::ap_skip`, `thm::btn_least_prime` |
| [affine_counting.md](affine_counting.md) | Coupled $r$-form correlation sums, full coordinatewise Möbius inversion, sharp $2^{O(M / \sqrt{\log M})}$ counting theorem, $\pi(N; q, k)$ + alternative search, twin/$r$-tuples, Goldbach, multiplicative summatory functions | `def::affine_counts`, `lem::coupled_eval`, `lem::mobius_inv`, `thm::affine_counting`, `cor::pi_ap`, `rem::alt_least_prime`, `cor::twin_tuples`, `cor::goldbach`, `rem::mult_summatory` |

## Reading Order

1. [references.md](references.md) — Bibliographic keys and formalization references.
2. [mtm_btn.md](mtm_btn.md) — Computational model, open-port BTNs, linear-precision contraction oracle, elementary gadgets, and Bézout identity.
3. [grh_ap.md](grh_ap.md) — Classical linear-space GRH analysis (independent branch from the BTN engine).
4. [fft_mul_gadget.md](fft_mul_gadget.md) — Unconditional FFT prime, linear-edge multiplication, $O(M)$-edge exact powering, and modular powering gadgets.
5. [quadrature_engine.md](quadrature_engine.md) — Rotated Laplace–Cauchy quadrature, CRT block-grouped matrix-chain contraction over linear modulus $2^{P_{\mathrm{lin}}}$, and rational rounding.
6. [least_prime_ap.md](least_prime_ap.md) — Subexponential $2^{O(M / \sqrt{\log M})}$ least-prime search via $F_{30}$ and CRT skipping.
7. [affine_counting.md](affine_counting.md) — Subexponential $2^{O(M / \sqrt{\log M})}$ exact affine prime-pattern counting and corollaries.
