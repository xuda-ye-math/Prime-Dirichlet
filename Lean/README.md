# `Lean`: Formal Verification of `Prime-Dirichlet` on Mathlib's `Turing.FinTM2`

This folder contains the standalone Lean 4 library `PrimeDirichletTM2`. Under the explicit external interfaces documented in Section 2, it proves all numbered theorems, corollaries, and multiplicative summatory bounds of [`../Paper/main.tex`](../Paper/main.tex) for concrete machines in Mathlib's finite multi-stack Turing machine model `Turing.FinTM2`, with no `sorry`, no `admit`, no `native_decide`, and no axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.

- The package is self-contained under [`Lean/`](./) on Lean `v4.34.1` (Mathlib `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`).
- The sub-$n \log n$ integer multiplier used in the unconditional-multiplier instantiation of Theorem 1 is imported from [`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean) (materialized locally under [`external/integer-mult-bounds-lean`](external/integer-mult-bounds-lean)); see [External dependencies](#5-external-dependencies-and-reference-repositories).
- The library has **145,485 lines** of Lean across **199 files**; Section 3 gives the breakdown by module.
- The log of the full verified build and executable kernel axiom gate is [`logs/FullBuild.log`](logs/FullBuild.log); Section 4 summarizes it.

---

## 1. What is proved

The target specifications are eight propositions in [`PrimeDirichletTM2/Model/MainStatements.lean`](PrimeDirichletTM2/Model/MainStatements.lean), and their proofs (together with multiplier instantiations and the uniform-constant Paper Oracle 2 bridge) are eighteen exported theorems in [`PrimeDirichletTM2/MainTheorems.lean`](PrimeDirichletTM2/MainTheorems.lean).

| Theorem in `MainTheorems.lean` | Statement in `Model/MainStatements.lean` | Paper |
| :--- | :--- | :--- |
| `main_theorem1_linearSpace` | `Model.Theorem1_LinearSpace κ` ($0 \le \kappa < 1/2$) | Theorem 1 (`thm:grh-ap`, strict $O(M)$ space) |
| `main_theorem1_linearSpace_of_nearSquareRoot` | Instantiated from verbatim `NearSquareRoot.UniformWorstCaseSpec` | Theorem 1 (`thm:grh-ap`, strict $O(M)$ space) |
| `main_theorem1_ofSubNLogNMul` | `Model.Theorem1_OfSubNLogNMul` | Theorem 1 (`thm:grh-ap`, time-only multiplier) |
| `main_theorem1_platypii_unconditional` | Discharges `SubNLogNMul` via `platypii` | Theorem 1 (`thm:grh-ap`, unconditional multiplier) |
| `main_theorem2_btnLeastPrime` | `Model.Theorem2_BTNLeastPrime` | Theorem 2 (`thm:btn-ap`, Algorithm 3 with $T_0 = \max(2, k)$) |
| `main_theorem3_affineCounting` | `Model.Theorem3_AffineCounting r hr` ($r \ge 1$) | Theorem 3 (`thm:affine`, both $\pi_{a, b}(N)$ and $\Pi_{a, b}^{(1, \dots, 1)}(N)$) |
| `main_corollary4_piAP` | `Model.Corollary4_PiAP` | Corollary 4 (`cor:pi-ap`, $\pi(N; q, k)$ for all $N \ge 2, q \ge 1, 1 \le k \le q$) |
| `main_corollary5_twinTuples` | `Model.Corollary5_TwinTuples r hr a ha b` | Corollary 5 (`cor:twin`, fixed $r$-tuple count and $[N, 2 N]$ search) |
| `main_corollary6_goldbach` | `Model.Corollary6_Goldbach` | Corollary 6 (`cor:goldbach`, prefix $G(N; N_0)$, full $G(N)$, least pair) |
| `main_remark1_multSummatory` | `Model.Remark1_MultSummatory` | Section 2 multiplicative summatory functions ($M, Q, D, \Phi$) |
| `btnOracleTM2_of_uniformPaperBTNOracle2`, `main_*_of_uniformPaperOracle` | Bridge from literal uniform-constant `UniformPaperBTNOracle2` to all six BTN results | Oracle 2 (`ora:btn`), Theorems 2–3, Corollaries 4–6, Section 2 sums |

In words, for Theorems 1 and 2 let $N \ge 2$ have binary bit-length $M := \lfloor \log_2 N \rfloor + 1$:

- **Theorem 1.** Under Oracle 1 (Dirichlet GRH with its explicit analytic bridge `GRHAnalyticBridge`) and a linear-space deterministic multiplier with saving exponent $0 \le \kappa < 1/2$, there exists a `FinTM2` with strict input and output discipline implementing Algorithms 1 and 2 that, given coprime $1 \le k < N$, computes Dirichlet's least prime $p(N, k)$ with worst-case cost

$$\text{time } O_\kappa\left(\frac{N M^6}{(\log M)^\kappa}\right) \text{ bit operations}, \qquad \text{space } O(M) \text{ bits.}$$

  Instantiating with `platypii`'s imported time-only `FinTM2` multiplier removes the multiplication hypothesis (still under Oracle 1 and `GRHAnalyticBridge`) for a positive $\kappa > 0$ (witnessed by $\kappa = 4223103985 / 2^{46}$) at working space $O(M (\log M)^{1 - \kappa})$ bits.
- **Theorem 2.** Under Oracle 2 (linear-precision bipartite Boolean tensor contraction), Xylouris's unconditional Linnik bound $p(N, k) \le C_0 N^5$, and the Trefethen–Weideman quadrature estimates—without Dirichlet GRH—there exists a `FinTM2` with strict input and output discipline implementing Algorithm 3 (starting at $T_0 = \max(2, k)$) that computes $p(N, k)$ with worst-case cost

$$\text{time } 2^{O(M / \sqrt{\log M})} = N^{o(1)} \text{ bit operations}, \qquad \text{space } \mathrm{poly}(M) \text{ bits.}$$

- **Theorem 3.** For every fixed arity $r \ge 1$, under the same three hypotheses there exist `FinTM2` machines with strict input and output discipline that, for every $N \ge 1$, $a \in \mathbb{Z}_{> 0}^r$, $b \in \mathbb{Z}^r$, and affine height parameter $M \ge 3$ (Definition 5) obeying $\max_i (a_i N + |b_i|) \le 2^M$, compute both the affine prime-pattern count $\pi_{a, b}(N)$ and the exact rational weighted correlation $\Pi_{a, b}^{(1, \dots, 1)}(N)$, each with worst-case cost

$$\text{time } 2^{O_r(M / \sqrt{\log M})} = 2^{o(M)} \text{ bit operations}, \qquad \text{space } \mathrm{poly}(M) \text{ bits.}$$

- **Corollaries 4, 5, and 6.** Under the same hypotheses, `FinTM2` machines with strict input and output discipline compute: (i) $\pi(N; q, k)$ for all $N \ge 2, q \ge 1, 1 \le k \le q$ (including $N < k$ and $\gcd(q, k) > 1$) at width $M := \max(3, \lfloor \log_2 \max(N, q) \rfloor + 1)$; (ii) for every fixed $r \ge 1$, $a \in \mathbb{Z}_{> 0}^r$, and $b \in \mathbb{Z}^r$, fixed affine $r$-tuple counts $\pi_{a, b}(N)$ and, for $N \ge 2$ at $M := \max(3, \lfloor \log_2 N \rfloor + 1)$, the least witness in $[N, 2 N]$ when one exists (returning `none` otherwise); and (iii) for even $N \ge 4$ at $M := \lfloor \log_2 N \rfloor + 1 \ge 3$, Goldbach prefix counts $G(N; N_0)$ for $2 \le N_0 \le \lfloor N / 2 \rfloor$, full counts $G(N)$, and the lexicographically least prime pair $(p, q)$ when $G(N) > 0$ (returning `none` otherwise)—each in bit time $2^{O(M / \sqrt{\log M})}$ and working space $\mathrm{poly}(M)$ bits.
- **Four multiplicative summatory functions.** Although the finalized manuscript states these in an unnumbered Section 2 paragraph without full proofs for space reasons, the Lean library proves all four on `FinTM2` with strict input and output discipline for $N \ge 2$ ($M := \max(3, \lfloor \log_2 N \rfloor + 1)$) in bit time $2^{O(M / \sqrt{\log M})}$ and working space $\mathrm{poly}(M)$ bits: the Mertens sum $\sum_{d \le N} \mu(d)$, squarefree count $\sum_{d^2 m \le N} \mu(d)$, divisor sum $\sum_{d m \le N} 1$, and totient sum $\sum_{d \le N} \varphi(d)$ (the last two requiring only Oracle 2 and Xylouris's bound, with no quadrature).

Representative top-level statements from [`PrimeDirichletTM2/Model/MainStatements.lean`](PrimeDirichletTM2/Model/MainStatements.lean):

```lean
def Theorem1_LinearSpace (κ : ℝ) : Prop :=
  RiemannZetaZerosOnLine → DirichletLZerosOnLine → GRHAnalyticBridge →
  LinearSpaceMulTM2 κ →
  ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
    TM2IODiscipline M.tm ∧
    ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : APInput,
        (M.time (encodeAPInput x).length : ℝ) ≤
          C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
        (M.space (encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ)

def Theorem2_BTNLeastPrime : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
    TM2IODiscipline M.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : APInput,
        (M.time (encodeAPInput x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M.space (encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s

def Theorem3_AffineCounting (r : ℕ) (_hr : 1 ≤ r) : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  (∃ M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine,
    TM2IODiscipline M₁.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : AffineSpec r,
        (M₁.time (encodeAffineSpec x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₂ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) ratEnc
      (fun x : AffineSpec r => PiAffine_rat x (fun _ => 1)),
    TM2IODiscipline M₂.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : AffineSpec r,
        (M₂.time (encodeAffineSpec x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₂.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s)
```

---

## 2. The machine model and explicit assumptions

The module [`PrimeDirichletTM2/Model`](PrimeDirichletTM2/Model.lean) imports Mathlib only. A reader who trusts Lean and Mathlib needs to inspect its eight files to audit all eight base theorem statements in `Model/MainStatements.lean` (plus [`UniformPaperBTNOracle2`](PrimeDirichletTM2/MainTheorems.lean) and [`NearSquareRoot.UniformWorstCaseSpec`](PrimeDirichletTM2/IntegerMultiplication/NearSquareRootSpec.lean) for the uniform-oracle and OpenAI-multiplier exported variants).

**`Turing.FinTM2`** (Mathlib, `Mathlib/Computability/TuringMachine/Computable.lean`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`):

- a finite set `K` of stacks, with designated input stack `k₀` and output stack `k₁`;
- a finite set `Λ` of labels, a finite set `σ` of internal states, and a program `m : Λ → TM2.Stmt`;
- one step executes one statement; the machine starts with the input on `k₀` and all other stacks empty, and halts with the output on `k₁` and all other stacks empty.

**Time and working space.** [`Model/TimeAndWorkSpace.lean`](PrimeDirichletTM2/Model/TimeAndWorkSpace.lean) defines `TM2OutputsInTimeSpace` and `TM2ComputableInTimeSpace`: `time` bounds the step count on every input of a given encoded length, and `space` bounds, at every intermediate configuration of the run, the total number of symbols across all stacks other than `k₀` and `k₁`.

**Input and output discipline.** [`Model/InputOutputDiscipline.lean`](PrimeDirichletTM2/Model/InputOutputDiscipline.lean) defines `TM2IODiscipline`: `k₀ ≠ k₁`, no statement pushes onto `k₀`, and no statement pops or peeks `k₁`, ruling out uncounted scratch storage on the input or output stack.

**Exact-width encodings.** [`Model/Encodings.lean`](PrimeDirichletTM2/Model/Encodings.lean) pads multi-parameter inputs (`APInput`, `PiAPInput`, `GoldbachPrefixInput`, `AffineSpec r`) to exact widths determined by $M$ so encoded input length uniquely identifies $M$ without collisions, alongside canonical LSB-first `natBitEnc`, signed `intBitEnc`, reduced `ratEnc`, and optional outputs.

### Correspondence with Definition 1 of the paper

A `FinTM2` with `TM2IODiscipline` translates directly to the paper's deterministic multitape Turing machine (read-only input tape, read-write work tapes, write-only output tape): each stack becomes a tape with its head at the top, each `FinTM2` step performs $O(1)$ stack operations, visited work-tape cells are bounded by $O(\text{working space})$, and `TM2IODiscipline` ensures the input tape is read-only and the output tape is write-only.

### Transparent external assumptions

Every non-elementary analytic or complexity-theoretic hypothesis for the eight base propositions is declared explicitly in [`Model/Oracles.lean`](PrimeDirichletTM2/Model/Oracles.lean) and [`Model/MultiplicationInterface.lean`](PrimeDirichletTM2/Model/MultiplicationInterface.lean) (none is asserted as a global `axiom`):

| Hypothesis | File | Role & Scope |
| :--- | :--- | :--- |
| `RiemannZetaZerosOnLine`, `DirichletLZerosOnLine` | `Model/Oracles.lean` | Oracle 1 (Dirichlet GRH), matching the exact critical-strip predicates of `grh-lean` (`grh-compact`); classically equivalent to the paper's primitive-character formulation via standard imprimitive-character Euler factors. |
| `GRHAnalyticBridge` | `Model/Oracles.lean` | Packages the explicit Bach–Sorenson / LLS least-prime bounds and Miller–Bach witness bound (`DirichletGRHConsequences`) from the two GRH zero predicates. |
| `LinearSpaceMulTM2 κ`, `SubNLogNMul` | `Model/MultiplicationInterface.lean` | Deterministic integer multiplication on `FinTM2` ($0 \le \kappa < 1/2$ in $O(L)$ space, or time-only sub-$n \log n$ discharged unconditionally by `platypii`). |
| `BTNOracleTM2` & `MainTheorems.UniformPaperBTNOracle2` | `Model/Oracles.lean`, `MainTheorems.lean` | Oracle 2: linear-precision ($1 \le P \le C s$) bipartite Boolean tensor contraction ($\lvert E \rvert \le C s$, $\Delta \le \lceil s^{9/10} \rceil$) with genuine `FinTM2` graph and local-tensor evaluators. `BTNOracleTM2` allows per-family constants; `MainTheorems.btnOracleTM2_of_uniformPaperBTNOracle2` proves `UniformPaperBTNOracle2 → BTNOracleTM2`, and the six `main_*_of_uniformPaperOracle` theorems in `MainTheorems.lean` derive all six BTN results from it. |
| `UnconditionalLinnik5` | `Model/Oracles.lean` | Xylouris's unconditional Linnik bound $p(N, k) \le C_0 N^5$ (used for the unconditional FFT prime of Lemma 3 and the search horizon of Theorem 2). |
| `TrefethenWeidemanInterface` | `Model/Oracles.lean` | Exponentially convergent periodic and real-line trapezoidal quadrature error bounds (Trefethen–Weideman 2014, Theorems 3.2 and 5.1; the real-line shifted-mesh majorant form follows directly from Theorem 5.1 by applying the Cauchy disk mean-value inequality on narrower strips, translating by the shift, and taking the strip limit) used in Lemma 6. |

---

## 3. Module structure

The diagram below is a conceptual architecture overview of the 15 modules:

```mermaid
flowchart TD
    model["Model"]
    nt["NumberTheory"]
    sm["StackMachine"]
    sub["TapeSubroutines"]
    aks["PrimalityTesting"]
    extmul["IntegerMultiplication"]
    btnmath["BTNMath"]
    grh["GRHSearch"]
    arith["ArithSubroutines"]
    quadmath["QuadratureMath"]
    btneng["BTNEngine"]
    subexp["SubexpLeastPrime"]
    mult["MultSummatory"]
    affine["AffineCounting"]
    main["MainTheorems"]

    model --> nt
    model --> sm
    model --> btnmath
    model --> extmul
    sm --> extmul
    nt --> btnmath
    btnmath --> quadmath
    sm --> sub
    sub --> aks
    sub --> arith
    nt --> arith
    arith --> grh
    nt --> grh
    extmul --> grh
    arith --> btneng
    quadmath --> btneng
    btnmath --> btneng
    aks --> btneng
    btneng --> subexp
    aks --> subexp
    nt --> subexp
    btneng --> affine
    subexp --> affine
    aks --> affine
    nt --> affine
    btneng --> mult
    quadmath --> mult
    grh --> main
    subexp --> main
    affine --> main
    mult --> main
    extmul --> main
```

The underlying file-level import graph across all 199 files (592 project import edges) is strictly acyclic and verified by `lake build`. A few shared low-level helper files are reused across sibling directories without introducing any cycle (`SubexpLeastPrime.Alg3CoreTM2` imports `AffineCounting.EncodingAdaptersTM2`; `MultSummatory.{SharedBezoutStage,DivisorTotientTM2}` imports `SubexpLeastPrime.SigmaBoxSpec` and `AffineCounting.{SubexpBoundsTM2,Cor4PiAPTM2}`; `AffineCounting.{CoupledStages,CoupledStageBuildersTM2,CoupledEvalMachine}` imports `MultSummatory.{SharedBezoutStage,DivisorTotientTM2}` and `SubexpLeastPrime.RatEncodeTM2`).

### File overview

Each module is a directory `PrimeDirichletTM2/<Module>/` with an aggregator `PrimeDirichletTM2/<Module>.lean`, except `MainTheorems.lean`, `AxiomAudit.lean`, and package root `PrimeDirichletTM2.lean`. Every `lake build PrimeDirichletTM2.<Module>` builds that module and its dependencies.

[`PrimeDirichletTM2/AxiomAudit.lean`](PrimeDirichletTM2/AxiomAudit.lean) runs during `lake build PrimeDirichletTM2` after all proof modules: it type-checks the 18 named theorem exports of `MainTheorems.lean`, runs an executable `Lean.collectAxioms` allowlist gate that fails the build if any audited theorem depends on an axiom outside `{propext, Classical.choice, Quot.sound}`, and prints `#print axioms` for each export.

| Module | Content | Paper | Files | Lines |
| :--- | :--- | :--- | ---: | ---: |
| [`Model`](PrimeDirichletTM2/Model.lean) | Encodings, time and working space, I/O discipline, multiplication interface, BTN model, explicit oracles, main statements | Definitions 1–2, 5; Oracles 1–2; Theorems 1–3; Corollaries 4–6 | 9 | 995 |
| [`NumberTheory`](PrimeDirichletTM2/NumberTheory.lean) | Bézout witness uniqueness, Ramanujan $\mu(d)$, $L_M \le 2^{2 M}$, exact rational rounding, GRH arithmetic & Chebyshev $\pi(x)$, CRT prime-power skipping | Lemmas 2, 8, 11; Section 4.1 | 4 | 2,534 |
| [`StackMachine`](PrimeDirichletTM2/StackMachine.lean) | Structured stack programs, subroutine calls, two-stack tape, machine embedding, composition, loops, streaming output, strict I/O lifting | Definition 1 | 12 | 6,950 |
| [`TapeSubroutines`](PrimeDirichletTM2/TapeSubroutines.lean) | `FinTM2` binary arithmetic primitives | Section 3 | 2 | 5,813 |
| [`PrimalityTesting`](PrimeDirichletTM2/PrimalityTesting.lean) | AKS primality test correctness, `FinTM2` machine, unconditional `tmAksIsPrimeUncond` | Sections 6–7 | 4 | 11,297 |
| [`IntegerMultiplication`](PrimeDirichletTM2/IntegerMultiplication.lean) | `platypii` sub-$n \log n$ bridge, verbatim `OAI.Computability.NearSquareRoot` spec, 2-way multi-tape TM to `FinTM2` simulation discharging `LinearSpaceMulTM2 κ` | Section 3, Theorem 1 | 5 | 1,691 |
| [`BTNMath`](PrimeDirichletTM2/BTNMath.lean) | Circuit IR, basic gadgets, Xylouris FFT prime, two-stage FFT multiplication, $O(M)$-edge exact powering, modular powering, CRT block-grouped matrix chain | Lemmas 1, 3, 4, 5, 7 | 14 | 11,577 |
| [`QuadratureMath`](PrimeDirichletTM2/QuadratureMath.lean) | Rotated Laplace–Cauchy quadrature (phase, $\log m$, $(\log y)^{-1}$), $F_{30}$ prime-power filter, full coordinatewise Möbius inversion, Corollaries 4–6 & Section 2 algebraic identities | Definitions 3–4; Lemmas 6, 9, 13; Sections 2, 6, 7 | 8 | 4,021 |
| [`ArithSubroutines`](PrimeDirichletTM2/ArithSubroutines.lean) | Barrett reduction & modular exponentiation, Algorithm 2 horizon & linear-scan sieve, Euclid GCD & modular inverse, integer roots, perfect-power test, $L_M$, signed arithmetic & `roundHalfUp`, first-$K$ primes & signed CRT reconstruction, certified fixed-point $\pi, \log 2, \log(3/2), \log m, \exp, \sin, \cos$, and $\operatorname{Log}(3/2 + e^{i \varphi})$ | Sections 4–7 | 35 | 26,527 |
| [`GRHSearch`](PrimeDirichletTM2/GRHSearch.lean) | Algorithm 2 linear-space Miller–Bach certification, Algorithm 1 sequential scan, all four Theorem 1 proofs | Algorithms 1–2, Theorem 1 | 5 | 3,542 |
| [`BTNEngine`](PrimeDirichletTM2/BTNEngine.lean) | Universal `CircuitDesc` to `BTNOracleTM2` adapter, constructive FFT prime machine, `CircuitDesc`-specialized CRT matrix-chain driver, certified `QuadratureMachine` ($5/8$ rounding & flat index decoders) | Lemmas 3, 6, 7 | 19 | 14,609 |
| [`SubexpLeastPrime`](PrimeDirichletTM2/SubexpLeastPrime.lean) | Shared gadget builders, concrete $S_1^{(j)}$ and dyadic-box $\Sigma$ circuits, exact $\Pi_j$ evaluator (`PiJEvalMachine`), Algorithm 3 outer loop ($T_0 = \max(2, k)$), Theorem 2 proof | Lemma 10, Algorithm 3, Theorem 2 | 26 | 17,846 |
| [`MultSummatory`](PrimeDirichletTM2/MultSummatory.lean) | Unweighted BTN machines for $D(N)$ and $\Phi(N)$, phase-only quadrature machines for $M(N)$ and $Q(N)$, complete `Remark1_MultSummatory` proof | Section 2 multiplicative summatory functions | 14 | 7,956 |
| [`AffineCounting`](PrimeDirichletTM2/AffineCounting.lean) | Exact $O(M)$-edge powering builder, coupled $r$-form and Goldbach BTN circuits, deterministic $S_0$ peeling, sharp $\lvert W_i \rvert \le 1$ telescoping evaluators, full $M^r$ Möbius inversion, Theorem 3 & Corollaries 4–6 proofs | Lemma 12, Theorem 3, Corollaries 4–6 | 39 | 29,784 |
| [`MainTheorems`](PrimeDirichletTM2/MainTheorems.lean) | Unified entry point for all 8 `Model.MainStatements` results, multiplier instantiations, and `UniformPaperBTNOracle2` bridge + corollaries | Theorems 1–3, Corollaries 4–6, Section 2 sums | 1 | 202 |
| `AxiomAudit.lean` and `PrimeDirichletTM2.lean` | Executable kernel axiom gate (`Lean.collectAxioms`), type `#check`s, `#print axioms`, and package root | | 2 | 141 |
| **Total** | | | **199** | **145,485** |

### Reading order

1. `Model`
2. `NumberTheory`, `StackMachine`, and `IntegerMultiplication`
3. `TapeSubroutines`, then `PrimalityTesting` and `ArithSubroutines`
4. `GRHSearch` (Theorem 1 complete)
5. `BTNMath` and `QuadratureMath`
6. `BTNEngine` (universal BTN contraction, CRT matrix-chain driver, and `QuadratureMachine`)
7. `SubexpLeastPrime` (Theorem 2 complete), `MultSummatory` (all four Section 2 sums complete), and `AffineCounting` (Theorem 3 and Corollaries 4–6 complete)
8. `MainTheorems` and `AxiomAudit`

### Where the Lean proof departs from or specializes the paper

The Lean library proves every top-level statement in Section 1, while several internal subroutines use verified specializations or equivalent constructions that preserve all stated complexity bounds:

| Component | Paper | Lean | File |
| :--- | :--- | :--- | :--- |
| Theorem 1 public time bound | Writes both $O(N M^5 M_{\mathbb{Z}}(M) / \log M)$ and $O_\kappa(N M^6 / (\log M)^\kappa)$ | Exports the specialized $O_\kappa(N M^6 / (\log M)^\kappa)$ bound in `Model.Theorem1_LinearSpace`; the intermediate `mulSpecTimeMax` estimate lives inside `LeastPrimeScanMachine.lean` | `Model/MainStatements.lean`, `GRHSearch/LeastPrimeScanMachine.lean` |
| FFT prime & inverse (Lemma 3) | Trial division and extended Euclidean algorithm | Unconditional AKS (`tmAksIsPrimeUncond`) and Fermat powering in $\mathrm{poly}(M)$ time | `BTNEngine/FFTPrimeMachine.lean` |
| Modular powering builder (Lemma 5(b)) | Uniform constructor for general $j \ge 1$ | Mathematical gadget `powerModGadget_spec` holds for all $j \ge 1$; executable builder `rawPowerMod` unrolls 6 squaring levels covering all $j < 64$ (sufficient for every $j \mid 30$ in Theorem 2) | `BTNMath/ModPowerGadget.lean`, `SubexpLeastPrime/GadgetBuildersModPowTM2.lean` |
| Matrix-chain driver (Lemma 7) | Arbitrary uniformly locally evaluable bipartite BTN | `matrixChain_driver_tm2` is specialized to the library's `CircuitDesc` gate language with padded size $s \ge 1024$ (covering every circuit family in Theorems 2–3, Corollaries 4–6, and Section 2 sums) | `BTNEngine/MatrixChainDriver.lean` |
| Exact $\Pi_j$ evaluation (Lemma 10) | Quadrature precision $20 M'$ and one division for $j = 1$ | Uses certified precision $10 M'$ (yielding scaled error $\le 1/8$) and BTN contraction for $j = 1, N \ge 2$ (with direct root/subtraction for $N = 1$), achieving the same exact value and asymptotic bound | `SubexpLeastPrime/SigmaBoxBridge.lean`, `SubexpLeastPrime/PiJEvalMachine.lean` |
| First-$K$ primes & small-root peeling | Chebyshev prime bound and Bernstein root extraction | Quadratic prime-size envelope $2 (L + 7)^2$ (still $O(\log s)$ bits) and certified binary-search integer roots `tmIntRoot` + `tmAksIsPrimeUncond` | `ArithSubroutines/FirstKPrimes.lean`, `AffineCounting/SmallRootCoreTM2.lean` |

---

## 4. Building and verifying

Requirements: Lean `v4.34.1` (pinned in [`lean-toolchain`](lean-toolchain)), Mathlib `v4.34.1`, and about 30 GB of disk for dependencies. `lakefile.toml` sets `moreLeanArgs = ["-M", "16384"]`.

On a fresh checkout, enter `Lean/` (where all commands below run) and first materialize the pinned `platypii/integer-mult-bounds-lean` dependency under `external/` (which is excluded from Git tracking):

```bash
cd Lean
git clone https://github.com/platypii/integer-mult-bounds-lean.git external/integer-mult-bounds-lean
git -C external/integer-mult-bounds-lean checkout 94b7e77e6710fe394b1a603a8f940f2f08928f45
```

Build the entire library and execute the kernel axiom gate (with a 48 GB memory cap):

```bash
systemd-run --user --scope -p MemoryMax=48G -- lake build PrimeDirichletTM2
```

Build a single module and its dependencies:

```bash
systemd-run --user --scope -p MemoryMax=12G -- lake build PrimeDirichletTM2.SubexpLeastPrime
```

Re-run the executable axiom allowlist gate directly against cached `.olean` artifacts:

```bash
systemd-run --user --scope -p MemoryMax=24G -- lake env lean -M 16384 PrimeDirichletTM2/AxiomAudit.lean
```

The log [`logs/FullBuild.log`](logs/FullBuild.log) records the full build run from an empty `.lake/build` folder (keeping the cached Mathlib and `platypii` dependencies in `.lake/packages` and `external/`), with a timestamp on every line, toolchain and dependency pins, peak RSS monitoring, the executable `AxiomAudit` check, SHA-256 checksums of all 199 source files, and a final `RESULT:` line.

Summary of the recorded clean build in [`logs/FullBuild.log`](logs/FullBuild.log):

| Item | Value |
| :--- | :--- |
| Date | 2026-12-10, 12:01:34 to 12:07:33 |
| Host | 32 cores, 60 GB RAM |
| Toolchain | `leanprover/lean4:v4.34.1` (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) |
| Build command | `systemd-run --user --scope -p MemoryMax=48G -- lake --no-ansi build PrimeDirichletTM2` |
| Initial `.lake/build` | Absent (all 199 files of `PrimeDirichletTM2` compiled from scratch) |
| Result | `RESULT: BUILD SUCCESS (PrimeDirichletTM2)`, `EXIT 0`, 14,489 jobs |
| Duration | `359 s` (5 min 59 s) |
| Peak memory | `46,667 MiB` under the limit of `49,152 MiB` |
| Library files compiled | `199 / 199` `.lean` files (`145,485` lines, `0` missing `.olean`s) |
| Source hygiene (separate static scan of the 199 files) | `0` `sorry`, `0` `admit`, `0` `sorryAx`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `partial def` |
| Executable axiom gate | `AxiomAudit PASSED: all 18 exported theorems depend strictly on [propext, Classical.choice, Quot.sound]` |

---

## 5. External dependencies and reference repositories

### Direct Lake dependency: `platypii/integer-mult-bounds-lean`

The unconditional sub-$n \log n$ integer multiplier for `main_theorem1_platypii_unconditional` is materialized under [`external/integer-mult-bounds-lean`](external/integer-mult-bounds-lean) and required in [`lakefile.toml`](lakefile.toml):

> Kenny Daniel (GitHub user `platypii`), *Integer multiplication in Lean*, <https://github.com/platypii/integer-mult-bounds-lean>, commit `94b7e77e6710fe394b1a603a8f940f2f08928f45` (MIT License).

It enters solely through [`PrimeDirichletTM2/IntegerMultiplication/SubNLogNMultiplication.lean`](PrimeDirichletTM2/IntegerMultiplication/SubNLogNMultiplication.lean), which re-exports `IntegerMultBounds.MathlibTM2.statement` as `subNLogNMul_bridge` discharging `Model.SubNLogNMul` ($\kappa = 4223103985 / 2^{46}$, time-only bound on `Turing.FinTM2`).

```bibtex
@misc{platypii2026lean,
  author       = {Daniel, Kenny},
  title        = {Integer multiplication in {Lean}},
  howpublished = {GitHub repository},
  month        = nov,
  year         = {2026},
  note         = {GitHub user platypii, commit 94b7e77e6710fe394b1a603a8f940f2f08928f45},
  url          = {https://github.com/platypii/integer-mult-bounds-lean}
}
```

### Linear-space multiplication bridge: `OAI.Computability.NearSquareRoot`

[`PrimeDirichletTM2/IntegerMultiplication/NearSquareRootSpec.lean`](PrimeDirichletTM2/IntegerMultiplication/NearSquareRootSpec.lean) ports the verbatim specification (`UniformMultiplicationSpec` / `UniformWorstCaseSpec`) of OpenAI's `OAI.Computability.NearSquareRoot` (Lean `v4.34.1`). [`TwoWayTMToFinTM2.lean`](PrimeDirichletTM2/IntegerMultiplication/TwoWayTMToFinTM2.lean) and [`NearSquareRootBridge.lean`](PrimeDirichletTM2/IntegerMultiplication/NearSquareRootBridge.lean) prove a complete time- and space-preserving 2-way multi-tape TM to `Turing.FinTM2` simulation discharging `Model.LinearSpaceMulTM2 κ` for every fixed $0 \le \kappa < 1/2$ directly from `UniformWorstCaseSpec` (used in `main_theorem1_linearSpace_of_nearSquareRoot`). The upstream 3,225-file proof additionally depends on external patched packages (`PrimeNumberTheoremAnd`, `StrongPNT`, `AbsorptionCutoff`) and is therefore kept cleanly decoupled through this exact specification boundary.

### Reference checkouts under `external/`

| Directory | Toolchain / Commit | Status & Scope Boundary |
| :--- | :--- | :--- |
| `external/integer-mult-bounds-lean` | `v4.34.1` (`94b7e77e`) | Direct Lake dependency discharging `Model.SubNLogNMul` in `main_theorem1_platypii_unconditional`. |
| `external/openai-math-extract` | `v4.34.1` (`231fff3d`) | Standalone reference build (`logs/OAI_IntMul_Build.log`, `logs/OAI_SubexpSAT_Build.log`); older time-only multiplication and `#k-SAT` exponent do not discharge linear-space multiplication or linear-precision `BTNOracleTM2`. |
| `external/grh-lean` | `v4.35.0` (`72fead10`) | Standalone reference build & axiom audit (`logs/GRH_Compact_Build.log`, standard 3 axioms only); toolchain `v4.35.0` prevents direct `.olean` import, and its exact predicates match `Model.RiemannZetaZerosOnLine` and `Model.DirichletLZerosOnLine`. |
| `external/linniks-constant-3.99` | `v4.35.0-rc3` (`0400629d`) | Standalone reference checkout; upstream excludes the full all-moduli Linnik bound, so `Model.UnconditionalLinnik5` isolates Xylouris's $p(N, k) \le C_0 N^5$ explicitly. |
