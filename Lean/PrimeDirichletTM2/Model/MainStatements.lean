import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PrimeDirichletTM2.Model.TimeAndWorkSpace
import PrimeDirichletTM2.Model.InputOutputDiscipline
import PrimeDirichletTM2.Model.MultiplicationInterface
import PrimeDirichletTM2.Model.Encodings
import PrimeDirichletTM2.Model.TargetFunctions
import PrimeDirichletTM2.Model.Oracles

/-!
# The Final Statements Proved in `PrimeDirichletTM2`

Every numbered theorem, corollary, and remark of `/data/projects/Prime-Dirichlet/Paper/main.tex`,
stated directly on Mathlib's `Turing.FinTM2` model (`TM2ComputableInTimeSpace` + `TM2IODiscipline`)
using Mathlib vocabulary only:

- **`Theorem1_LinearSpace`** & **`Theorem1_OfSubNLogNMul`** (Theorem 1, `thm:grh-ap`): deterministic
  least-prime computation `p(N, k)` under Oracle 1 (strict `O(M)` working space under
  `LinearSpaceMulTM2 κ` for `0 ≤ κ < 1/2`, and `O(M (log M)^(1 - κ))` working space instantiated
  unconditionally with `platypii`'s `FinTM2` multiplier).
- **`Theorem2_BTNLeastPrime`** (Theorem 2, `thm:btn-ap`): deterministic `p(N, k)` in bit time
  `2^(O(M / √(log M)))` and working space `poly(M)` under Oracle 2.
- **`Theorem3_AffineCounting`** (Theorem 3, `thm:affine`): deterministic computation of BOTH
  `π_{a, b}(N)` and `Π_{a, b}^{(1, ..., 1)}(N)` in sharp bit time `2^(O_r(M / √(log M)))` and
  working space `poly(M)`.
- **`Corollary4_PiAP`** (Corollary 4, `cor:pi-ap`): `π(N; q, k)` for `N ≥ 2, q ≥ 1, 1 ≤ k ≤ q` in
  sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`.
- **`Corollary5_TwinTuples`** (Corollary 5, `cor:twin`): fixed affine `r`-tuple count `π_{a, b}(N)`
  and dyadic least-tuple search on `[N, 2N]` in sharp bit time `2^(O(M / √(log M)))` and `poly(M)`
  space.
- **`Corollary6_Goldbach`** (Corollary 6, `cor:goldbach`): prefix count `G(N; N₀)`, full count
  `G(N)`, and lexicographically least Goldbach pair `(p, q)` in sharp bit time `2^(O(M / √(log M)))`
  and `poly(M)` space.
- **`Remark1_MultSummatory`** (Remark 1, `rem:mult-summatory`): Mertens sum (`ℤ`), squarefree count,
  divisor sum, and Euler totient sum in bit time `2^(O(M / √(log M)))` and space `poly(M)`.
-/

open Turing Computability

namespace PrimeDirichletTM2.Model

/-- **Theorem 1 (`thm:grh-ap`, strict linear-space form)**: given Oracle 1 (with its classical
analytic bridge) and a linear-space `FinTM2` multiplier `LinearSpaceMulTM2 κ` (`0 ≤ κ < 1/2`),
there exists a `FinTM2` with `TM2IODiscipline` computing `p(N, k)` for every `x : APInput`
in worst-case bit time `O(N M^6 / (log M)^κ)` and **strict linear working space `O(M)`**. -/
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

/-- **Theorem 1 (`thm:grh-ap`, unconditional-multiplier `platypii` form)**: given Oracle 1 and a
time-only `SubNLogNMul` multiplier (discharged unconditionally by `platypii`'s `FinTM2` multiplier
at `κ = 4223103985 / 2^46`), there exists a `FinTM2` with `TM2IODiscipline` computing `p(N, k)`
in bit time `O(N M^6 / (log M)^κ)` and working space `O(M (log M)^(1 - κ))`. -/
def Theorem1_OfSubNLogNMul : Prop :=
  RiemannZetaZerosOnLine → DirichletLZerosOnLine → GRHAnalyticBridge →
  SubNLogNMul →
  ∃ κ : ℝ, 0 < κ ∧
    ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
      TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : APInput,
          (M.time (encodeAPInput x).length : ℝ) ≤
            C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
          (M.space (encodeAPInput x).length : ℝ) ≤
            C_s * (x.M : ℝ) * (Real.log (x.M : ℝ)) ^ (1 - κ)

/-- **Theorem 2 (`thm:btn-ap`)**: using Oracle 2 (`BTNOracleTM2`), Xylouris's unconditional Linnik
bound (`UnconditionalLinnik5`), and Trefethen–Weideman quadrature (`TrefethenWeidemanInterface`),
there exists a `FinTM2` with `TM2IODiscipline` computing `p(N, k)` for every `x : APInput` in bit
time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
def Theorem2_BTNLeastPrime : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
    TM2IODiscipline M.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : APInput,
        (M.time (encodeAPInput x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M.space (encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s

/-- **Theorem 3 (`thm:affine`)**: for fixed `r ≥ 1`, using Oracle 2, Xylouris's unconditional
Linnik bound (for the FFT prime of Lemma 3), and Trefethen–Weideman, there exist deterministic
`FinTM2` machines with `TM2IODiscipline` computing:
1. `π_{a, b}(N)` in sharp bit time `2^(O_r(M / √(log M)))` and working space `poly(M)`, and
2. `Π_{a, b}^{(1, ..., 1)}(N)` in sharp bit time `2^(O_r(M / √(log M)))` and working space `poly(M)`. -/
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

/-- **Corollary 4 (`cor:pi-ap`)**: using Oracle 2, Xylouris's Linnik bound, and Trefethen–Weideman,
there exists a `FinTM2` with `TM2IODiscipline` computing `π(N; q, k)` for every `x : PiAPInput`
(`N ≥ 2, q ≥ 1, 1 ≤ k ≤ q`) in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
def Corollary4_PiAP : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  ∃ M : TM2ComputableInTimeSpace encodePiAPInput natBitEnc piAPOfInput,
    TM2IODiscipline M.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : PiAPInput,
        (M.time (encodePiAPInput x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M.space (encodePiAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s

/-- **Corollary 5 (`cor:twin`)**: for fixed `r ≥ 1`, `a : Fin r → ℕ` (`a_i ≥ 1`), and `b : Fin r → ℤ`,
there exist deterministic `FinTM2` machines with `TM2IODiscipline` computing:
1. the exact count `π_{a, b}(N)` for `N ≥ 2`, and
2. the least `n ∈ [N, 2N]` with all `a_i n + b_i` prime (`Option ℕ`),
both in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
def Corollary5_TwinTuples (r : ℕ) (_hr : 1 ≤ r) (a : Fin r → ℕ) (_ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ) : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  (∃ M₁ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => piAffineFixed a b x.N),
    TM2IODiscipline M₁.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : NatGe2,
        (M₁.time (encodeNatGe2 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₁.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₂ : TM2ComputableInTimeSpace encodeNatGe2 optionNatBitEnc
      (fun x => leastAffineTupleInDyadic a b x.N),
    TM2IODiscipline M₂.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : NatGe2,
        (M₂.time (encodeNatGe2 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₂.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s)

/-- **Corollary 6 (`cor:goldbach`)**: using Oracle 2, Xylouris's Linnik bound, and
Trefethen–Weideman, there exist deterministic `FinTM2` machines with `TM2IODiscipline` computing:
1. the prefix Goldbach count `G(N; N₀)` on `GoldbachPrefixInput`,
2. the full Goldbach count `G(N)` on `EvenGe4`, and
3. the lexicographically least prime pair `(p, q)` with `p ≤ q`, `p + q = N` (`Option (ℕ × ℕ)`),
all in sharp bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
def Corollary6_Goldbach : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  (∃ M₁ : TM2ComputableInTimeSpace encodeGoldbachPrefixInput natBitEnc
      (fun x => goldbachPrefix x.N x.N₀),
    TM2IODiscipline M₁.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : GoldbachPrefixInput,
        (M₁.time (encodeGoldbachPrefixInput x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₁.space (encodeGoldbachPrefixInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₂ : TM2ComputableInTimeSpace encodeEvenGe4 natBitEnc (fun x => goldbachCount x.N),
    TM2IODiscipline M₂.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : EvenGe4,
        (M₂.time (encodeEvenGe4 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₂.space (encodeEvenGe4 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₃ : TM2ComputableInTimeSpace encodeEvenGe4 optionNatPairEnc
      (fun x => leastGoldbachPair x.N),
    TM2IODiscipline M₃.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : EvenGe4,
        (M₃.time (encodeEvenGe4 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₃.space (encodeEvenGe4 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s)

/-- **Remark 1 (`rem:mult-summatory`)**: using Oracle 2, Xylouris's Linnik bound, and
Trefethen–Weideman, there exist deterministic `FinTM2` machines with `TM2IODiscipline` computing
the Mertens sum `∑_{n ≤ N} μ(n)`, squarefree count, divisor sum, and Euler totient sum for
`N ≥ 2`, each in bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
def Remark1_MultSummatory : Prop :=
  BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
  (∃ M₁ : TM2ComputableInTimeSpace encodeNatGe2 intBitEnc (fun x => mertensSum x.N),
    TM2IODiscipline M₁.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : NatGe2,
        (M₁.time (encodeNatGe2 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₁.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₂ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => squarefreeCount x.N),
    TM2IODiscipline M₂.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : NatGe2,
        (M₂.time (encodeNatGe2 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₂.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₃ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => divisorSum x.N),
    TM2IODiscipline M₃.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : NatGe2,
        (M₃.time (encodeNatGe2 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₃.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
  (∃ M₄ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => totientSum x.N),
    TM2IODiscipline M₄.tm ∧
    ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
      ∀ x : NatGe2,
        (M₄.time (encodeNatGe2 x).length : ℝ) ≤
          (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (M₄.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s)

end PrimeDirichletTM2.Model
