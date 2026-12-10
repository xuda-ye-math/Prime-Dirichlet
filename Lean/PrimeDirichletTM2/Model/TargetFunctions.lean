import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.PrimesInAP
import PrimeDirichletTM2.Model.Encodings

/-!
# Target Number-Theoretic Functions

Pure-Mathlib definitions of every number-theoretic function computed in `Paper/main.tex`:

- `leastPrimeAP`: least prime `p(N, k) ≡ k (mod N)` (Theorems 1 and 2);
- `StrongProbablePrime` and `RepresentedInSubgroup`: strong probable prime test (Algorithm 2);
- `piAffine` and `PiAffine_rat`: affine prime-pattern count `π_{a, b}(N)` and weighted prime-power
  correlation sum `Π_{a, b}^{(j_1, ..., j_r)}(N)` (Definition 5, Theorem 3);
- `piAP`: exact prime count `π(N; q, k)` in an arithmetic progression (Corollary 4);
- `leastAffineTupleInDyadic`: least `n ∈ [N, 2N]` with all `a_i n + b_i` prime (Corollary 5);
- `goldbachPrefix`, `goldbachCount`, `leastGoldbachPair`: `G(N; N₀)`, `G(N)`, and minimal pair
  (Corollary 6);
- `mertensSum`, `squarefreeCount`, `divisorSum`, `totientSum` (Remark 1).
-/

open scoped Classical ArithmeticFunction.Moebius
open Finset BigOperators

namespace PrimeDirichletTM2.Model

/-! ## Least Prime in an Arithmetic Progression (Theorems 1 and 2) -/

/-- Existence of a prime congruent to `k` modulo `N` for `2 ≤ N` and `Nat.Coprime k N`,
by Mathlib's Dirichlet's theorem on primes in arithmetic progressions. -/
theorem exists_prime_modEq (N k : ℕ) (hN : 2 ≤ N) (hcop : Nat.Coprime k N) :
    ∃ p : ℕ, p.Prime ∧ p ≡ k [MOD N] := by
  obtain ⟨p, _, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega : N ≠ 0) hcop
  exact ⟨p, hp, hmod⟩

/-- Least prime `p(N, k)` satisfying `p(N, k) ≡ k [MOD N]`. -/
noncomputable def leastPrimeAP (N k : ℕ) (hN : 2 ≤ N) (hcop : Nat.Coprime k N) : ℕ :=
  Nat.find (exists_prime_modEq N k hN hcop)

/-- Convenience wrapper for `APInput`. -/
noncomputable def leastPrimeOfInput (x : APInput) : ℕ :=
  leastPrimeAP x.N x.k x.hN x.hcop

/-! ## Strong Probable Prime Test (Algorithm 2 / Oracle 1) -/

/-- The `2`-adic valuation `ν = v_2(n - 1)` in `n - 1 = 2^ν * u`. -/
def twoAdicExponent (n : ℕ) : ℕ := (n - 1).factorization 2

/-- The odd part `u = (n - 1) / 2^ν` in `n - 1 = 2^ν * u`. -/
def oddPartPred (n : ℕ) : ℕ := (n - 1) / 2 ^ twoAdicExponent n

/-- Strong probable prime predicate for base `a` modulo `n` (Algorithm 2):
`a^u ≡ 1 (mod n)` or `∃ j < ν, a^(2^j * u) ≡ -1 (mod n)`. -/
def StrongProbablePrime (n a : ℕ) : Prop :=
  let ν := twoAdicExponent n
  let u := oddPartPred n
  ((a : ZMod n) ^ u = 1) ∨ (∃ j < ν, (a : ZMod n) ^ (2 ^ j * u) = -1)

/-- Integer `a` is represented in a subgroup `G ≤ (ZMod n)ˣ`. -/
def RepresentedInSubgroup (n : ℕ) (G : Subgroup (ZMod n)ˣ) (a : ℕ) : Prop :=
  ∃ u : (ZMod n)ˣ, u ∈ G ∧ (u : ZMod n) = (a : ZMod n)

/-! ## Affine Prime-Pattern Counting (Definition 5, Theorem 3, Corollaries 4–5) -/

/-- Prime-power exponent `ν` of `y = p^ν` (`0` if `y` is not a prime power). -/
def primePowExp (y : ℕ) : ℕ :=
  if IsPrimePow y then y.factorization y.minFac else 0

/-- Exact rational von Mangoldt ratio `Λ(y) / log y`: equals `1 / ν` if `y = p^ν` and `0` otherwise. -/
noncomputable def vonMangoldtDivLogRat (y : ℕ) : ℚ :=
  if IsPrimePow y then (1 : ℚ) / (primePowExp y : ℚ) else 0

/-- Exact `j`-th integer root `y ≥ 2` of `z : ℤ` when one exists (`0` otherwise). -/
noncomputable def rootOf (z : ℤ) (j : ℕ) : ℕ :=
  if h : ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ j : ℕ) : ℤ) then Classical.choose h else 0

/-- Evaluation of the `i`-th affine form `a_i n + b_i`. -/
def AffineSpec.eval {r : ℕ} (spec : AffineSpec r) (i : Fin r) (n : ℕ) : ℤ :=
  (spec.a i : ℤ) * (n : ℤ) + spec.b i

/-- **Definition 5, Eq. (7.2)**: exact affine prime-pattern count
`π_{a, b}(N) := #{1 ≤ n ≤ N : ∀ i, a_i n + b_i is a positive prime}`. -/
noncomputable def piAffine {r : ℕ} (spec : AffineSpec r) : ℕ :=
  ((Finset.Icc 1 spec.N).filter fun n =>
    ∀ i : Fin r, 0 < spec.eval i n ∧ (spec.eval i n).toNat.Prime).card

/-- **Definition 5, Eq. (7.3)**: weighted prime-power correlation sum
`Π_{a, b}^{(j_1, ..., j_r)}(N) ∈ ℚ`. -/
noncomputable def PiAffine_rat {r : ℕ} (spec : AffineSpec r) (j : Fin r → ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 spec.N,
    if ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ spec.eval i n = ((y ^ (j i) : ℕ) : ℤ) then
      ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (spec.eval i n) (j i))
    else 0

/-- **Corollary 4**: exact prime count `π(N; q, k) := #{p ≤ N : p prime ∧ p ≡ k [MOD q]}`. -/
noncomputable def piAP (N q k : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun p => p.Prime ∧ p ≡ k [MOD q]).card

/-- Convenience wrapper for `PiAPInput`. -/
noncomputable def piAPOfInput (x : PiAPInput) : ℕ :=
  piAP x.N x.q x.k

/-- Fixed-form affine prime-pattern count `π_{a, b}(N)` for fixed `a : Fin r → ℕ`, `b : Fin r → ℤ`. -/
noncomputable def piAffineFixed {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun (n : ℕ) =>
    ∀ i : Fin r, 0 < (a i : ℤ) * (n : ℤ) + b i ∧
      ((a i : ℤ) * (n : ℤ) + b i).toNat.Prime).card

/-- **Corollary 5**: least `n ∈ [N, 2N]` with all `a_i n + b_i` prime, or `none` if none exists. -/
noncomputable def leastAffineTupleInDyadic {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (N : ℕ) :
    Option ℕ :=
  if h : ∃ n ∈ Finset.Icc N (2 * N),
      ∀ i : Fin r, 0 < (a i : ℤ) * (n : ℤ) + b i ∧
        ((a i : ℤ) * (n : ℤ) + b i).toNat.Prime then
    some (Nat.find (show ∃ (n : ℕ), N ≤ n ∧ n ≤ 2 * N ∧
      ∀ i : Fin r, 0 < (a i : ℤ) * (n : ℤ) + b i ∧
        ((a i : ℤ) * (n : ℤ) + b i).toNat.Prime from by
      obtain ⟨n, hn, hpr⟩ := h
      exact ⟨n, (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2, hpr⟩))
  else none

/-! ## Goldbach Partitions (Corollary 6) -/

/-- **Corollary 6**: prefix Goldbach count
`G(N; N₀) := #{2 ≤ n₁ ≤ N₀ : n₁ prime ∧ (N - n₁) prime}`. -/
noncomputable def goldbachPrefix (N N₀ : ℕ) : ℕ :=
  ((Finset.Icc 2 N₀).filter fun n₁ => n₁.Prime ∧ (N - n₁).Prime).card

/-- **Corollary 6**: full Goldbach count `G(N) := G(N; ⌊N / 2⌋)` (multiplicity 1 at `N/2`). -/
noncomputable def goldbachCount (N : ℕ) : ℕ :=
  goldbachPrefix N (N / 2)

/-- **Corollary 6**: lexicographically least prime pair `(p, q)` with `p ≤ q` and `p + q = N`,
or `none` if `G(N) = 0`. -/
noncomputable def leastGoldbachPair (N : ℕ) : Option (ℕ × ℕ) :=
  if h : ∃ p, 2 ≤ p ∧ p ≤ N / 2 ∧ p.Prime ∧ (N - p).Prime then
    let p := Nat.find h
    some (p, N - p)
  else none

/-! ## Multiplicative Summatory Functions (Remark 1) -/

/-- **Remark 1**: Mertens function `M(N) := ∑_{1 ≤ n ≤ N} μ(n) : ℤ`. -/
def mertensSum (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, μ n

/-- **Remark 1**: squarefree counting function `Q(N) := ∑_{1 ≤ n ≤ N} [Squarefree n]`. -/
noncomputable def squarefreeCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Squarefree).card

/-- **Remark 1**: divisor summatory function `D(N) := ∑_{1 ≤ d ≤ N} ⌊N / d⌋`. -/
def divisorSum (N : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 N, N / d

/-- **Remark 1**: Euler totient summatory function `Φ(N) := ∑_{1 ≤ n ≤ N} φ(n)`. -/
def totientSum (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, Nat.totient n

end PrimeDirichletTM2.Model
