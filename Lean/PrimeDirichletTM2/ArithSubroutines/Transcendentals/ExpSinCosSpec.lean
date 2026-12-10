import PrimeDirichletTM2.ArithSubroutines.Transcendentals.PiAndLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Analytic Specifications for Fixed-Point `exp`, `cos`, `sin` (`Transcendentals.ExpSinCosSpec`)

Pure definitions and certified `≤ 2^(-B)` error bounds for:
- `expFixed (x : ℤ) (B : ℕ) : ℤ` approximating `Real.exp ((x : ℝ) / 2^B)`
- `sinCosFixed (θ : ℤ) (B : ℕ) : ℤ × ℤ` approximating `(Real.cos ((θ : ℝ) / 2^B), Real.sin ((θ : ℝ) / 2^B))`

Both share the same fixed-point Taylor term recurrence on reduced inputs `|r| < 1/2`,
followed by repeated squaring (`expFixed`) or double-angle doubling (`sinCosFixed`),
and deterministic half-upward rounding (`roundHalfUp`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Shared Floor-Division and Taylor Term Error Bounds -/

lemma abs_intFdiv_sub_div_le_one (a : ℤ) {d : ℕ} (hd : 0 < d) :
    |((Int.fdiv a (d : ℤ) : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Int.fdiv_eq_ediv_of_nonneg a (le_of_lt hdZ)]
  have hmod_nonneg : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a (ne_of_gt hdZ)
  have hmod_lt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a hdZ
  have hdiv : a % (d : ℤ) + (d : ℤ) * (a / (d : ℤ)) = a := Int.emod_add_mul_ediv a (d : ℤ)
  have hR : ((a % (d : ℤ) : ℤ) : ℝ) + (d : ℝ) * ((a / (d : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdiv
  have hdiff : ((a / (d : ℤ) : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) =
      -((a % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
    field_simp [ne_of_gt hdR]; linarith
  rw [hdiff, abs_div, abs_neg, abs_of_pos hdR]
  have hmn : (0 : ℝ) ≤ ((a % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod_nonneg
  have hml : ((a % (d : ℤ) : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hmod_lt
  rw [abs_of_nonneg hmn, div_le_one hdR]
  exact hml

lemma int_natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    simp [abs_of_nonneg]
  · conv_rhs => rw [h]
    simp [abs_of_nonneg]

/-- Shared fixed-point Taylor term step: `term_{k+1} = ⌊⌊term_k * y / 2^B'⌋ / (k + 1)⌋`. -/
def taylorTermStep (y : ℤ) (B' : ℕ) (term : ℤ) (k : ℕ) : ℤ :=
  Int.fdiv (Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)

/-- `k`-th fixed-point Taylor term approximating `2^B' * (y / 2^B')^k / k!`. -/
def taylorTerm (y : ℤ) (B' : ℕ) : ℕ → ℤ
  | 0 => ((2 ^ B' : ℕ) : ℤ)
  | k + 1 => taylorTermStep y B' (taylorTerm y B' k) k

lemma taylorTerm_err (y : ℤ) (B' : ℕ) (hy : |(y : ℝ) / (2 : ℝ) ^ B'| ≤ 1 / 2) (k : ℕ) :
    |(taylorTerm y B' k : ℝ) - (2 : ℝ) ^ B' * ((y : ℝ) / (2 : ℝ) ^ B') ^ k / (k.factorial : ℝ)| ≤ 4 := by
  induction k with
  | zero =>
    rw [taylorTerm]; push_cast
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, abs_zero]
    norm_num
  | succ k ih =>
    set r : ℝ := (y : ℝ) / (2 : ℝ) ^ B'
    set t : ℝ := (taylorTerm y B' k : ℝ)
    set v : ℝ := (2 : ℝ) ^ B' * r ^ k / (k.factorial : ℝ)
    set q1 : ℤ := Int.fdiv (taylorTerm y B' k * y) ((2 ^ B' : ℕ) : ℤ)
    have h2pos : 0 < 2 ^ B' := by positivity
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    have hkR : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkpos
    have hkRpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith
    have hq1 : |(q1 : ℝ) - t * r| ≤ 1 := by
      have h := abs_intFdiv_sub_div_le_one (taylorTerm y B' k * y) h2pos
      have heq : ((taylorTerm y B' k * y : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ) = t * r := by
        dsimp only [t, r]; push_cast; ring
      rwa [heq] at h
    have hq2 : |(taylorTerm y B' (k + 1) : ℝ) - (q1 : ℝ) / ((k + 1 : ℕ) : ℝ)| ≤ 1 := by
      dsimp only [taylorTerm, taylorTermStep]
      exact abs_intFdiv_sub_div_le_one q1 hkpos
    have hv_next : (2 : ℝ) ^ B' * r ^ (k + 1) / ((k + 1).factorial : ℝ) =
        v * r / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [v]
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hkf, hk1]
    rw [hv_next]
    have hsplit : (taylorTerm y B' (k + 1) : ℝ) - v * r / ((k + 1 : ℕ) : ℝ) =
        ((taylorTerm y B' (k + 1) : ℝ) - (q1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
        ((q1 : ℝ) - t * r) / ((k + 1 : ℕ) : ℝ) +
        (t - v) * r / ((k + 1 : ℕ) : ℝ) := by ring
    rw [hsplit]
    have htri : |((taylorTerm y B' (k + 1) : ℝ) - (q1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
        ((q1 : ℝ) - t * r) / ((k + 1 : ℕ) : ℝ) + (t - v) * r / ((k + 1 : ℕ) : ℝ)| ≤
        |(taylorTerm y B' (k + 1) : ℝ) - (q1 : ℝ) / ((k + 1 : ℕ) : ℝ)| +
        |((q1 : ℝ) - t * r) / ((k + 1 : ℕ) : ℝ)| + |(t - v) * r / ((k + 1 : ℕ) : ℝ)| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hdiv1 : |((q1 : ℝ) - t * r) / ((k + 1 : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hkRpos, div_le_iff₀ hkRpos]; linarith
    have hdiv2 : |(t - v) * r / ((k + 1 : ℕ) : ℝ)| ≤ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hkRpos, div_le_iff₀ hkRpos]
      have hmul : |t - v| * |r| ≤ 4 * (1 / 2) :=
        mul_le_mul ih hy (abs_nonneg r) (by norm_num)
      linarith
    linarith

lemma taylorTerm_natAbs_le (y : ℤ) (B' : ℕ) (hy : |(y : ℝ) / (2 : ℝ) ^ B'| ≤ 1 / 2) (k : ℕ) :
    (taylorTerm y B' k).natAbs ≤ 2 ^ B' + 4 := by
  have herr := taylorTerm_err y B' hy k
  have hmain : |(2 : ℝ) ^ B' * ((y : ℝ) / (2 : ℝ) ^ B') ^ k / (k.factorial : ℝ)| ≤ (2 : ℝ) ^ B' := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ B'), abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < (k.factorial : ℝ))]
    have hrk : |(y : ℝ) / (2 : ℝ) ^ B'| ^ k ≤ 1 := by
      calc |(y : ℝ) / (2 : ℝ) ^ B'| ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) hy k
        _ ≤ 1 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ = 1 := one_pow k
    have hkf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hnum : (2 : ℝ) ^ B' * |(y : ℝ) / (2 : ℝ) ^ B'| ^ k ≤ (2 : ℝ) ^ B' := by
      simpa using mul_le_mul_of_nonneg_left hrk (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B')
    exact (div_le_self (by positivity) hkf).trans hnum
  have habs : |(taylorTerm y B' k : ℝ)| ≤ (2 : ℝ) ^ B' + 4 := by
    have h := abs_sub_abs_le_abs_sub (taylorTerm y B' k : ℝ)
      ((2 : ℝ) ^ B' * ((y : ℝ) / (2 : ℝ) ^ B') ^ k / (k.factorial : ℝ))
    linarith
  have habs' : ((taylorTerm y B' k).natAbs : ℝ) ≤ ((2 ^ B' + 4 : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast; exact habs
  exact_mod_cast habs'

private lemma exp_one_lt_four : Real.exp 1 < 4 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma exp_le_two_pow_two_mul {t : ℝ} {M : ℕ} (ht : t ≤ (M : ℝ)) :
    Real.exp t ≤ (2 : ℝ) ^ (2 * M) := by
  calc Real.exp t ≤ Real.exp (M : ℝ) := Real.exp_le_exp.mpr ht
    _ = Real.exp ((M : ℕ) * (1 : ℝ)) := by simp
    _ = (Real.exp 1) ^ M := by rw [Real.exp_nat_mul]
    _ ≤ (4 : ℝ) ^ M := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt exp_one_lt_four) M
    _ = (2 : ℝ) ^ (2 * M) := by rw [pow_mul]; norm_num

private lemma exp_inv_le_two_pow {t : ℝ} {M : ℕ} (ht : -(M : ℝ) ≤ t) :
    (Real.exp t)⁻¹ ≤ (2 : ℝ) ^ (2 * M) := by
  rw [← Real.exp_neg]; exact exp_le_two_pow_two_mul (by linarith)

private lemma linear_le_two_pow_shift (c b n : ℕ) (h0 : c * b ≤ 2 ^ 12) (hc : c ≤ 2 ^ 12) :
    c * (n + b) ≤ 2 ^ (n + 12) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hpow : 2 ^ (n + 1 + 12) = 2 ^ (n + 12) + 2 ^ (n + 12) := by
      rw [show n + 1 + 12 = (n + 12) + 1 by omega, pow_succ]; ring
    have hge : c ≤ 2 ^ (n + 12) := le_trans hc (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hre : c * (n + 1 + b) = c * (n + b) + c := by ring
    omega

/-! ## Section 2: Fixed-Point Exponential (`expFixed`) -/

/-- Tail-recursive Taylor accumulator for `exp(y / 2^B')`: sums `K` terms starting from `(acc, term, k)`. -/
def expTaylorLoop (y : ℤ) (B' : ℕ) : ℕ → ℤ → ℤ → ℕ → ℤ
  | 0, acc, _, _ => acc
  | rem + 1, acc, term, k =>
    expTaylorLoop y B' rem (acc + term) (taylorTermStep y B' term k) (k + 1)

lemma expTaylorLoop_eq_sum (y : ℤ) (B' : ℕ) :
    ∀ (rem : ℕ) (acc : ℤ) (k : ℕ),
      expTaylorLoop y B' rem acc (taylorTerm y B' k) k =
      acc + ∑ i ∈ Finset.range rem, taylorTerm y B' (k + i)
  | 0, acc, _ => by simp [expTaylorLoop]
  | rem + 1, acc, k => by
    simp only [expTaylorLoop]
    rw [show taylorTermStep y B' (taylorTerm y B' k) k = taylorTerm y B' (k + 1) from rfl]
    rw [expTaylorLoop_eq_sum y B' rem (acc + taylorTerm y B' k) (k + 1)]
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    have hshift : ∑ x ∈ Finset.range rem, taylorTerm y B' (k + (x + 1)) =
        ∑ x ∈ Finset.range rem, taylorTerm y B' (k + 1 + x) := by
      refine Finset.sum_congr rfl fun x _ => ?_; ring_nf
    rw [hshift]; ring

/-- Repeated fixed-point squaring `u ↦ ⌊u^2 / 2^B'⌋` applied `s` times. -/
def expSqLoop (B' : ℕ) : ℕ → ℤ → ℤ
  | 0, u => u
  | j + 1, u => expSqLoop B' j (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ))

/-- Helper parameters for `expFixed x B`. -/
def expM (x : ℤ) (B : ℕ) : ℕ := x.natAbs / 2 ^ B + 1
def expS (x : ℤ) (B : ℕ) : ℕ := (natEnc (expM x B)).length + 1
def expG (x : ℤ) (B : ℕ) : ℕ := 7 * expM x B + 3 * expS x B + B + 24
def expB' (x : ℤ) (B : ℕ) : ℕ := B + expG x B
def expK (x : ℤ) (B : ℕ) : ℕ := expB' x B + 8

/-- Fixed-point `exp(x / 2^B)` to precision `2^(-B)` via argument halving, Taylor series, and squaring. -/
def expFixed (x : ℤ) (B : ℕ) : ℤ :=
  let s := expS x B
  let g := expG x B
  let B' := expB' x B
  let K := expK x B
  let y := x * ((2 ^ (g - s) : ℕ) : ℤ)
  let u0 := expTaylorLoop y B' K 0 ((2 ^ B' : ℕ) : ℤ) 0
  let us := expSqLoop B' s u0
  roundHalfUp us g

lemma exp_reduced_bound (x : ℤ) (B : ℕ) :
    let s := expS x B
    let g := expG x B
    let B' := expB' x B
    let y := x * ((2 ^ (g - s) : ℕ) : ℤ)
    |(y : ℝ) / (2 : ℝ) ^ B'| ≤ 1 / 2 ∧
    ((y : ℝ) / (2 : ℝ) ^ B') * (2 : ℝ) ^ s = (x : ℝ) / (2 : ℝ) ^ B ∧
    |(x : ℝ) / (2 : ℝ) ^ B| ≤ (expM x B : ℝ) := by
  intro s g B' y
  have hs_le_g : s ≤ g := by dsimp only [g, expG]; omega
  have hMlt : expM x B < 2 ^ (natEnc (expM x B)).length := lt_two_pow_natEnc_length (expM x B)
  have h2Mlt : 2 * expM x B < 2 ^ s := by
    dsimp only [s, expS]; rw [pow_succ']; omega
  have hxlt : x.natAbs < expM x B * 2 ^ B := by
    dsimp only [expM]
    have hdiv := Nat.div_add_mod x.natAbs (2 ^ B)
    have hmod := Nat.mod_lt x.natAbs (by positivity : 0 < 2 ^ B)
    nlinarith
  have hx_real : |(x : ℝ) / (2 : ℝ) ^ B| ≤ (expM x B : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ B), div_le_iff₀ (by positivity)]
    rw [← int_natAbs_cast_real]; exact_mod_cast le_of_lt hxlt
  have hgs : B' = B + s + (g - s) := by dsimp only [B', expB']; omega
  have hratio : (y : ℝ) / (2 : ℝ) ^ B' = ((x : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ s := by
    dsimp only [y]
    rw [hgs, pow_add, pow_add]
    push_cast
    have h1 : (2 : ℝ) ^ B ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (g - s) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  refine ⟨?_, ?_, hx_real⟩
  · rw [hratio, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s),
      div_le_iff₀ (by positivity)]
    have h2M : (2 : ℝ) * (expM x B : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast le_of_lt h2Mlt
    linarith
  · rw [hratio, div_mul_cancel₀ _ (by positivity)]

private lemma expTaylor_base_err (x : ℤ) (B : ℕ) :
    let M := expM x B
    let s := expS x B
    let g := expG x B
    let B' := expB' x B
    let K := expK x B
    let y := x * ((2 ^ (g - s) : ℕ) : ℤ)
    let u0 := expTaylorLoop y B' K 0 ((2 ^ B' : ℕ) : ℤ) 0
    |(u0 : ℝ) / (2 : ℝ) ^ B' / Real.exp ((y : ℝ) / (2 : ℝ) ^ B') - 1| ≤
      (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ)) := by
  intro M s g B' K y u0
  set r : ℝ := (y : ℝ) / (2 : ℝ) ^ B'
  have hr : |r| ≤ 1 / 2 := (exp_reduced_bound x B).1
  have hu0_eq : u0 = ∑ i ∈ Finset.range K, taylorTerm y B' i := by
    have h := expTaylorLoop_eq_sum y B' K 0 0
    dsimp only [u0]
    rw [show ((2 ^ B' : ℕ) : ℤ) = taylorTerm y B' 0 from rfl, h, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [zero_add]
  have hsum_err : |(u0 : ℝ) / (2 : ℝ) ^ B' - ∑ i ∈ Finset.range K, r ^ i / (i.factorial : ℝ)| ≤
      (4 * (K : ℝ)) / (2 : ℝ) ^ B' := by
    rw [hu0_eq, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i ∈ Finset.range K,
        |(taylorTerm y B' i : ℝ) / (2 : ℝ) ^ B' - r ^ i / (i.factorial : ℝ)| ≤ 4 / (2 : ℝ) ^ B' := by
      intro i _
      have h := taylorTerm_err y B' hr i
      have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
      rw [show (taylorTerm y B' i : ℝ) / (2 : ℝ) ^ B' - r ^ i / (i.factorial : ℝ) =
          ((taylorTerm y B' i : ℝ) - (2 : ℝ) ^ B' * r ^ i / (i.factorial : ℝ)) / (2 : ℝ) ^ B' by
        field_simp [ne_of_gt h2p]]
      rw [abs_div, abs_of_pos h2p]
      exact div_le_div_of_nonneg_right h (le_of_lt h2p)
    calc ∑ i ∈ Finset.range K, |(taylorTerm y B' i : ℝ) / (2 : ℝ) ^ B' - r ^ i / (i.factorial : ℝ)|
        ≤ ∑ _i ∈ Finset.range K, (4 / (2 : ℝ) ^ B') := Finset.sum_le_sum hterm
      _ = (4 * (K : ℝ)) / (2 : ℝ) ^ B' := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have htail : |Real.exp r - ∑ i ∈ Finset.range K, r ^ i / (i.factorial : ℝ)| ≤ 2 / (2 : ℝ) ^ K := by
    have hKpos : 0 < K := by dsimp only [K, expK]; omega
    have hb := Real.exp_bound (le_trans hr (by norm_num)) hKpos
    have hrK : |r| ^ K ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (abs_nonneg r) hr K
    have hfac : ((K.succ : ℕ) : ℝ) / ((K.factorial : ℝ) * (K : ℝ)) ≤ 2 := by
      have hKf : (1 : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
      rw [div_le_iff₀ (by positivity)]
      have hKsucc : ((K.succ : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hKsucc]; nlinarith
    calc |Real.exp r - ∑ i ∈ Finset.range K, r ^ i / (i.factorial : ℝ)|
        ≤ |r| ^ K * (((K.succ : ℕ) : ℝ) / ((K.factorial : ℝ) * (K : ℝ))) := hb
      _ ≤ (1 / 2 : ℝ) ^ K * 2 := mul_le_mul hrK hfac (by positivity) (by positivity)
      _ = 2 / (2 : ℝ) ^ K := by rw [one_div, inv_pow]; ring
  have htot : |(u0 : ℝ) / (2 : ℝ) ^ B' - Real.exp r| ≤ (4 * (K : ℝ) + 1) / (2 : ℝ) ^ B' := by
    have hKge : (2 : ℝ) / (2 : ℝ) ^ K ≤ 1 / (2 : ℝ) ^ B' := by
      dsimp only [K, expK]; rw [pow_add]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
      rw [div_le_div_iff₀ (by positivity) h2p]; norm_num; linarith
    have hsub := abs_sub_le ((u0 : ℝ) / (2 : ℝ) ^ B') (∑ i ∈ Finset.range K, r ^ i / (i.factorial : ℝ)) (Real.exp r)
    rw [abs_sub_comm (∑ i ∈ Finset.range K, r ^ i / (i.factorial : ℝ)) (Real.exp r)] at hsub
    have hadd : (4 * (K : ℝ)) / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = (4 * (K : ℝ) + 1) / (2 : ℝ) ^ B' := by ring
    linarith
  have hE0_inv : (Real.exp r)⁻¹ ≤ 2 := by
    have h1 : Real.exp (-r) ≤ 2 := by
      have hr1 : -r ≤ 1 / 2 := by linarith [(abs_le.mp hr).1]
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 4 := by
        rw [← Real.exp_add]; norm_num; exact exp_one_lt_four
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact le_trans (Real.exp_le_exp.mpr hr1) hexp_half
    rwa [Real.exp_neg] at h1
  have hE0_pos : 0 < Real.exp r := Real.exp_pos r
  rw [show (u0 : ℝ) / (2 : ℝ) ^ B' / Real.exp r - 1 =
      ((u0 : ℝ) / (2 : ℝ) ^ B' - Real.exp r) * (Real.exp r)⁻¹ by field_simp [ne_of_gt hE0_pos]]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hE0_pos)]
  have hnum_nat : 2 * (4 * K + 1) ≤ 2 ^ (B + M + s + 12) := by
    have hK_le : 2 * (4 * K + 1) ≤ 64 * (B + M + s + 5) := by
      clear u0 hu0_eq hsum_err htail htot hE0_inv hE0_pos r hr y
      dsimp only [K, expK, B', expB', g, expG]; omega
    exact le_trans hK_le (linear_le_two_pow_shift 64 5 (B + M + s) (by norm_num) (by norm_num))
  have hnum_R : 2 * (4 * (K : ℝ) + 1) ≤ (2 : ℝ) ^ (B + M + s + 12) := by exact_mod_cast hnum_nat
  have hexp_le : ((B + M + s + 12 : ℕ) : ℤ) - (B' : ℤ) ≤ -(B + 4 * M + 2 * s + 10 : ℤ) := by
    clear u0 hu0_eq hsum_err htail htot hE0_inv hE0_pos r hr y hnum_nat hnum_R
    dsimp only [B', expB', g, expG]; omega
  calc |(u0 : ℝ) / (2 : ℝ) ^ B' - Real.exp r| * (Real.exp r)⁻¹
      ≤ ((4 * (K : ℝ) + 1) / (2 : ℝ) ^ B') * 2 :=
        mul_le_mul htot hE0_inv (inv_nonneg.mpr (le_of_lt hE0_pos))
          (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by positivity))
    _ = (2 * (4 * (K : ℝ) + 1)) / (2 : ℝ) ^ B' := by ring
    _ ≤ (2 : ℝ) ^ (B + M + s + 12) / (2 : ℝ) ^ B' :=
        div_le_div_of_nonneg_right hnum_R (by positivity)
    _ ≤ (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (B + M + s + 12), ← zpow_natCast (2 : ℝ) B',
          ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) hexp_le

private lemma expSqStep_nat_bound (B M s B' j : ℕ) (r : ℝ) (u : ℤ)
    (hj : j ≤ s) (habs : |r * (2 : ℝ) ^ s| ≤ (M : ℝ))
    (hδ : |(u : ℝ) / (2 : ℝ) ^ B' / Real.exp (r * (2 : ℝ) ^ j) - 1| ≤
      (4 : ℝ) ^ j * (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ))) :
    u.natAbs ≤ 2 ^ (B' + 2 * M + 1) := by
  have h4j : (4 : ℝ) ^ j * (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ)) ≤ 1 := by
    have h4eq : (4 : ℝ) ^ j = (2 : ℝ) ^ ((2 * j : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]; norm_num
    have hexp : ((2 * j : ℕ) : ℤ) + -(B + 4 * M + 2 * s + 10 : ℤ) ≤ 0 := by omega
    rw [h4eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) hexp) (by norm_num)
  have hEj_le : Real.exp (r * (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (2 * M) := by
    apply exp_le_two_pow_two_mul
    have h1 : |r * (2 : ℝ) ^ j| ≤ |r * (2 : ℝ) ^ s| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (abs_nonneg r)
    exact le_trans (le_abs_self _) (le_trans h1 habs)
  have hEpos : 0 < Real.exp (r * (2 : ℝ) ^ j) := Real.exp_pos _
  have hu_div : |(u : ℝ) / (2 : ℝ) ^ B'| ≤ 2 * Real.exp (r * (2 : ℝ) ^ j) := by
    have hsub := abs_sub_abs_le_abs_sub ((u : ℝ) / (2 : ℝ) ^ B' / Real.exp (r * (2 : ℝ) ^ j)) 1
    rw [abs_one] at hsub
    have hle2 : |(u : ℝ) / (2 : ℝ) ^ B' / Real.exp (r * (2 : ℝ) ^ j)| ≤ 2 := by linarith
    rw [abs_div, abs_of_pos hEpos, div_le_iff₀ hEpos] at hle2
    linarith
  have hu_abs : |(u : ℝ)| ≤ (2 : ℝ) ^ (B' + 2 * M + 1) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ B'), div_le_iff₀ (by positivity)] at hu_div
    calc |(u : ℝ)| ≤ 2 * Real.exp (r * (2 : ℝ) ^ j) * (2 : ℝ) ^ B' := hu_div
      _ ≤ 2 * (2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ B' := by
          have := mul_le_mul_of_nonneg_left hEj_le (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (2 : ℝ) ^ (B' + 2 * M + 1) := by rw [pow_succ, pow_add]; ring
  have hu' : (u.natAbs : ℝ) ≤ ((2 ^ (B' + 2 * M + 1) : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast; exact hu_abs
  exact_mod_cast hu'

private lemma expSqLoop_inv_aux (x : ℤ) (B : ℕ) (u0 : ℤ)
    (hbase0 : |(u0 : ℝ) / (2 : ℝ) ^ (expB' x B) /
        Real.exp (((x * ((2 ^ (expG x B - expS x B) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (expB' x B)) - 1| ≤
      (2 : ℝ) ^ (-(B + 4 * expM x B + 2 * expS x B + 10 : ℤ))) :
    let M := expM x B
    let s := expS x B
    let g := expG x B
    let B' := expB' x B
    let y := x * ((2 ^ (g - s) : ℕ) : ℤ)
    ∀ j ≤ s,
      let uj := expSqLoop B' j u0
      let Ej := Real.exp (((y : ℝ) / (2 : ℝ) ^ B') * (2 : ℝ) ^ j)
      |(uj : ℝ) / (2 : ℝ) ^ B' / Ej - 1| ≤
        (4 : ℝ) ^ j * (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ)) ∧
      uj.natAbs ≤ 2 ^ (B' + 2 * M + 1) := by
  intro M s g B' y
  set r : ℝ := (y : ℝ) / (2 : ℝ) ^ B'
  set D : ℝ := (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ))
  have hred := exp_reduced_bound x B
  have hrs : r * (2 : ℝ) ^ s = (x : ℝ) / (2 : ℝ) ^ B := hred.2.1
  have hMx : |(x : ℝ) / (2 : ℝ) ^ B| ≤ (M : ℝ) := hred.2.2
  have habs : |r * (2 : ℝ) ^ s| ≤ (M : ℝ) := by rw [hrs]; exact hMx
  have hDpos : 0 < D := by positivity
  have hbase : |(u0 : ℝ) / (2 : ℝ) ^ B' / Real.exp (r * (2 : ℝ) ^ 0) - 1| ≤ (4 : ℝ) ^ 0 * D := by
    simp only [pow_zero, mul_one, one_mul]; exact hbase0
  have hsq_succ : ∀ (j : ℕ) (u : ℤ),
      expSqLoop B' (j + 1) u = Int.fdiv (expSqLoop B' j u * expSqLoop B' j u) ((2 ^ B' : ℕ) : ℤ) := by
    intro j; induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; exact ih _
  have hexp_inv : ((2 * M : ℕ) : ℤ) - (B' : ℤ) ≤ -(B + 4 * M + 2 * s + 10 : ℤ) := by
    clear u0 hbase0 hbase hsq_succ hred hrs hMx habs r D hDpos y
    dsimp only [B', expB', g, expG]; omega
  intro j hj
  induction j with
  | zero => exact ⟨hbase, expSqStep_nat_bound B M s B' 0 r u0 hj habs hbase⟩
  | succ j ih =>
    have hj' : j ≤ s := by omega
    have hprev := ih hj'
    set uj := expSqLoop B' j u0
    set uj1 := expSqLoop B' (j + 1) u0
    set Ej := Real.exp (r * (2 : ℝ) ^ j)
    set Ej1 := Real.exp (r * (2 : ℝ) ^ (j + 1))
    have hEj1_eq : Ej1 = Ej * Ej := by
      dsimp only [Ej1, Ej]; rw [← Real.exp_add, pow_succ]; congr 1; ring
    have hEj_pos : 0 < Ej := Real.exp_pos _
    have hEj1_pos : 0 < Ej1 := Real.exp_pos _
    set δj : ℝ := (uj : ℝ) / (2 : ℝ) ^ B' / Ej - 1
    have hδj_le : |δj| ≤ (4 : ℝ) ^ j * D := hprev.1
    have h4j : (4 : ℝ) ^ j * D ≤ 1 := by
      have h4eq : (4 : ℝ) ^ j = (2 : ℝ) ^ ((2 * j : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_mul]; norm_num
      have hexp : ((2 * j : ℕ) : ℤ) + -(B + 4 * M + 2 * s + 10 : ℤ) ≤ 0 := by omega
      rw [h4eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) hexp) (by norm_num)
    have hδj_le1 : |δj| ≤ 1 := le_trans hδj_le h4j
    have huj_eq : (uj : ℝ) / (2 : ℝ) ^ B' = Ej * (1 + δj) := by
      dsimp only [δj]; field_simp [ne_of_gt hEj_pos]; ring
    have hη : |(uj1 : ℝ) / (2 : ℝ) ^ B' - ((uj : ℝ) / (2 : ℝ) ^ B') ^ 2| ≤ 1 / (2 : ℝ) ^ B' := by
      have h := abs_intFdiv_sub_div_le_one (uj * uj) (by positivity : 0 < 2 ^ B')
      have huj1_def : uj1 = Int.fdiv (uj * uj) ((2 ^ B' : ℕ) : ℤ) := hsq_succ j u0
      rw [huj1_def]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
      rw [show ((Int.fdiv (uj * uj) ((2 ^ B' : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B' -
            ((uj : ℝ) / (2 : ℝ) ^ B') ^ 2 =
          (((Int.fdiv (uj * uj) ((2 ^ B' : ℕ) : ℤ) : ℤ) : ℝ) - ((uj * uj : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ)) /
            (2 : ℝ) ^ B' by push_cast; field_simp [ne_of_gt h2p]]
      rw [abs_div, abs_of_pos h2p]
      exact div_le_div_of_nonneg_right h (le_of_lt h2p)
    have hEj1_inv : Ej1⁻¹ ≤ (2 : ℝ) ^ (2 * M) := by
      apply exp_inv_le_two_pow
      have h1 : |r * (2 : ℝ) ^ (j + 1)| ≤ |r * (2 : ℝ) ^ s| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)),
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (abs_nonneg r)
      exact (abs_le.mp (le_trans h1 habs)).1
    have hη_div : (1 / (2 : ℝ) ^ B') * Ej1⁻¹ ≤ (4 : ℝ) ^ j * D := by
      calc (1 / (2 : ℝ) ^ B') * Ej1⁻¹ ≤ (1 / (2 : ℝ) ^ B') * (2 : ℝ) ^ (2 * M) :=
            mul_le_mul_of_nonneg_left hEj1_inv (by positivity)
        _ = (2 : ℝ) ^ ((2 * M : ℕ) : ℤ) / (2 : ℝ) ^ ((B' : ℕ) : ℤ) := by
            rw [zpow_natCast, zpow_natCast]; ring
        _ = (2 : ℝ) ^ (((2 * M : ℕ) : ℤ) - (B' : ℤ)) := by rw [← zpow_sub₀ (by norm_num)]
        _ ≤ D := zpow_le_zpow_right₀ (by norm_num) hexp_inv
        _ ≤ (4 : ℝ) ^ j * D := by
            have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            nlinarith
    have hδj1 : |(uj1 : ℝ) / (2 : ℝ) ^ B' / Ej1 - 1| ≤ (4 : ℝ) ^ (j + 1) * D := by
      have hsplit : (uj1 : ℝ) / (2 : ℝ) ^ B' / Ej1 - 1 =
          ((uj1 : ℝ) / (2 : ℝ) ^ B' - ((uj : ℝ) / (2 : ℝ) ^ B') ^ 2) * Ej1⁻¹ +
          (2 * δj + δj * δj) := by
        have hEj1_ne : Ej1 ≠ 0 := ne_of_gt hEj1_pos
        have hEj2 : Ej ^ 2 = Ej1 := by rw [sq, ← hEj1_eq]
        rw [huj_eq, div_eq_mul_inv, mul_pow, hEj2, sub_mul, mul_right_comm Ej1,
          mul_inv_cancel₀ hEj1_ne]
        ring
      rw [hsplit]
      have h1 : |((uj1 : ℝ) / (2 : ℝ) ^ B' - ((uj : ℝ) / (2 : ℝ) ^ B') ^ 2) * Ej1⁻¹| ≤ (4 : ℝ) ^ j * D := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hEj1_pos)]
        exact le_trans (mul_le_mul_of_nonneg_right hη (inv_nonneg.mpr (le_of_lt hEj1_pos))) hη_div
      have h2 : |2 * δj + δj * δj| ≤ 3 * ((4 : ℝ) ^ j * D) := by
        have hsq : |δj * δj| ≤ |δj| := by rw [abs_mul]; nlinarith [abs_nonneg δj]
        have htri := abs_add_le (2 * δj) (δj * δj)
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at htri
        linarith only [htri, hsq, hδj_le]
      have hpow : (4 : ℝ) ^ (j + 1) * D = (4 : ℝ) ^ j * D + 3 * ((4 : ℝ) ^ j * D) := by
        rw [pow_succ]; ring
      rw [hpow]
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    exact ⟨hδj1, expSqStep_nat_bound B M s B' (j + 1) r uj1 hj habs hδj1⟩

/-- Error and uniform magnitude invariant for the `s` squaring steps of `expFixed`. -/
lemma expSqLoop_inv (x : ℤ) (B : ℕ) :
    let M := expM x B
    let s := expS x B
    let g := expG x B
    let B' := expB' x B
    let K := expK x B
    let y := x * ((2 ^ (g - s) : ℕ) : ℤ)
    let u0 := expTaylorLoop y B' K 0 ((2 ^ B' : ℕ) : ℤ) 0
    ∀ j ≤ s,
      let uj := expSqLoop B' j u0
      let Ej := Real.exp (((y : ℝ) / (2 : ℝ) ^ B') * (2 : ℝ) ^ j)
      |(uj : ℝ) / (2 : ℝ) ^ B' / Ej - 1| ≤
        (4 : ℝ) ^ j * (2 : ℝ) ^ (-(B + 4 * M + 2 * s + 10 : ℤ)) ∧
      uj.natAbs ≤ 2 ^ (B' + 2 * M + 1) :=
  expSqLoop_inv_aux x B _ (expTaylor_base_err x B)

theorem expFixed_spec (x : ℤ) (B : ℕ) :
    |(expFixed x B : ℝ) / (2 : ℝ) ^ B - Real.exp ((x : ℝ) / (2 : ℝ) ^ B)| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold expFixed
  dsimp only
  apply roundHalfUp_err_le (g := expG x B)
  have hB' : B + expG x B = expB' x B := rfl
  rw [hB']
  have hinv := (expSqLoop_inv x B (expS x B) le_rfl).1
  have hred := exp_reduced_bound x B
  rw [hred.2.1] at hinv
  set E := Real.exp ((x : ℝ) / (2 : ℝ) ^ B)
  have hEpos : 0 < E := Real.exp_pos _
  have hEle : E ≤ (2 : ℝ) ^ (2 * expM x B) := exp_le_two_pow_two_mul (le_trans (le_abs_self _) hred.2.2)
  set us := expSqLoop (expB' x B) (expS x B)
    (expTaylorLoop (x * ((2 ^ (expG x B - expS x B) : ℕ) : ℤ)) (expB' x B) (expK x B) 0 ((2 ^ expB' x B : ℕ) : ℤ) 0)
  rw [show (us : ℝ) / (2 : ℝ) ^ expB' x B - E = ((us : ℝ) / (2 : ℝ) ^ expB' x B / E - 1) * E by
    field_simp [ne_of_gt hEpos]]
  rw [abs_mul, abs_of_pos hEpos]
  calc |(us : ℝ) / (2 : ℝ) ^ expB' x B / E - 1| * E
      ≤ ((4 : ℝ) ^ expS x B * (2 : ℝ) ^ (-(B + 4 * expM x B + 2 * expS x B + 10 : ℤ))) *
        (2 : ℝ) ^ (2 * expM x B) := mul_le_mul hinv hEle (le_of_lt hEpos) (by positivity)
    _ = (2 : ℝ) ^ (-(B + 2 * expM x B + 10 : ℤ)) := by
        rw [show (4 : ℝ) ^ expS x B = (2 : ℝ) ^ ((2 * expS x B : ℕ) : ℤ) by
              rw [zpow_natCast, pow_mul]; norm_num,
            ← zpow_natCast (2 : ℝ) (2 * expM x B),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; omega
    _ ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
        rw [show (2 : ℝ) ^ (-(B : ℤ)) / 2 = (2 : ℝ) ^ (-(B : ℤ) - 1) by
          rw [zpow_sub₀ (by norm_num), zpow_one]]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-! ## Section 3: Fixed-Point Sine and Cosine (`sinCosFixed`) -/

/-- One step of the joint `(cos, sin)` Taylor accumulator. -/
def sinCosAccStep (cAcc sAcc term : ℤ) (k : ℕ) : ℤ × ℤ :=
  let cNext := if k % 4 = 0 then cAcc + term else if k % 4 = 2 then cAcc - term else cAcc
  let sNext := if k % 4 = 1 then sAcc + term else if k % 4 = 3 then sAcc - term else sAcc
  (cNext, sNext)

/-- Tail-recursive Taylor loop computing `(cos(y / 2^B'), sin(y / 2^B'))` over `rem` terms. -/
def sinCosTaylorLoop (y : ℤ) (B' : ℕ) : ℕ → ℤ → ℤ → ℤ → ℕ → ℤ × ℤ
  | 0, cAcc, sAcc, _, _ => (cAcc, sAcc)
  | rem + 1, cAcc, sAcc, term, k =>
    let p := sinCosAccStep cAcc sAcc term k
    sinCosTaylorLoop y B' rem p.1 p.2 (taylorTermStep y B' term k) (k + 1)

private lemma sinCosTaylorLoop_two_mul (y : ℤ) (B' : ℕ) :
    ∀ (m : ℕ) (cAcc sAcc : ℤ) (j0 : ℕ),
      sinCosTaylorLoop y B' (2 * m) cAcc sAcc (taylorTerm y B' (2 * j0)) (2 * j0) =
      (cAcc + ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (j0 + j) * taylorTerm y B' (2 * (j0 + j)),
       sAcc + ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (j0 + j) * taylorTerm y B' (2 * (j0 + j) + 1))
  | 0, cAcc, sAcc, _ => by simp [sinCosTaylorLoop]
  | m + 1, cAcc, sAcc, j0 => by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    dsimp only [sinCosTaylorLoop, sinCosAccStep]
    rw [show taylorTermStep y B' (taylorTerm y B' (2 * j0)) (2 * j0) =
        taylorTerm y B' (2 * j0 + 1) from rfl]
    rw [show taylorTermStep y B' (taylorTerm y B' (2 * j0 + 1)) (2 * j0 + 1) =
        taylorTerm y B' (2 * (j0 + 1)) by rfl]
    rw [show 2 * j0 + 1 + 1 = 2 * (j0 + 1) by omega]
    rw [sinCosTaylorLoop_two_mul y B' m _ _ (j0 + 1)]
    have hshiftC : ∑ x ∈ Finset.range m, (-1 : ℤ) ^ (j0 + 1 + x) * taylorTerm y B' (2 * (j0 + 1 + x)) =
        ∑ x ∈ Finset.range m, (-1 : ℤ) ^ (j0 + (x + 1)) * taylorTerm y B' (2 * (j0 + (x + 1))) := by
      refine Finset.sum_congr rfl fun x _ => ?_; ring_nf
    have hshiftS : ∑ x ∈ Finset.range m, (-1 : ℤ) ^ (j0 + 1 + x) * taylorTerm y B' (2 * (j0 + 1 + x) + 1) =
        ∑ x ∈ Finset.range m, (-1 : ℤ) ^ (j0 + (x + 1)) * taylorTerm y B' (2 * (j0 + (x + 1)) + 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_; ring_nf
    rw [Finset.sum_range_succ', Finset.sum_range_succ', ← hshiftC, ← hshiftS]
    simp only [add_zero]
    rcases Nat.even_or_odd j0 with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h0 : (2 * (k + k)) % 4 = 0 := by omega
      have h1 : (2 * (k + k) + 1) % 4 = 1 := by omega
      have hp : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [h0, h1, hp, ↓reduceIte, one_mul,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 3 by decide,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide]
      ext <;> ring
    · subst hk
      have h2 : (2 * (2 * k + 1)) % 4 = 2 := by omega
      have h3 : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
      have hp : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp only [h2, h3, hp, ↓reduceIte, neg_mul, one_mul,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      ext <;> ring

/-- Double-angle iteration `(c, s) ↦ (⌊c^2/2^B'⌋ - ⌊s^2/2^B'⌋, ⌊(c+c)*s/2^B'⌋)` applied `j` times. -/
def sinCosDoubleStep (B' : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (Int.fdiv (p.1 * p.1) ((2 ^ B' : ℕ) : ℤ) - Int.fdiv (p.2 * p.2) ((2 ^ B' : ℕ) : ℤ),
   Int.fdiv ((p.1 + p.1) * p.2) ((2 ^ B' : ℕ) : ℤ))

def sinCosDoubleLoop (B' : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | j + 1, p => sinCosDoubleLoop B' j (sinCosDoubleStep B' p)

/-- Helper parameters for `sinCosFixed θ B`. -/
def scM (θ : ℤ) (B : ℕ) : ℕ := θ.natAbs / 2 ^ B + 1
def scS (θ : ℤ) (B : ℕ) : ℕ := (natEnc (scM θ B)).length + 1
def scG (θ : ℤ) (B : ℕ) : ℕ := 4 * scS θ B + B + 24
def scB' (θ : ℤ) (B : ℕ) : ℕ := B + scG θ B
def scK (θ : ℤ) (B : ℕ) : ℕ := scB' θ B + 8

/-- Fixed-point `(cos(θ / 2^B), sin(θ / 2^B))` to precision `2^(-B)`. -/
def sinCosFixed (θ : ℤ) (B : ℕ) : ℤ × ℤ :=
  let s := scS θ B
  let g := scG θ B
  let B' := scB' θ B
  let K := scK θ B
  let y := θ * ((2 ^ (g - s) : ℕ) : ℤ)
  let p0 := sinCosTaylorLoop y B' K 0 0 ((2 ^ B' : ℕ) : ℤ) 0
  let ps := sinCosDoubleLoop B' s p0
  (roundHalfUp ps.1 g, roundHalfUp ps.2 g)

lemma sc_reduced_bound (θ : ℤ) (B : ℕ) :
    let s := scS θ B
    let g := scG θ B
    let B' := scB' θ B
    let y := θ * ((2 ^ (g - s) : ℕ) : ℤ)
    |(y : ℝ) / (2 : ℝ) ^ B'| ≤ 1 / 2 ∧
    ((y : ℝ) / (2 : ℝ) ^ B') * (2 : ℝ) ^ s = (θ : ℝ) / (2 : ℝ) ^ B := by
  intro s g B' y
  have hs_le_g : s ≤ g := by dsimp only [g, scG]; omega
  have hMlt : scM θ B < 2 ^ (natEnc (scM θ B)).length := lt_two_pow_natEnc_length (scM θ B)
  have h2Mlt : 2 * scM θ B < 2 ^ s := by dsimp only [s, scS]; rw [pow_succ']; omega
  have hxlt : θ.natAbs < scM θ B * 2 ^ B := by
    dsimp only [scM]
    have hdiv := Nat.div_add_mod θ.natAbs (2 ^ B)
    have hmod := Nat.mod_lt θ.natAbs (by positivity : 0 < 2 ^ B)
    nlinarith
  have hx_real : |(θ : ℝ) / (2 : ℝ) ^ B| ≤ (scM θ B : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ B), div_le_iff₀ (by positivity)]
    rw [← int_natAbs_cast_real]; exact_mod_cast le_of_lt hxlt
  have hgs : B' = B + s + (g - s) := by dsimp only [B', scB']; omega
  have hratio : (y : ℝ) / (2 : ℝ) ^ B' = ((θ : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ s := by
    dsimp only [y]; rw [hgs, pow_add, pow_add]; push_cast
    have h1 : (2 : ℝ) ^ B ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (g - s) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  refine ⟨?_, ?_⟩
  · rw [hratio, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s),
      div_le_iff₀ (by positivity)]
    have h2M : (2 : ℝ) * (scM θ B : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast le_of_lt h2Mlt
    linarith
  · rw [hratio, div_mul_cancel₀ _ (by positivity)]

private lemma trig_tail_bound {r : ℝ} (hr : |r| ≤ 1 / 2) (m : ℕ) :
    |Real.cos r - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
      2 / (2 : ℝ) ^ (2 * m) ∧
    |Real.sin r - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
      2 / (2 : ℝ) ^ (2 * m) := by
  have hgeom : HasSum (fun n : ℕ => ((1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n)
      (((1 / 4 : ℝ) ^ m) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval : ((1 / 4 : ℝ) ^ m) * (1 - 1 / 4)⁻¹ ≤ 2 / (2 : ℝ) ^ (2 * m) := by
    have h4 : (1 / 4 : ℝ) ^ m = 1 / (2 : ℝ) ^ (2 * m) := by
      rw [one_div, inv_pow, pow_mul]; norm_num
    rw [h4]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * m) := by positivity
    have h1 : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rw [h1]
    have hL : 1 / (2 : ℝ) ^ (2 * m) * (4 / 3) = (4 / 3) * (1 / (2 : ℝ) ^ (2 * m)) := by ring
    have hR : 2 / (2 : ℝ) ^ (2 * m) = 2 * (1 / (2 : ℝ) ^ (2 * m)) := by ring
    linarith
  have hpow4 : ∀ n : ℕ, (1 / 2 : ℝ) ^ (2 * (n + m)) = ((1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n := by
    intro n
    rw [mul_add, pow_add, pow_mul, pow_mul]
    have hq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [hq]; ring
  constructor
  · have htail : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ))
        (Real.cos r - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
      (hasSum_nat_add_iff' (f := fun n : ℕ => (-1 : ℝ) ^ n * r ^ (2 * n) / ((2 * n).factorial : ℝ)) m).mpr
        (Real.hasSum_cos r)
    have hpt : ∀ n : ℕ, |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ)| ≤
        ((1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n := by
      intro n
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos _ : (0 : ℝ) < ((2 * (n + m)).factorial : ℝ))]
      have hfac : (1 : ℝ) ≤ ((2 * (n + m)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      calc |r| ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ)
          ≤ |r| ^ (2 * (n + m)) := div_le_self (by positivity) hfac
        _ ≤ (1 / 2 : ℝ) ^ (2 * (n + m)) := pow_le_pow_left₀ (abs_nonneg r) hr _
        _ = ((1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n := hpow4 n
    have hsum_abs' : Summable (fun n : ℕ =>
        |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hgeom.summable
    have hsum_abs : Summable (fun n : ℕ =>
        ‖(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs'
    have hle1 : |Real.cos r - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
        ∑' n : ℕ, |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ)| := by
      rw [← htail.tsum_eq]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
    have hle2 : (∑' n : ℕ, |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m)) / ((2 * (n + m)).factorial : ℝ)|) ≤
        ((1 / 4 : ℝ) ^ m) * (1 - 1 / 4)⁻¹ := by
      rw [← hgeom.tsum_eq]
      exact hsum_abs'.tsum_le_tsum hpt hgeom.summable
    exact le_trans hle1 (le_trans hle2 hval)
  · have htail : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ))
        (Real.sin r - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) :=
      (hasSum_nat_add_iff' (f := fun n : ℕ => (-1 : ℝ) ^ n * r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) m).mpr
        (Real.hasSum_sin r)
    have hpt : ∀ n : ℕ, |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ)| ≤
        ((1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n := by
      intro n
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos _ : (0 : ℝ) < ((2 * (n + m) + 1).factorial : ℝ))]
      have hfac : (1 : ℝ) ≤ ((2 * (n + m) + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      calc |r| ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ)
          ≤ |r| ^ (2 * (n + m) + 1) := div_le_self (by positivity) hfac
        _ ≤ (1 / 2 : ℝ) ^ (2 * (n + m) + 1) := pow_le_pow_left₀ (abs_nonneg r) hr _
        _ ≤ (1 / 2 : ℝ) ^ (2 * (n + m)) := by
            rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * (n + m)) by positivity]
        _ = ((1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n := hpow4 n
    have hsum_abs' : Summable (fun n : ℕ =>
        |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hgeom.summable
    have hsum_abs : Summable (fun n : ℕ =>
        ‖(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs'
    have hle1 : |Real.sin r - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
        ∑' n : ℕ, |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ)| := by
      rw [← htail.tsum_eq]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
    have hle2 : (∑' n : ℕ, |(-1 : ℝ) ^ (n + m) * r ^ (2 * (n + m) + 1) / ((2 * (n + m) + 1).factorial : ℝ)|) ≤
        ((1 / 4 : ℝ) ^ m) * (1 - 1 / 4)⁻¹ := by
      rw [← hgeom.tsum_eq]
      exact hsum_abs'.tsum_le_tsum hpt hgeom.summable
    exact le_trans hle1 (le_trans hle2 hval)

private lemma sinCosTaylor_base_err (θ : ℤ) (B : ℕ) :
    let s := scS θ B
    let g := scG θ B
    let B' := scB' θ B
    let K := scK θ B
    let y := θ * ((2 ^ (g - s) : ℕ) : ℤ)
    let p0 := sinCosTaylorLoop y B' K 0 0 ((2 ^ B' : ℕ) : ℤ) 0
    |(p0.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos ((y : ℝ) / (2 : ℝ) ^ B')| +
    |(p0.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin ((y : ℝ) / (2 : ℝ) ^ B')| ≤
      (2 : ℝ) ^ (-(B + 3 * s + 10 : ℤ)) := by
  intro s g B' K y p0
  set r : ℝ := (y : ℝ) / (2 : ℝ) ^ B'
  have hr : |r| ≤ 1 / 2 := (sc_reduced_bound θ B).1
  set m := B + 2 * s + 16
  have hKeq : K = 2 * m := by dsimp only [K, scK, B', scB', g, scG, m]; omega
  have hp0_eq : p0 = (∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * taylorTerm y B' (2 * j),
                      ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * taylorTerm y B' (2 * j + 1)) := by
    have h := sinCosTaylorLoop_two_mul y B' m 0 0 0
    dsimp only [p0]
    rw [hKeq, show ((2 ^ B' : ℕ) : ℤ) = taylorTerm y B' (2 * 0) from rfl, h]
    ext
    · dsimp only; rw [zero_add]; refine Finset.sum_congr rfl fun j _ => by simp
    · dsimp only; rw [zero_add]; refine Finset.sum_congr rfl fun j _ => by simp
  have htail := trig_tail_bound hr m
  have h2m_le : 2 / (2 : ℝ) ^ (2 * m) ≤ 1 / (2 : ℝ) ^ B' := by
    rw [← hKeq]; dsimp only [K, scK]; rw [pow_add]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
    rw [div_le_div_iff₀ (by positivity) h2p]; norm_num; linarith
  have hcos_sum : |(p0.1 : ℝ) / (2 : ℝ) ^ B' -
      ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
      (4 * (m : ℝ)) / (2 : ℝ) ^ B' := by
    rw [hp0_eq]; dsimp only; rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ j ∈ Finset.range m,
        |(((-1 : ℤ) ^ j * taylorTerm y B' (2 * j) : ℤ) : ℝ) / (2 : ℝ) ^ B' -
          (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤ 4 / (2 : ℝ) ^ B' := by
      intro j _
      have h := taylorTerm_err y B' hr (2 * j)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
      rw [show (((-1 : ℤ) ^ j * taylorTerm y B' (2 * j) : ℤ) : ℝ) / (2 : ℝ) ^ B' -
            (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ) =
          (-1 : ℝ) ^ j * (((taylorTerm y B' (2 * j) : ℝ) -
            (2 : ℝ) ^ B' * r ^ (2 * j) / ((2 * j).factorial : ℝ)) / (2 : ℝ) ^ B') by
        push_cast; field_simp [ne_of_gt h2p]]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos h2p]
      exact div_le_div_of_nonneg_right h (le_of_lt h2p)
    calc ∑ j ∈ Finset.range m, _ ≤ ∑ _j ∈ Finset.range m, (4 / (2 : ℝ) ^ B') := Finset.sum_le_sum hterm
      _ = (4 * (m : ℝ)) / (2 : ℝ) ^ B' := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsin_sum : |(p0.2 : ℝ) / (2 : ℝ) ^ B' -
      ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
      (4 * (m : ℝ)) / (2 : ℝ) ^ B' := by
    rw [hp0_eq]; dsimp only; rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ j ∈ Finset.range m,
        |(((-1 : ℤ) ^ j * taylorTerm y B' (2 * j + 1) : ℤ) : ℝ) / (2 : ℝ) ^ B' -
          (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤ 4 / (2 : ℝ) ^ B' := by
      intro j _
      have h := taylorTerm_err y B' hr (2 * j + 1)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
      rw [show (((-1 : ℤ) ^ j * taylorTerm y B' (2 * j + 1) : ℤ) : ℝ) / (2 : ℝ) ^ B' -
            (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) =
          (-1 : ℝ) ^ j * (((taylorTerm y B' (2 * j + 1) : ℝ) -
            (2 : ℝ) ^ B' * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) / (2 : ℝ) ^ B') by
        push_cast; field_simp [ne_of_gt h2p]]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos h2p]
      exact div_le_div_of_nonneg_right h (le_of_lt h2p)
    calc ∑ j ∈ Finset.range m, _ ≤ ∑ _j ∈ Finset.range m, (4 / (2 : ℝ) ^ B') := Finset.sum_le_sum hterm
      _ = (4 * (m : ℝ)) / (2 : ℝ) ^ B' := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hcos_tot : |(p0.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos r| ≤ (4 * (m : ℝ) + 1) / (2 : ℝ) ^ B' := by
    have hsub := abs_sub_le ((p0.1 : ℝ) / (2 : ℝ) ^ B')
      (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)) (Real.cos r)
    have ht1 : |∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ) - Real.cos r| ≤
        2 / (2 : ℝ) ^ (2 * m) := by rw [abs_sub_comm]; exact htail.1
    have hadd : (4 * (m : ℝ)) / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = (4 * (m : ℝ) + 1) / (2 : ℝ) ^ B' := by ring
    linarith [ht1, h2m_le]
  have hsin_tot : |(p0.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin r| ≤ (4 * (m : ℝ) + 1) / (2 : ℝ) ^ B' := by
    have hsub := abs_sub_le ((p0.2 : ℝ) / (2 : ℝ) ^ B')
      (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) (Real.sin r)
    have ht2 : |∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) - Real.sin r| ≤
        2 / (2 : ℝ) ^ (2 * m) := by rw [abs_sub_comm]; exact htail.2
    have hadd : (4 * (m : ℝ)) / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = (4 * (m : ℝ) + 1) / (2 : ℝ) ^ B' := by ring
    linarith [ht2, h2m_le]
  have hnum_nat : 8 * m + 2 ≤ 2 ^ (B + s + 12) := by
    have hle : 8 * m + 2 ≤ 16 * (B + s + 9) := by dsimp only [m]; omega
    exact le_trans hle (linear_le_two_pow_shift 16 9 (B + s) (by norm_num) (by norm_num))
  have hnum_R : 8 * (m : ℝ) + 2 ≤ (2 : ℝ) ^ (B + s + 12) := by exact_mod_cast hnum_nat
  have hsum2 : (4 * (m : ℝ) + 1) / (2 : ℝ) ^ B' + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ B' =
      (8 * (m : ℝ) + 2) / (2 : ℝ) ^ B' := by ring
  have hexp_le : ((B + s + 12 : ℕ) : ℤ) - (B' : ℤ) ≤ -(B + 3 * s + 10 : ℤ) := by
    clear p0 hp0_eq htail h2m_le hcos_sum hsin_sum hcos_tot hsin_tot hnum_nat hnum_R hsum2 r hr y m hKeq
    dsimp only [B', scB', g, scG]; omega
  calc |(p0.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos r| + |(p0.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin r|
      ≤ (8 * (m : ℝ) + 2) / (2 : ℝ) ^ B' := by linarith
    _ ≤ (2 : ℝ) ^ (B + s + 12) / (2 : ℝ) ^ B' := div_le_div_of_nonneg_right hnum_R (by positivity)
    _ ≤ (2 : ℝ) ^ (-(B + 3 * s + 10 : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (B + s + 12), ← zpow_natCast (2 : ℝ) B',
          ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) hexp_le

private lemma sinCosDoubleStep_err (B' : ℕ) (pj : ℤ × ℤ) (φj : ℝ)
    (hcr_le : |(pj.1 : ℝ) / (2 : ℝ) ^ B'| ≤ 2) (hsr_le : |(pj.2 : ℝ) / (2 : ℝ) ^ B'| ≤ 2) :
    let pj1 := sinCosDoubleStep B' pj
    |(pj1.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos (2 * φj)| +
    |(pj1.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin (2 * φj)| ≤
      7 * (|(pj.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos φj| + |(pj.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin φj|) +
      3 / (2 : ℝ) ^ B' := by
  intro pj1
  set cr : ℝ := (pj.1 : ℝ) / (2 : ℝ) ^ B'
  set sr : ℝ := (pj.2 : ℝ) / (2 : ℝ) ^ B'
  have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
  have hcc : |(Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - cr * cr| ≤ 1 / (2 : ℝ) ^ B' := by
    have h := abs_intFdiv_sub_div_le_one (pj.1 * pj.1) (by positivity : 0 < 2 ^ B')
    rw [show (Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - cr * cr =
        ((Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) - ((pj.1 * pj.1 : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ)) /
          (2 : ℝ) ^ B' by dsimp only [cr]; push_cast; field_simp [ne_of_gt h2p]]
    rw [abs_div, abs_of_pos h2p]; exact div_le_div_of_nonneg_right h (le_of_lt h2p)
  have hss : |(Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - sr * sr| ≤ 1 / (2 : ℝ) ^ B' := by
    have h := abs_intFdiv_sub_div_le_one (pj.2 * pj.2) (by positivity : 0 < 2 ^ B')
    rw [show (Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - sr * sr =
        ((Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) - ((pj.2 * pj.2 : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ)) /
          (2 : ℝ) ^ B' by dsimp only [sr]; push_cast; field_simp [ne_of_gt h2p]]
    rw [abs_div, abs_of_pos h2p]; exact div_le_div_of_nonneg_right h (le_of_lt h2p)
  have h2cs : |(Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - 2 * cr * sr| ≤
      1 / (2 : ℝ) ^ B' := by
    have h := abs_intFdiv_sub_div_le_one ((pj.1 + pj.1) * pj.2) (by positivity : 0 < 2 ^ B')
    rw [show (Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - 2 * cr * sr =
        ((Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) -
          (((pj.1 + pj.1) * pj.2 : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ)) / (2 : ℝ) ^ B' by
      dsimp only [cr, sr]; push_cast; field_simp [ne_of_gt h2p]; ring]
    rw [abs_div, abs_of_pos h2p]; exact div_le_div_of_nonneg_right h (le_of_lt h2p)
  have hcos_step : |(pj1.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos (2 * φj)| ≤
      3 * (|cr - Real.cos φj| + |sr - Real.sin φj|) + 2 / (2 : ℝ) ^ B' := by
    have hcos2 : Real.cos (2 * φj) = Real.cos φj ^ 2 - Real.sin φj ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq φj]
    rw [hcos2]; dsimp only [pj1, sinCosDoubleStep]; rw [Int.cast_sub]
    have hsplit : ((Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) -
          (Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ)) / (2 : ℝ) ^ B' -
          (Real.cos φj ^ 2 - Real.sin φj ^ 2) =
        ((Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - cr * cr) -
        ((Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - sr * sr) +
        (cr + Real.cos φj) * (cr - Real.cos φj) -
        (sr + Real.sin φj) * (sr - Real.sin φj) := by ring
    rw [hsplit]
    have h1 : |(cr + Real.cos φj) * (cr - Real.cos φj)| ≤ 3 * |cr - Real.cos φj| := by
      rw [abs_mul]
      have hc3 : |cr + Real.cos φj| ≤ 3 :=
        le_trans (abs_add_le _ _) (by linarith [Real.abs_cos_le_one φj])
      exact mul_le_mul_of_nonneg_right hc3 (abs_nonneg _)
    have h2 : |(sr + Real.sin φj) * (sr - Real.sin φj)| ≤ 3 * |sr - Real.sin φj| := by
      rw [abs_mul]
      have hs3 : |sr + Real.sin φj| ≤ 3 :=
        le_trans (abs_add_le _ _) (by linarith [Real.abs_sin_le_one φj])
      exact mul_le_mul_of_nonneg_right hs3 (abs_nonneg _)
    have ht1 := abs_sub ((Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - cr * cr -
        ((Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - sr * sr) +
        (cr + Real.cos φj) * (cr - Real.cos φj)) ((sr + Real.sin φj) * (sr - Real.sin φj))
    have ht2 := abs_add_le ((Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - cr * cr -
        ((Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - sr * sr))
        ((cr + Real.cos φj) * (cr - Real.cos φj))
    have ht3 := abs_sub ((Int.fdiv (pj.1 * pj.1) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - cr * cr)
        ((Int.fdiv (pj.2 * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - sr * sr)
    have h2d : 1 / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = 2 / (2 : ℝ) ^ B' := by ring
    linarith
  have hsin_step : |(pj1.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin (2 * φj)| ≤
      4 * (|cr - Real.cos φj| + |sr - Real.sin φj|) + 1 / (2 : ℝ) ^ B' := by
    rw [Real.sin_two_mul]; dsimp only [pj1, sinCosDoubleStep]
    have hsplit : (Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' -
          2 * Real.sin φj * Real.cos φj =
        ((Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - 2 * cr * sr) +
        2 * cr * (sr - Real.sin φj) + 2 * Real.sin φj * (cr - Real.cos φj) := by ring
    rw [hsplit]
    have h1 : |2 * cr * (sr - Real.sin φj)| ≤ 4 * |sr - Real.sin φj| := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have : 2 * |cr| ≤ 4 := by linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have h2 : |2 * Real.sin φj * (cr - Real.cos φj)| ≤ 2 * |cr - Real.cos φj| := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have : 2 * |Real.sin φj| ≤ 2 := by linarith [Real.abs_sin_le_one φj]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have ht1 := abs_add_le
      (((Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - 2 * cr * sr) +
        2 * cr * (sr - Real.sin φj)) (2 * Real.sin φj * (cr - Real.cos φj))
    have ht2 := abs_add_le
      ((Int.fdiv ((pj.1 + pj.1) * pj.2) ((2 ^ B' : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B' - 2 * cr * sr)
      (2 * cr * (sr - Real.sin φj))
    linarith [abs_nonneg (cr - Real.cos φj)]
  have hsum3 : 2 / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = 3 / (2 : ℝ) ^ B' := by ring
  linarith

private lemma sinCosDoubleLoop_inv_aux (θ : ℤ) (B : ℕ) (p0 : ℤ × ℤ)
    (hbase0 : |(p0.1 : ℝ) / (2 : ℝ) ^ (scB' θ B) -
        Real.cos (((θ * ((2 ^ (scG θ B - scS θ B) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (scB' θ B))| +
      |(p0.2 : ℝ) / (2 : ℝ) ^ (scB' θ B) -
        Real.sin (((θ * ((2 ^ (scG θ B - scS θ B) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (scB' θ B))| ≤
      (2 : ℝ) ^ (-(B + 3 * scS θ B + 10 : ℤ))) :
    let s := scS θ B
    let g := scG θ B
    let B' := scB' θ B
    let y := θ * ((2 ^ (g - s) : ℕ) : ℤ)
    ∀ j ≤ s,
      let pj := sinCosDoubleLoop B' j p0
      let φj := ((y : ℝ) / (2 : ℝ) ^ B') * (2 : ℝ) ^ j
      |(pj.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos φj| + |(pj.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin φj| ≤
        (8 : ℝ) ^ j * (2 : ℝ) ^ (-(B + 3 * s + 10 : ℤ)) ∧
      pj.1.natAbs ≤ 2 ^ (B' + 1) ∧ pj.2.natAbs ≤ 2 ^ (B' + 1) := by
  intro s g B' y
  set r : ℝ := (y : ℝ) / (2 : ℝ) ^ B'
  set D : ℝ := (2 : ℝ) ^ (-(B + 3 * s + 10 : ℤ))
  have hDpos : 0 < D := by positivity
  have hbound_nat : ∀ (j : ℕ), j ≤ s → ∀ (p : ℤ × ℤ),
      |(p.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos (r * (2 : ℝ) ^ j)| +
      |(p.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin (r * (2 : ℝ) ^ j)| ≤ (8 : ℝ) ^ j * D →
      p.1.natAbs ≤ 2 ^ (B' + 1) ∧ p.2.natAbs ≤ 2 ^ (B' + 1) := by
    intro j hj p herr
    have h8j : (8 : ℝ) ^ j * D ≤ 1 := by
      have h8eq : (8 : ℝ) ^ j = (2 : ℝ) ^ ((3 * j : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_mul]; norm_num
      have hexp : ((3 * j : ℕ) : ℤ) + -(B + 3 * s + 10 : ℤ) ≤ 0 := by omega
      rw [h8eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) hexp) (by norm_num)
    have hc1 : |(p.1 : ℝ) / (2 : ℝ) ^ B'| ≤ 2 := by
      have h := abs_sub_abs_le_abs_sub ((p.1 : ℝ) / (2 : ℝ) ^ B') (Real.cos (r * (2 : ℝ) ^ j))
      have hcos := Real.abs_cos_le_one (r * (2 : ℝ) ^ j)
      linarith [abs_nonneg ((p.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin (r * (2 : ℝ) ^ j))]
    have hs1 : |(p.2 : ℝ) / (2 : ℝ) ^ B'| ≤ 2 := by
      have h := abs_sub_abs_le_abs_sub ((p.2 : ℝ) / (2 : ℝ) ^ B') (Real.sin (r * (2 : ℝ) ^ j))
      have hsin := Real.abs_sin_le_one (r * (2 : ℝ) ^ j)
      linarith [abs_nonneg ((p.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos (r * (2 : ℝ) ^ j))]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at hc1 hs1
    have hc' : (p.1.natAbs : ℝ) ≤ ((2 ^ (B' + 1) : ℕ) : ℝ) := by
      rw [int_natAbs_cast_real]; push_cast; rw [pow_succ]; linarith
    have hs' : (p.2.natAbs : ℝ) ≤ ((2 ^ (B' + 1) : ℕ) : ℝ) := by
      rw [int_natAbs_cast_real]; push_cast; rw [pow_succ]; linarith
    exact ⟨by exact_mod_cast hc', by exact_mod_cast hs'⟩
  have hbase : |(p0.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos (r * (2 : ℝ) ^ 0)| +
      |(p0.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin (r * (2 : ℝ) ^ 0)| ≤ (8 : ℝ) ^ 0 * D := by
    simp only [pow_zero, mul_one, one_mul]; exact hbase0
  have hstep_succ : ∀ (j : ℕ) (p : ℤ × ℤ),
      sinCosDoubleLoop B' (j + 1) p = sinCosDoubleStep B' (sinCosDoubleLoop B' j p) := by
    intro j; induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; exact ih _
  have hexp3 : (2 : ℤ) - (B' : ℤ) ≤ -(B + 3 * s + 10 : ℤ) := by
    clear p0 hbase0 hbase hbound_nat hstep_succ r D hDpos y
    dsimp only [B', scB', g, scG]; omega
  intro j hj
  induction j with
  | zero => exact ⟨hbase, hbound_nat 0 hj p0 hbase⟩
  | succ j ih =>
    have hj' : j ≤ s := by omega
    have hprev := ih hj'
    set pj := sinCosDoubleLoop B' j p0
    set φj := r * (2 : ℝ) ^ j
    have hφ2 : r * (2 : ℝ) ^ (j + 1) = 2 * φj := by dsimp only [φj]; rw [pow_succ]; ring
    have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
    have h8j : (8 : ℝ) ^ j * D ≤ 1 := by
      have h8eq : (8 : ℝ) ^ j = (2 : ℝ) ^ ((3 * j : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_mul]; norm_num
      have hexp : ((3 * j : ℕ) : ℤ) + -(B + 3 * s + 10 : ℤ) ≤ 0 := by omega
      rw [h8eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) hexp) (by norm_num)
    have hcr_le : |(pj.1 : ℝ) / (2 : ℝ) ^ B'| ≤ 2 := by
      have h := abs_sub_abs_le_abs_sub ((pj.1 : ℝ) / (2 : ℝ) ^ B') (Real.cos φj)
      have hcos := Real.abs_cos_le_one φj
      linarith [hprev.1, abs_nonneg ((pj.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin φj)]
    have hsr_le : |(pj.2 : ℝ) / (2 : ℝ) ^ B'| ≤ 2 := by
      have h := abs_sub_abs_le_abs_sub ((pj.2 : ℝ) / (2 : ℝ) ^ B') (Real.sin φj)
      have hsin := Real.abs_sin_le_one φj
      linarith [hprev.1, abs_nonneg ((pj.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos φj)]
    have hstep := sinCosDoubleStep_err B' pj φj hcr_le hsr_le
    have h3_le : 3 / (2 : ℝ) ^ B' ≤ (8 : ℝ) ^ j * D := by
      calc 3 / (2 : ℝ) ^ B' ≤ 4 / (2 : ℝ) ^ B' := div_le_div_of_nonneg_right (by norm_num) (le_of_lt h2p)
        _ = (2 : ℝ) ^ ((2 : ℤ) - (B' : ℤ)) := by
            rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
        _ ≤ D := zpow_le_zpow_right₀ (by norm_num) hexp3
        _ ≤ (8 : ℝ) ^ j * D := by
            have h18 : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            nlinarith
    have herr_next : |((sinCosDoubleLoop B' (j + 1) p0).1 : ℝ) / (2 : ℝ) ^ B' - Real.cos (r * (2 : ℝ) ^ (j + 1))| +
        |((sinCosDoubleLoop B' (j + 1) p0).2 : ℝ) / (2 : ℝ) ^ B' - Real.sin (r * (2 : ℝ) ^ (j + 1))| ≤
        (8 : ℝ) ^ (j + 1) * D := by
      rw [hstep_succ j p0, hφ2]
      have hpow : (8 : ℝ) ^ (j + 1) * D = 7 * ((8 : ℝ) ^ j * D) + (8 : ℝ) ^ j * D := by
        rw [pow_succ]; ring
      rw [hpow]; linarith [hprev.1]
    exact ⟨herr_next, hbound_nat (j + 1) hj _ herr_next⟩

/-- Error and uniform magnitude invariant for the `s` double-angle steps of `sinCosFixed`. -/
lemma sinCosDoubleLoop_inv (θ : ℤ) (B : ℕ) :
    let s := scS θ B
    let g := scG θ B
    let B' := scB' θ B
    let K := scK θ B
    let y := θ * ((2 ^ (g - s) : ℕ) : ℤ)
    let p0 := sinCosTaylorLoop y B' K 0 0 ((2 ^ B' : ℕ) : ℤ) 0
    ∀ j ≤ s,
      let pj := sinCosDoubleLoop B' j p0
      let φj := ((y : ℝ) / (2 : ℝ) ^ B') * (2 : ℝ) ^ j
      |(pj.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos φj| + |(pj.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin φj| ≤
        (8 : ℝ) ^ j * (2 : ℝ) ^ (-(B + 3 * s + 10 : ℤ)) ∧
      pj.1.natAbs ≤ 2 ^ (B' + 1) ∧ pj.2.natAbs ≤ 2 ^ (B' + 1) :=
  sinCosDoubleLoop_inv_aux θ B _ (sinCosTaylor_base_err θ B)

theorem sinCosFixed_cos_spec (θ : ℤ) (B : ℕ) :
    |((sinCosFixed θ B).1 : ℝ) / (2 : ℝ) ^ B - Real.cos ((θ : ℝ) / (2 : ℝ) ^ B)| ≤
      (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold sinCosFixed; dsimp only
  apply roundHalfUp_err_le (g := scG θ B)
  have hB' : B + scG θ B = scB' θ B := rfl; rw [hB']
  have hinv := (sinCosDoubleLoop_inv θ B (scS θ B) le_rfl).1
  rw [(sc_reduced_bound θ B).2] at hinv
  have h8 : (8 : ℝ) ^ scS θ B * (2 : ℝ) ^ (-(B + 3 * scS θ B + 10 : ℤ)) ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
    rw [show (8 : ℝ) ^ scS θ B = (2 : ℝ) ^ ((3 * scS θ B : ℕ) : ℤ) by
          rw [zpow_natCast, pow_mul]; norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) ^ (-(B : ℤ)) / 2 = (2 : ℝ) ^ (-(B : ℤ) - 1) by
          rw [zpow_sub₀ (by norm_num), zpow_one]]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  linarith [abs_nonneg (((sinCosDoubleLoop (scB' θ B) (scS θ B)
    (sinCosTaylorLoop (θ * ((2 ^ (scG θ B - scS θ B) : ℕ) : ℤ)) (scB' θ B) (scK θ B) 0 0
      ((2 ^ scB' θ B : ℕ) : ℤ) 0)).2 : ℝ) / (2 : ℝ) ^ scB' θ B - Real.sin ((θ : ℝ) / (2 : ℝ) ^ B))]

theorem sinCosFixed_sin_spec (θ : ℤ) (B : ℕ) :
    |((sinCosFixed θ B).2 : ℝ) / (2 : ℝ) ^ B - Real.sin ((θ : ℝ) / (2 : ℝ) ^ B)| ≤
      (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold sinCosFixed; dsimp only
  apply roundHalfUp_err_le (g := scG θ B)
  have hB' : B + scG θ B = scB' θ B := rfl; rw [hB']
  have hinv := (sinCosDoubleLoop_inv θ B (scS θ B) le_rfl).1
  rw [(sc_reduced_bound θ B).2] at hinv
  have h8 : (8 : ℝ) ^ scS θ B * (2 : ℝ) ^ (-(B + 3 * scS θ B + 10 : ℤ)) ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
    rw [show (8 : ℝ) ^ scS θ B = (2 : ℝ) ^ ((3 * scS θ B : ℕ) : ℤ) by
          rw [zpow_natCast, pow_mul]; norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) ^ (-(B : ℤ)) / 2 = (2 : ℝ) ^ (-(B : ℤ) - 1) by
          rw [zpow_sub₀ (by norm_num), zpow_one]]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  linarith [abs_nonneg (((sinCosDoubleLoop (scB' θ B) (scS θ B)
    (sinCosTaylorLoop (θ * ((2 ^ (scG θ B - scS θ B) : ℕ) : ℤ)) (scB' θ B) (scK θ B) 0 0
      ((2 ^ scB' θ B : ℕ) : ℤ) 0)).1 : ℝ) / (2 : ℝ) ^ scB' θ B - Real.cos ((θ : ℝ) / (2 : ℝ) ^ B))]

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
