import PrimeDirichletTM2.AffineCounting.CoupledBoxCircuitTM2
import PrimeDirichletTM2.BTNEngine.QuadratureMachine
import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers
import PrimeDirichletTM2.QuadratureMath.RotatedQuadrature

/-!
# Mathematical Core & Wire Alignment for Coupled `r`-Form Evaluation (`CoupledEvalMath`)

Formalizes the first half of the mathematical foundation of Paper Lemma 11 (`lem:coupled-eval`)
for fixed `r ≥ 1`:

1. **Uniform parameters & bitmasks**: `coupledM'`, `coupledPquad`, `coupledP1mc`, `coupledP0`,
   `coupledPfac`, `coupledShiftE`, `coupledShiftEMax`, `maskOfNat`, `maskCard`, `activeFinset`,
   and elementary growth lemma `pow10_le_two_pow`.
2. **Recursive quadrature-tuple indexing**: `coupledQuadCardAux`, `coupledQuadTotalCard`,
   `coupledQuadWeightsAux`, `coupledQuadScalarAux`, `gMul`, exact bijection `coupledQuadEquiv`,
   and cardinality bounds (`coupledQuadTotalCard_pos`, `coupledQuadTotalCard_le_poly`,
   `coupledQuadTotalCard_le_two_pow`).
3. **Bitwise wire alignment for `coupledBoxDesignatedWires`**: `coupledTrueWeight`,
   `coupledBox_prod_eq_quad`, `coupledBox_quadTrueWeight_prod_norm_le`,
   `coupledQuadWeightsAux_hRound`, and `coupledQuadScalarAux_complex_eq`.
-/

open scoped Classical BigOperators ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Uniform Parameters, Bitmasks, and Elementary Growth Bounds -/

/-- Uniform bit-width padding `M' = x.M + 1 + M₀` for `CoupledEvalInput r` (matches
`coupledEvalToEmptyInst`). -/
def coupledM' {r : ℕ} (M₀ : ℕ) (x : AffineSpec r) : ℕ := x.M + 1 + M₀

/-- Quadrature precision `P_quad = 10 * r * M'` per active coordinate. -/
def coupledPquad (r M' : ℕ) : ℕ := 10 * r * M'

/-- Matrix-chain target precision `P₁ = 20 * r * M'` (`C₃ = 20`). -/
def coupledP1mc (r M' : ℕ) : ℕ := 20 * r * M'

/-- Matrix-chain wire-rounding precision `P₀(r, k, M')` for `k` active coordinates (`C₁ = 3, C₂ = 840`). -/
def coupledP0 (r k M' : ℕ) : ℕ := mcP0 r 3 840 M' (4 * k * M') (20 * r * M')

/-- Per-coordinate outer-scalar precision `P_fac = (840 * r + 30) * r * M'`. -/
def coupledPfac (r M' : ℕ) : ℕ := (840 * r + 30) * r * M'

/-- Binary scale exponent `E_I = k * P_fac + (4 * k * M') * P₀(r, k, M')` for a subset of size `k`. -/
def coupledShiftE (r k M' : ℕ) : ℕ := k * coupledPfac r M' + (4 * k * M') * coupledP0 r k M'

/-- Common target binary scale exponent `E_* = coupledShiftE r r M'` across all non-empty subsets. -/
def coupledShiftEMax (r M' : ℕ) : ℕ := coupledShiftE r r M'

/-- Number of active coordinates in `mask : Fin r → Bool`. -/
def maskCard {r : ℕ} (mask : Fin r → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin r)).filter (fun i => mask i = true)).card

/-- Active coordinate finset of `mask : Fin r → Bool`. -/
def activeFinset {r : ℕ} (mask : Fin r → Bool) : Finset (Fin r) :=
  (Finset.univ : Finset (Fin r)).filter (fun i => mask i = true)

/-- Bitmask `Fin r → Bool` decoded from a natural number `m` (`1 ≤ m < 2^r`). -/
def maskOfNat (r m : ℕ) : Fin r → Bool := fun i => m.testBit i.val

lemma maskCard_le {r : ℕ} (mask : Fin r → Bool) : maskCard mask ≤ r := by
  unfold maskCard
  calc ((Finset.univ : Finset (Fin r)).filter _).card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_filter_le _ _
    _ = r := by simp

lemma maskCard_pos_of_nonempty {r : ℕ} {mask : Fin r → Bool} (h : ∃ i, mask i = true) :
    1 ≤ maskCard mask := by
  rcases h with ⟨i, hi⟩
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma testBit_log2_self {m : ℕ} (hm : 1 ≤ m) : m.testBit (Nat.log 2 m) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hpos : 0 < 2 ^ Nat.log 2 m := Nat.two_pow_pos _
  have hq1 : 1 ≤ m / 2 ^ Nat.log 2 m := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
  have hq2 : m / 2 ^ Nat.log 2 m < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ'] at h2; omega)
  have hq : m / 2 ^ Nat.log 2 m = 1 := by omega
  simp [hq]

lemma maskOfNat_nonempty {r m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ r) :
    ∃ i : Fin r, maskOfNat r m i = true := by
  have hlog : Nat.log 2 m < r := Nat.log_lt_of_lt_pow (by omega) hm2
  exact ⟨⟨Nat.log 2 m, hlog⟩, testBit_log2_self hm1⟩

lemma listOfFn_maskOfNat (r m : ℕ) : List.ofFn (maskOfNat r m) = fixedWidthBits r m := by
  apply List.ext_getElem (by simp [fixedWidthBits])
  intro i hi1 hi2
  simp [maskOfNat, fixedWidthBits]

private lemma testBit_add_of_disjoint :
    ∀ (k a b : ℕ), (∀ j, (a.testBit j && b.testBit j) = false) →
      (a + b).testBit k = (a.testBit k || b.testBit k) := by
  intro k
  induction k with
  | zero =>
    intro a b hdisj
    have h0 := hdisj 0
    simp only [Nat.testBit_zero] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp_all [Nat.add_mod]
  | succ k ih =>
    intro a b hdisj
    have h0 := hdisj 0
    have hcarry : (a + b) / 2 = a / 2 + b / 2 := by
      have ha_le : a % 2 + b % 2 ≤ 1 := by
        by_contra hgt
        have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        simp [Nat.testBit_zero, ha1, hb1] at h0
      omega
    rw [Nat.testBit_succ, hcarry, Nat.testBit_succ, Nat.testBit_succ]
    refine ih (a / 2) (b / 2) fun j => ?_
    simpa [Nat.testBit_succ] using hdisj (j + 1)

lemma activeFinset_maskOfNat_bij (r : ℕ) :
    ∀ S : Finset (Fin r), S.Nonempty →
      ∃! m : ℕ, 1 ≤ m ∧ m < 2 ^ r ∧ activeFinset (maskOfNat r m) = S := by
  intro S hS
  let m := ∑ i ∈ S, 2 ^ i.val
  have hm_bits : ∀ i : Fin r, m.testBit i.val = decide (i ∈ S) := by
    have hgen : ∀ (T : Finset (Fin r)) (k : ℕ),
        (∑ j ∈ T, 2 ^ j.val).testBit k = decide (∃ j ∈ T, j.val = k) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro k; simp
      | insert a T ha ih =>
        intro k
        rw [Finset.sum_insert ha]
        have hdisj : ∀ j, ((2 ^ a.val).testBit j && (∑ x ∈ T, 2 ^ x.val).testBit j) = false := by
          intro j
          by_cases hja : j = a.val
          · subst hja
            rw [ih a.val]
            have hnot : ¬ ∃ x ∈ T, x.val = a.val := fun ⟨x, hxT, hxa⟩ => ha (Fin.ext hxa ▸ hxT)
            simp [hnot]
          · have hne : a.val ≠ j := Ne.symm hja
            simp [hne]
        rw [testBit_add_of_disjoint k _ _ hdisj, Nat.testBit_two_pow, ih k]
        by_cases hka : a.val = k
        · subst hka; simp
        · simp [hka]
    intro i
    rw [hgen S i.val]
    by_cases hi : i ∈ S
    · simp only [hi, decide_true]; exact decide_eq_true ⟨i, hi, rfl⟩
    · simp only [hi, decide_false]
      exact decide_eq_false (fun ⟨j, hj, hji⟩ => hi (Fin.ext hji ▸ hj))
  have hm1 : 1 ≤ m := by
    rcases hS with ⟨i, hi⟩
    have hle : 2 ^ i.val ≤ m :=
      Finset.single_le_sum (f := fun j : Fin r => 2 ^ j.val) (fun _ _ => Nat.zero_le _) hi
    exact le_trans (Nat.one_le_pow i.val 2 (by decide)) hle
  have hm2 : m < 2 ^ r := by
    calc m = ∑ i ∈ S, 2 ^ i.val := rfl
      _ ≤ ∑ i : Fin r, 2 ^ i.val := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ k ∈ Finset.range r, 2 ^ k := Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) r
      _ = 2 ^ r - 1 := by
          have := Nat.geomSum_eq (by decide : 2 ≤ 2) r
          simpa using this
      _ < 2 ^ r := Nat.sub_lt (Nat.two_pow_pos r) (by decide)
  have hact : activeFinset (maskOfNat r m) = S := by
    ext i
    unfold activeFinset maskOfNat
    rw [Finset.mem_filter]
    simp [hm_bits i]
  refine ⟨m, ⟨hm1, hm2, hact⟩, fun m' ⟨_, hm'2, hact'⟩ => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hkr : k < r
  · let i : Fin r := ⟨k, hkr⟩
    have h1 : m'.testBit k = true ↔ i ∈ S := by
      rw [← hact']; unfold activeFinset maskOfNat; rw [Finset.mem_filter]; simp [i]
    have h2 : m.testBit k = true ↔ i ∈ S := by
      rw [← hact]; unfold activeFinset maskOfNat; rw [Finset.mem_filter]; simp [i]
    cases hb1 : m'.testBit k <;> cases hb2 : m.testBit k <;> simp_all
  · have hlt1 : m' < 2 ^ k := lt_of_lt_of_le hm'2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : m < 2 ^ k := lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

lemma coupledP0_mono {r k₁ k₂ M' : ℕ} (hk : k₁ ≤ k₂) :
    coupledP0 r k₁ M' ≤ coupledP0 r k₂ M' := by
  unfold coupledP0 mcP0
  have h1 : 2 * (4 * k₁ * M') ≤ 2 * (4 * k₂ * M') := by nlinarith
  have h2 := Nat.clog_mono_right 2 h1
  omega

lemma coupledShiftE_le_max {r k M' : ℕ} (hk : k ≤ r) :
    coupledShiftE r k M' ≤ coupledShiftEMax r M' := by
  unfold coupledShiftEMax coupledShiftE
  have h1 : k * coupledPfac r M' ≤ r * coupledPfac r M' := Nat.mul_le_mul_right _ hk
  have h2 : 4 * k * M' ≤ 4 * r * M' := by nlinarith
  have h3 := coupledP0_mono (r := r) (M' := M') hk
  have h4 : 4 * k * M' * coupledP0 r k M' ≤ 4 * r * M' * coupledP0 r r M' := Nat.mul_le_mul h2 h3
  omega

lemma coupledShiftEMax_le {r M' : ℕ} (hr : 1 ≤ r) (hM' : 16 ≤ M') :
    coupledShiftEMax r M' ≤ (8000 * r + 2000) * (r * M') ^ 2 := by
  have hs2 : 2 ≤ r * M' := by nlinarith
  have hP0 := (mcPRec_le (r := r) (C₁ := 3) (C₂ := 840) (C₃ := 20)
    (M := M') (K := 4 * r * M') (P₁ := 20 * r * M') (s := r * M')
    hr le_rfl (by nlinarith) le_rfl hs2).1
  unfold coupledShiftEMax coupledShiftE coupledPfac coupledP0
  have h1 : r * ((840 * r + 30) * r * M') ≤ (840 * r + 30) * (r * M') ^ 2 := by
    have hrM : r ≤ r * M' := Nat.le_mul_of_pos_right r (by omega)
    have hmul : r * ((840 * r + 30) * r * M') = (840 * r + 30) * (r * (r * M')) := by ring
    have hsq : (r * M') ^ 2 = (r * M') * (r * M') := sq _
    rw [hmul, hsq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrM)
  have h2 : 4 * r * M' * mcP0 r 3 840 M' (4 * r * M') (20 * r * M') ≤
      4 * (20 + (3 + 2 * 840 + 10) * r + 16) * (r * M') ^ 2 := by
    calc 4 * r * M' * mcP0 r 3 840 M' (4 * r * M') (20 * r * M')
        ≤ (4 * r * M') * ((20 + (3 + 2 * 840 + 10) * r + 16) * (r * M')) :=
          Nat.mul_le_mul_left (4 * r * M') hP0
      _ = 4 * (20 + (3 + 2 * 840 + 10) * r + 16) * (r * M') ^ 2 := by ring
  have hcoeff : (840 * r + 30) + 4 * (20 + (3 + 2 * 840 + 10) * r + 16) ≤ 8000 * r + 2000 := by omega
  have hsum : (840 * r + 30) * (r * M') ^ 2 + 4 * (20 + (3 + 2 * 840 + 10) * r + 16) * (r * M') ^ 2 =
      ((840 * r + 30) + 4 * (20 + (3 + 2 * 840 + 10) * r + 16)) * (r * M') ^ 2 := by ring
  exact le_trans (Nat.add_le_add h1 h2) (by rw [hsum]; exact Nat.mul_le_mul_right _ hcoeff)

/-- Elementary growth bound: `n^10 ≤ 2^n` for all `n ≥ 64`. -/
lemma pow10_le_two_pow {n : ℕ} (hn : 64 ≤ n) : n ^ 10 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 1) ^ 10 ≤ 2 * m ^ 10 := by
      have h16 : 16 * (m + 1) ≤ 17 * m := by omega
      have h17 : 17 ^ 10 ≤ 2 * 16 ^ 10 := by decide
      have hmul : 16 ^ 10 * (m + 1) ^ 10 ≤ 16 ^ 10 * (2 * m ^ 10) := by
        calc 16 ^ 10 * (m + 1) ^ 10 = (16 * (m + 1)) ^ 10 := (Nat.mul_pow 16 (m + 1) 10).symm
          _ ≤ (17 * m) ^ 10 := Nat.pow_le_pow_left h16 10
          _ = 17 ^ 10 * m ^ 10 := Nat.mul_pow 17 m 10
          _ ≤ (2 * 16 ^ 10) * m ^ 10 := Nat.mul_le_mul_right _ h17
          _ = 16 ^ 10 * (2 * m ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    calc (m + 1) ^ 10 ≤ 2 * m ^ 10 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

/-! ## Section 2: Recursive Quadrature-Tuple Indexing, Weights & Exact Gaussian Product -/

/-- Exact Gaussian integer product `(a + i b) * (c + i d)`. -/
def gMul (x y : IntPair) : IntPair :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

lemma roundedWeightOfPair_gMul (B₁ B₂ : ℕ) (x y : IntPair) :
    roundedWeightOfPair (B₁ + B₂) (gMul x y) =
      roundedWeightOfPair B₁ x * roundedWeightOfPair B₂ y := by
  unfold roundedWeightOfPair gMul
  have h2 : ((2 : ℝ) ^ (B₁ + B₂) : ℂ) = ((2 : ℝ) ^ B₁ : ℂ) * ((2 : ℝ) ^ B₂ : ℂ) := by
    norm_cast; exact pow_add 2 B₁ B₂
  rw [h2, div_mul_div_comm]
  congr 1
  push_cast
  linear_combination -Complex.I_sq * (x.2 : ℂ) * (y.2 : ℂ)

/-- Recursive total quadrature-tuple cardinality over coordinates `0 .. k - 1`. -/
def coupledQuadCardAux (mask : List Bool) (ℓds : List ℕ) (P_quad : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let prev := coupledQuadCardAux mask ℓds P_quad k
    let c := if mask.getD k false then quadTupleCard (ℓds.getD k 0) P_quad else 1
    prev * c

/-- Total quadrature-tuple cardinality across all active coordinates of `mask`. -/
def coupledQuadTotalCard {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ) : ℕ :=
  coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad r

lemma coupledQuadCardAux_eq_prod {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad k =
        ∏ i : Fin k, if mask ⟨i.val, by omega⟩ then quadTupleCard (ℓd ⟨i.val, by omega⟩) P_quad else 1
  | 0, _ => by simp [coupledQuadCardAux]
  | k + 1, hk => by
    simp only [coupledQuadCardAux]
    rw [coupledQuadCardAux_eq_prod mask ℓd P_quad k (by omega), Fin.prod_univ_castSucc]
    have hm : (List.ofFn mask).getD k false = mask ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hl : (List.ofFn ℓd).getD k 0 = ℓd ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [hm, hl]; rfl

lemma coupledQuadTotalCard_eq_prod {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ) :
    coupledQuadTotalCard mask ℓd P_quad =
      ∏ i : Fin r, if mask i then quadTupleCard (ℓd i) P_quad else 1 := by
  simpa [coupledQuadTotalCard] using coupledQuadCardAux_eq_prod mask ℓd P_quad r le_rfl

lemma quadTupleCard_pos_of_ge1 {ℓ_d P₁ : ℕ} (hP : 1 ≤ P₁) : 1 ≤ quadTupleCard ℓ_d P₁ := by
  unfold quadTupleCard phaseTupleCard logTupleCard cauchyL1 laplaceL0
  have h1 : 1 ≤ 24 * P₁ := by omega
  have h2 : 1 ≤ 4 * P₁ ^ 2 := by nlinarith
  have h3 : 1 ≤ ℓ_d + 2 := by omega
  exact Nat.mul_pos (Nat.mul_pos h1 (Nat.mul_pos h3 h2))
    (Nat.mul_pos (Nat.mul_pos h1 h2) (Nat.mul_pos h1 h2))

lemma coupledQuadTotalCard_pos {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) {P_quad : ℕ}
    (hP : 1 ≤ P_quad) : 1 ≤ coupledQuadTotalCard mask ℓd P_quad := by
  rw [coupledQuadTotalCard_eq_prod]
  exact Finset.one_le_prod fun i _ => by
    split_ifs
    · exact quadTupleCard_pos_of_ge1 hP
    · exact le_rfl

lemma quadTupleCard_le_coupled_poly {r M' ℓ_d : ℕ} (hr : 1 ≤ r) (hM' : 16 ≤ M') (hℓ : ℓ_d < M') :
    quadTupleCard ℓ_d (coupledPquad r M') ≤ 2 * 10 ^ 16 * (r * M') ^ 10 := by
  have hcard : quadTupleCard ℓ_d (coupledPquad r M') = Fintype.card (QuadTuple ℓ_d (coupledPquad r M')) := by
    rw [← Fintype.card_fin (quadTupleCard ℓ_d (coupledPquad r M'))]
    exact Fintype.card_congr (quadTupleEquivIdx ℓ_d (coupledPquad r M'))
  rw [hcard]
  have h1 := rotatedQuadrature_card_le (M := M') hℓ (by omega) (P₁ := coupledPquad r M')
  have hMr : M' ≤ r * M' := Nat.le_mul_of_pos_left M' hr
  calc Fintype.card (QuadTuple ℓ_d (coupledPquad r M'))
      ≤ 1769472 * M' * (10 * (r * M')) ^ 9 := by simpa [coupledPquad, mul_assoc] using h1
    _ ≤ 1769472 * (r * M') * (10 * (r * M')) ^ 9 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMr)
    _ = 1769472 * 10 ^ 9 * (r * M') ^ 10 := by ring
    _ ≤ 2 * 10 ^ 16 * (r * M') ^ 10 := Nat.mul_le_mul_right _ (by decide)

lemma quadTupleCard_le_two_pow_three_mul {r M' ℓ_d : ℕ} (hM' : 1024 ≤ M')
    (hrM : 16 * r ≤ M') (hℓ : ℓ_d < M') :
    quadTupleCard ℓ_d (coupledPquad r M') ≤ 2 ^ (3 * M') := by
  have hcard : quadTupleCard ℓ_d (coupledPquad r M') = Fintype.card (QuadTuple ℓ_d (coupledPquad r M')) := by
    rw [← Fintype.card_fin (quadTupleCard ℓ_d (coupledPquad r M'))]
    exact Fintype.card_congr (quadTupleEquivIdx ℓ_d (coupledPquad r M'))
  rw [hcard]
  have h1 := rotatedQuadrature_card_le (M := M') hℓ (by omega) (P₁ := coupledPquad r M')
  have hconst : 1769472 * 10 ^ 9 ≤ 2 ^ M' :=
    le_trans (by decide : 1769472 * 10 ^ 9 ≤ 2 ^ 51) (Nat.pow_le_pow_right (by decide) (by omega))
  have hr9 : r ^ 9 ≤ 2 ^ M' := by
    calc r ^ 9 ≤ (2 ^ r) ^ 9 := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) 9
      _ = 2 ^ (9 * r) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ M' := Nat.pow_le_pow_right (by decide) (by omega)
  have hM10 : M' ^ 10 ≤ 2 ^ M' := pow10_le_two_pow (by omega)
  have heq : 1769472 * M' * (10 * r * M') ^ 9 = (1769472 * 10 ^ 9) * r ^ 9 * M' ^ 10 := by ring
  calc Fintype.card (QuadTuple ℓ_d (coupledPquad r M'))
      ≤ (1769472 * 10 ^ 9) * r ^ 9 * M' ^ 10 := by simpa only [coupledPquad, heq] using h1
    _ ≤ 2 ^ M' * 2 ^ M' * 2 ^ M' := Nat.mul_le_mul (Nat.mul_le_mul hconst hr9) hM10
    _ = 2 ^ (3 * M') := by rw [← pow_add, ← pow_add]; congr 1; omega

lemma coupledQuadTotalCard_le_poly {r M' : ℕ} (hr : 1 ≤ r) (hM' : 16 ≤ M')
    (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (hℓ : ∀ i, ℓd i < M') :
    coupledQuadTotalCard mask ℓd (coupledPquad r M') ≤ (2 * 10 ^ 16) ^ r * (r * M') ^ (10 * r) := by
  rw [coupledQuadTotalCard_eq_prod]
  calc ∏ i : Fin r, (if mask i then quadTupleCard (ℓd i) (coupledPquad r M') else 1)
      ≤ ∏ _i : Fin r, (2 * 10 ^ 16 * (r * M') ^ 10) := by
        refine Finset.prod_le_prod fun i _ => ?_
        split_ifs
        · exact quadTupleCard_le_coupled_poly hr hM' (hℓ i)
        · exact Nat.mul_pos (by decide) (Nat.pow_pos (by nlinarith))
    _ = (2 * 10 ^ 16 * (r * M') ^ 10) ^ r := by simp
    _ = (2 * 10 ^ 16) ^ r * (r * M') ^ (10 * r) := by rw [Nat.mul_pow, ← pow_mul]

lemma coupledQuadTotalCard_le_two_pow {r M' : ℕ} (hM' : 1024 ≤ M')
    (hrM : 16 * r ≤ M') (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (hℓ : ∀ i, ℓd i < M') :
    coupledQuadTotalCard mask ℓd (coupledPquad r M') ≤ 2 ^ (3 * r * M') := by
  rw [coupledQuadTotalCard_eq_prod]
  calc ∏ i : Fin r, (if mask i then quadTupleCard (ℓd i) (coupledPquad r M') else 1)
      ≤ ∏ _i : Fin r, (2 ^ (3 * M')) := by
        refine Finset.prod_le_prod fun i _ => ?_
        split_ifs
        · exact quadTupleCard_le_two_pow_three_mul hM' hrM (hℓ i)
        · exact Nat.one_le_pow _ _ (by decide)
    _ = (2 ^ (3 * M')) ^ r := by simp
    _ = 2 ^ (3 * r * M') := by rw [← pow_mul]; congr 1; ring

/-- Active-coordinate quadrature tuple family `Π i ∈ active, QuadTuple (ℓd i) P_quad`. -/
abbrev CoupledQuadTuple {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ) :=
  (i : { i : Fin r // mask i = true }) → QuadTuple (ℓd i.val) P_quad

/-- Mixed-radix bijection between `Fin (coupledQuadCardAux ... k)` and per-coordinate
`Fin (if mask i then quadTupleCard (ℓd i) P_quad else 1)` over `i : Fin k`. -/
def coupledQuadFinEquivAux {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      Fin (coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad k) ≃
        ((i : Fin k) → Fin (if mask ⟨i.val, by omega⟩ then quadTupleCard (ℓd ⟨i.val, by omega⟩) P_quad else 1))
  | 0, _ =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, by simp [coupledQuadCardAux]⟩
      left_inv := fun x => by
        apply Fin.ext; dsimp only
        have hx : x.val < 1 := by simpa [coupledQuadCardAux] using x.isLt
        omega
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | k + 1, hk =>
    let c := if mask ⟨k, hk⟩ then quadTupleCard (ℓd ⟨k, hk⟩) P_quad else 1
    have hm : (List.ofFn mask).getD k false = mask ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hl : (List.ofFn ℓd).getD k 0 = ℓd ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hcardEq : coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad (k + 1) =
        coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad k * c := by
      simp only [coupledQuadCardAux, hm, hl, c]
    let ePrev := coupledQuadFinEquivAux mask ℓd P_quad k (by omega)
    let eProd : Fin (coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad (k + 1)) ≃
        Fin (coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad k) × Fin c :=
      (finCongr hcardEq).trans finProdFinEquiv.symm
    { toFun := fun idx i =>
        if hi : i.val < k then ePrev (eProd idx).1 ⟨i.val, hi⟩
        else
          have heq : i.val = k := by have := i.isLt; omega
          ⟨(eProd idx).2.val, by simpa only [heq] using (eProd idx).2.isLt⟩
      invFun := fun f =>
        eProd.symm (ePrev.symm (fun i => f ⟨i.val, by omega⟩), f ⟨k, by omega⟩)
      left_inv := fun idx => by
        have h1 : (fun i : Fin k => if hi : i.val < k then ePrev (eProd idx).1 ⟨i.val, hi⟩
            else ⟨(eProd idx).2.val, by have := i.isLt; omega⟩) = ePrev (eProd idx).1 := by
          funext i; simp [i.isLt]
        have h2 : (if hi : k < k then ePrev (eProd idx).1 ⟨k, hi⟩
            else ⟨(eProd idx).2.val, (eProd idx).2.isLt⟩) = (eProd idx).2 := by simp
        dsimp only
        rw [h1, h2, ePrev.symm_apply_apply, Prod.mk.eta, eProd.symm_apply_apply]
      right_inv := fun f => by
        funext i
        dsimp only
        rw [eProd.apply_symm_apply]
        dsimp only
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte, ePrev.apply_symm_apply]
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          simp only [hi, ↓reduceDIte]
          cases heq
          rfl }

lemma coupledQuadFinEquivAux_last {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ)
    (k : ℕ) (hk : k + 1 ≤ r)
    (idx : Fin (coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad (k + 1))) :
    let c := if mask ⟨k, hk⟩ then quadTupleCard (ℓd ⟨k, hk⟩) P_quad else 1
    (coupledQuadFinEquivAux mask ℓd P_quad (k + 1) hk idx ⟨k, Nat.lt_succ_self k⟩).val = idx.val % c ∧
    ∀ i : Fin k,
      (coupledQuadFinEquivAux mask ℓd P_quad (k + 1) hk idx ⟨i.val, by omega⟩).val =
        (coupledQuadFinEquivAux mask ℓd P_quad k (by omega)
          ⟨idx.val / c, by
            have hm : (List.ofFn mask).getD k false = mask ⟨k, hk⟩ := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
            have hl : (List.ofFn ℓd).getD k 0 = ℓd ⟨k, hk⟩ := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
            have hlt : idx.val < coupledQuadCardAux (List.ofFn mask) (List.ofFn ℓd) P_quad k * c := by
              have h0 := idx.isLt
              simp only [coupledQuadCardAux, hm, hl] at h0
              exact h0
            have hcpos : 0 < c := by
              by_cases h0 : c = 0
              · rw [h0, mul_zero] at hlt; omega
              · omega
            exact (Nat.div_lt_iff_lt_mul hcpos).mpr hlt⟩ i).val := by
  intro c
  simp only [coupledQuadFinEquivAux, Equiv.coe_fn_mk, lt_irrefl, ↓reduceDIte, Equiv.trans_apply,
    finCongr_apply, finProdFinEquiv_symm_apply]
  refine ⟨rfl, fun i => ?_⟩
  simp only [i.isLt, ↓reduceDIte]
  rfl

/-- Canonical bijection `Fin (coupledQuadTotalCard mask ℓd P_quad) ≃ CoupledQuadTuple mask ℓd P_quad`. -/
def coupledQuadEquiv {r : ℕ} (mask : Fin r → Bool) (ℓd : Fin r → ℕ) (P_quad : ℕ) :
    Fin (coupledQuadTotalCard mask ℓd P_quad) ≃ CoupledQuadTuple mask ℓd P_quad :=
  let eFin : Fin (coupledQuadTotalCard mask ℓd P_quad) ≃
      ((i : Fin r) → Fin (if mask i then quadTupleCard (ℓd i) P_quad else 1)) :=
    coupledQuadFinEquivAux mask ℓd P_quad r le_rfl
  { toFun := fun idx i =>
      quadTupleEquivIdx (ℓd i.val) P_quad ⟨(eFin idx i.val).val, by
        have h := (eFin idx i.val).isLt; simpa [i.property] using h⟩
    invFun := fun σ =>
      eFin.symm fun i =>
        if h : mask i = true then
          ⟨((quadTupleEquivIdx (ℓd i) P_quad).symm (σ ⟨i, h⟩)).val, by
            simpa only [h, ↓reduceIte] using ((quadTupleEquivIdx (ℓd i) P_quad).symm (σ ⟨i, h⟩)).isLt⟩
        else ⟨0, by simp [h]⟩
    left_inv := fun idx => by
      dsimp only
      have heq : (fun i : Fin r =>
          if h : mask i = true then
            ⟨((quadTupleEquivIdx (ℓd i) P_quad).symm
              (quadTupleEquivIdx (ℓd i) P_quad ⟨(eFin idx i).val, by have := (eFin idx i).isLt; simpa [h] using this⟩)).val,
              by
                have hlt := (eFin idx i).isLt
                simp only [Equiv.symm_apply_apply]
                simpa only [h, ↓reduceIte] using hlt⟩
          else ⟨0, by simp [h]⟩) = eFin idx := by
        funext i
        by_cases h : mask i = true
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
        · simp only [h, Bool.false_eq_true, ↓reduceDIte]
          have hlt := (eFin idx i).isLt; simp only [h, Bool.false_eq_true, ↓reduceIte] at hlt
          exact Fin.ext (by dsimp only; omega)
      rw [heq]
      exact eFin.symm_apply_apply idx
    right_inv := fun σ => by
      funext ⟨i, hi⟩
      dsimp only
      rw [eFin.apply_symm_apply]
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply] }

/-- Recursive concatenated rounded weight list across active coordinates `0 .. k - 1`. -/
def coupledQuadWeightsAux (mask : List Bool) (ℓds ℓms ℓys : List ℕ) (M' P_quad P₀ qIdx : ℕ) :
    ℕ → List IntPair
  | 0 => []
  | k + 1 =>
    let ld := ℓds.getD k 0; let lm := ℓms.getD k 0; let ly := ℓys.getD k 0
    let c := if mask.getD k false then quadTupleCard ld P_quad else 1
    let prev := coupledQuadWeightsAux mask ℓds ℓms ℓys M' P_quad P₀ (qIdx / c) k
    if mask.getD k false then
      prev ++ quadWeightsApprox ld lm ly M' P_quad (quadTupleRawOfIdx ld P_quad (qIdx % c)) P₀
    else prev

/-- Recursive exact Gaussian product of per-coordinate rounded scalars across active coordinates `0 .. k - 1`. -/
def coupledQuadScalarAux (mask : List Bool) (ℓds ℓms ℓys : List ℕ) (P_quad P_fac qIdx : ℕ) :
    ℕ → IntPair
  | 0 => (1, 0)
  | k + 1 =>
    let ld := ℓds.getD k 0; let lm := ℓms.getD k 0; let ly := ℓys.getD k 0
    let c := if mask.getD k false then quadTupleCard ld P_quad else 1
    let prev := coupledQuadScalarAux mask ℓds ℓms ℓys P_quad P_fac (qIdx / c) k
    if mask.getD k false then
      gMul prev (quadScalarApprox ld lm ly P_quad (quadTupleRawOfIdx ld P_quad (qIdx % c)) P_fac)
    else prev

/-- List of exact complex weights aligned with `coupledBoxDesignatedWires a`. -/
noncomputable def coupledTrueWeightsList {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (P_quad : ℕ)
    (σ : CoupledQuadTuple a.mask a.ℓd P_quad) : List ℂ :=
  ((List.finRange r).filter (fun i => a.mask i)).flatMap fun i =>
    if h : a.mask i = true then
      List.ofFn (quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad (σ ⟨i, h⟩))
    else []

lemma coupledTrueWeightsList_length {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (P_quad : ℕ)
    (σ : CoupledQuadTuple a.mask a.ℓd P_quad) :
    (coupledTrueWeightsList a P_quad σ).length = (coupledBoxDesignatedWires a).length := by
  unfold coupledTrueWeightsList coupledBoxDesignatedWires
  rw [List.length_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hm : a.mask i = true := (List.mem_filter.mp hi).2
  simp [hm, busAt_length]; ring

/-- Indexed exact complex weight `wTrue` aligned with `coupledBoxDesignatedWires a`. -/
noncomputable def coupledTrueWeight {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (P_quad : ℕ)
    (σ : CoupledQuadTuple a.mask a.ℓd P_quad) (t : Fin (coupledBoxDesignatedWires a).length) : ℂ :=
  (coupledTrueWeightsList a P_quad σ)[t.val]'(by rw [coupledTrueWeightsList_length]; exact t.isLt)

/-! ## Section 3: Bitwise Wire Alignment, Partial-Product Bound & `5/8` Rounding -/

private lemma bitsToNatList_testBit' (bs : List Bool) :
    ∀ r (hr : r < bs.length), (bitsToNatList bs).testBit r = bs[r]'hr := by
  induction bs with
  | nil => intro r hr; simp at hr
  | cons b bs ih =>
    intro r hr
    cases r with
    | zero => simp only [bitsToNatList, List.getElem_cons_zero]; cases b <;> simp [Nat.testBit_zero]
    | succ r =>
      have hr' : r < bs.length := by simpa using hr
      simp only [bitsToNatList, List.getElem_cons_succ, Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * bitsToNatList bs) / 2 = bitsToNatList bs := by cases b <;> [simp; (simp; omega)]
      rw [hdiv]; exact ih r hr'

private lemma busVal_busAt_testBit (M' b r : ℕ) (hr : r < M') (val : ℕ → Bool) :
    (busVal (busAt M' b) val).testBit r = val (b * M' + r) := by
  unfold busVal
  have hlen : ((busAt M' b).map val).length = M' := by simp [busAt]
  have h := bitsToNatList_testBit' ((busAt M' b).map val) r (by omega)
  simpa [busAt] using h

private lemma coupledBox_single_coord_prod {M' : ℕ} (ℓd ℓm ℓy P_quad : ℕ)
    (σ : QuadTuple ℓd P_quad) (base : ℕ) (val : ℕ → Bool) :
    let ws := busAt M' base ++ busAt M' (base + 1) ++ busAt M' (base + 2) ++ busAt M' (base + 3)
    let d := busVal (busAt M' base) val
    let h := busVal (busAt M' (base + 1)) val
    let m := busVal (busAt M' (base + 2)) val
    let y := busVal (busAt M' (base + 3)) val
    ((ws.zip (List.ofFn (quadTrueWeight ℓd ℓm ℓy M' P_quad σ))).map
      (fun p => if val p.1 then p.2 else 1)).prod =
    ∏ j ∈ Finset.range M',
      (if d.testBit j then quadFactorD ℓd P_quad σ j else 1) *
      (if h.testBit j then quadFactorH ℓd P_quad σ j else 1) *
      (if m.testBit j then quadFactorM ℓd ℓm P_quad σ j else 1) *
      (if y.testBit j then quadFactorY ℓd ℓy P_quad σ j else 1) := by
  intro ws d h m y
  rw [← quadTrueWeight_prod_eq ℓd ℓm ℓy M' P_quad d h m y σ]
  have hwsLen : ws.length = 4 * M' := by simp [ws, busAt_length]; omega
  have hzipLen : (ws.zip (List.ofFn (quadTrueWeight ℓd ℓm ℓy M' P_quad σ))).length = 4 * M' := by
    simp [hwsLen]
  rw [← Fin.prod_univ_getElem]
  refine Finset.prod_bij (fun (t : Fin _) _ => (⟨t.val, by simpa [hzipLen] using t.isLt⟩ : Fin (4 * M')))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun t _ => ⟨⟨t.val, by simp [hzipLen, t.isLt]⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
  have ht : t.val < 4 * M' := by simpa [hzipLen] using t.isLt
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  have hbit : val (ws[t.val]'(by omega)) = quadBitAt M' d h m y t.val := by
    dsimp only [ws, d, h, m, y, quadBitAt]
    by_cases h1 : t.val < M'
    · rw [List.getElem_append_left (by simp [busAt_length]; omega),
          List.getElem_append_left (by simp [busAt_length]; omega),
          List.getElem_append_left (by simp [busAt_length]; omega)]
      simp only [h1, ↓reduceIte, busVal_busAt_testBit M' base t.val h1]
      simp [busAt]
    · by_cases h2 : t.val < 2 * M'
      · rw [List.getElem_append_left (by simp [busAt_length]; omega),
            List.getElem_append_left (by simp [busAt_length]; omega),
            List.getElem_append_right (by simp [busAt_length]; omega)]
        simp only [h1, h2, ↓reduceIte, busAt_length,
          busVal_busAt_testBit M' (base + 1) (t.val - M') (by omega)]
        simp [busAt]
      · by_cases h3 : t.val < 3 * M'
        · rw [List.getElem_append_left (by simp [busAt_length]; omega),
              List.getElem_append_right (by simp [busAt_length]; omega)]
          have hlen2 : (busAt M' base ++ busAt M' (base + 1)).length = 2 * M' := by simp [busAt_length]; omega
          simp only [h1, h2, h3, ↓reduceIte, hlen2,
            busVal_busAt_testBit M' (base + 2) (t.val - 2 * M') (by omega)]
          simp [busAt]
        · rw [List.getElem_append_right (by simp [busAt_length]; omega)]
          have hlen3 : (busAt M' base ++ busAt M' (base + 1) ++ busAt M' (base + 2)).length = 3 * M' := by
            simp [busAt_length]; omega
          simp only [h1, h2, h3, ↓reduceIte, hlen3,
            busVal_busAt_testBit M' (base + 3) (t.val - 3 * M') (by omega)]
          simp [busAt]
  rw [hbit]

private lemma list_zip_flatMap_prod {ι α β γ : Type*} [CommMonoid γ]
    (xs : List ι) (f : ι → List α) (g : ι → List β) (h : α × β → γ)
    (hlen : ∀ x ∈ xs, (f x).length = (g x).length) :
    (((xs.flatMap f).zip (xs.flatMap g)).map h).prod =
      (xs.map fun x => (((f x).zip (g x)).map h).prod).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
    have hx : (f x).length = (g x).length := hlen x (by simp)
    rw [List.zip_append hx, List.map_append, List.prod_append, ih (fun y hy => hlen y (by simp [hy]))]

/-- Bitwise wire-product equality linking `extendWire` on `coupledBoxDesignatedWires a` to
`∏_{i ∈ active} W_quad_factors_i(d_i, h_i, m_i, y_i)`. -/
theorem coupledBox_prod_eq_quad {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (P_quad : ℕ)
    (σ : CoupledQuadTuple a.mask a.ℓd P_quad) (w : Fin (coupledBoxCircuitDesc a).nWires → Bool) :
    let D := coupledBoxCircuitDesc a
    let ws := coupledBoxDesignatedWires a
    (∏ t : Fin ws.length,
      if extendWire D w (ws[t.val]'t.isLt) then coupledTrueWeight a P_quad σ t else 1) =
    ∏ i : { i : Fin r // a.mask i = true },
      ∏ j ∈ Finset.range a.M',
        (if (busVal (busAt a.M' (1 + 6 * i.val.val)) (extendWire D w)).testBit j then quadFactorD (a.ℓd i.val) P_quad (σ i) j else 1) *
        (if (busVal (busAt a.M' (1 + 6 * i.val.val + 1)) (extendWire D w)).testBit j then quadFactorH (a.ℓd i.val) P_quad (σ i) j else 1) *
        (if (busVal (busAt a.M' (1 + 6 * i.val.val + 2)) (extendWire D w)).testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) P_quad (σ i) j else 1) *
        (if (busVal (busAt a.M' (1 + 6 * i.val.val + 3)) (extendWire D w)).testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) P_quad (σ i) j else 1) := by
  intro D ws
  set wList := coupledTrueWeightsList a P_quad σ
  have hlen : ws.length = wList.length := (coupledTrueWeightsList_length a P_quad σ).symm
  have hzipEq : (∏ t : Fin ws.length,
      if extendWire D w (ws[t.val]'t.isLt) then coupledTrueWeight a P_quad σ t else 1) =
      ((ws.zip wList).map (fun p => if extendWire D w p.1 then p.2 else 1)).prod := by
    rw [← Fin.prod_univ_getElem]
    have hzl : (ws.zip wList).length = ws.length := by simp [List.length_zip, hlen]
    refine Finset.prod_bij (fun (t : Fin ws.length) _ => (⟨t.val, by simp [hzl, t.isLt]⟩ : Fin _))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ => ⟨⟨t.val, by simpa [hzl] using t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
    simp [coupledTrueWeight, wList]
  rw [hzipEq]
  unfold ws wList coupledBoxDesignatedWires coupledTrueWeightsList
  rw [list_zip_flatMap_prod _ _ _ _ (fun i hi => by
    have hm : a.mask i = true := (List.mem_filter.mp hi).2
    simp [hm, busAt_length]; omega)]
  have hnd : ((List.finRange r).filter (fun i => a.mask i)).Nodup := (List.nodup_finRange r).filter _
  rw [← List.prod_toFinset _ hnd]
  refine Finset.prod_bij (fun i hi => ⟨i, by
      have := List.mem_toFinset.mp hi; exact (List.mem_filter.mp this).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun ⟨i, hi⟩ _ => ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩), rfl⟩)
    (fun i hi => ?_)
  have hm : a.mask i = true := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  simp only [hm, ↓reduceDIte]
  exact coupledBox_single_coord_prod (a.ℓd i) (a.ℓm i) (a.ℓy i) P_quad (σ ⟨i, hm⟩) (1 + 6 * i.val) (extendWire D w)

/-- Partial-product bound matching `matrixChain_driver_tm2`'s `hWProd` with `C₂ = 840` at
`P_quad = 10 * r * a.M'`. -/
theorem coupledBox_quadTrueWeight_prod_norm_le {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledBoxInstance r M₀) (σ : CoupledQuadTuple a.mask a.ℓd (coupledPquad r a.M')) :
    ∏ t : Fin (coupledBoxDesignatedWires a).length,
      max 1 ‖coupledTrueWeight a (coupledPquad r a.M') σ t‖ ≤
      (2 : ℝ) ^ (840 * r ^ 2 * a.M') := by
  let Pq := coupledPquad r a.M'
  have hPq16 : 16 ≤ Pq := by unfold Pq coupledPquad; have := le_trans hM₀ a.hM'; nlinarith
  have hlistEq : (∏ t : Fin (coupledBoxDesignatedWires a).length, max 1 ‖coupledTrueWeight a Pq σ t‖) =
      ((coupledTrueWeightsList a Pq σ).map (fun z => max 1 ‖z‖)).prod := by
    rw [← Fin.prod_univ_getElem]
    have hlen := coupledTrueWeightsList_length a Pq σ
    refine Finset.prod_bij (fun (t : Fin _) _ => (⟨t.val, by simp [hlen, t.isLt]⟩ : Fin _))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ => ⟨⟨t.val, by simpa [hlen] using t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => by
        simp [coupledTrueWeight])
  change (∏ t : Fin (coupledBoxDesignatedWires a).length, max 1 ‖coupledTrueWeight a Pq σ t‖) ≤ _
  rw [hlistEq]
  unfold coupledTrueWeightsList
  have hprod_fm : ∀ (xs : List (Fin r)) (f : Fin r → List ℝ),
      (xs.flatMap f).prod = (xs.map fun x => (f x).prod).prod := by
    intro xs f
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [List.map_flatMap, hprod_fm]
  have hnd : ((List.finRange r).filter (fun i => a.mask i)).Nodup := (List.nodup_finRange r).filter _
  rw [← List.prod_toFinset _ hnd]
  have hcard : (((List.finRange r).filter (fun i => a.mask i)).toFinset).card ≤ r := by
    rw [List.toFinset_card_of_nodup hnd]
    calc ((List.finRange r).filter (fun i => a.mask i)).length ≤ (List.finRange r).length := List.length_filter_le _ _
      _ = r := by simp
  have heach : ∀ i ∈ ((List.finRange r).filter (fun i => a.mask i)).toFinset,
      ((if h : a.mask i = true then List.ofFn (quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' Pq (σ ⟨i, h⟩))
        else []).map (fun z => max 1 ‖z‖)).prod ≤ (2 : ℝ) ^ (840 * r * a.M') := by
    intro i hi
    have hm : a.mask i = true := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    simp only [hm, ↓reduceDIte]
    have hofFn : ((List.ofFn (quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' Pq (σ ⟨i, hm⟩))).map
        (fun z => max 1 ‖z‖)).prod =
        ∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' Pq (σ ⟨i, hm⟩) t‖ := by
      rw [List.map_ofFn, ← Fin.prod_univ_getElem]
      refine Finset.prod_bij (fun t _ => ⟨t.val, by simpa using t.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun t _ => ⟨⟨t.val, by simp [t.isLt]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ => by simp)
    rw [hofFn]
    have h1 : (∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' Pq (σ ⟨i, hm⟩) t‖) =
        ∏ j ∈ Finset.range a.M',
          max 1 ‖quadFactorD (a.ℓd i) Pq (σ ⟨i, hm⟩) j‖ *
          max 1 ‖quadFactorH (a.ℓd i) Pq (σ ⟨i, hm⟩) j‖ *
          max 1 ‖quadFactorM (a.ℓd i) (a.ℓm i) Pq (σ ⟨i, hm⟩) j‖ *
          max 1 ‖quadFactorY (a.ℓd i) (a.ℓy i) Pq (σ ⟨i, hm⟩) j‖ := by
      have hrange : (∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' Pq (σ ⟨i, hm⟩) t‖) =
          ∏ k ∈ Finset.range (4 * a.M'),
            max 1 ‖if k < a.M' then quadFactorD (a.ℓd i) Pq (σ ⟨i, hm⟩) k
              else if k < 2 * a.M' then quadFactorH (a.ℓd i) Pq (σ ⟨i, hm⟩) (k - a.M')
              else if k < 3 * a.M' then quadFactorM (a.ℓd i) (a.ℓm i) Pq (σ ⟨i, hm⟩) (k - 2 * a.M')
              else quadFactorY (a.ℓd i) (a.ℓy i) Pq (σ ⟨i, hm⟩) (k - 3 * a.M')‖ := by
        rw [← Fin.prod_univ_eq_prod_range]; rfl
      rw [hrange, show 4 * a.M' = ((a.M' + a.M') + a.M') + a.M' by omega,
        Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
      · refine Finset.prod_congr rfl fun j hj => by have := Finset.mem_range.mp hj; simp [this]
      · refine Finset.prod_congr rfl fun j hj => by
          have := Finset.mem_range.mp hj
          simp [show ¬(a.M' + j < a.M') by omega, show a.M' + j < 2 * a.M' by omega]
      · refine Finset.prod_congr rfl fun j hj => by
          have := Finset.mem_range.mp hj
          simp [show ¬(a.M' + a.M' + j < a.M') by omega, show ¬(a.M' + a.M' + j < 2 * a.M') by omega,
            show a.M' + a.M' + j < 3 * a.M' by omega, show a.M' + a.M' + j - 2 * a.M' = j by omega]
      · refine Finset.prod_congr rfl fun j _ => by
          simp [show ¬(a.M' + a.M' + a.M' + j < a.M') by omega, show ¬(a.M' + a.M' + a.M' + j < 2 * a.M') by omega,
            show ¬(a.M' + a.M' + a.M' + j < 3 * a.M') by omega, show a.M' + a.M' + a.M' + j - 3 * a.M' = j by omega]
    rw [h1]
    refine le_trans (rotatedQuadrature_partial_prod_le hPq16 (σ ⟨i, hm⟩)) ?_
    have hexp_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (42 * (Pq : ℝ))
        = (Real.exp 1) ^ (420 * r * a.M') := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [Pq, coupledPquad]; push_cast; ring
      _ ≤ (4 : ℝ) ^ (420 * r * a.M') := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp_le _
      _ = (2 : ℝ) ^ (840 * r * a.M') := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have hnn : ∀ i ∈ ((List.finRange r).filter (fun i => a.mask i)).toFinset,
      0 ≤ ((if h : a.mask i = true then List.ofFn (quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' Pq (σ ⟨i, h⟩))
        else []).map (fun z => max 1 ‖z‖)).prod := fun i _ =>
    List.prod_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_trans zero_le_one (le_max_left _ _)
  calc ∏ i ∈ ((List.finRange r).filter (fun i => a.mask i)).toFinset, _
      ≤ ∏ _i ∈ ((List.finRange r).filter (fun i => a.mask i)).toFinset, (2 : ℝ) ^ (840 * r * a.M') :=
        real_prod_le_prod hnn heach
    _ = ((2 : ℝ) ^ (840 * r * a.M')) ^ (((List.finRange r).filter (fun i => a.mask i)).toFinset).card := by simp
    _ ≤ ((2 : ℝ) ^ (840 * r * a.M')) ^ r :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hcard
    _ = (2 : ℝ) ^ (840 * r ^ 2 * a.M') := by rw [← pow_mul]; congr 1; ring

/-- Exact structural equality between `coupledQuadWeightsAux` and `flatMap` over active coordinates. -/
lemma coupledQuadWeightsAux_eq_flatMap {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (P_quad P₀ : ℕ)
    (qIdx : Fin (coupledQuadTotalCard a.mask a.ℓd P_quad)) :
    coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
        a.M' P_quad P₀ qIdx.val r =
      ((List.finRange r).filter (fun i => a.mask i)).flatMap fun i =>
        if h : a.mask i = true then
          quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad
            (quadTupleToRaw (coupledQuadEquiv a.mask a.ℓd P_quad qIdx ⟨i, h⟩)) P₀
        else [] := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ r)
      (idx : Fin (coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k)),
      coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
          a.M' P_quad P₀ idx.val k =
        (((List.finRange r).take k).filter (fun i => a.mask i)).flatMap fun i =>
          if h : i.val < k then
            if hm : a.mask i = true then
              quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad
                (quadTupleRawOfIdx (a.ℓd i) P_quad
                  (coupledQuadFinEquivAux a.mask a.ℓd P_quad k hk idx ⟨i.val, h⟩).val) P₀
            else []
          else [] := by
    intro k
    induction k with
    | zero => intro _ _; simp [coupledQuadWeightsAux]
    | succ k ih =>
      intro hk idx
      simp only [coupledQuadWeightsAux]
      have hm : (List.ofFn a.mask).getD k false = a.mask ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hld : (List.ofFn a.ℓd).getD k 0 = a.ℓd ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hlm : (List.ofFn a.ℓm).getD k 0 = a.ℓm ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hly : (List.ofFn a.ℓy).getD k 0 = a.ℓy ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      rw [hm, hld, hlm, hly]
      set c := if a.mask ⟨k, hk⟩ then quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad else 1
      have hlt_prev : idx.val / c < coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k := by
        have hlt : idx.val < coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k * c := by
          have h0 := idx.isLt
          simp only [coupledQuadCardAux, hm, hld] at h0
          exact h0
        have hcpos : 0 < c := by
          by_cases h0 : c = 0
          · rw [h0, mul_zero] at hlt; omega
          · omega
        exact (Nat.div_lt_iff_lt_mul hcpos).mpr hlt
      have hlast := coupledQuadFinEquivAux_last a.mask a.ℓd P_quad k hk idx
      rw [ih (by omega) ⟨idx.val / c, hlt_prev⟩]
      have htake : (List.finRange r).take (k + 1) = (List.finRange r).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]; simp
      rw [htake, List.filter_append, List.flatMap_append]
      have hleft :
          ((((List.finRange r).take k).filter (fun i => a.mask i)).flatMap fun i =>
            if h : i.val < k then
              if hm' : a.mask i = true then
                quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad
                  (quadTupleRawOfIdx (a.ℓd i) P_quad
                    (coupledQuadFinEquivAux a.mask a.ℓd P_quad k (by omega) ⟨idx.val / c, hlt_prev⟩ ⟨i.val, h⟩).val) P₀
              else []
            else []) =
          ((((List.finRange r).take k).filter (fun i => a.mask i)).flatMap fun i =>
            if h : i.val < k + 1 then
              if hm' : a.mask i = true then
                quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad
                  (quadTupleRawOfIdx (a.ℓd i) P_quad
                    (coupledQuadFinEquivAux a.mask a.ℓd P_quad (k + 1) hk idx ⟨i.val, h⟩).val) P₀
              else []
            else []) := by
        refine List.flatMap_congr fun i hi => ?_
        have hik : i.val < k := by
          have hmem := (List.mem_filter.mp hi).1
          rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
          have hj' : j < k := by simp at hj; omega
          simp [hj']
        have hik1 : i.val < k + 1 := by omega
        simp only [hik, hik1, ↓reduceDIte]
        rw [hlast.2 ⟨i.val, hik⟩]
      rw [hleft]
      by_cases hmk : a.mask ⟨k, hk⟩ = true
      · simp only [hmk, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Nat.lt_succ_self, ↓reduceDIte]
        congr 3; exact hlast.1.symm
      · have hmf : a.mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hmk
        simp [hmf]
  have h := hgen r le_rfl qIdx
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  refine List.flatMap_congr fun i hi => ?_
  have hm : a.mask i = true := (List.mem_filter.mp hi).2
  simp only [i.isLt, hm, ↓reduceDIte]
  have hraw := quadTupleToRaw_ofIdx (a.ℓd i) P_quad
    ⟨(coupledQuadFinEquivAux a.mask a.ℓd P_quad r le_rfl qIdx i).val, by
      have := (coupledQuadFinEquivAux a.mask a.ℓd P_quad r le_rfl qIdx i).isLt
      simpa [hm] using this⟩
  exact congrArg (fun raw => quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad raw P₀) hraw.symm

lemma coupledQuadWeightsAux_length {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (P_quad P₀ : ℕ)
    (qIdx : Fin (coupledQuadTotalCard a.mask a.ℓd P_quad)) :
    (coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
      a.M' P_quad P₀ qIdx.val r).length = (coupledBoxDesignatedWires a).length := by
  rw [coupledQuadWeightsAux_eq_flatMap a P_quad P₀ qIdx]
  unfold coupledBoxDesignatedWires
  rw [List.length_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hm : a.mask i = true := (List.mem_filter.mp hi).2
  simp [hm, quadWeightsApprox_length, busAt_length]; omega

private lemma list_flatMap_getElem_prop {ι α β : Type*} (xs : List ι)
    (f : ι → List α) (g : ι → List β) (P : α → β → Prop)
    (hlen : ∀ x ∈ xs, (f x).length = (g x).length)
    (hP : ∀ x (hx : x ∈ xs), ∀ (j : ℕ) (hj : j < (f x).length),
      P ((f x)[j]'hj) ((g x)[j]'(hlen x hx ▸ hj))) :
    ∀ (t : ℕ) (ht : t < (xs.flatMap f).length),
      P ((xs.flatMap f)[t]'ht)
        ((xs.flatMap g)[t]'(by
          have : (xs.flatMap f).length = (xs.flatMap g).length := by
            rw [List.length_flatMap, List.length_flatMap]; congr 1
            exact List.map_congr_left fun x hx => hlen x hx
          omega)) := by
  induction xs with
  | nil => intro t ht; simp at ht
  | cons x xs ih =>
    intro t ht
    simp only [List.flatMap_cons] at ht ⊢
    have hx : (f x).length = (g x).length := hlen x (by simp)
    by_cases htx : t < (f x).length
    · rw [List.getElem_append_left htx, List.getElem_append_left (by omega)]
      exact hP x (by simp) t htx
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hsub : t - (g x).length = t - (f x).length := by omega
      simp only [hsub]
      exact ih (fun y hy => hlen y (by simp [hy])) (fun y hy => hP y (by simp [hy]))
        (t - (f x).length) (by simp only [List.length_append] at ht; omega)

/-- Exact `5/8` coordinate rounding certificate for every wire in `coupledBoxDesignatedWires a`. -/
theorem coupledQuadWeightsAux_hRound {r M₀ : ℕ} (a : CoupledBoxInstance r M₀)
    {P_quad : ℕ} (hP : 16 ≤ P_quad) (P₀ : ℕ)
    (qIdx : Fin (coupledQuadTotalCard a.mask a.ℓd P_quad))
    (t : Fin (coupledBoxDesignatedWires a).length) :
    let uvs := coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
      a.M' P_quad P₀ qIdx.val r
    let uv := uvs[t.val]'(by rw [coupledQuadWeightsAux_length]; exact t.isLt)
    let w := coupledTrueWeight a P_quad (coupledQuadEquiv a.mask a.ℓd P_quad qIdx) t
    |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧
    |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 := by
  set σ := coupledQuadEquiv a.mask a.ℓd P_quad qIdx
  have h1 := list_flatMap_getElem_prop
    ((List.finRange r).filter (fun i => a.mask i))
    (fun i => if h : a.mask i = true then
      quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad (quadTupleToRaw (σ ⟨i, h⟩)) P₀ else [])
    (fun i => if h : a.mask i = true then
      List.ofFn (quadTrueWeight (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad (σ ⟨i, h⟩)) else [])
    (fun uv w => |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧ |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8)
    (fun i hi => by
      have hm : a.mask i = true := (List.mem_filter.mp hi).2
      simp [hm, quadWeightsApprox_length])
    (fun i hi j hj => by
      have hm : a.mask i = true := (List.mem_filter.mp hi).2
      simp only [hm, ↓reduceDIte] at hj ⊢
      have hj' : j < 4 * a.M' := by rwa [quadWeightsApprox_length] at hj
      simp only [List.getElem_ofFn]
      exact quadWeightsApprox_hRound hP (σ ⟨i, hm⟩) P₀ ⟨j, hj'⟩)
    t.val (by
      rw [← coupledQuadWeightsAux_eq_flatMap a P_quad P₀ qIdx, coupledQuadWeightsAux_length]
      exact t.isLt)
  dsimp only [coupledTrueWeight, coupledTrueWeightsList]
  have heq : (coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
      a.M' P_quad P₀ qIdx.val r)[t.val]'(by rw [coupledQuadWeightsAux_length]; exact t.isLt) =
      (((List.finRange r).filter (fun i => a.mask i)).flatMap fun i =>
        if h : a.mask i = true then
          quadWeightsApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) a.M' P_quad (quadTupleToRaw (σ ⟨i, h⟩)) P₀
        else [])[t.val]'(by
          rw [← coupledQuadWeightsAux_eq_flatMap a P_quad P₀ qIdx, coupledQuadWeightsAux_length]
          exact t.isLt) := by
    congr 1; exact coupledQuadWeightsAux_eq_flatMap a P_quad P₀ qIdx
  rw [heq]; exact h1

/-- Exact complex value of `coupledQuadScalarAux` as a product over active coordinates. -/
theorem coupledQuadScalarAux_complex_eq {r M₀ : ℕ} (a : CoupledBoxInstance r M₀)
    (P_quad P_fac : ℕ) (qIdx : Fin (coupledQuadTotalCard a.mask a.ℓd P_quad)) :
    roundedWeightOfPair (maskCard a.mask * P_fac)
        (coupledQuadScalarAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
          P_quad P_fac qIdx.val r) =
      ∏ i : { i : Fin r // a.mask i = true },
        roundedWeightOfPair P_fac
          (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) P_quad
            (quadTupleToRaw (coupledQuadEquiv a.mask a.ℓd P_quad qIdx i)) P_fac) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ r)
      (idx : Fin (coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k)),
      let cnt := ((Finset.univ : Finset (Fin k)).filter (fun i => a.mask ⟨i.val, by omega⟩ = true)).card
      roundedWeightOfPair (cnt * P_fac)
        (coupledQuadScalarAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
          P_quad P_fac idx.val k) =
      ∏ i : Fin k,
        if a.mask ⟨i.val, by omega⟩ = true then
          roundedWeightOfPair P_fac
            (quadScalarApprox (a.ℓd ⟨i.val, by omega⟩) (a.ℓm ⟨i.val, by omega⟩) (a.ℓy ⟨i.val, by omega⟩)
              P_quad (quadTupleRawOfIdx (a.ℓd ⟨i.val, by omega⟩) P_quad
                (coupledQuadFinEquivAux a.mask a.ℓd P_quad k hk idx i).val) P_fac)
        else 1 := by
    intro k
    induction k with
    | zero =>
      intro _ _; simp [coupledQuadScalarAux, roundedWeightOfPair]
    | succ k ih =>
      intro hk idx
      simp only [coupledQuadScalarAux]
      have hm : (List.ofFn a.mask).getD k false = a.mask ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hld : (List.ofFn a.ℓd).getD k 0 = a.ℓd ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hlm : (List.ofFn a.ℓm).getD k 0 = a.ℓm ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hly : (List.ofFn a.ℓy).getD k 0 = a.ℓy ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      rw [hm, hld, hlm, hly]
      set c := if a.mask ⟨k, hk⟩ then quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad else 1
      have hlt_prev : idx.val / c < coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k := by
        have hlt : idx.val < coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k * c := by
          have h0 := idx.isLt
          simp only [coupledQuadCardAux, hm, hld] at h0
          exact h0
        have hcpos : 0 < c := by
          by_cases h0 : c = 0
          · rw [h0, mul_zero] at hlt; omega
          · omega
        exact (Nat.div_lt_iff_lt_mul hcpos).mpr hlt
      have hlast := coupledQuadFinEquivAux_last a.mask a.ℓd P_quad k hk idx
      have hcnt :
          ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => a.mask ⟨i.val, by omega⟩ = true)).card =
          ((Finset.univ : Finset (Fin k)).filter (fun i => a.mask ⟨i.val, by omega⟩ = true)).card +
            if a.mask ⟨k, hk⟩ = true then 1 else 0 := by
        simp only [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
      rw [hcnt, Fin.prod_univ_castSucc]
      have hih := ih (by omega) ⟨idx.val / c, hlt_prev⟩
      dsimp only at hih
      have hprod_eq :
          (∏ i : Fin k, if a.mask ⟨i.val, by omega⟩ = true then
            roundedWeightOfPair P_fac (quadScalarApprox (a.ℓd ⟨i.val, by omega⟩) (a.ℓm ⟨i.val, by omega⟩)
              (a.ℓy ⟨i.val, by omega⟩) P_quad (quadTupleRawOfIdx (a.ℓd ⟨i.val, by omega⟩) P_quad
                (coupledQuadFinEquivAux a.mask a.ℓd P_quad k (by omega) ⟨idx.val / c, hlt_prev⟩ i).val) P_fac)
            else 1) =
          (∏ i : Fin k, if a.mask ⟨(i.castSucc : Fin (k + 1)).val, by omega⟩ = true then
            roundedWeightOfPair P_fac (quadScalarApprox (a.ℓd ⟨(i.castSucc : Fin (k + 1)).val, by omega⟩)
              (a.ℓm ⟨(i.castSucc : Fin (k + 1)).val, by omega⟩) (a.ℓy ⟨(i.castSucc : Fin (k + 1)).val, by omega⟩)
              P_quad (quadTupleRawOfIdx (a.ℓd ⟨(i.castSucc : Fin (k + 1)).val, by omega⟩) P_quad
                (coupledQuadFinEquivAux a.mask a.ℓd P_quad (k + 1) hk idx i.castSucc).val) P_fac)
            else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc]; rw [← hlast.2 i]; rfl
      by_cases hmk : a.mask ⟨k, hk⟩ = true
      · simp only [Fin.val_last, hmk, ↓reduceIte, Nat.add_mul, one_mul]
        rw [roundedWeightOfPair_gMul, hih, hprod_eq]
        congr 1
        have hlast_eq : (coupledQuadFinEquivAux a.mask a.ℓd P_quad (k + 1) hk idx (Fin.last k)).val = idx.val % c :=
          hlast.1
        rw [hlast_eq]
      · simp only [Fin.val_last, hmk, Bool.false_eq_true, ↓reduceIte, add_zero, mul_one]
        rw [hih, hprod_eq]
  have h := hgen r le_rfl qIdx
  dsimp only at h
  change roundedWeightOfPair (maskCard a.mask * P_fac) _ = _
  rw [show maskCard a.mask = ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask ⟨i.val, i.isLt⟩ = true)).card from rfl]
  rw [h, ← Finset.prod_filter (p := fun i : Fin r => a.mask i = true)]
  refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => congrArg Subtype.val heq)
    (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩) (fun i hi => ?_)
  have hm : a.mask i = true := (Finset.mem_filter.mp hi).2
  have hraw := quadTupleToRaw_ofIdx (a.ℓd i) P_quad
    ⟨(coupledQuadFinEquivAux a.mask a.ℓd P_quad r le_rfl qIdx i).val, by
      have := (coupledQuadFinEquivAux a.mask a.ℓd P_quad r le_rfl qIdx i).isLt
      simpa [hm] using this⟩
  exact congrArg (fun raw => roundedWeightOfPair P_fac
    (quadScalarApprox (a.ℓd i) (a.ℓm i) (a.ℓy i) P_quad raw P_fac)) hraw.symm

end PrimeDirichletTM2.TM2.AffineCounting
