import PrimeDirichletTM2.AffineCounting.GoldbachBoxBijection
import PrimeDirichletTM2.AffineCounting.SmallRootGoldbachTM2
import PrimeDirichletTM2.BTNEngine.QuadratureMachine
import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers
import PrimeDirichletTM2.QuadratureMath.RotatedQuadrature
import PrimeDirichletTM2.QuadratureMath.F30Core

/-!
# Goldbach `r = 2` Parameters, Wire Alignment & Exact Decomposition (`GoldbachEvalCore`)

Core mathematical definitions and exact identities for Stage B2b (`GoldbachEvalMachine`):

1. **Uniform parameters & quadrature-node indexing**:
   - `gbM' M₀ p := p.val.1.M + 1 + M₀`, `gbP0 M' K := mcP0 2 3 672 M' K (40 * M')`,
   - Common shift `gbShiftE M' := 8 * M' * gbP0 M' (8 * M') + 5480 * M'` and `|I| = 1` scalar
     precision `gbPscal1 M' := gbShiftE M' - 4 * M' * gbP0 M' (4 * M')`, putting all three
     non-empty subsets `(true, false)`, `(false, true)`, `(true, true)` on the exact same
     denominator `2^(gbShiftE M')`.
2. **Bitwise wire alignment, partial-product bound (`C₂ = 672`), and `5/8` rounding certificate**:
   `goldbachBox_prod_eq_quad`, `goldbachBox_trueWeight_prod_norm_le`, `gbUvsFn_hRound`.
3. **Exact algebraic decomposition** (`piGoldbach_complex_eq_s0_add_empty_add_subsets`):
   `PiGoldbach_rat = PiGoldbach_S0_rat + |goldbachEmptySet| + Σ_{10} + Σ_{01} + Σ_{11}`.
-/

open scoped Classical BigOperators ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Uniform Parameters & Quadrature-Node Indexing -/

/-- Uniform bit-width parameter `M' = p.val.1.M + 1 + M₀` for `p : GoldbachEvalInput`. -/
def gbM' (M₀ : ℕ) (p : GoldbachEvalInput) : ℕ :=
  p.val.1.M + 1 + M₀

/-- Matrix-chain rounding precision `P₀` for `r = 2, C₁ = 3, C₂ = 672, P₁ = 40 * M'`. -/
def gbP0 (M' K : ℕ) : ℕ :=
  mcP0 2 3 672 M' K (40 * M')

/-- Common binary shift `E_* = 8 * M' * P₀(8 * M') + 5480 * M'` shared by all 3 non-empty subsets. -/
def gbShiftE (M' : ℕ) : ℕ :=
  8 * M' * gbP0 M' (8 * M') + 5480 * M'

/-- Scalar precision for `|I| = 1` subsets chosen so `4 * M' * P₀(4 * M') + gbPscal1 M' = gbShiftE M'`. -/
def gbPscal1 (M' : ℕ) : ℕ :=
  gbShiftE M' - 4 * M' * gbP0 M' (4 * M')

lemma gbP0_mono {M' K₁ K₂ : ℕ} (h : K₁ ≤ K₂) : gbP0 M' K₁ ≤ gbP0 M' K₂ := by
  unfold gbP0 mcP0
  have hc : Nat.clog 2 (2 * K₁) ≤ Nat.clog 2 (2 * K₂) := Nat.clog_mono_right 2 (by omega)
  omega

lemma gbShiftE_eq_one (M' : ℕ) :
    4 * M' * gbP0 M' (4 * M') + gbPscal1 M' = gbShiftE M' := by
  have h1 : gbP0 M' (4 * M') ≤ gbP0 M' (8 * M') := gbP0_mono (by omega)
  have h2 : 4 * M' * gbP0 M' (4 * M') ≤ 8 * M' * gbP0 M' (8 * M') :=
    Nat.mul_le_mul (by omega) h1
  unfold gbPscal1 gbShiftE; omega

lemma gbPscal1_ge (M' : ℕ) : 5480 * M' ≤ gbPscal1 M' := by
  have h1 : gbP0 M' (4 * M') ≤ gbP0 M' (8 * M') := gbP0_mono (by omega)
  have h2 : 4 * M' * gbP0 M' (4 * M') ≤ 8 * M' * gbP0 M' (8 * M') :=
    Nat.mul_le_mul (by omega) h1
  unfold gbPscal1 gbShiftE; omega

lemma gbP0_le {M' K : ℕ} (hM' : 1024 ≤ M') (hK : K ≤ 8 * M') :
    gbP0 M' K ≤ 5500 * M' := by
  have h := (mcPRec_le (r := 2) (C₁ := 3) (C₂ := 672) (C₃ := 20)
    (M := M') (K := K) (P₁ := 40 * M') (s := 2 * M')
    (by decide) le_rfl (by omega) (by omega) (by omega)).1
  unfold gbP0; omega

lemma gbShiftE_le {M' : ℕ} (hM' : 1024 ≤ M') :
    gbShiftE M' ≤ 50000 * M' ^ 2 := by
  have hP0 := gbP0_le hM' (K := 8 * M') le_rfl
  unfold gbShiftE
  have h1 : 8 * M' * gbP0 M' (8 * M') ≤ 8 * M' * (5500 * M') := Nat.mul_le_mul_left _ hP0
  have hsq : M' ≤ M' ^ 2 := by nlinarith
  have hring : 8 * M' * (5500 * M') = 44000 * M' ^ 2 := by ring
  omega

/-- Stride for flat quadrature-pair decoding (`c₂` if `mask₂`, else `1`). -/
def gbQuadStride₂ {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : ℕ :=
  if a.mask₂ then quadTupleCard a.ℓd₂ (16 * a.M') else 1

/-- Total number of quadrature nodes for a Goldbach dyadic box `a`. -/
def gbQuadCard {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : ℕ :=
  (if a.mask₁ then quadTupleCard a.ℓd₁ (16 * a.M') else 1) * gbQuadStride₂ a

/-- First-coordinate quadrature flat index decoded from `idx`. -/
def gbQuadIdx₁ {M₀ : ℕ} (a : GoldbachBoxInstance M₀) (idx : ℕ) : ℕ :=
  idx / gbQuadStride₂ a

/-- Second-coordinate quadrature flat index decoded from `idx`. -/
def gbQuadIdx₂ {M₀ : ℕ} (a : GoldbachBoxInstance M₀) (idx : ℕ) : ℕ :=
  idx % gbQuadStride₂ a

lemma quadTupleCard16_pos {ℓ M' : ℕ} (hM' : 1 ≤ M') :
    1 ≤ quadTupleCard ℓ (16 * M') := by
  unfold quadTupleCard phaseTupleCard logTupleCard cauchyL1 laplaceL0
  have h1 : 1 ≤ 24 * (16 * M') := by omega
  have h2 : 1 ≤ 4 * (16 * M') ^ 2 := by nlinarith
  have h3 : 1 ≤ (ℓ + 2) * (4 * (16 * M') ^ 2) := Nat.mul_pos (by omega) h2
  have h4 : 1 ≤ 24 * (16 * M') * ((ℓ + 2) * (4 * (16 * M') ^ 2)) := Nat.mul_pos h1 h3
  have h5 : 1 ≤ 24 * (16 * M') * (4 * (16 * M') ^ 2) := Nat.mul_pos h1 h2
  exact Nat.mul_pos h4 (Nat.mul_pos h5 h5)

private lemma quadTupleCard16_le_poly {ℓ M' : ℕ} (hℓ : ℓ < M') (hM' : 1 ≤ M') :
    quadTupleCard ℓ (16 * M') ≤ 2 * 10 ^ 18 * M' ^ 10 := by
  have hcard : quadTupleCard ℓ (16 * M') = Fintype.card (QuadTuple ℓ (16 * M')) := by
    rw [← Fintype.card_fin (quadTupleCard ℓ (16 * M'))]
    exact Fintype.card_congr (quadTupleEquivIdx ℓ (16 * M'))
  rw [hcard]
  have h1 := rotatedQuadrature_card_le (M := M') hℓ hM' (P₁ := 16 * M')
  calc Fintype.card (QuadTuple ℓ (16 * M'))
      ≤ 1769472 * M' * (16 * M') ^ 9 := h1
    _ = 1769472 * 16 ^ 9 * M' ^ 10 := by ring
    _ ≤ 2 * 10 ^ 18 * M' ^ 10 := Nat.mul_le_mul_right _ (by decide)

private lemma quadTupleCard16_le_two_pow {ℓ M' : ℕ} (hℓ : ℓ < M') (hM' : 1024 ≤ M') :
    quadTupleCard ℓ (16 * M') ≤ 2 ^ (11 * M') := by
  have hcard : quadTupleCard ℓ (16 * M') = Fintype.card (QuadTuple ℓ (16 * M')) := by
    rw [← Fintype.card_fin (quadTupleCard ℓ (16 * M'))]
    exact Fintype.card_congr (quadTupleEquivIdx ℓ (16 * M'))
  rw [hcard]
  have h1 := rotatedQuadrature_card_le (M := M') hℓ (by omega) (P₁ := 16 * M')
  have hMlt : M' < 2 ^ M' := Nat.lt_two_pow_self
  calc Fintype.card (QuadTuple ℓ (16 * M'))
      ≤ 1769472 * M' * (16 * M') ^ 9 := h1
    _ ≤ 2 ^ 21 * 2 ^ M' * (16 * 2 ^ M') ^ 9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (le_of_lt hMlt))
          (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) (le_of_lt hMlt)) 9)
    _ = 2 ^ (21 + 36) * 2 ^ (10 * M') := by
        rw [Nat.mul_pow, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ 2 ^ M' * 2 ^ (10 * M') :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ (11 * M') := by rw [← pow_add]; congr 1; omega

lemma gbQuadStride₂_pos {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    1 ≤ gbQuadStride₂ a := by
  unfold gbQuadStride₂; split_ifs
  · exact quadTupleCard16_pos (by have := le_trans hM₀ a.hM'; omega)
  · exact le_rfl

lemma gbQuadCard_pos {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    1 ≤ gbQuadCard a := by
  unfold gbQuadCard
  have h1 : 1 ≤ (if a.mask₁ then quadTupleCard a.ℓd₁ (16 * a.M') else 1) := by
    split_ifs
    · exact quadTupleCard16_pos (by have := le_trans hM₀ a.hM'; omega)
    · exact le_rfl
  exact Nat.mul_pos h1 (gbQuadStride₂_pos hM₀ a)

lemma gbQuadCard_le_poly {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    gbQuadCard a ≤ 4 * 10 ^ 36 * a.M' ^ 20 := by
  have hM1 : 1 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
  have h1 : (if a.mask₁ then quadTupleCard a.ℓd₁ (16 * a.M') else 1) ≤ 2 * 10 ^ 18 * a.M' ^ 10 := by
    split_ifs
    · exact quadTupleCard16_le_poly a.hℓd₁_lt hM1
    · have : 1 ≤ a.M' ^ 10 := one_le_pow₀ hM1; omega
  have h2 : gbQuadStride₂ a ≤ 2 * 10 ^ 18 * a.M' ^ 10 := by
    unfold gbQuadStride₂; split_ifs
    · exact quadTupleCard16_le_poly a.hℓd₂_lt hM1
    · have : 1 ≤ a.M' ^ 10 := one_le_pow₀ hM1; omega
  unfold gbQuadCard
  calc _ ≤ (2 * 10 ^ 18 * a.M' ^ 10) * (2 * 10 ^ 18 * a.M' ^ 10) := Nat.mul_le_mul h1 h2
    _ = 4 * 10 ^ 36 * a.M' ^ 20 := by ring

lemma gbQuadCard_le_two_pow {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    gbQuadCard a ≤ 2 ^ (22 * a.M') := by
  have hM1024 : 1024 ≤ a.M' := le_trans hM₀ a.hM'
  have h1 : (if a.mask₁ then quadTupleCard a.ℓd₁ (16 * a.M') else 1) ≤ 2 ^ (11 * a.M') := by
    split_ifs
    · exact quadTupleCard16_le_two_pow a.hℓd₁_lt hM1024
    · exact Nat.one_le_pow _ _ (by decide)
  have h2 : gbQuadStride₂ a ≤ 2 ^ (11 * a.M') := by
    unfold gbQuadStride₂; split_ifs
    · exact quadTupleCard16_le_two_pow a.hℓd₂_lt hM1024
    · exact Nat.one_le_pow _ _ (by decide)
  unfold gbQuadCard
  calc _ ≤ 2 ^ (11 * a.M') * 2 ^ (11 * a.M') := Nat.mul_le_mul h1 h2
    _ = 2 ^ (22 * a.M') := by rw [← pow_add]; congr 1; omega

lemma gbQuadIdx₁_lt {M₀ : ℕ} (hM₀ : 16 ≤ M₀) {a : GoldbachBoxInstance M₀} {idx : ℕ}
    (hIdx : idx < gbQuadCard a) (hm₁ : a.mask₁ = true) :
    gbQuadIdx₁ a idx < quadTupleCard a.ℓd₁ (16 * a.M') := by
  unfold gbQuadIdx₁
  have hs := gbQuadStride₂_pos hM₀ a
  refine (Nat.div_lt_iff_lt_mul hs).mpr ?_
  simpa only [gbQuadCard, hm₁, ↓reduceIte] using hIdx

lemma gbQuadIdx₂_lt {M₀ : ℕ} (hM₀ : 16 ≤ M₀) {a : GoldbachBoxInstance M₀} (idx : ℕ)
    (hm₂ : a.mask₂ = true) :
    gbQuadIdx₂ a idx < quadTupleCard a.ℓd₂ (16 * a.M') := by
  unfold gbQuadIdx₂ gbQuadStride₂
  simp only [hm₂, ↓reduceIte]
  exact Nat.mod_lt idx (quadTupleCard16_pos (by have := le_trans hM₀ a.hM'; omega))

/-! ## Section 2: Bitwise Wire Weights, Exact Product Alignment & `5/8` Rounding Certificate -/

/-- Rounded `IntPair` bitwise weight list for `goldbachBoxDesignatedWires a` at flat node `idx`. -/
def gbUvsFn {M₀ : ℕ} (a : GoldbachBoxInstance M₀) (idx : ℕ) : List IntPair :=
  let P₀ := gbP0 a.M' (goldbachBoxDesignatedWires a).length
  let σ₁ := quadTupleRawOfIdx a.ℓd₁ (16 * a.M') (gbQuadIdx₁ a idx)
  let σ₂ := quadTupleRawOfIdx a.ℓd₂ (16 * a.M') (gbQuadIdx₂ a idx)
  (if a.mask₁ then quadWeightsApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') σ₁ P₀ else []) ++
  (if a.mask₂ then quadWeightsApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') σ₂ P₀ else [])

lemma gbUvsFn_length {M₀ : ℕ} (a : GoldbachBoxInstance M₀) (idx : ℕ) :
    (gbUvsFn a idx).length = (goldbachBoxDesignatedWires a).length := by
  unfold gbUvsFn goldbachBoxDesignatedWires
  cases a.mask₁ <;> cases a.mask₂ <;> simp [quadWeightsApprox_length, busAt_length] <;> ring

/-- Exact complex target weight on designated wire `t` at flat node `idx < gbQuadCard a`. -/
noncomputable def gbTrueWeight {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀)
    (idx : ℕ) (hIdx : idx < gbQuadCard a) (t : Fin (goldbachBoxDesignatedWires a).length) : ℂ :=
  if h1 : a.mask₁ = true then
    if ht : t.val < 4 * a.M' then
      quadTrueWeight a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M')
        (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx h1⟩)
        ⟨t.val, ht⟩
    else if h2 : a.mask₂ = true then
      quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
        (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx h2⟩)
        ⟨t.val - 4 * a.M', by
          have hlen := (goldbachBoxDesignatedWires_bounds (by omega) a).1
          unfold goldbachActiveCount at hlen
          simp only [h1, h2, ↓reduceIte] at hlen; omega⟩
    else 1
  else if h2 : a.mask₂ = true then
    quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
      (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx h2⟩)
      ⟨t.val, by
        have hlen := (goldbachBoxDesignatedWires_bounds (by omega) a).1
        unfold goldbachActiveCount at hlen
        have h1f : a.mask₁ = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte] at hlen; omega⟩
  else 1

private lemma bitsToNatList_testBit_g (bs : List Bool) :
    ∀ r (hr : r < bs.length), (bitsToNatList bs).testBit r = bs[r]'hr := by
  induction bs with
  | nil => intro r hr; simp at hr
  | cons b bs ih =>
    intro r hr
    cases r with
    | zero =>
      simp only [bitsToNatList, List.getElem_cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ r =>
      have hr' : r < bs.length := by simpa using hr
      simp only [bitsToNatList, List.getElem_cons_succ, Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * bitsToNatList bs) / 2 = bitsToNatList bs := by cases b <;> [simp; (simp; omega)]
      rw [hdiv]; exact ih r hr'

private lemma busVal_busAt_testBit_g (M' b r : ℕ) (hr : r < M') (val : ℕ → Bool) :
    (busVal (busAt M' b) val).testBit r = val (b * M' + r) := by
  unfold busVal
  have hlen : ((busAt M' b).map val).length = M' := by simp [busAt_length]
  have h := bitsToNatList_testBit_g ((busAt M' b).map val) r (by omega)
  simpa [busAt] using h

private lemma fourBus_getElem (M' b₀ : ℕ) (t : ℕ) (ht : t < 4 * M') :
    let ws := busAt M' b₀ ++ busAt M' (b₀ + 1) ++ busAt M' (b₀ + 2) ++ busAt M' (b₀ + 3)
    ws[t]'(by simp only [ws, List.length_append, busAt_length]; omega) =
      if t < M' then b₀ * M' + t
      else if t < 2 * M' then (b₀ + 1) * M' + (t - M')
      else if t < 3 * M' then (b₀ + 2) * M' + (t - 2 * M')
      else (b₀ + 3) * M' + (t - 3 * M') := by
  intro ws
  have hL0 : (busAt M' b₀).length = M' := busAt_length M' b₀
  have hL1 : (busAt M' (b₀ + 1)).length = M' := busAt_length M' (b₀ + 1)
  have hL2 : (busAt M' (b₀ + 2)).length = M' := busAt_length M' (b₀ + 2)
  have hget : ∀ k r (hr : r < M'), (busAt M' k)[r]'(by rw [busAt_length]; exact hr) = k * M' + r := by
    intro k r hr; simp [busAt]
  by_cases h1 : t < M'
  · simp only [h1, ↓reduceIte, ws]
    rw [List.getElem_append_left (by simp [hL0, hL1, hL2]; omega),
      List.getElem_append_left (by simp [hL0, hL1]; omega),
      List.getElem_append_left (by omega)]
    exact hget b₀ t h1
  · by_cases h2 : t < 2 * M'
    · simp only [h1, h2, ↓reduceIte, ws]
      rw [List.getElem_append_left (by simp [hL0, hL1, hL2]; omega),
        List.getElem_append_left (by simp [hL0, hL1]; omega),
        List.getElem_append_right (by omega)]
      simp only [hL0]; exact hget (b₀ + 1) (t - M') (by omega)
    · by_cases h3 : t < 3 * M'
      · simp only [h1, h2, h3, ↓reduceIte, ws]
        rw [List.getElem_append_left (by simp [hL0, hL1, hL2]; omega),
          List.getElem_append_right (by simp [hL0, hL1]; omega)]
        simp only [List.length_append, hL0, hL1, show t - (M' + M') = t - 2 * M' by omega]
        exact hget (b₀ + 2) (t - 2 * M') (by omega)
      · simp only [h1, h2, h3, ↓reduceIte, ws]
        rw [List.getElem_append_right (by simp [hL0, hL1, hL2]; omega)]
        simp only [List.length_append, hL0, hL1, hL2, show t - (M' + M' + M') = t - 3 * M' by omega]
        exact hget (b₀ + 3) (t - 3 * M') (by omega)

private lemma coord_quad_prod_eq (M' b₀ ℓd ℓm ℓy P₁ : ℕ) (σ : QuadTuple ℓd P₁)
    (val : ℕ → Bool) :
    let ws := busAt M' b₀ ++ busAt M' (b₀ + 1) ++ busAt M' (b₀ + 2) ++ busAt M' (b₀ + 3)
    (∏ t : Fin (4 * M'),
      if val (ws[t.val]'(by simp only [ws, List.length_append, busAt_length]; omega)) then
        quadTrueWeight ℓd ℓm ℓy M' P₁ σ t
      else 1) =
    ∏ j ∈ Finset.range M',
      (if (busVal (busAt M' b₀) val).testBit j then quadFactorD ℓd P₁ σ j else 1) *
      (if (busVal (busAt M' (b₀ + 1)) val).testBit j then quadFactorH ℓd P₁ σ j else 1) *
      (if (busVal (busAt M' (b₀ + 2)) val).testBit j then quadFactorM ℓd ℓm P₁ σ j else 1) *
      (if (busVal (busAt M' (b₀ + 3)) val).testBit j then quadFactorY ℓd ℓy P₁ σ j else 1) := by
  intro ws
  rw [← quadTrueWeight_prod_eq ℓd ℓm ℓy M' P₁ _ _ _ _ σ]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hw := fourBus_getElem M' b₀ t.val t.isLt
  dsimp only [ws] at hw ⊢
  rw [hw]
  have hbit : val (if t.val < M' then b₀ * M' + t.val
      else if t.val < 2 * M' then (b₀ + 1) * M' + (t.val - M')
      else if t.val < 3 * M' then (b₀ + 2) * M' + (t.val - 2 * M')
      else (b₀ + 3) * M' + (t.val - 3 * M')) =
      quadBitAt M' (busVal (busAt M' b₀) val) (busVal (busAt M' (b₀ + 1)) val)
        (busVal (busAt M' (b₀ + 2)) val) (busVal (busAt M' (b₀ + 3)) val) t.val := by
    unfold quadBitAt
    by_cases h1 : t.val < M'
    · simp only [h1, ↓reduceIte, busVal_busAt_testBit_g M' b₀ t.val h1]
    · by_cases h2 : t.val < 2 * M'
      · simp only [h1, h2, ↓reduceIte, busVal_busAt_testBit_g M' (b₀ + 1) (t.val - M') (by omega)]
      · by_cases h3 : t.val < 3 * M'
        · simp only [h1, h2, h3, ↓reduceIte, busVal_busAt_testBit_g M' (b₀ + 2) (t.val - 2 * M') (by omega)]
        · simp only [h1, h2, h3, ↓reduceIte, busVal_busAt_testBit_g M' (b₀ + 3) (t.val - 3 * M') (by omega)]
  rw [hbit]

/-- Bitwise factor product for a single active coordinate `(d, h, m, y)`. -/
noncomputable def quadCoordProd (ℓd ℓm ℓy M' P₁ : ℕ) (σ : QuadTuple ℓd P₁) (d h m y : ℕ) : ℂ :=
  ∏ j ∈ Finset.range M',
    (if d.testBit j then quadFactorD ℓd P₁ σ j else 1) *
    (if h.testBit j then quadFactorH ℓd P₁ σ j else 1) *
    (if m.testBit j then quadFactorM ℓd ℓm P₁ σ j else 1) *
    (if y.testBit j then quadFactorY ℓd ℓy P₁ σ j else 1)

/-- Bitwise wire-product equality linking `extendWire` on `goldbachBoxDesignatedWires a` to the
active-coordinate `quadCoordProd` product. -/
theorem goldbachBox_prod_eq_quad {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀)
    (idx : ℕ) (hIdx : idx < gbQuadCard a) (w : Fin (goldbachBoxCircuitDesc a).nWires → Bool) :
    let D := goldbachBoxCircuitDesc a
    let ws := goldbachBoxDesignatedWires a
    let val := extendWire D w
    (∏ t : Fin ws.length,
      if val (ws[t.val]'t.isLt) then gbTrueWeight hM₀ a idx hIdx t else 1) =
    (if h1 : a.mask₁ = true then
      quadCoordProd a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M')
        (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx h1⟩)
        (busVal (busAt a.M' 2) val) (busVal (busAt a.M' 3) val)
        (busVal (busAt a.M' 4) val) (busVal (busAt a.M' 5) val)
     else 1) *
    (if h2 : a.mask₂ = true then
      quadCoordProd a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
        (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx h2⟩)
        (busVal (busAt a.M' 8) val) (busVal (busAt a.M' 9) val)
        (busVal (busAt a.M' 10) val) (busVal (busAt a.M' 11) val)
     else 1) := by
  intro D ws val
  by_cases hm1 : a.mask₁ = true
  · by_cases hm2 : a.mask₂ = true
    · simp only [hm1, hm2, ↓reduceDIte]
      have hlen : ws.length = 4 * a.M' + 4 * a.M' := by
        have h := (goldbachBoxDesignatedWires_bounds (by omega) a).1
        unfold goldbachActiveCount at h; simp only [hm1, hm2, ↓reduceIte] at h; dsimp only [ws]; omega
      set ws1 := busAt a.M' 2 ++ busAt a.M' 3 ++ busAt a.M' 4 ++ busAt a.M' 5
      set ws2 := busAt a.M' 8 ++ busAt a.M' 9 ++ busAt a.M' 10 ++ busAt a.M' 11
      have hws : ws = ws1 ++ ws2 := by unfold ws goldbachBoxDesignatedWires; simp [hm1, hm2, ws1, ws2]
      have hws1L : ws1.length = 4 * a.M' := by simp [ws1, busAt_length]; ring
      have hws2L : ws2.length = 4 * a.M' := by simp [ws2, busAt_length]; ring
      have hsplit : (∏ t : Fin ws.length, if val (ws[t.val]'t.isLt) then gbTrueWeight hM₀ a idx hIdx t else 1) =
          (∏ t : Fin (4 * a.M'), if val (ws1[t.val]'(by omega)) then
              quadTrueWeight a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M')
                (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx hm1⟩) t else 1) *
          (∏ t : Fin (4 * a.M'), if val (ws2[t.val]'(by omega)) then
              quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
                (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩) t else 1) := by
        have h1 : (∏ t : Fin ws.length, if val (ws[t.val]'t.isLt) then gbTrueWeight hM₀ a idx hIdx t else 1) =
            ∏ t : Fin (4 * a.M' + 4 * a.M'),
              if val (ws[t.val]'(hlen.symm ▸ t.isLt)) then gbTrueWeight hM₀ a idx hIdx ⟨t.val, hlen.symm ▸ t.isLt⟩ else 1 := by
          refine Finset.prod_bij (fun t _ => ⟨t.val, hlen ▸ t.isLt⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t _ => ⟨⟨t.val, hlen.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [h1, Fin.prod_univ_add]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_) (Finset.prod_congr rfl fun t _ => ?_)
        · have hget : ws[t.val]'(hlen.symm ▸ (Fin.castAdd (4 * a.M') t).isLt) = ws1[t.val]'(by omega) := by
            simp only [hws]; exact List.getElem_append_left (by omega)
          simp only [Fin.val_castAdd, hget, gbTrueWeight, hm1, t.isLt, ↓reduceDIte]
        · have hge : ¬(4 * a.M' + t.val < 4 * a.M') := by omega
          have hget : ws[4 * a.M' + t.val]'(hlen.symm ▸ (Fin.natAdd (4 * a.M') t).isLt) = ws2[t.val]'(by omega) := by
            simp only [hws]; rw [List.getElem_append_right (by omega)]; simp [hws1L]
          simp only [Fin.val_natAdd, hget, gbTrueWeight, hm1, hm2, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hsplit]
      exact congrArg₂ (· * ·)
        (coord_quad_prod_eq a.M' 2 a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') _ val)
        (coord_quad_prod_eq a.M' 8 a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') _ val)
    · have hm2f : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hm1, hm2f, Bool.false_eq_true, ↓reduceDIte, mul_one]
      set ws1 := busAt a.M' 2 ++ busAt a.M' 3 ++ busAt a.M' 4 ++ busAt a.M' 5
      have hws : ws = ws1 := by unfold ws goldbachBoxDesignatedWires; simp [hm1, hm2f, ws1]
      have hlen : ws.length = 4 * a.M' := by rw [hws]; simp [ws1, busAt_length]; ring
      unfold quadCoordProd
      rw [← coord_quad_prod_eq a.M' 2 a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') _ val]
      refine Finset.prod_bij (fun t _ => ⟨t.val, hlen ▸ t.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun t _ => ⟨⟨t.val, hlen.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
      have ht : t.val < 4 * a.M' := hlen ▸ t.isLt
      simp only [gbTrueWeight, hm1, ht, ↓reduceDIte, hws]; rfl
  · have hm2 : a.mask₂ = true := by rcases a.hMaskNonempty with h | h; exact absurd h hm1; exact h
    have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
    simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceDIte, one_mul]
    set ws2 := busAt a.M' 8 ++ busAt a.M' 9 ++ busAt a.M' 10 ++ busAt a.M' 11
    have hws : ws = ws2 := by unfold ws goldbachBoxDesignatedWires; simp [hm1f, hm2, ws2]
    have hlen : ws.length = 4 * a.M' := by rw [hws]; simp [ws2, busAt_length]; ring
    unfold quadCoordProd
    rw [← coord_quad_prod_eq a.M' 8 a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') _ val]
    refine Finset.prod_bij (fun t _ => ⟨t.val, hlen ▸ t.isLt⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ => ⟨⟨t.val, hlen.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
    simp only [gbTrueWeight, hm1f, hm2, Bool.false_eq_true, ↓reduceDIte, hws]; rfl

private lemma single_quadTrueWeight_prod_norm_le {ℓd ℓm ℓy M' : ℕ} (hM' : 16 ≤ M')
    (σ : QuadTuple ℓd (16 * M')) :
    ∏ t : Fin (4 * M'), max 1 ‖quadTrueWeight ℓd ℓm ℓy M' (16 * M') σ t‖ ≤ (2 : ℝ) ^ (1344 * M') := by
  have hP16 : 16 ≤ 16 * M' := by omega
  have h1 : (∏ t : Fin (4 * M'), max 1 ‖quadTrueWeight ℓd ℓm ℓy M' (16 * M') σ t‖) =
      ∏ j ∈ Finset.range M',
        max 1 ‖quadFactorD ℓd (16 * M') σ j‖ *
        max 1 ‖quadFactorH ℓd (16 * M') σ j‖ *
        max 1 ‖quadFactorM ℓd ℓm (16 * M') σ j‖ *
        max 1 ‖quadFactorY ℓd ℓy (16 * M') σ j‖ := by
    have hrange : (∏ t : Fin (4 * M'), max 1 ‖quadTrueWeight ℓd ℓm ℓy M' (16 * M') σ t‖) =
        ∏ k ∈ Finset.range (4 * M'),
          max 1 ‖if k < M' then quadFactorD ℓd (16 * M') σ k
            else if k < 2 * M' then quadFactorH ℓd (16 * M') σ (k - M')
            else if k < 3 * M' then quadFactorM ℓd ℓm (16 * M') σ (k - 2 * M')
            else quadFactorY ℓd ℓy (16 * M') σ (k - 3 * M')‖ := by
      rw [← Fin.prod_univ_eq_prod_range]; rfl
    rw [hrange, show 4 * M' = ((M' + M') + M') + M' by omega,
      Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    · refine Finset.prod_congr rfl fun j hj => by have := Finset.mem_range.mp hj; simp [this]
    · refine Finset.prod_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        simp [show ¬(M' + j < M') by omega, show M' + j < 2 * M' by omega]
    · refine Finset.prod_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        simp [show ¬(M' + M' + j < M') by omega, show ¬(M' + M' + j < 2 * M') by omega,
          show M' + M' + j < 3 * M' by omega, show M' + M' + j - 2 * M' = j by omega]
    · refine Finset.prod_congr rfl fun j _ => by
        simp [show ¬(M' + M' + M' + j < M') by omega, show ¬(M' + M' + M' + j < 2 * M') by omega,
          show ¬(M' + M' + M' + j < 3 * M') by omega, show M' + M' + M' + j - 3 * M' = j by omega]
  rw [h1]
  refine le_trans (rotatedQuadrature_partial_prod_le hP16 σ) ?_
  have hexp_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (42 * ((16 * M' : ℕ) : ℝ))
      = (Real.exp 1) ^ (672 * M') := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (4 : ℝ) ^ (672 * M') := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp_le _
    _ = (2 : ℝ) ^ (1344 * M') := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring

/-- Partial-product norm bound matching `matrixChain_driver_tm2` with `r = 2, C₂ = 672`. -/
theorem goldbachBox_trueWeight_prod_norm_le {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    (a : GoldbachBoxInstance M₀) (idx : ℕ) (hIdx : idx < gbQuadCard a) :
    ∏ t : Fin (goldbachBoxDesignatedWires a).length, max 1 ‖gbTrueWeight hM₀ a idx hIdx t‖ ≤
      (2 : ℝ) ^ (672 * 2 ^ 2 * a.M') := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hpow12 : (2 : ℝ) ^ (1344 * a.M') ≤ (2 : ℝ) ^ (672 * 2 ^ 2 * a.M') :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlen_eq := (goldbachBoxDesignatedWires_bounds (by omega) a).1
  by_cases hm1 : a.mask₁ = true
  · by_cases hm2 : a.mask₂ = true
    · have hL : (goldbachBoxDesignatedWires a).length = 4 * a.M' + 4 * a.M' := by
        unfold goldbachActiveCount at hlen_eq; simp only [hm1, hm2, ↓reduceIte] at hlen_eq; omega
      have hsplit : (∏ t : Fin (goldbachBoxDesignatedWires a).length, max 1 ‖gbTrueWeight hM₀ a idx hIdx t‖) =
          (∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M')
            (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx hm1⟩) t‖) *
          (∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
            (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩) t‖) := by
        have h1 : (∏ t : Fin (goldbachBoxDesignatedWires a).length, max 1 ‖gbTrueWeight hM₀ a idx hIdx t‖) =
            ∏ t : Fin (4 * a.M' + 4 * a.M'), max 1 ‖gbTrueWeight hM₀ a idx hIdx ⟨t.val, hL.symm ▸ t.isLt⟩‖ := by
          refine Finset.prod_bij (fun t _ => ⟨t.val, hL ▸ t.isLt⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t _ => ⟨⟨t.val, hL.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [h1, Fin.prod_univ_add]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_) (Finset.prod_congr rfl fun t _ => ?_)
        · simp only [Fin.val_castAdd, gbTrueWeight, hm1, t.isLt, ↓reduceDIte]
        · have hge : ¬(4 * a.M' + t.val < 4 * a.M') := by omega
          simp only [Fin.val_natAdd, gbTrueWeight, hm1, hm2, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hsplit]
      calc _ ≤ (2 : ℝ) ^ (1344 * a.M') * (2 : ℝ) ^ (1344 * a.M') :=
            mul_le_mul (single_quadTrueWeight_prod_norm_le hM16 _)
              (single_quadTrueWeight_prod_norm_le hM16 _)
              (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        _ = (2 : ℝ) ^ (672 * 2 ^ 2 * a.M') := by rw [← pow_add]; congr 1; ring
    · have hm2f : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      have hL : (goldbachBoxDesignatedWires a).length = 4 * a.M' := by
        unfold goldbachActiveCount at hlen_eq; simp only [hm1, hm2f, Bool.false_eq_true, ↓reduceIte] at hlen_eq; omega
      have h1 : (∏ t : Fin (goldbachBoxDesignatedWires a).length, max 1 ‖gbTrueWeight hM₀ a idx hIdx t‖) =
          ∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M')
            (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx hm1⟩) t‖ := by
        refine Finset.prod_bij (fun t _ => ⟨t.val, hL ▸ t.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun t _ => ⟨⟨t.val, hL.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
        have ht : t.val < 4 * a.M' := hL ▸ t.isLt
        simp only [gbTrueWeight, hm1, ht, ↓reduceDIte]
      rw [h1]; exact le_trans (single_quadTrueWeight_prod_norm_le hM16 _) hpow12
  · have hm2 : a.mask₂ = true := by rcases a.hMaskNonempty with h | h; exact absurd h hm1; exact h
    have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
    have hL : (goldbachBoxDesignatedWires a).length = 4 * a.M' := by
      unfold goldbachActiveCount at hlen_eq; simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceIte] at hlen_eq; omega
    have h1 : (∏ t : Fin (goldbachBoxDesignatedWires a).length, max 1 ‖gbTrueWeight hM₀ a idx hIdx t‖) =
        ∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
          (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩) t‖ := by
      refine Finset.prod_bij (fun t _ => ⟨t.val, hL ▸ t.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun t _ => ⟨⟨t.val, hL.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
      simp only [gbTrueWeight, hm1f, hm2, Bool.false_eq_true, ↓reduceDIte]
    rw [h1]; exact le_trans (single_quadTrueWeight_prod_norm_le hM16 _) hpow12

/-- Exact `5/8` coordinate rounding certificate for `gbUvsFn` matching `matrixChain_driver_tm2`. -/
theorem gbUvsFn_hRound {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀)
    (idx : ℕ) (hIdx : idx < gbQuadCard a) (t : Fin (goldbachBoxDesignatedWires a).length) :
    let P₀ := gbP0 a.M' (goldbachBoxDesignatedWires a).length
    let uv := (gbUvsFn a idx)[t.val]'(by rw [gbUvsFn_length]; exact t.isLt)
    let w := gbTrueWeight hM₀ a idx hIdx t
    |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧
    |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 := by
  have hP16 : 16 ≤ 16 * a.M' := by have := le_trans hM₀ a.hM'; omega
  set P₀ := gbP0 a.M' (goldbachBoxDesignatedWires a).length
  by_cases hm1 : a.mask₁ = true
  · set σ₁ := quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx hm1⟩
    have hraw₁ : quadTupleRawOfIdx a.ℓd₁ (16 * a.M') (gbQuadIdx₁ a idx) = quadTupleToRaw σ₁ :=
      (quadTupleToRaw_ofIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx hm1⟩).symm
    by_cases ht : t.val < 4 * a.M'
    · have hget : (gbUvsFn a idx)[t.val]'(by rw [gbUvsFn_length]; exact t.isLt) =
          (quadWeightsApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') (quadTupleToRaw σ₁) P₀)[t.val]'(by
            rw [quadWeightsApprox_length]; exact ht) := by
        unfold gbUvsFn; simp only [hm1, ↓reduceIte]
        rw [List.getElem_append_left (by rw [quadWeightsApprox_length]; exact ht)]
        simp only [hraw₁, P₀]
      have hw : gbTrueWeight hM₀ a idx hIdx t = quadTrueWeight a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') σ₁ ⟨t.val, ht⟩ := by
        simp only [gbTrueWeight, hm1, ht, ↓reduceDIte, σ₁]
      dsimp only; rw [hget, hw]
      exact quadWeightsApprox_hRound hP16 σ₁ P₀ ⟨t.val, ht⟩
    · have hm2 : a.mask₂ = true := by
        have hlen := (goldbachBoxDesignatedWires_bounds (by omega) a).1
        unfold goldbachActiveCount at hlen
        by_contra h2; have h2f : a.mask₂ = false := Bool.eq_false_iff.mpr h2
        simp only [hm1, h2f, Bool.false_eq_true, ↓reduceIte] at hlen; omega
      set σ₂ := quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩
      have hraw₂ : quadTupleRawOfIdx a.ℓd₂ (16 * a.M') (gbQuadIdx₂ a idx) = quadTupleToRaw σ₂ :=
        (quadTupleToRaw_ofIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩).symm
      have ht2 : t.val - 4 * a.M' < 4 * a.M' := by
        have hlen := (goldbachBoxDesignatedWires_bounds (by omega) a).1
        unfold goldbachActiveCount at hlen; simp only [hm1, hm2, ↓reduceIte] at hlen; omega
      have hget : (gbUvsFn a idx)[t.val]'(by rw [gbUvsFn_length]; exact t.isLt) =
          (quadWeightsApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') (quadTupleToRaw σ₂) P₀)[t.val - 4 * a.M']'(by
            rw [quadWeightsApprox_length]; exact ht2) := by
        unfold gbUvsFn; simp only [hm1, hm2, ↓reduceIte]
        rw [List.getElem_append_right (by rw [quadWeightsApprox_length]; omega)]
        simp only [quadWeightsApprox_length, hraw₂, P₀]
      have hw : gbTrueWeight hM₀ a idx hIdx t = quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') σ₂ ⟨t.val - 4 * a.M', ht2⟩ := by
        simp only [gbTrueWeight, hm1, hm2, ht, ↓reduceDIte, σ₂]
      dsimp only; rw [hget, hw]
      exact quadWeightsApprox_hRound hP16 σ₂ P₀ ⟨t.val - 4 * a.M', ht2⟩
  · have hm2 : a.mask₂ = true := by rcases a.hMaskNonempty with h | h; exact absurd h hm1; exact h
    have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
    set σ₂ := quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩
    have hraw₂ : quadTupleRawOfIdx a.ℓd₂ (16 * a.M') (gbQuadIdx₂ a idx) = quadTupleToRaw σ₂ :=
      (quadTupleToRaw_ofIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩).symm
    have ht2 : t.val < 4 * a.M' := by
      have hlen := (goldbachBoxDesignatedWires_bounds (by omega) a).1
      unfold goldbachActiveCount at hlen; simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceIte] at hlen; omega
    have hget : (gbUvsFn a idx)[t.val]'(by rw [gbUvsFn_length]; exact t.isLt) =
        (quadWeightsApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') (quadTupleToRaw σ₂) P₀)[t.val]'(by
          rw [quadWeightsApprox_length]; exact ht2) := by
      unfold gbUvsFn; simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceIte, List.nil_append, hraw₂, P₀]
    have hw : gbTrueWeight hM₀ a idx hIdx t = quadTrueWeight a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') σ₂ ⟨t.val, ht2⟩ := by
      simp only [gbTrueWeight, hm1f, hm2, Bool.false_eq_true, ↓reduceDIte, σ₂]
    dsimp only; rw [hget, hw]
    exact quadWeightsApprox_hRound hP16 σ₂ P₀ ⟨t.val, ht2⟩

/-! ## Section 3: Box Flat-Index Construction & Exact Algebraic Decomposition -/

/-- Number of single-coordinate dyadic triples `(ℓd, ℓm, ℓy) ∈ [1, M') × [1, M') × [2, M')`. -/
def gbBoxSingleCount (M' : ℕ) : ℕ :=
  (M' - 1) * ((M' - 1) * (M' - 2))

/-- Decode flat single-coordinate box index into `(ℓd, ℓm, ℓy)`. -/
def gbBoxTriplesOfIdx (M' bIdx : ℕ) : ℕ × (ℕ × ℕ) :=
  let s2 := M' - 2
  let s1 := (M' - 1) * s2
  (bIdx / s1 + 1, ((bIdx % s1) / s2 + 1, (bIdx % s1) % s2 + 2))

/-- Number of dyadic boxes for subset `(mask₁, mask₂)` at bit-width `M'`. -/
def gbBoxCount (mask₁ mask₂ : Bool) (M' : ℕ) : ℕ :=
  (if mask₁ then gbBoxSingleCount M' else 1) * (if mask₂ then gbBoxSingleCount M' else 1)

lemma gbBoxCount_pos {M' : ℕ} (hM' : 16 ≤ M') (mask₁ mask₂ : Bool) :
    1 ≤ gbBoxCount mask₁ mask₂ M' := by
  have hb : 1 ≤ gbBoxSingleCount M' := by
    unfold gbBoxSingleCount; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  unfold gbBoxCount
  exact Nat.mul_pos (by split_ifs <;> omega) (by split_ifs <;> omega)

lemma gbBoxCount_le {M' : ℕ} (hM' : 16 ≤ M') (mask₁ mask₂ : Bool) :
    gbBoxCount mask₁ mask₂ M' ≤ M' ^ 6 := by
  have h1 : gbBoxSingleCount M' ≤ M' ^ 3 := by
    unfold gbBoxSingleCount
    rw [pow_succ, pow_succ, pow_one, mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have ha : (if mask₁ then gbBoxSingleCount M' else 1) ≤ M' ^ 3 := by
    split_ifs; exact h1; exact one_le_pow₀ (by omega)
  have hb : (if mask₂ then gbBoxSingleCount M' else 1) ≤ M' ^ 3 := by
    split_ifs; exact h1; exact one_le_pow₀ (by omega)
  unfold gbBoxCount
  calc _ ≤ M' ^ 3 * M' ^ 3 := Nat.mul_le_mul ha hb
    _ = M' ^ 6 := by rw [← pow_add]

lemma gbBoxCount_le_two_pow {M' : ℕ} (hM' : 16 ≤ M') (mask₁ mask₂ : Bool) :
    gbBoxCount mask₁ mask₂ M' ≤ 2 ^ (6 * M') := by
  have hlt : M' ≤ 2 ^ M' := le_of_lt Nat.lt_two_pow_self
  calc gbBoxCount mask₁ mask₂ M' ≤ M' ^ 6 := gbBoxCount_le hM' mask₁ mask₂
    _ ≤ (2 ^ M') ^ 6 := Nat.pow_le_pow_left hlt 6
    _ = 2 ^ (6 * M') := by rw [← pow_mul]; congr 1; ring

private lemma gbBoxTriplesOfIdx_bounds {M' idx : ℕ} (hM' : 3 ≤ M') (hidx : idx < gbBoxSingleCount M') :
    let t := gbBoxTriplesOfIdx M' idx
    1 ≤ t.1 ∧ t.1 < M' ∧ 1 ≤ t.2.1 ∧ t.2.1 < M' ∧ 2 ≤ t.2.2 ∧ t.2.2 < M' := by
  set s2 := M' - 2; set s1 := (M' - 1) * s2
  have hs2 : 0 < s2 := by omega
  have hs1 : 0 < s1 := Nat.mul_pos (by omega) hs2
  have hld : idx / s1 < M' - 1 := (Nat.div_lt_iff_lt_mul hs1).mpr (by simpa [gbBoxSingleCount, s1, s2] using hidx)
  have hrem : idx % s1 < (M' - 1) * s2 := Nat.mod_lt idx hs1
  have hlm : (idx % s1) / s2 < M' - 1 := (Nat.div_lt_iff_lt_mul hs2).mpr hrem
  have hln : (idx % s1) % s2 < s2 := Nat.mod_lt _ hs2
  dsimp only [s1, s2] at hld hrem hlm hln
  simp only [gbBoxTriplesOfIdx]
  exact ⟨Nat.le_add_left 1 _, by omega, Nat.le_add_left 1 _, by omega, Nat.le_add_left 2 _, by omega⟩

/-- Construct `GoldbachBoxInstance M₀` from `p : GoldbachEvalInput`, fixed non-empty mask `(mask₁, mask₂)`,
and flat box index `bIdx < gbBoxCount mask₁ mask₂ (gbM' M₀ p)`. -/
def gbBoxOfFlatIdx (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (mask₁ mask₂ : Bool)
    (hMask : mask₁ = true ∨ mask₂ = true) (p : GoldbachEvalInput)
    (bIdx : Fin (gbBoxCount mask₁ mask₂ (gbM' M₀ p))) : GoldbachBoxInstance M₀ :=
  let M' := gbM' M₀ p
  have hM'16 : 16 ≤ M' := by unfold M' gbM'; omega
  let c₂ := if mask₂ then gbBoxSingleCount M' else 1
  have hc₂ : 0 < c₂ := by
    dsimp only [c₂]; split_ifs
    · unfold gbBoxSingleCount; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    · exact Nat.zero_lt_one
  let t₁ := if mask₁ then gbBoxTriplesOfIdx M' (bIdx.val / c₂) else (0, (0, 0))
  let t₂ := if mask₂ then gbBoxTriplesOfIdx M' (bIdx.val % c₂) else (0, (0, 0))
  have hb₁ : mask₁ = true → 1 ≤ t₁.1 ∧ t₁.1 < M' ∧ 1 ≤ t₁.2.1 ∧ t₁.2.1 < M' ∧ 2 ≤ t₁.2.2 ∧ t₁.2.2 < M' := by
    intro hm; dsimp only [t₁]; simp only [hm, ↓reduceIte]
    refine gbBoxTriplesOfIdx_bounds (by omega) ((Nat.div_lt_iff_lt_mul hc₂).mpr ?_)
    simpa [gbBoxCount, hm, c₂] using bIdx.isLt
  have hb₂ : mask₂ = true → 1 ≤ t₂.1 ∧ t₂.1 < M' ∧ 1 ≤ t₂.2.1 ∧ t₂.2.1 < M' ∧ 2 ≤ t₂.2.2 ∧ t₂.2.2 < M' := by
    intro hm; dsimp only [t₂]; simp only [hm, ↓reduceIte]
    refine gbBoxTriplesOfIdx_bounds (by omega) ?_
    simpa [c₂, hm] using Nat.mod_lt bIdx.val hc₂
  { x := p.val.1, j₁ := p.val.2.1, j₂ := p.val.2.2, M' := M'
    mask₁ := mask₁, mask₂ := mask₂
    ℓd₁ := t₁.1, ℓm₁ := t₁.2.1, ℓy₁ := t₁.2.2
    ℓd₂ := t₂.1, ℓm₂ := t₂.2.1, ℓy₂ := t₂.2.2
    hj1_lo := p.property.1, hj1_hi := p.property.2.1
    hj2_lo := p.property.2.2.1, hj2_hi := p.property.2.2.2
    hM'_x := by unfold M' gbM'; omega
    hM' := by unfold M' gbM'; omega
    hMaskNonempty := hMask
    hℓd₁_lt := by by_cases h : mask₁ = true; exact (hb₁ h).2.1; simp [t₁, h]; omega
    hℓm₁_lt := by by_cases h : mask₁ = true; exact (hb₁ h).2.2.2.1; simp [t₁, h]; omega
    hℓy₁_lt := by by_cases h : mask₁ = true; exact (hb₁ h).2.2.2.2.2; simp [t₁, h]; omega
    hℓd₂_lt := by by_cases h : mask₂ = true; exact (hb₂ h).2.1; simp [t₂, h]; omega
    hℓm₂_lt := by by_cases h : mask₂ = true; exact (hb₂ h).2.2.2.1; simp [t₂, h]; omega
    hℓy₂_lt := by by_cases h : mask₂ = true; exact (hb₂ h).2.2.2.2.2; simp [t₂, h]; omega
    hℓ1_lo := fun h => ⟨(hb₁ h).1, (hb₁ h).2.2.1, (hb₁ h).2.2.2.2.1⟩
    hℓ2_lo := fun h => ⟨(hb₂ h).1, (hb₂ h).2.2.1, (hb₂ h).2.2.2.2.1⟩ }

/-- Exact complex witness weight on `goldbachBoxWitnesses a` for active coordinates. -/
noncomputable def gbWitnessWeight {M₀ : ℕ} (a : GoldbachBoxInstance M₀)
    (t : (ℕ × ℕ) × (CoordTuple × CoordTuple)) : ℂ :=
  (if a.mask₁ then W_exact t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1) *
  (if a.mask₂ then W_exact t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1)

/-- Exact complex sum over all dyadic boxes for a fixed non-empty mask `(mask₁, mask₂)`. -/
noncomputable def gbExactSubsetSum (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (mask₁ mask₂ : Bool)
    (hMask : mask₁ = true ∨ mask₂ = true) (p : GoldbachEvalInput) : ℂ :=
  ∑ bIdx : Fin (gbBoxCount mask₁ mask₂ (gbM' M₀ p)),
    ∑ t ∈ goldbachBoxWitnesses (gbBoxOfFlatIdx M₀ hM₀ mask₁ mask₂ hMask p bIdx),
      gbWitnessWeight (gbBoxOfFlatIdx M₀ hM₀ mask₁ mask₂ hMask p bIdx) t

private noncomputable def coordFullSum (y : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Icc 2 y) ×ˢ (Finset.Icc 2 y)).filter (fun p => p.1 * p.2 = y),
    ∑ w ∈ bezoutWitnesses p.1, W_exact p.1 w.1 p.2 y

private lemma vonMangoldtDivLogRat_eq_one_add_coordFullSum {y : ℕ} (hy : 4 ≤ y) :
    (vonMangoldtDivLogRat y : ℂ) = 1 + coordFullSum y := by
  have hR := vonMangoldtDivLogRat_eq_one_add_sum (by omega : 2 ≤ y)
  have hC := congrArg Complex.ofReal hR
  simp only [Complex.ofReal_ratCast, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast] at hC
  rw [hC]; congr 1; unfold coordFullSum
  refine Finset.sum_congr rfl fun p hp => ?_
  have hd2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
  rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_log (Nat.cast_nonneg _),
    moebius_eq_bezout_sum hd2, Finset.sum_mul]
  rfl

private def coordFullSet (y : ℕ) : Finset CoordTuple :=
  ((((Finset.Icc 2 y) ×ˢ (Finset.Icc 2 y)).filter (fun p => p.1 * p.2 = y)).sigma
    (fun p => bezoutWitnesses p.1)).image (fun z => (z.1.1, z.2.1, z.1.2, y, z.2.2.1, z.2.2.2))

private lemma coordFullSum_eq_coordFullSet (y : ℕ) :
    coordFullSum y = ∑ c ∈ coordFullSet y, W_exact c.1 c.2.1 c.2.2.1 c.2.2.2.1 := by
  unfold coordFullSum coordFullSet
  rw [Finset.sum_sigma', Finset.sum_image]
  rintro ⟨⟨d₁, m₁⟩, ⟨h₁, u₁, v₁⟩⟩ _ ⟨⟨d₂, m₂⟩, ⟨h₂, u₂, v₂⟩⟩ _ heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl, _, rfl, rfl⟩; rfl

private lemma mem_coordFullSet_iff {y : ℕ} {c : CoordTuple} :
    c ∈ coordFullSet y ↔
      2 ≤ c.1 ∧ c.1 ≤ y ∧ 2 ≤ c.2.2.1 ∧ c.2.2.1 ≤ y ∧ c.1 * c.2.2.1 = y ∧ c.2.2.2.1 = y ∧
      1 ≤ c.2.1 ∧ c.2.1 < c.1 ∧ 1 ≤ c.2.2.2.2.1 ∧ c.2.2.2.2.1 < c.1 ∧
      c.2.2.2.2.2 < c.2.1 ∧ c.2.2.2.2.1 * c.2.1 = c.2.2.2.2.2 * c.1 + 1 := by
  unfold coordFullSet
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨d, m⟩, ⟨h, u, v⟩⟩, ⟨⟨⟨⟨hd2, hdy⟩, ⟨hm2, hmy⟩⟩, hdm⟩, hbz⟩, rfl⟩
    dsimp only at hbz
    rcases mem_bezoutWitnesses.mp hbz with ⟨hh1, hhd, hu1, hud, hvh, hbe⟩
    exact ⟨hd2, hdy, hm2, hmy, hdm, rfl, hh1, hhd, hu1, hud, hvh, hbe⟩
  · rintro ⟨hd2, hdy, hm2, hmy, hdm, hy, hh1, hhd, hu1, hud, hvh, hbz⟩
    refine ⟨⟨(c.1, c.2.2.1), (c.2.1, c.2.2.2.2.1, c.2.2.2.2.2)⟩,
      ⟨⟨⟨⟨hd2, hdy⟩, ⟨hm2, hmy⟩⟩, hdm⟩, mem_bezoutWitnesses.mpr ⟨hh1, hhd, hu1, hud, hvh, hbz⟩⟩, ?_⟩
    rcases c with ⟨d, h, m, y', u, v⟩; dsimp only at hy; subst hy; rfl

private lemma log2_eq_of_dyadic {x ℓ : ℕ} (h1 : 2 ^ ℓ ≤ x) (h2 : x < 2 ^ (ℓ + 1)) :
    Nat.log 2 x = ℓ := by
  have ha : ℓ ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) h1
  have hb : Nat.log 2 x < ℓ + 1 :=
    Nat.log_lt_of_lt_pow (by have := Nat.one_le_pow ℓ 2 (by decide); omega) h2
  omega

private lemma gbBoxTriplesOfIdx_inj {M' i₁ i₂ : ℕ} (_hM' : 3 ≤ M')
    (heq : gbBoxTriplesOfIdx M' i₁ = gbBoxTriplesOfIdx M' i₂) : i₁ = i₂ := by
  set s2 := M' - 2; set s1 := (M' - 1) * s2
  simp only [gbBoxTriplesOfIdx, Prod.mk.injEq] at heq
  rcases heq with ⟨h1, h2, h3⟩
  have hq : i₁ / s1 = i₂ / s1 := by dsimp only [s1, s2]; omega
  have hr1 : i₁ % s1 / s2 = i₂ % s1 / s2 := by dsimp only [s1, s2]; omega
  have hr2 : i₁ % s1 % s2 = i₂ % s1 % s2 := by dsimp only [s1, s2]; omega
  have hrm : i₁ % s1 = i₂ % s1 := by
    have a := Nat.div_add_mod (i₁ % s1) s2; have b := Nat.div_add_mod (i₂ % s1) s2; nlinarith
  have a := Nat.div_add_mod i₁ s1; have b := Nat.div_add_mod i₂ s1; nlinarith

private lemma gbExactSubsetSum_eq_empty_sum {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (mask₁ mask₂ : Bool)
    (hMask : mask₁ = true ∨ mask₂ = true) (p : GoldbachEvalInput) :
    gbExactSubsetSum M₀ hM₀ mask₁ mask₂ hMask p =
      ∑ n₁ ∈ goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2,
        (if mask₁ then coordFullSum (rootOf (n₁ : ℤ) p.val.2.1) else 1) *
        (if mask₂ then coordFullSum (rootOf ((p.val.1.N - n₁ : ℕ) : ℤ) p.val.2.2) else 1) := by
  set x := p.val.1; set j₁ := p.val.2.1; set j₂ := p.val.2.2; set M' := gbM' M₀ p
  have hM'16 : 16 ≤ M' := by unfold M' gbM'; omega
  have hj1 : 1 ≤ j₁ := p.property.1
  have hj2 : 1 ≤ j₂ := p.property.2.2.1
  have hNlt : x.N < 2 ^ M' :=
    lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow x)
      (Nat.pow_le_pow_right (by decide) (by dsimp only [x, M']; unfold gbM'; omega))
  have hN0le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  let coordSet : Bool → ℕ → Finset CoordTuple := fun m y =>
    if m then coordFullSet y else {(0, 0, 0, y, 0, 0)}
  have hRHS : (∑ n₁ ∈ goldbachEmptySet x j₁ j₂,
      (if mask₁ then coordFullSum (rootOf (n₁ : ℤ) j₁) else 1) *
      (if mask₂ then coordFullSum (rootOf ((x.N - n₁ : ℕ) : ℤ) j₂) else 1)) =
      ∑ z ∈ (goldbachEmptySet x j₁ j₂).sigma (fun n₁ =>
        coordSet mask₁ (rootOf (n₁ : ℤ) j₁) ×ˢ coordSet mask₂ (rootOf ((x.N - n₁ : ℕ) : ℤ) j₂)),
        (if mask₁ then W_exact z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2.1 else 1) *
        (if mask₂ then W_exact z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 else 1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    refine congrArg₂ (· * ·) ?_ ?_
    · cases mask₁ <;> simp [coordSet, coordFullSum_eq_coordFullSet]
    · cases mask₂ <;> simp [coordSet, coordFullSum_eq_coordFullSet]
  rw [hRHS]; unfold gbExactSubsetSum; rw [Finset.sum_sigma']
  have hmemCoord : ∀ (m : Bool) (ℓd ℓm ℓy : ℕ) (c : CoordTuple),
      IsGoldbachCoordBox x.N m ℓd ℓm ℓy c → c ∈ coordSet m c.2.2.2.1 := by
    intro m ℓd ℓm ℓy c hc
    dsimp only [coordSet]; unfold IsGoldbachCoordBox at hc
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hc ⊢
      rcases c with ⟨d, h, m', y, u, v⟩; dsimp only at hc ⊢; rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    · simp only [↓reduceIte] at hc ⊢; rw [mem_coordFullSet_iff]
      rcases hc with ⟨hd2, _, _, _, hm2, _, _, _, _, _, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
      exact ⟨hd2, by rw [← hdm]; exact Nat.le_mul_of_pos_right _ (by omega),
        hm2, by rw [← hdm]; exact Nat.le_mul_of_pos_left _ (by omega), hdm, rfl, hh1, hhd, hu1, hud, hvh, hbz⟩
  refine Finset.sum_bij (fun z _ => ⟨z.2.1.1, z.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨bIdx, ⟨⟨n₁, n₂⟩, ⟨c₁, c₂⟩⟩⟩ hz
    set a := gbBoxOfFlatIdx M₀ hM₀ mask₁ mask₂ hMask p bIdx
    have hW : IsGoldbachBoxWitness a n₁ n₂ c₁ c₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2
    have hax : a.x = x := rfl; have haj1 : a.j₁ = j₁ := rfl; have haj2 : a.j₂ = j₂ := rfl
    have ham1 : a.mask₁ = mask₁ := rfl; have ham2 : a.mask₂ = mask₂ := rfl
    rcases hW with ⟨hn1_lo, hn1_hi, hsum, hy1_4, _, hp1, hy2_4, _, hp2, hc1, hc2⟩
    rw [hax] at hn1_hi hsum hc1 hc2; rw [haj1] at hp1; rw [haj2] at hp2; rw [ham1] at hc1; rw [ham2] at hc2
    have hn1_mem : n₁ ∈ goldbachEmptySet x j₁ j₂ := by
      simp only [goldbachEmptySet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1_lo, hn1_hi⟩, ⟨c₁.2.2.2.1, hy1_4, hp1.symm⟩, ⟨c₂.2.2.2.1, hy2_4, by omega⟩⟩
    have hr1 : rootOf (n₁ : ℤ) j₁ = c₁.2.2.2.1 :=
      rootOf_eq hj1 (by omega) (by exact_mod_cast hp1.symm)
    have hr2 : rootOf ((x.N - n₁ : ℕ) : ℤ) j₂ = c₂.2.2.2.1 :=
      rootOf_eq hj2 (by omega) (by exact_mod_cast (show x.N - n₁ = c₂.2.2.2.1 ^ j₂ by omega))
    simp only [Finset.mem_sigma, Finset.mem_product, hr1, hr2]
    exact ⟨hn1_mem, hmemCoord mask₁ a.ℓd₁ a.ℓm₁ a.ℓy₁ c₁ hc1, hmemCoord mask₂ a.ℓd₂ a.ℓm₂ a.ℓy₂ c₂ hc2⟩
  · rintro ⟨b₁, ⟨⟨n₁, n₂⟩, ⟨c₁, c₂⟩⟩⟩ hz₁ ⟨b₂, ⟨⟨n₁', n₂'⟩, ⟨c₁', c₂'⟩⟩⟩ hz₂ heq
    set a₁ := gbBoxOfFlatIdx M₀ hM₀ mask₁ mask₂ hMask p b₁
    set a₂ := gbBoxOfFlatIdx M₀ hM₀ mask₁ mask₂ hMask p b₂
    have hW₁ : IsGoldbachBoxWitness a₁ n₁ n₂ c₁ c₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz₁).2).2
    have hW₂ : IsGoldbachBoxWitness a₂ n₁' n₂' c₁' c₂' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz₂).2).2
    have hn1_eq : n₁ = n₁' := congrArg Sigma.fst heq
    have hc_eq : (c₁, c₂) = (c₁', c₂') := eq_of_heq (Sigma.mk.inj heq).2
    rcases Prod.mk.inj hc_eq with ⟨rfl, rfl⟩; subst hn1_eq
    have hn2_eq : n₂ = n₂' := by
      have h1 : n₁ + n₂ = x.N := hW₁.2.2.1; have h2 : n₁ + n₂' = x.N := hW₂.2.2.1; omega
    subst hn2_eq
    have htriEq : ∀ {c : CoordTuple} {i₁ i₂ : ℕ},
        IsGoldbachCoordBox x.N true (gbBoxTriplesOfIdx M' i₁).1 (gbBoxTriplesOfIdx M' i₁).2.1 (gbBoxTriplesOfIdx M' i₁).2.2 c →
        IsGoldbachCoordBox x.N true (gbBoxTriplesOfIdx M' i₂).1 (gbBoxTriplesOfIdx M' i₂).2.1 (gbBoxTriplesOfIdx M' i₂).2.2 c →
        i₁ = i₂ := by
      intro c i₁ i₂ h1 h2
      unfold IsGoldbachCoordBox at h1 h2; simp only [↓reduceIte] at h1 h2
      refine gbBoxTriplesOfIdx_inj (M' := M') (by clear * - hM'16; omega) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact (log2_eq_of_dyadic h1.2.2.1 h1.2.2.2.1).symm.trans (log2_eq_of_dyadic h2.2.2.1 h2.2.2.2.1)
      · exact (log2_eq_of_dyadic h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1).symm.trans
          (log2_eq_of_dyadic h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1)
      · exact (log2_eq_of_dyadic h1.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.1).symm.trans
          (log2_eq_of_dyadic h2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1)
    have hb_eq : b₁ = b₂ := by
      set c₂s := if mask₂ then gbBoxSingleCount M' else 1
      have hdiv : b₁.val / c₂s = b₂.val / c₂s := by
        by_cases hm1 : mask₁ = true
        · have hc1_1 := hW₁.2.2.2.2.2.2.2.2.2.1; have hc1_2 := hW₂.2.2.2.2.2.2.2.2.2.1
          dsimp only [a₁, a₂, gbBoxOfFlatIdx] at hc1_1 hc1_2; simp only [hm1, ↓reduceIte] at hc1_1 hc1_2
          exact htriEq hc1_1 hc1_2
        · have hm1f : mask₁ = false := Bool.eq_false_iff.mpr hm1
          have hb1 : b₁.val < c₂s := by simpa [gbBoxCount, hm1f, c₂s] using b₁.isLt
          have hb2 : b₂.val < c₂s := by simpa [gbBoxCount, hm1f, c₂s] using b₂.isLt
          rw [Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2]
      have hmod : b₁.val % c₂s = b₂.val % c₂s := by
        by_cases hm2 : mask₂ = true
        · have hc2_1 := hW₁.2.2.2.2.2.2.2.2.2.2; have hc2_2 := hW₂.2.2.2.2.2.2.2.2.2.2
          dsimp only [a₁, a₂, gbBoxOfFlatIdx] at hc2_1 hc2_2
          simp only [c₂s, hm2, ↓reduceIte] at hc2_1 hc2_2 ⊢
          exact htriEq hc2_1 hc2_2
        · have hm2f : mask₂ = false := Bool.eq_false_iff.mpr hm2; simp [c₂s, hm2f, Nat.mod_one]
      ext; have a := Nat.div_add_mod b₁.val c₂s; have b := Nat.div_add_mod b₂.val c₂s; nlinarith
    subst hb_eq; rfl
  · rintro ⟨n₁, ⟨c₁, c₂⟩⟩ hz
    rcases Finset.mem_sigma.mp hz with ⟨hn1_mem, hc_mem⟩
    rcases Finset.mem_product.mp hc_mem with ⟨hc1_mem, hc2_mem⟩
    dsimp only at hc1_mem hc2_mem
    simp only [goldbachEmptySet, Finset.mem_filter, Finset.mem_Icc] at hn1_mem
    rcases hn1_mem with ⟨⟨hn1_lo, hn1_hi⟩, ⟨y₁, hy1_4, hy1_eq⟩, ⟨y₂, hy2_4, hy2_eq⟩⟩
    have hr1 : rootOf (n₁ : ℤ) j₁ = y₁ := rootOf_eq hj1 (by omega) (by exact_mod_cast hy1_eq)
    have hr2 : rootOf ((x.N - n₁ : ℕ) : ℤ) j₂ = y₂ := rootOf_eq hj2 (by omega) (by exact_mod_cast hy2_eq)
    rw [hr1] at hc1_mem; rw [hr2] at hc2_mem
    have hy1_leN : y₁ ≤ x.N :=
      le_trans (le_trans (Nat.le_self_pow (by omega) y₁) (le_of_eq hy1_eq.symm)) (le_trans hn1_hi hN0le)
    have hy2_leN : y₂ ≤ x.N :=
      le_trans (le_trans (Nat.le_self_pow (by omega) y₂) (le_of_eq hy2_eq.symm)) (Nat.sub_le _ _)
    have hlog_enc : ∀ (c : CoordTuple) (y : ℕ), y ≤ x.N → 4 ≤ y → c ∈ coordFullSet y →
        let t := (Nat.log 2 c.1, (Nat.log 2 c.2.2.1, Nat.log 2 c.2.2.2.1))
        let s2 := M' - 2; let s1 := (M' - 1) * s2
        let e := (t.1 - 1) * s1 + ((t.2.1 - 1) * s2 + (t.2.2 - 2))
        e < gbBoxSingleCount M' ∧ gbBoxTriplesOfIdx M' e = t ∧
        c.1 < 2 ^ M' ∧ c.2.1 < 2 ^ M' ∧ c.2.2.1 < 2 ^ M' ∧ c.2.2.2.1 < 2 ^ M' ∧
        c.2.2.2.2.1 < 2 ^ M' ∧ c.2.2.2.2.2 < 2 ^ M' ∧
        IsGoldbachCoordBox x.N true t.1 t.2.1 t.2.2 c := by
      intro c y hyN hy4 hc
      rcases mem_coordFullSet_iff.mp hc with ⟨hd2, hdy, hm2, hmy, hdm, hcy, hh1, hhd, hu1, hud, hvh, hbz⟩
      have hylt : y < 2 ^ M' := lt_of_le_of_lt hyN hNlt
      have hdlt : c.1 < 2 ^ M' := lt_of_le_of_lt hdy hylt
      have hmlt : c.2.2.1 < 2 ^ M' := lt_of_le_of_lt hmy hylt
      have hld1 : 1 ≤ Nat.log 2 c.1 := Nat.le_log_of_pow_le (by decide) (by simpa using hd2)
      have hld2 : Nat.log 2 c.1 < M' := Nat.log_lt_of_lt_pow (by omega) hdlt
      have hlm1 : 1 ≤ Nat.log 2 c.2.2.1 := Nat.le_log_of_pow_le (by decide) (by simpa using hm2)
      have hlm2 : Nat.log 2 c.2.2.1 < M' := Nat.log_lt_of_lt_pow (by omega) hmlt
      have hly1 : 2 ≤ Nat.log 2 c.2.2.2.1 := Nat.le_log_of_pow_le (by decide) (by rw [hcy]; simpa using hy4)
      have hly2 : Nat.log 2 c.2.2.2.1 < M' := Nat.log_lt_of_lt_pow (by omega) (by rw [hcy]; exact hylt)
      set s2 := M' - 2; set s1 := (M' - 1) * s2
      have hs2 : 0 < s2 := by omega
      have hs1 : 0 < s1 := Nat.mul_pos (by omega) hs2
      set ℓd := Nat.log 2 c.1; set ℓm := Nat.log 2 c.2.2.1; set ℓy := Nat.log 2 c.2.2.2.1
      set e := (ℓd - 1) * s1 + ((ℓm - 1) * s2 + (ℓy - 2))
      have hrem_lt : (ℓm - 1) * s2 + (ℓy - 2) < s1 := by
        have h1 : (ℓm - 1 + 1) * s2 ≤ (M' - 1) * s2 := Nat.mul_le_mul_right s2 (by omega)
        have h2 : (ℓm - 1 + 1) * s2 = (ℓm - 1) * s2 + s2 := by ring
        dsimp only [s1]; omega
      have he_lt : e < gbBoxSingleCount M' := by
        have h1 : (ℓd - 1 + 1) * s1 ≤ (M' - 1) * s1 := Nat.mul_le_mul_right s1 (by omega)
        have h2 : (ℓd - 1 + 1) * s1 = (ℓd - 1) * s1 + s1 := by ring
        unfold gbBoxSingleCount; dsimp only [e, s1, s2] at *; omega
      have htr : gbBoxTriplesOfIdx M' e = (ℓd, (ℓm, ℓy)) := by
        simp only [gbBoxTriplesOfIdx, e]
        have hd_eq : ((ℓd - 1) * s1 + ((ℓm - 1) * s2 + (ℓy - 2))) / s1 = ℓd - 1 := by
          rw [Nat.mul_comm (ℓd - 1), Nat.mul_add_div hs1, Nat.div_eq_of_lt hrem_lt, add_zero]
        have hrm_eq : ((ℓd - 1) * s1 + ((ℓm - 1) * s2 + (ℓy - 2))) % s1 = (ℓm - 1) * s2 + (ℓy - 2) := by
          rw [Nat.mul_comm (ℓd - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hm_eq : ((ℓm - 1) * s2 + (ℓy - 2)) / s2 = ℓm - 1 := by
          rw [Nat.mul_comm (ℓm - 1), Nat.mul_add_div hs2, Nat.div_eq_of_lt (by dsimp only [s2]; omega), add_zero]
        have hy_eq : ((ℓm - 1) * s2 + (ℓy - 2)) % s2 = ℓy - 2 := by
          rw [Nat.mul_comm (ℓm - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [s2]; omega)]
        rw [hd_eq, hrm_eq, hm_eq, hy_eq]; simp only [Prod.mk.injEq]; omega
      refine ⟨he_lt, htr, hdlt, lt_trans hhd hdlt, hmlt, by rw [hcy]; exact hylt,
        lt_trans hud hdlt, lt_trans hvh (lt_trans hhd hdlt), ?_⟩
      unfold IsGoldbachCoordBox; simp only [↓reduceIte]
      exact ⟨hd2, le_trans hdy hyN, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _,
        hm2, le_trans hmy hyN, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _,
        Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _, by rw [hcy]; exact hdm,
        hh1, hhd, hu1, hud, hvh, hbz⟩
    set s2 := M' - 2; set s1 := (M' - 1) * s2
    set e₁ := if mask₁ then (Nat.log 2 c₁.1 - 1) * s1 + ((Nat.log 2 c₁.2.2.1 - 1) * s2 + (Nat.log 2 c₁.2.2.2.1 - 2)) else 0
    set e₂ := if mask₂ then (Nat.log 2 c₂.1 - 1) * s1 + ((Nat.log 2 c₂.2.2.1 - 1) * s2 + (Nat.log 2 c₂.2.2.2.1 - 2)) else 0
    set c₂s := if mask₂ then gbBoxSingleCount M' else 1
    have hc₂s_pos : 0 < c₂s := by
      dsimp only [c₂s]; split_ifs
      · unfold gbBoxSingleCount; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      · exact Nat.zero_lt_one
    have he₁_lt : e₁ < if mask₁ then gbBoxSingleCount M' else 1 := by
      dsimp only [e₁]; by_cases hm1 : mask₁ = true
      · simp only [hm1, ↓reduceIte] at hc1_mem ⊢; exact (hlog_enc c₁ y₁ hy1_leN hy1_4 hc1_mem).1
      · have hm1f : mask₁ = false := Bool.eq_false_iff.mpr hm1
        simp only [hm1f, Bool.false_eq_true, ↓reduceIte]; omega
    have he₂_lt : e₂ < c₂s := by
      dsimp only [e₂, c₂s]; by_cases hm2 : mask₂ = true
      · simp only [hm2, ↓reduceIte] at hc2_mem ⊢; exact (hlog_enc c₂ y₂ hy2_leN hy2_4 hc2_mem).1
      · have hm2f : mask₂ = false := Bool.eq_false_iff.mpr hm2
        simp only [hm2f, Bool.false_eq_true, ↓reduceIte]; omega
    have hidx_lt : e₁ * c₂s + e₂ < gbBoxCount mask₁ mask₂ M' := by
      unfold gbBoxCount
      have h1 : (e₁ + 1) * c₂s ≤ (if mask₁ then gbBoxSingleCount M' else 1) * c₂s := Nat.mul_le_mul_right c₂s he₁_lt
      have h2 : (e₁ + 1) * c₂s = e₁ * c₂s + c₂s := by ring
      dsimp only [c₂s] at h1 h2 he₂_lt ⊢; omega
    let bIdx : Fin (gbBoxCount mask₁ mask₂ M') := ⟨e₁ * c₂s + e₂, hidx_lt⟩
    have hdiv_eq : bIdx.val / c₂s = e₁ := by
      dsimp only [bIdx]; rw [Nat.mul_comm e₁, Nat.mul_add_div hc₂s_pos, Nat.div_eq_of_lt he₂_lt, add_zero]
    have hmod_eq : bIdx.val % c₂s = e₂ := by
      dsimp only [bIdx]; rw [Nat.mul_comm e₁, Nat.mul_add_mod, Nat.mod_eq_of_lt he₂_lt]
    have hmemBox : ∀ (m : Bool) (c : CoordTuple) (y e : ℕ),
        y ≤ x.N → 4 ≤ y → c ∈ coordSet m y →
        (m = true → e = (Nat.log 2 c.1 - 1) * s1 + ((Nat.log 2 c.2.2.1 - 1) * s2 + (Nat.log 2 c.2.2.2.1 - 2))) →
        (c.1 < 2 ^ M' ∧ c.2.1 < 2 ^ M' ∧ c.2.2.1 < 2 ^ M' ∧ c.2.2.2.1 < 2 ^ M' ∧
          c.2.2.2.2.1 < 2 ^ M' ∧ c.2.2.2.2.2 < 2 ^ M') ∧ c.2.2.2.1 = y ∧
        IsGoldbachCoordBox x.N m (if m then gbBoxTriplesOfIdx M' e else (0, (0, 0))).1
          (if m then gbBoxTriplesOfIdx M' e else (0, (0, 0))).2.1
          (if m then gbBoxTriplesOfIdx M' e else (0, (0, 0))).2.2 c := by
      intro m c y e hyN hy4 hc he
      cases m
      · simp only [coordSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hc
        subst hc; refine ⟨⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _,
          lt_of_le_of_lt hyN hNlt, Nat.two_pow_pos _, Nat.two_pow_pos _⟩, rfl, ?_⟩
        unfold IsGoldbachCoordBox; simp
      · simp only [coordSet, ↓reduceIte] at hc
        have h := hlog_enc c y hyN hy4 hc
        refine ⟨⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
          (mem_coordFullSet_iff.mp hc).2.2.2.2.2.1, ?_⟩
        simp only [↓reduceIte, he rfl]; rw [h.2.1]; exact h.2.2.2.2.2.2.2.2
    have hmb1 := hmemBox mask₁ c₁ y₁ e₁ hy1_leN hy1_4 hc1_mem (fun hm => by simp [e₁, hm])
    have hmb2 := hmemBox mask₂ c₂ y₂ e₂ hy2_leN hy2_4 hc2_mem (fun hm => by simp [e₂, hm])
    refine ⟨⟨bIdx, ((n₁, x.N - n₁), (c₁, c₂))⟩, ?_, rfl⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨lt_of_le_of_lt (le_trans hn1_hi hN0le) hNlt, lt_of_le_of_lt (Nat.sub_le _ _) hNlt⟩, hmb1.1, hmb2.1⟩
    · dsimp only [IsGoldbachBoxWitness, gbBoxOfFlatIdx]
      refine ⟨hn1_lo, hn1_hi, Nat.add_sub_of_le (le_trans hn1_hi hN0le),
        by rw [hmb1.2.1]; exact hy1_4, by rw [hmb1.2.1]; exact hy1_leN,
        by rw [hmb1.2.1]; exact hy1_eq.symm, by rw [hmb2.2.1]; exact hy2_4, by rw [hmb2.2.1]; exact hy2_leN,
        by rw [hmb2.2.1]; exact hy2_eq.symm, ?_, ?_⟩
      · simpa only [M', c₂s, hdiv_eq] using hmb1.2.2
      · simpa only [M', c₂s, hmod_eq] using hmb2.2.2

/-- **Exact Goldbach `r = 2` Algebraic Decomposition**:
`PiGoldbach_rat = PiGoldbach_S0_rat + |goldbachEmptySet| + Σ_{10} + Σ_{01} + Σ_{11}`. -/
theorem piGoldbach_complex_eq_s0_add_empty_add_subsets {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    (p : GoldbachEvalInput) :
    (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2 : ℂ) =
      (PiGoldbach_S0_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2 : ℂ) +
      ((goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card : ℂ) +
      gbExactSubsetSum M₀ hM₀ true false (Or.inl rfl) p +
      gbExactSubsetSum M₀ hM₀ false true (Or.inr rfl) p +
      gbExactSubsetSum M₀ hM₀ true true (Or.inl rfl) p := by
  set x := p.val.1; set j₁ := p.val.2.1; set j₂ := p.val.2.2
  have hj1 : 1 ≤ j₁ := p.property.1
  have hj2 : 1 ≤ j₂ := p.property.2.2.1
  have hS0sub : goldbachSmallRootSet x.N x.N₀ j₁ j₂ ⊆ Finset.Icc 2 x.N₀ := Finset.filter_subset _ _
  have hSplitQ : PiGoldbach_rat x.N x.N₀ j₁ j₂ =
      PiGoldbach_S0_rat x.N x.N₀ j₁ j₂ +
      ∑ n₁ ∈ goldbachEmptySet x j₁ j₂,
        vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
        vonMangoldtDivLogRat (rootOf ((x.N - n₁ : ℕ) : ℤ) j₂) := by
    unfold PiGoldbach_rat PiGoldbach_S0_rat
    rw [← Finset.sum_sdiff hS0sub, add_comm]
    congr 1
    have hdisj : ∀ n₁ ∈ Finset.Icc 2 x.N₀ \ goldbachSmallRootSet x.N x.N₀ j₁ j₂,
        ((∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)) ∧
         (∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((x.N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ))) ↔
        n₁ ∈ goldbachEmptySet x j₁ j₂ := by
      intro n₁ hn₁
      rcases Finset.mem_sdiff.mp hn₁ with ⟨hIcc, hNotS0⟩
      simp only [goldbachSmallRootSet, Finset.mem_filter, hIcc, true_and, not_or] at hNotS0
      simp only [goldbachEmptySet, Finset.mem_filter, hIcc, true_and]
      constructor
      · rintro ⟨⟨y₁, hy1_2, h1⟩, ⟨y₂, hy2_2, h2⟩⟩
        have h1' : n₁ = y₁ ^ j₁ := by exact_mod_cast h1
        have h2' : x.N - n₁ = y₂ ^ j₂ := by exact_mod_cast h2
        have hy1_4 : 4 ≤ y₁ := by
          by_contra hlt; rcases (by omega : y₁ = 2 ∨ y₁ = 3) with rfl | rfl
          · exact hNotS0.1 h1'
          · exact hNotS0.2.1 h1'
        have hy2_4 : 4 ≤ y₂ := by
          by_contra hlt; rcases (by omega : y₂ = 2 ∨ y₂ = 3) with rfl | rfl
          · exact hNotS0.2.2.1 h2'
          · exact hNotS0.2.2.2 h2'
        exact ⟨⟨y₁, hy1_4, h1'⟩, ⟨y₂, hy2_4, h2'⟩⟩
      · rintro ⟨⟨y₁, hy1_4, h1⟩, ⟨y₂, hy2_4, h2⟩⟩
        exact ⟨⟨y₁, by omega, by exact_mod_cast h1⟩, ⟨y₂, by omega, by exact_mod_cast h2⟩⟩
    have hEsub : goldbachEmptySet x j₁ j₂ ⊆ Finset.Icc 2 x.N₀ \ goldbachSmallRootSet x.N x.N₀ j₁ j₂ := by
      intro n₁ hn₁
      simp only [goldbachEmptySet, Finset.mem_filter] at hn₁
      rcases hn₁ with ⟨hIcc, ⟨y₁, hy1_4, h1⟩, ⟨y₂, hy2_4, h2⟩⟩
      refine Finset.mem_sdiff.mpr ⟨hIcc, ?_⟩
      simp only [goldbachSmallRootSet, Finset.mem_filter, hIcc, true_and, not_or]
      have hgt1_2 : 2 ^ j₁ < y₁ ^ j₁ := Nat.pow_lt_pow_left (by omega) (by omega)
      have hgt1_3 : 3 ^ j₁ < y₁ ^ j₁ := Nat.pow_lt_pow_left (by omega) (by omega)
      have hgt2_2 : 2 ^ j₂ < y₂ ^ j₂ := Nat.pow_lt_pow_left (by omega) (by omega)
      have hgt2_3 : 3 ^ j₂ < y₂ ^ j₂ := Nat.pow_lt_pow_left (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hfilt : (Finset.Icc 2 x.N₀ \ goldbachSmallRootSet x.N x.N₀ j₁ j₂).filter (fun n₁ : ℕ =>
        (∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)) ∧
        (∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((x.N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ))) =
        goldbachEmptySet x j₁ j₂ := by
      ext n₁; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hm, hp⟩ => (hdisj n₁ hm).mp hp, fun hm => ⟨hEsub hm, (hdisj n₁ (hEsub hm)).mpr hm⟩⟩
    rw [← Finset.sum_filter, hfilt]
  rw [hSplitQ, Rat.cast_add, Rat.cast_sum,
    gbExactSubsetSum_eq_empty_sum hM₀ true false (Or.inl rfl) p,
    gbExactSubsetSum_eq_empty_sum hM₀ false true (Or.inr rfl) p,
    gbExactSubsetSum_eq_empty_sum hM₀ true true (Or.inl rfl) p]
  have hExpand : (∑ n₁ ∈ goldbachEmptySet x j₁ j₂,
      ((vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
        vonMangoldtDivLogRat (rootOf ((x.N - n₁ : ℕ) : ℤ) j₂) : ℚ) : ℂ)) =
      ((goldbachEmptySet x j₁ j₂).card : ℂ) +
      (∑ n₁ ∈ goldbachEmptySet x j₁ j₂, coordFullSum (rootOf (n₁ : ℤ) j₁) * 1) +
      (∑ n₁ ∈ goldbachEmptySet x j₁ j₂, 1 * coordFullSum (rootOf ((x.N - n₁ : ℕ) : ℤ) j₂)) +
      (∑ n₁ ∈ goldbachEmptySet x j₁ j₂,
        coordFullSum (rootOf (n₁ : ℤ) j₁) * coordFullSum (rootOf ((x.N - n₁ : ℕ) : ℤ) j₂)) := by
    have hcard : ((goldbachEmptySet x j₁ j₂).card : ℂ) = ∑ _n₁ ∈ goldbachEmptySet x j₁ j₂, (1 : ℂ) := by simp
    rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    simp only [goldbachEmptySet, Finset.mem_filter] at hn₁
    rcases hn₁ with ⟨_, ⟨y₁, hy1_4, h1⟩, ⟨y₂, hy2_4, h2⟩⟩
    have hr1 : rootOf (n₁ : ℤ) j₁ = y₁ := rootOf_eq hj1 (by omega) (by exact_mod_cast h1)
    have hr2 : rootOf ((x.N - n₁ : ℕ) : ℤ) j₂ = y₂ := rootOf_eq hj2 (by omega) (by exact_mod_cast h2)
    rw [Rat.cast_mul, hr1, hr2,
      vonMangoldtDivLogRat_eq_one_add_coordFullSum hy1_4,
      vonMangoldtDivLogRat_eq_one_add_coordFullSum hy2_4]
    ring
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [hExpand]; ring

end PrimeDirichletTM2.TM2.AffineCounting
