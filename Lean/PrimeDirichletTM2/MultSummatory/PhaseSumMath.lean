import PrimeDirichletTM2.MultSummatory.DivisorTotientCircuits
import PrimeDirichletTM2.BTNEngine.QuadPhaseEvalTM2
import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers
import PrimeDirichletTM2.QuadratureMath.RotatedQuadrature

/-!
# Shared Phase-Only Quadrature Mathematics & Exact Rounding (`PhaseSumMath`)

Pure mathematical foundation shared by Stage B3 (`MertensEvalTM2` and `SquarefreeEvalTM2`):
1. Universal Lemma 6 phase-only parameter schedule (`phaseP1`, `phaseP0`, `phaseP2`, `phaseShift`)
   for `r = 1`, `C₁ = 3`, `C₂ = 1212`, `C₃ = 20`, `K = 2 * M'`.
2. `PhaseBoxInst M₀`, `PhaseBoxQuery M₀`, and unary-`M'`-padded encodings `ePhaseBoxInst`,
   `ePhaseBoxQuery` (bit-for-bit identical to `eMertensBoxInst` and `eSquarefreeBoxInst`).
3. `matrixChain_driver_tm2` math bridges (`phaseTrueWeight_prod_max_le`,
   `extendWire_phaseTrueWeight_prod_eq`).
4. Exact rounding & error theorem (`phaseSum_roundHalfUp_eq`) and uniform term-size bound
   (`phaseTerm_natAbs_le`): for `M' ≥ 1024`, summing `re_λ * Z₀ - im_λ * Z₁` across all
   `1 ≤ ℓ_d < M'` and `0 ≤ idx < phaseTupleCard ℓ_d (20 * M')` and applying `roundHalfUp` at shift
   `phaseShift M'` recovers the exact integer target sum with total error `< 1/4`.
5. Dyadic box partition identities (`dyadic_sum_Icc_eq`, `dyadic_sum_squarefree_eq`).
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Universal Phase-Only Lemma 6 Parameter Schedule & Box Query Types -/

/-- Phase-only quadrature precision `P₁(M') = 20 * M'`. -/
def phaseP1 (M' : ℕ) : ℕ := 20 * M'

/-- Phase-only Lemma 6 rounding precision `P₀(M') = mcP0 1 3 1212 M' (2 * M') (20 * M')`. -/
def phaseP0 (M' : ℕ) : ℕ := mcP0 1 3 1212 M' (2 * M') (phaseP1 M')

/-- Phase-only outer scalar approximation precision `P₂(M') = P₀(M') + 2`. -/
def phaseP2 (M' : ℕ) : ℕ := phaseP0 M' + 2

/-- Common binary shift `(2 * M') * P₀(M') + P₂(M')` for the signed integer accumulator. -/
def phaseShift (M' : ℕ) : ℕ := (2 * M') * phaseP0 M' + phaseP2 M'

lemma phaseP0_bounds {M' : ℕ} (_hM : 16 ≤ M') :
    2457 * M' ≤ phaseP0 M' ∧ phaseP0 M' ≤ 2500 * M' := by
  unfold phaseP0 phaseP1 mcP0
  have hclog : Nat.clog 2 (2 * (2 * M')) ≤ 4 * M' := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    have heq : 2 * (2 * M') = 4 * M' := by ring
    rw [heq]; exact le_of_lt (Nat.lt_two_pow_self (n := 4 * M'))
  omega

lemma phaseShift_bounds {M' : ℕ} (hM : 16 ≤ M') :
    2 * M' * (2457 * M') ≤ phaseShift M' ∧ phaseShift M' ≤ 6000 * M' ^ 2 := by
  have hp := phaseP0_bounds hM
  unfold phaseShift phaseP2
  constructor
  · have := Nat.mul_le_mul_left (2 * M') hp.1; omega
  · have h1 : 2 * M' * phaseP0 M' ≤ 2 * M' * (2500 * M') := Nat.mul_le_mul_left (2 * M') hp.2
    have h2 : 2 * M' * (2500 * M') = 5000 * M' ^ 2 := by ring
    have h3 : M' ≤ M' ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) M'
    have h4 : 2500 * M' + 2 ≤ 1000 * M' ^ 2 := by nlinarith
    omega

lemma phaseTupleCard_pos {ℓ_d P₁ : ℕ} (hP : 16 ≤ P₁) : 0 < phaseTupleCard ℓ_d P₁ := by
  unfold phaseTupleCard cauchyL1 laplaceL0
  have h1 : 0 < 24 * P₁ := by omega
  have h2 : 0 < (ℓ_d + 2) * (4 * P₁ ^ 2) := Nat.mul_pos (by omega) (by positivity)
  exact Nat.mul_pos h1 h2

lemma phaseTupleCard_le {ℓ_d M' : ℕ} (hℓ : ℓ_d < M') (hM : 1 ≤ M') :
    phaseTupleCard ℓ_d (phaseP1 M') ≤ 2 ^ 21 * M' ^ 4 := by
  unfold phaseTupleCard phaseP1 cauchyL1 laplaceL0
  have hℓ2 : ℓ_d + 2 ≤ 2 * M' := by omega
  have hmul : (24 * (20 * M')) * ((ℓ_d + 2) * (4 * (20 * M') ^ 2)) ≤
      (24 * (20 * M')) * ((2 * M') * (4 * (20 * M') ^ 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hℓ2)
  have hcalc : (24 * (20 * M')) * ((2 * M') * (4 * (20 * M') ^ 2)) = 1536000 * M' ^ 4 := by ring
  have h15 : 1536000 ≤ 2 ^ 21 := by norm_num
  calc _ ≤ 1536000 * M' ^ 4 := by rw [← hcalc]; exact hmul
    _ ≤ 2 ^ 21 * M' ^ 4 := Nat.mul_le_mul_right _ h15

/-- Validated dyadic-box instance `(N, M', ℓ_d)` shared by Mertens and Squarefree phase sums. -/
structure PhaseBoxInst (M₀ : ℕ) where
  N : ℕ
  M' : ℕ
  ℓ_d : ℕ
  hN2 : 2 ≤ N
  hN_lt : N < 2 ^ M'
  hℓd_lo : 1 ≤ ℓ_d
  hℓd_hi : ℓ_d < M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded encoding of `PhaseBoxInst M₀` (identical to `eMertensBoxInst` and `eSquarefreeBoxInst`). -/
def ePhaseBoxInst {M₀ : ℕ} (a : PhaseBoxInst M₀) : List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) boolListBitEnc
    (((a.N, a.M'), a.ℓ_d), List.replicate a.M' false)

lemma ePhaseBoxInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : PhaseBoxInst M₀) :
    a.M' ≤ (ePhaseBoxInst a).length ∧ (ePhaseBoxInst a).length ≤ 30 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hNL : (natEnc a.N).length ≤ a.M' := by
    have h0 : a.N ≠ 0 := by have := a.hN2; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr a.hN_lt
    have h1 := natEnc_length_le_log2_add_one a.N; omega
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hldL : (natEnc a.ℓ_d).length ≤ a.M' := le_trans (natEnc_length_le_self a.ℓ_d) (le_of_lt a.hℓd_hi)
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold ePhaseBoxInst
  simp only [pairBitEnc_length, nat2Enc, hrep]
  omega

/-- Validated single-term query `(box, idx)` for `matrixChain_driver_tm2`. -/
structure PhaseBoxQuery (M₀ : ℕ) where
  box : PhaseBoxInst M₀
  idx : ℕ
  hIdx : idx < phaseTupleCard box.ℓ_d (phaseP1 box.M')

/-- Unary-`M'`-padded encoding of `PhaseBoxQuery M₀`. -/
def ePhaseBoxQuery {M₀ : ℕ} (q : PhaseBoxQuery M₀) : List Bool :=
  pairBitEnc ePhaseBoxInst natEnc (q.box, q.idx)

lemma ePhaseBoxQuery_len_le {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (q : PhaseBoxQuery M₀) :
    (ePhaseBoxQuery q).length ≤ 100 * q.box.M' := by
  have hM16 : 16 ≤ q.box.M' := le_trans hM₀ q.box.hM'
  have hB := (ePhaseBoxInst_len_bounds hM₀ q.box).2
  have hIdxLe : q.idx ≤ 2 ^ (21 + 4 * q.box.M') := by
    have h1 : q.idx ≤ 2 ^ 21 * q.box.M' ^ 4 :=
      le_trans (le_of_lt q.hIdx) (phaseTupleCard_le q.box.hℓd_hi (by omega))
    have h2 : q.box.M' ^ 4 ≤ 2 ^ (4 * q.box.M') := by
      calc q.box.M' ^ 4 ≤ (2 ^ q.box.M') ^ 4 := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) 4
        _ = 2 ^ (4 * q.box.M') := by rw [← pow_mul]; congr 1; ring
    calc q.idx ≤ 2 ^ 21 * 2 ^ (4 * q.box.M') := le_trans h1 (Nat.mul_le_mul_left _ h2)
      _ = 2 ^ (21 + 4 * q.box.M') := (pow_add 2 21 (4 * q.box.M')).symm
  have hIdxL : (natEnc q.idx).length ≤ 21 + 4 * q.box.M' + 1 := by
    by_cases h0 : q.idx = 0
    · rw [h0]; simp [natEnc_length_zero]
    · have h1 := natEnc_length_le_log2_add_one q.idx
      have h2 : Nat.log 2 q.idx ≤ 21 + 4 * q.box.M' := by
        calc Nat.log 2 q.idx ≤ Nat.log 2 (2 ^ (21 + 4 * q.box.M')) := Nat.log_mono_right hIdxLe
          _ = 21 + 4 * q.box.M' := Nat.log_pow (by decide) _
      omega
  unfold ePhaseBoxQuery
  rw [pairBitEnc_length]; dsimp only
  omega

/-! ## Section 2: `matrixChain_driver_tm2` Math Bridges -/

/-- Partial-product bound for `phaseTrueWeight` matching `matrixChain_driver_tm2` with `r = 1, C₂ = 1212`. -/
theorem phaseTrueWeight_prod_max_le {ℓ_d M' : ℕ} (hM : 1 ≤ M')
    (σ : PhaseTuple ℓ_d (phaseP1 M')) :
    ∏ t : Fin (2 * M'), max 1 ‖phaseTrueWeight ℓ_d M' (phaseP1 M') σ t‖ ≤
      (2 : ℝ) ^ (1212 * 1 ^ 2 * M') := by
  have hP16 : 16 ≤ phaseP1 M' := by unfold phaseP1; omega
  have hrew : (∏ t : Fin (2 * M'), max 1 ‖phaseTrueWeight ℓ_d M' (phaseP1 M') σ t‖) =
      ∏ j ∈ Finset.range M',
        max 1 ‖phaseFactorD ℓ_d (phaseP1 M') σ j‖ * max 1 ‖phaseFactorH ℓ_d (phaseP1 M') σ j‖ := by
    have h1 : (∏ t : Fin (2 * M'), max 1 ‖phaseTrueWeight ℓ_d M' (phaseP1 M') σ t‖) =
        ∏ k ∈ Finset.range (2 * M'),
          max 1 ‖if k < M' then phaseFactorD ℓ_d (phaseP1 M') σ k
                 else phaseFactorH ℓ_d (phaseP1 M') σ (k - M')‖ := by
      rw [← Fin.prod_univ_eq_prod_range]; rfl
    rw [h1, show 2 * M' = M' + M' by omega, Finset.prod_range_add, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < M' := Finset.mem_range.mp hj
      simp [hjlt]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hnot : ¬ (M' + j < M') := by omega
      simp [hnot]
  rw [hrew]
  refine le_trans (phase_partial_prod_le hP16 σ) ?_
  have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (30 * (phaseP1 M' : ℝ)) = (Real.exp 1) ^ (600 * M') := by
    rw [← Real.exp_nat_mul]; congr 1; unfold phaseP1; push_cast; ring
  rw [hexp]
  calc (Real.exp 1) ^ (600 * M')
      ≤ ((2 : ℝ) ^ 2) ^ (600 * M') := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he4 _
    _ = (2 : ℝ) ^ (1200 * M') := by rw [← pow_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (1212 * 1 ^ 2 * M') := pow_le_pow_right₀ (by norm_num) (by omega)

/-- Extracting bit `j < M'` from `busVal (busAt M' b) (extendWire D w)` recovers `extendWire D w (b * M' + j)`. -/
lemma busVal_busAt_extendWire_testBit {D : CircuitDesc} {k M' b j : ℕ}
    (hk : k * M' ≤ D.nWires) (hb : b < k) (hj : j < M') (w : Fin D.nWires → Bool) :
    (busVal (busAt M' b) (extendWire D w)).testBit j = extendWire D w (b * M' + j) := by
  set x := busVal (busAt M' b) (extendWire D w)
  have hx_lt : x < 2 ^ M' := by simpa [busAt_length] using busVal_lt (busAt M' b) (extendWire D w)
  have h1 : bitsToNat M' (fun i : Fin M' => x.testBit i.val) = x := by
    rw [bitsToNat_eq_bitsToNatList]
    have hmap : List.ofFn (fun i : Fin M' => x.testBit i.val) =
        (List.range M').map (fun i => x.testBit i) := by
      apply List.ext_getElem <;> simp
    rw [hmap]
    exact bitsToNatList_of_testBit M' x hx_lt
  have h2 : x = bitsToNat M' (fun i : Fin M' => w ⟨b * M' + i.val, by
      have : (b + 1) * M' ≤ k * M' := Nat.mul_le_mul_right M' (by omega)
      nlinarith [i.isLt]⟩) := by
    dsimp only [x]; unfold extendWire; exact busVal_busAt_of_fn hk hb w
  have hbit := congrFun (bitsToNat_injective M' (h1.trans h2)) ⟨j, hj⟩
  have hlt : b * M' + j < D.nWires := by
    have : (b + 1) * M' ≤ k * M' := Nat.mul_le_mul_right M' (by omega)
    nlinarith
  simpa [extendWire, hlt] using hbit

/-- Exact match between the `matrixChain_driver_tm2` designated-wire product over `List.range (2 * M')`
and the Factor 1 bitwise product in `W_phase_quad`. -/
theorem extendWire_phaseTrueWeight_prod_eq {D : CircuitDesc} {ℓ_d M' P₁ : ℕ}
    (h2M : 2 * M' ≤ D.nWires) (σ : PhaseTuple ℓ_d P₁) (w : Fin D.nWires → Bool) :
    (∏ t : Fin (2 * M'),
      if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
        phaseTrueWeight ℓ_d M' P₁ σ t
      else 1) =
    ∏ j ∈ Finset.range M',
      (if (busVal (busAt M' 0) (extendWire D w)).testBit j then phaseFactorD ℓ_d P₁ σ j else 1) *
      (if (busVal (busAt M' 1) (extendWire D w)).testBit j then phaseFactorH ℓ_d P₁ σ j else 1) := by
  rw [← phaseTrueWeight_prod_eq ℓ_d M' P₁
    (busVal (busAt M' 0) (extendWire D w)) (busVal (busAt M' 1) (extendWire D w)) σ]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hget : (List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt) = t.val :=
    List.getElem_range (by rw [List.length_range]; exact t.isLt)
  rw [hget]
  by_cases ht : t.val < M'
  · have hb := busVal_busAt_extendWire_testBit h2M (b := 0) (by decide) ht w
    simp only [ht, ↓reduceIte, zero_mul, zero_add] at hb ⊢
    rw [hb]
  · have hj : t.val - M' < M' := by omega
    have hb := busVal_busAt_extendWire_testBit h2M (b := 1) (by decide) hj w
    have hadd : 1 * M' + (t.val - M') = t.val := by omega
    rw [hadd] at hb
    simp only [ht, ↓reduceIte, hb]

/-! ## Section 3: Exact Rounding & Magnitude Bounds for the Phase-Only Quadrature Sum -/

/-- Exact signed integer contribution of `(ℓ_d, idx)` given `(Z₀, Z₁)` from `matrixChain_driver_tm2`. -/
def phaseTermInt (ℓ_d M' idx : ℕ) (Z : IntPair) : ℤ :=
  let lam := phaseScalarApprox ℓ_d (phaseP1 M') (phaseTupleRawOfIdx ℓ_d (phaseP1 M') idx) (phaseP2 M')
  lam.1 * Z.1 - lam.2 * Z.2

/-- Real part identity: `(λ_hat * Z_hat).re = phaseTermInt / 2^(phaseShift M')`. -/
lemma phaseTermInt_div_eq_re (ℓ_d M' idx : ℕ) (Z : IntPair) :
    let lam := phaseScalarApprox ℓ_d (phaseP1 M') (phaseTupleRawOfIdx ℓ_d (phaseP1 M') idx) (phaseP2 M')
    let lamC := roundedWeightOfPair (phaseP2 M') lam
    let ZC := ((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)) * (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ))
    (lamC * ZC).re = (phaseTermInt ℓ_d M' idx Z : ℝ) / (2 : ℝ) ^ (phaseShift M') := by
  intro lam lamC ZC
  have h2pow : (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ)) =
      ((((2 : ℝ) ^ ((2 * M') * phaseP0 M'))⁻¹ : ℝ) : ℂ) := by
    rw [zpow_neg, zpow_natCast]; push_cast; rfl
  have hZC_re : ZC.re = (Z.1 : ℝ) / (2 : ℝ) ^ ((2 * M') * phaseP0 M') := by
    dsimp only [ZC]; rw [h2pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [div_eq_mul_inv]
  have hZC_im : ZC.im = (Z.2 : ℝ) / (2 : ℝ) ^ ((2 * M') * phaseP0 M') := by
    dsimp only [ZC]; rw [h2pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp [div_eq_mul_inv]
  rw [Complex.mul_re, roundedWeightOfPair_re, roundedWeightOfPair_im, hZC_re, hZC_im]
  unfold phaseTermInt phaseShift
  dsimp only [lam]
  rw [pow_add]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ ((2 * M') * phaseP0 M') := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (phaseP2 M') := by positivity
  push_cast
  field_simp [ne_of_gt h1, ne_of_gt h2]

/-- Single-term error and magnitude bounds for `phaseTermInt` when `Z` satisfies the Lemma 6 bound. -/
theorem phaseTerm_err_and_bound
    {D : CircuitDesc} {ℓ_d M' idx : ℕ} (hM : 1024 ≤ M') (_hℓ : ℓ_d < M')
    (hIdx : idx < phaseTupleCard ℓ_d (phaseP1 M'))
    (_h2M : 2 * M' ≤ D.nWires)
    (hCard : (baseSupport D).card ≤ 2 ^ (3 * M'))
    (Z : IntPair)
    (hZ :
      let σ := phaseTupleOfIdx ℓ_d (phaseP1 M') ⟨idx, hIdx⟩
      ‖((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)) * (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ)) -
        ∑ w ∈ baseSupport D, ∏ t : Fin (2 * M'),
          if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
            phaseTrueWeight ℓ_d M' (phaseP1 M') σ t
          else 1‖ ≤ (2 : ℝ) ^ (-(phaseP1 M' : ℤ))) :
    let σ := phaseTupleOfIdx ℓ_d (phaseP1 M') ⟨idx, hIdx⟩
    let lam := phaseScalarApprox ℓ_d (phaseP1 M') (phaseTupleRawOfIdx ℓ_d (phaseP1 M') idx) (phaseP2 M')
    let lamC := roundedWeightOfPair (phaseP2 M') lam
    let ZC := ((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)) * (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ))
    let Sbox := ∑ w ∈ baseSupport D, ∏ t : Fin (2 * M'),
      if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
        phaseTrueWeight ℓ_d M' (phaseP1 M') σ t
      else 1
    ‖lamC * ZC - phaseScalar ℓ_d (phaseP1 M') σ * Sbox‖ ≤ (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) ∧
    Z.1.natAbs ≤ 2 ^ ((2 * M') * phaseP0 M' + 1216 * M') ∧
    Z.2.natAbs ≤ 2 ^ ((2 * M') * phaseP0 M' + 1216 * M') ∧
    (phaseTermInt ℓ_d M' idx Z).natAbs ≤ 2 ^ (phaseShift M' + 1220 * M') := by
  intro σ lam lamC ZC Sbox
  have hM1 : 1 ≤ M' := by omega
  have hP16 : 16 ≤ phaseP1 M' := by unfold phaseP1; omega
  have hP0 := phaseP0_bounds (by omega : 16 ≤ M')
  -- 1. Bound `‖Sbox‖ ≤ 2^(1215 * M')`
  have hSbox_norm : ‖Sbox‖ ≤ (2 : ℝ) ^ (1215 * M') := by
    have hprod_each : ∀ w ∈ baseSupport D,
        ‖∏ t : Fin (2 * M'),
          if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
            phaseTrueWeight ℓ_d M' (phaseP1 M') σ t
          else 1‖ ≤ (2 : ℝ) ^ (1212 * M') := by
      intro w _
      rw [Complex.norm_prod]
      have hle : ∀ t : Fin (2 * M'),
          ‖if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
            phaseTrueWeight ℓ_d M' (phaseP1 M') σ t
          else 1‖ ≤ max 1 ‖phaseTrueWeight ℓ_d M' (phaseP1 M') σ t‖ := by
        intro t
        by_cases hb : extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt))
        · simp only [hb, ↓reduceIte]; exact le_max_right _ _
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, norm_one]; exact le_max_left _ _
      calc ∏ t : Fin (2 * M'), _
          ≤ ∏ t : Fin (2 * M'), max 1 ‖phaseTrueWeight ℓ_d M' (phaseP1 M') σ t‖ :=
            real_prod_le_prod (fun _ _ => norm_nonneg _) (fun t _ => hle t)
        _ ≤ (2 : ℝ) ^ (1212 * 1 ^ 2 * M') := phaseTrueWeight_prod_max_le hM1 σ
        _ = (2 : ℝ) ^ (1212 * M') := by ring_nf
    calc ‖Sbox‖ ≤ ∑ w ∈ baseSupport D, ‖∏ t : Fin (2 * M'), _‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ baseSupport D, (2 : ℝ) ^ (1212 * M') := Finset.sum_le_sum hprod_each
      _ = ((baseSupport D).card : ℝ) * (2 : ℝ) ^ (1212 * M') := by simp
      _ ≤ (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (1212 * M') :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ = (2 : ℝ) ^ (1215 * M') := by rw [← pow_add]; congr 1; ring
  -- 2. Bound `‖ZC‖ ≤ 2^(1216 * M')`
  have h2negP1 : (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hZC_norm : ‖ZC‖ ≤ (2 : ℝ) ^ (1216 * M') := by
    have htri := norm_sub_norm_le ZC Sbox
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1215 * M') := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (1215 * M') ≤ (2 : ℝ) ^ (1216 * M') := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [htri, hZ, hSbox_norm, h2negP1, h1, h2]
  -- 3. Bound `‖phaseScalar‖ ≤ 2^15` and `‖lamC - phaseScalar‖ ≤ 2^(-phaseP2 M')`
  have hLamExact : ‖phaseScalar ℓ_d (phaseP1 M') σ‖ ≤ (2 : ℝ) ^ 15 := by
    have h1 := phaseScalar_norm_le hP16 σ
    have h2 : Real.exp (2 * Real.pi) ≤ 4096 := le_of_lt (by simpa [show (2 : ℝ) ^ 12 = 4096 by norm_num] using exp_two_pi_lt)
    norm_num; linarith
  have hLamErr : ‖lamC - phaseScalar ℓ_d (phaseP1 M') σ‖ ≤ (2 : ℝ) ^ (-(phaseP2 M' : ℤ)) := by
    have hraw : phaseTupleToRaw σ = phaseTupleRawOfIdx ℓ_d (phaseP1 M') idx :=
      phaseTupleToRaw_ofIdx ℓ_d (phaseP1 M') ⟨idx, hIdx⟩
    have h := phaseScalarApprox_err hP16 σ (phaseP2 M')
    rwa [hraw] at h
  have hLamHat_norm : ‖lamC‖ ≤ (2 : ℝ) ^ 16 := by
    have htri := norm_sub_norm_le lamC (phaseScalar ℓ_d (phaseP1 M') σ)
    have hle1 : (2 : ℝ) ^ (-(phaseP2 M' : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h15 : (2 : ℝ) ^ 15 + 1 ≤ (2 : ℝ) ^ 16 := by norm_num
    linarith only [htri, hLamErr, hLamExact, hle1, h15]
  -- 4. Combined complex error
  have hErr : ‖lamC * ZC - phaseScalar ℓ_d (phaseP1 M') σ * Sbox‖ ≤ (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) := by
    have hsp : lamC * ZC - phaseScalar ℓ_d (phaseP1 M') σ * Sbox =
        phaseScalar ℓ_d (phaseP1 M') σ * (ZC - Sbox) + (lamC - phaseScalar ℓ_d (phaseP1 M') σ) * ZC := by ring
    rw [hsp]
    have h1 : ‖phaseScalar ℓ_d (phaseP1 M') σ * (ZC - Sbox)‖ ≤ (2 : ℝ) ^ (15 - (phaseP1 M' : ℤ)) := by
      rw [norm_mul]
      calc ‖phaseScalar ℓ_d (phaseP1 M') σ‖ * ‖ZC - Sbox‖
          ≤ (2 : ℝ) ^ 15 * (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) :=
            mul_le_mul hLamExact hZ (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (15 - (phaseP1 M' : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) 15, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]; rfl
    have h2 : ‖(lamC - phaseScalar ℓ_d (phaseP1 M') σ) * ZC‖ ≤ (2 : ℝ) ^ (15 - (phaseP1 M' : ℤ)) := by
      rw [norm_mul]
      calc ‖lamC - phaseScalar ℓ_d (phaseP1 M') σ‖ * ‖ZC‖
          ≤ (2 : ℝ) ^ (-(phaseP2 M' : ℤ)) * (2 : ℝ) ^ (1216 * M') :=
            mul_le_mul hLamErr hZC_norm (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((1216 * M' : ℤ) - (phaseP2 M' : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) (1216 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
        _ ≤ (2 : ℝ) ^ (15 - (phaseP1 M' : ℤ)) := by
            refine zpow_le_zpow_right₀ (by norm_num) ?_
            unfold phaseP2 phaseP1; omega
    have hsum : (2 : ℝ) ^ (15 - (phaseP1 M' : ℤ)) + (2 : ℝ) ^ (15 - (phaseP1 M' : ℤ)) =
        (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) := by
      have heq : (16 : ℤ) - (phaseP1 M' : ℤ) = 1 + (15 - (phaseP1 M' : ℤ)) := by omega
      rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    exact le_trans (norm_add_le _ _) (by linarith only [h1, h2, hsum])
  -- 5. Coordinate bounds on `Z.1`, `Z.2`, and `phaseTermInt`
  have hZ12 : Z.1.natAbs ≤ 2 ^ ((2 * M') * phaseP0 M' + 1216 * M') ∧
      Z.2.natAbs ≤ 2 ^ ((2 * M') * phaseP0 M' + 1216 * M') := by
    have hnorm_Z : ‖(Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)‖ ≤ (2 : ℝ) ^ ((2 * M') * phaseP0 M' + 1216 * M') := by
      have hmul : ‖ZC‖ = ‖(Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)‖ / (2 : ℝ) ^ ((2 * M') * phaseP0 M') := by
        dsimp only [ZC]
        rw [norm_mul, norm_zpow, Complex.norm_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((2 * M') * phaseP0 M') := by positivity
      rw [hmul, div_le_iff₀ h2pos] at hZC_norm
      calc ‖(Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)‖
          ≤ (2 : ℝ) ^ (1216 * M') * (2 : ℝ) ^ ((2 * M') * phaseP0 M') := hZC_norm
        _ = (2 : ℝ) ^ ((2 * M') * phaseP0 M' + 1216 * M') := by rw [pow_add, mul_comm]
    have hre_le : |(Z.1 : ℝ)| ≤ (2 : ℝ) ^ ((2 * M') * phaseP0 M' + 1216 * M') := by
      have h1 := Complex.abs_re_le_norm ((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ))
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.intCast_im, mul_zero, sub_zero, add_zero] at h1
      exact le_trans h1 hnorm_Z
    have him_le : |(Z.2 : ℝ)| ≤ (2 : ℝ) ^ ((2 * M') * phaseP0 M' + 1216 * M') := by
      have h1 := Complex.abs_im_le_norm ((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ))
      simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.intCast_re, one_mul, zero_add] at h1
      exact le_trans h1 hnorm_Z
    have hcast : ∀ (z : ℤ) (k : ℕ), |(z : ℝ)| ≤ (2 : ℝ) ^ k → z.natAbs ≤ 2 ^ k := by
      intro z k h
      have h1 : ((z.natAbs : ℤ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        rw [Int.natCast_natAbs, Int.cast_abs]; simpa using h
      have h2 : (z.natAbs : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h1
      exact Int.ofNat_le.mp h2
    exact ⟨hcast Z.1 _ hre_le, hcast Z.2 _ him_le⟩
  have hTermAbs : (phaseTermInt ℓ_d M' idx Z).natAbs ≤ 2 ^ (phaseShift M' + 1220 * M') := by
    have hlam12 : lam.1.natAbs ≤ 2 ^ (phaseP2 M' + 16) ∧ lam.2.natAbs ≤ 2 ^ (phaseP2 M' + 16) := by
      have hre := Complex.abs_re_le_norm lamC
      have him := Complex.abs_im_le_norm lamC
      rw [roundedWeightOfPair_re] at hre
      rw [roundedWeightOfPair_im] at him
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (phaseP2 M') := by positivity
      have h1 : |(lam.1 : ℝ)| ≤ (2 : ℝ) ^ (phaseP2 M' + 16) := by
        have ha : |(lam.1 : ℝ)| / (2 : ℝ) ^ (phaseP2 M') ≤ (2 : ℝ) ^ 16 := by
          rw [← abs_of_pos h2pos, ← abs_div]; exact le_trans hre hLamHat_norm
        rw [div_le_iff₀ h2pos] at ha; rw [pow_add, mul_comm]; exact ha
      have h2 : |(lam.2 : ℝ)| ≤ (2 : ℝ) ^ (phaseP2 M' + 16) := by
        have ha : |(lam.2 : ℝ)| / (2 : ℝ) ^ (phaseP2 M') ≤ (2 : ℝ) ^ 16 := by
          rw [← abs_of_pos h2pos, ← abs_div]; exact le_trans him hLamHat_norm
        rw [div_le_iff₀ h2pos] at ha; rw [pow_add, mul_comm]; exact ha
      have hcast : ∀ (z : ℤ) (k : ℕ), |(z : ℝ)| ≤ (2 : ℝ) ^ k → z.natAbs ≤ 2 ^ k := by
        intro z k h
        have hc : ((z.natAbs : ℤ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
          rw [Int.natCast_natAbs, Int.cast_abs]; simpa using h
        have h2 : (z.natAbs : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hc
        exact Int.ofNat_le.mp h2
      exact ⟨hcast lam.1 _ h1, hcast lam.2 _ h2⟩
    have htri : (phaseTermInt ℓ_d M' idx Z).natAbs ≤ lam.1.natAbs * Z.1.natAbs + lam.2.natAbs * Z.2.natAbs := by
      unfold phaseTermInt; dsimp only [lam]
      have hsub := Int.natAbs_sub_le (lam.1 * Z.1) (lam.2 * Z.2)
      rwa [Int.natAbs_mul, Int.natAbs_mul] at hsub
    have hprod1 : lam.1.natAbs * Z.1.natAbs ≤ 2 ^ (phaseShift M' + 1216 * M' + 16) := by
      calc lam.1.natAbs * Z.1.natAbs
          ≤ 2 ^ (phaseP2 M' + 16) * 2 ^ ((2 * M') * phaseP0 M' + 1216 * M') :=
            Nat.mul_le_mul hlam12.1 hZ12.1
        _ = 2 ^ (phaseShift M' + 1216 * M' + 16) := by
            rw [← pow_add]; unfold phaseShift; congr 1; ring
    have hprod2 : lam.2.natAbs * Z.2.natAbs ≤ 2 ^ (phaseShift M' + 1216 * M' + 16) := by
      calc lam.2.natAbs * Z.2.natAbs
          ≤ 2 ^ (phaseP2 M' + 16) * 2 ^ ((2 * M') * phaseP0 M' + 1216 * M') :=
            Nat.mul_le_mul hlam12.2 hZ12.2
        _ = 2 ^ (phaseShift M' + 1216 * M' + 16) := by
            rw [← pow_add]; unfold phaseShift; congr 1; ring
    have hsum : 2 ^ (phaseShift M' + 1216 * M' + 16) + 2 ^ (phaseShift M' + 1216 * M' + 16) ≤
        2 ^ (phaseShift M' + 1220 * M') := by
      have h1 : 2 ^ (phaseShift M' + 1216 * M' + 16) + 2 ^ (phaseShift M' + 1216 * M' + 16) =
          2 ^ (phaseShift M' + 1216 * M' + 17) := by rw [← two_mul, ← pow_succ']
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hErr, hZ12.1, hZ12.2, hTermAbs⟩

/-- **Exact Rounding Theorem (`phaseSum_roundHalfUp_eq`)**:
summing `phaseTermInt` over all dyadic boxes `1 ≤ ℓ_d < M'` and all phase quadrature indices
`0 ≤ idx < phaseTupleCard ℓ_d (20 * M')` and applying `roundHalfUp` at shift `phaseShift M'`
recovers the exact integer target sum whenever `M' ≥ 1024`. -/
theorem phaseSum_roundHalfUp_eq
    (hTW : TrefethenWeidemanInterface)
    {M' : ℕ} (hM : 1024 ≤ M')
    (circ : (ℓ_d : ℕ) → 1 ≤ ℓ_d → ℓ_d < M' → CircuitDesc)
    (h2M : ∀ ℓ_d hlo hhi, 2 * M' ≤ (circ ℓ_d hlo hhi).nWires)
    (hCard : ∀ ℓ_d hlo hhi, (baseSupport (circ ℓ_d hlo hhi)).card ≤ 2 ^ (3 * M'))
    (hBox : ∀ ℓ_d hlo hhi, ∀ w ∈ baseSupport (circ ℓ_d hlo hhi),
      let d := busVal (busAt M' 0) (extendWire (circ ℓ_d hlo hhi) w)
      let h := busVal (busAt M' 1) (extendWire (circ ℓ_d hlo hhi) w)
      2 ^ ℓ_d ≤ d ∧ d < 2 ^ (ℓ_d + 1) ∧ 1 ≤ h ∧ h < d)
    (Zof : (ℓ_d : ℕ) → 1 ≤ ℓ_d → ℓ_d < M' → (idx : ℕ) → idx < phaseTupleCard ℓ_d (phaseP1 M') → IntPair)
    (hZ : ∀ ℓ_d hlo hhi idx hIdx,
      let D := circ ℓ_d hlo hhi
      let σ := phaseTupleOfIdx ℓ_d (phaseP1 M') ⟨idx, hIdx⟩
      let Z := Zof ℓ_d hlo hhi idx hIdx
      ‖((Z.1 : ℂ) + Complex.I * (Z.2 : ℂ)) * (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ)) -
        ∑ w ∈ baseSupport D, ∏ t : Fin (2 * M'),
          if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
            phaseTrueWeight ℓ_d M' (phaseP1 M') σ t
          else 1‖ ≤ (2 : ℝ) ^ (-(phaseP1 M' : ℤ)))
    (Target : ℤ)
    (hTarget :
      (∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
        ∑ w ∈ baseSupport (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2),
          W_phase_exact
            (busVal (busAt M' 0) (extendWire (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2) w))
            (busVal (busAt M' 1) (extendWire (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2) w))) =
        (Target : ℂ)) :
    let Acc : ℤ :=
      ∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
        ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
          phaseTermInt ℓ_d.1 M' idx.1
            (Zof ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2 idx.1 (Finset.mem_range.mp idx.2))
    roundHalfUp Acc (phaseShift M') = Target := by
  intro Acc
  have hP16 : 16 ≤ phaseP1 M' := by unfold phaseP1; omega
  have hM1 : 1 ≤ M' := by omega
  let ExactSum : ℂ :=
    ∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
      ∑ w ∈ baseSupport (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2),
        W_phase_exact
          (busVal (busAt M' 0) (extendWire (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2) w))
          (busVal (busAt M' 1) (extendWire (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2) w))
  let QuadSum : ℂ :=
    ∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
      ∑ w ∈ baseSupport (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2),
        W_phase_quad ℓ_d.1 M' (phaseP1 M')
          (busVal (busAt M' 0) (extendWire (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2) w))
          (busVal (busAt M' 1) (extendWire (circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2) w))
  let ApproxSum : ℂ :=
    ∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
      ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
        roundedWeightOfPair (phaseP2 M')
          (phaseScalarApprox ℓ_d.1 (phaseP1 M') (phaseTupleRawOfIdx ℓ_d.1 (phaseP1 M') idx.1) (phaseP2 M')) *
          ((((Zof ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2 idx.1 (Finset.mem_range.mp idx.2)).1 : ℂ) +
            Complex.I * ((Zof ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2 idx.1 (Finset.mem_range.mp idx.2)).2 : ℂ)) *
            (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ)))
  -- Step 1: Rewrite `QuadSum` by swapping `w` and `σ` and reindexing `σ` by `idx`
  have hQuad_swap : QuadSum =
      ∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
        ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
          let D := circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2
          let σ := phaseTupleOfIdx ℓ_d.1 (phaseP1 M') ⟨idx.1, Finset.mem_range.mp idx.2⟩
          phaseScalar ℓ_d.1 (phaseP1 M') σ *
            ∑ w ∈ baseSupport D, ∏ t : Fin (2 * M'),
              if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
                phaseTrueWeight ℓ_d.1 M' (phaseP1 M') σ t
              else 1 := by
    refine Finset.sum_congr rfl fun ℓ_d _ => ?_
    set D := circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2
    have h2M_D := h2M ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2
    have hinner : ∑ w ∈ baseSupport D, W_phase_quad ℓ_d.1 M' (phaseP1 M')
          (busVal (busAt M' 0) (extendWire D w)) (busVal (busAt M' 1) (extendWire D w)) =
        ∑ σ : PhaseTuple ℓ_d.1 (phaseP1 M'),
          phaseScalar ℓ_d.1 (phaseP1 M') σ *
            ∑ w ∈ baseSupport D, ∏ t : Fin (2 * M'),
              if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
                phaseTrueWeight ℓ_d.1 M' (phaseP1 M') σ t
              else 1 := by
      unfold W_phase_quad
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [extendWire_phaseTrueWeight_prod_eq h2M_D σ w]
    rw [hinner]
    rw [← (phaseTupleEquivIdx ℓ_d.1 (phaseP1 M')).sum_comp]
    symm
    refine Finset.sum_bij (fun idx _ => (⟨idx.1, Finset.mem_range.mp idx.2⟩ : Fin (phaseTupleCard ℓ_d.1 (phaseP1 M'))))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, Finset.mem_range.mpr i.isLt⟩, Finset.mem_attach _ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  -- Step 2: Bound `‖QuadSum - ExactSum‖ ≤ 1 / 16`
  have hErr1 : ‖QuadSum - ExactSum‖ ≤ 1 / 16 := by
    let term1 := fun (ℓ_d : {x // x ∈ Finset.Ico 1 M'}) =>
      let D := circ ℓ_d.1 (Finset.mem_Ico.mp ℓ_d.2).1 (Finset.mem_Ico.mp ℓ_d.2).2
      ∑ w ∈ baseSupport D,
        (W_phase_quad ℓ_d.1 M' (phaseP1 M')
          (busVal (busAt M' 0) (extendWire D w)) (busVal (busAt M' 1) (extendWire D w)) -
        W_phase_exact (busVal (busAt M' 0) (extendWire D w)) (busVal (busAt M' 1) (extendWire D w)))
    have hsub : QuadSum - ExactSum = ∑ ℓ_d ∈ (Finset.Ico 1 M').attach, term1 ℓ_d := by
      dsimp only [QuadSum, ExactSum, term1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib]
    rw [hsub]
    have hbox_le : ∀ ℓ_d ∈ (Finset.Ico 1 M').attach,
        ‖term1 ℓ_d‖ ≤ (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) := by
      intro ℓ_d _
      dsimp only [term1]
      have hlo := (Finset.mem_Ico.mp ℓ_d.2).1
      have hhi := (Finset.mem_Ico.mp ℓ_d.2).2
      calc ‖∑ w ∈ baseSupport (circ ℓ_d.1 hlo hhi), _‖
          ≤ ∑ w ∈ baseSupport (circ ℓ_d.1 hlo hhi), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _w ∈ baseSupport (circ ℓ_d.1 hlo hhi), (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hb := hBox ℓ_d.1 hlo hhi w hw
            exact W_phase_error hTW hP16 hhi hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
        _ = ((baseSupport (circ ℓ_d.1 hlo hhi)).card : ℝ) * (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) := by simp
        _ ≤ (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hCard ℓ_d.1 hlo hhi) (by positivity)
    have hMpow : (M' : ℝ) ≤ (2 : ℝ) ^ M' := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    calc ‖∑ ℓ_d ∈ (Finset.Ico 1 M').attach, term1 ℓ_d‖
        ≤ ∑ ℓ_d ∈ (Finset.Ico 1 M').attach, ‖term1 ℓ_d‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ_d ∈ (Finset.Ico 1 M').attach, (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(phaseP1 M' : ℤ)) :=
          Finset.sum_le_sum hbox_le
      _ = (((Finset.Ico 1 M').attach.card : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(phaseP1 M' : ℤ))) := by simp
      _ ≤ (2 : ℝ) ^ M' * ((2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(phaseP1 M' : ℤ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (Finset.Ico 1 M').attach.card ≤ M' := by simp
          exact le_trans (by exact_mod_cast hc) hMpow
      _ = (2 : ℝ) ^ ((4 * M' : ℤ) - (phaseP1 M' : ℤ)) := by
          rw [← mul_assoc, ← pow_add, show M' + 3 * M' = 4 * M' by ring,
            ← zpow_natCast (2 : ℝ) (4 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
      _ ≤ (2 : ℝ) ^ (-(4 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by unfold phaseP1; omega)
      _ = 1 / 16 := by norm_num
  -- Step 3: Bound `‖ApproxSum - QuadSum‖ ≤ 1 / 16`
  have hErr2 : ‖ApproxSum - QuadSum‖ ≤ 1 / 16 := by
    let term2 := fun (ℓ_d : {x // x ∈ Finset.Ico 1 M'}) =>
      let hlo := (Finset.mem_Ico.mp ℓ_d.2).1
      let hhi := (Finset.mem_Ico.mp ℓ_d.2).2
      let D := circ ℓ_d.1 hlo hhi
      ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
        (roundedWeightOfPair (phaseP2 M')
          (phaseScalarApprox ℓ_d.1 (phaseP1 M') (phaseTupleRawOfIdx ℓ_d.1 (phaseP1 M') idx.1) (phaseP2 M')) *
          ((((Zof ℓ_d.1 hlo hhi idx.1 (Finset.mem_range.mp idx.2)).1 : ℂ) +
            Complex.I * ((Zof ℓ_d.1 hlo hhi idx.1 (Finset.mem_range.mp idx.2)).2 : ℂ)) *
            (2 : ℂ) ^ (-(((2 * M') * phaseP0 M' : ℕ) : ℤ))) -
        phaseScalar ℓ_d.1 (phaseP1 M') (phaseTupleOfIdx ℓ_d.1 (phaseP1 M') ⟨idx.1, Finset.mem_range.mp idx.2⟩) *
          ∑ w ∈ baseSupport D,
            ∏ t : Fin (2 * M'),
              if extendWire D w ((List.range (2 * M'))[t.val]'(by rw [List.length_range]; exact t.isLt)) then
                phaseTrueWeight ℓ_d.1 M' (phaseP1 M')
                  (phaseTupleOfIdx ℓ_d.1 (phaseP1 M') ⟨idx.1, Finset.mem_range.mp idx.2⟩) t
              else 1)
    have hsub : ApproxSum - QuadSum = ∑ ℓ_d ∈ (Finset.Ico 1 M').attach, term2 ℓ_d := by
      rw [hQuad_swap]
      dsimp only [ApproxSum, term2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib]
    rw [hsub]
    have hMpow : (M' : ℝ) ≤ (2 : ℝ) ^ M' := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have hbox_le : ∀ ℓ_d ∈ (Finset.Ico 1 M').attach,
        ‖term2 ℓ_d‖ ≤ (2 : ℝ) ^ (21 + 4 * M') * (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) := by
      intro ℓ_d _
      dsimp only [term2]
      have hlo := (Finset.mem_Ico.mp ℓ_d.2).1
      have hhi := (Finset.mem_Ico.mp ℓ_d.2).2
      have hC_le : (phaseTupleCard ℓ_d.1 (phaseP1 M') : ℝ) ≤ (2 : ℝ) ^ (21 + 4 * M') := by
        have h1 := phaseTupleCard_le hhi hM1
        have h2 : M' ^ 4 ≤ 2 ^ (4 * M') := by
          calc M' ^ 4 ≤ (2 ^ M') ^ 4 := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) 4
            _ = 2 ^ (4 * M') := by rw [← pow_mul]; congr 1; ring
        have h3 : phaseTupleCard ℓ_d.1 (phaseP1 M') ≤ 2 ^ (21 + 4 * M') := by
          calc _ ≤ 2 ^ 21 * M' ^ 4 := h1
            _ ≤ 2 ^ 21 * 2 ^ (4 * M') := Nat.mul_le_mul_left _ h2
            _ = 2 ^ (21 + 4 * M') := (pow_add 2 21 (4 * M')).symm
        exact_mod_cast h3
      calc ‖∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach, _‖
          ≤ ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
              (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            exact (phaseTerm_err_and_bound hM hhi (Finset.mem_range.mp idx.2)
              (h2M ℓ_d.1 hlo hhi) (hCard ℓ_d.1 hlo hhi)
              (Zof ℓ_d.1 hlo hhi idx.1 (Finset.mem_range.mp idx.2))
              (hZ ℓ_d.1 hlo hhi idx.1 (Finset.mem_range.mp idx.2))).1
        _ = ((phaseTupleCard ℓ_d.1 (phaseP1 M') : ℕ) : ℝ) * (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) := by simp
        _ ≤ (2 : ℝ) ^ (21 + 4 * M') * (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
    calc ‖∑ ℓ_d ∈ (Finset.Ico 1 M').attach, term2 ℓ_d‖
        ≤ ∑ ℓ_d ∈ (Finset.Ico 1 M').attach, ‖term2 ℓ_d‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ_d ∈ (Finset.Ico 1 M').attach,
            (2 : ℝ) ^ (21 + 4 * M') * (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ)) := Finset.sum_le_sum hbox_le
      _ = (((Finset.Ico 1 M').attach.card : ℕ) : ℝ) *
            ((2 : ℝ) ^ (21 + 4 * M') * (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ))) := by simp
      _ ≤ (2 : ℝ) ^ M' * ((2 : ℝ) ^ (21 + 4 * M') * (2 : ℝ) ^ (16 - (phaseP1 M' : ℤ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (Finset.Ico 1 M').attach.card ≤ M' := by simp
          exact le_trans (by exact_mod_cast hc) hMpow
      _ = (2 : ℝ) ^ ((37 + 5 * M' : ℤ) - (phaseP1 M' : ℤ)) := by
          rw [← mul_assoc, ← pow_add, show M' + (21 + 4 * M') = 21 + 5 * M' by ring,
            ← zpow_natCast (2 : ℝ) (21 + 5 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(4 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by unfold phaseP1; omega)
      _ = 1 / 16 := by norm_num
  -- Step 4: Connect `ApproxSum.re = Acc / 2^(phaseShift M')` and conclude `roundHalfUp Acc (phaseShift M') = Target`
  have hRe : ApproxSum.re = (Acc : ℝ) / (2 : ℝ) ^ (phaseShift M') := by
    dsimp only [ApproxSum, Acc]
    rw [Complex.re_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ_d _ => ?_
    rw [Complex.re_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => ?_
    exact phaseTermInt_div_eq_re ℓ_d.1 M' idx.1 _
  have hDist : |(Acc : ℝ) / (2 : ℝ) ^ (phaseShift M') - (Target : ℝ)| ≤ 1 / 8 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub ApproxSum QuadSum ExactSum
    have hRe_sub : |(Acc : ℝ) / (2 : ℝ) ^ (phaseShift M') - (Target : ℝ)| ≤ ‖ApproxSum - ExactSum‖ := by
      have h1 := Complex.abs_re_le_norm (ApproxSum - ExactSum)
      have hEq : (ApproxSum - ExactSum).re = (Acc : ℝ) / (2 : ℝ) ^ (phaseShift M') - (Target : ℝ) := by
        rw [Complex.sub_re, hRe, show ExactSum = (Target : ℂ) from hTarget, Complex.intCast_re]
      rwa [hEq] at h1
    linarith only [hRe_sub, htri, hErr1, hErr2]
  have hRound := roundHalfUp_abs_sub_le Acc (phaseShift M')
  have hFinal : |(roundHalfUp Acc (phaseShift M') : ℝ) - (Target : ℝ)| < 1 := by
    have htri := abs_sub_le (roundHalfUp Acc (phaseShift M') : ℝ)
      ((Acc : ℝ) / (2 : ℝ) ^ (phaseShift M')) (Target : ℝ)
    linarith only [htri, hRound, hDist]
  have hInt : |roundHalfUp Acc (phaseShift M') - Target| < 1 := by
    have : ((|roundHalfUp Acc (phaseShift M') - Target| : ℤ) : ℝ) < 1 := by
      simpa [Int.cast_abs, Int.cast_sub] using hFinal
    exact_mod_cast this
  have hB := abs_lt.mp hInt
  omega

/-! ## Section 4: Dyadic Box Partition Identities for Mertens and Squarefree Sums -/

/-- Partition of `Finset.Icc 2 N` into dyadic shells `2^ℓ ≤ d < 2^(ℓ + 1)` for `1 ≤ ℓ < M'`
when `N < 2^M'`. -/
theorem dyadic_sum_Icc_eq {M' N : ℕ} (hN_lt : N < 2 ^ M') (f : ℕ → ℂ) :
    ∑ ℓ ∈ Finset.Ico 1 M',
      ∑ d ∈ (Finset.Icc 2 N).filter (fun d => 2 ^ ℓ ≤ d ∧ d < 2 ^ (ℓ + 1)), f d =
    ∑ d ∈ Finset.Icc 2 N, f d := by
  have hpart : (Finset.Icc 2 N).biUnion (fun d => {d}) = Finset.Icc 2 N := by simp
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, _, hd, _, _⟩; exact hd
    · intro hd
      refine ⟨Nat.log 2 d, ⟨?_, ?_⟩, hd, Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by decide) d⟩
      · have hlog2 : Nat.log 2 2 = 1 := by decide
        rw [← hlog2]; exact Nat.log_mono_right hd.1
      · exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (lt_of_le_of_lt hd.2 hN_lt)
  · intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have hlt : ℓ₁ < ℓ₂ ∨ ℓ₂ < ℓ₁ := lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have : 2 ^ (ℓ₁ + 1) ≤ 2 ^ ℓ₂ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ (ℓ₂ + 1) ≤ 2 ^ ℓ₁ := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Partition of `{(d, m) ∈ [2, N] × [1, N] : d^2 m ≤ N}` into dyadic `d`-shells `2^ℓ ≤ d < 2^(ℓ + 1)`
for `1 ≤ ℓ < M'` when `N < 2^M'`. -/
theorem dyadic_sum_squarefree_eq {M' N : ℕ} (hN_lt : N < 2 ^ M') (f : ℕ × ℕ → ℂ) :
    ∑ ℓ ∈ Finset.Ico 1 M',
      ∑ p ∈ (Finset.Icc 2 N ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 * p.1 * p.2 ≤ N ∧ 2 ^ ℓ ≤ p.1 ∧ p.1 < 2 ^ (ℓ + 1)), f p =
    ∑ p ∈ (Finset.Icc 2 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.1 * p.2 ≤ N), f p := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨_, _, hp, hd2m, _, _⟩; exact ⟨hp, hd2m⟩
    · rintro ⟨hp, hd2m⟩
      refine ⟨Nat.log 2 p.1, ⟨?_, ?_⟩, hp, hd2m, Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by decide) p.1⟩
      · have hlog2 : Nat.log 2 2 = 1 := by decide
        rw [← hlog2]; exact Nat.log_mono_right hp.1.1
      · exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (lt_of_le_of_lt hp.1.2 hN_lt)
  · intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have hlt : ℓ₁ < ℓ₂ ∨ ℓ₂ < ℓ₁ := lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have : 2 ^ (ℓ₁ + 1) ≤ 2 ^ ℓ₂ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ (ℓ₂ + 1) ≤ 2 ^ ℓ₁ := Nat.pow_le_pow_right (by decide) (by omega)
      omega

end PrimeDirichletTM2.TM2.MultSummatory
