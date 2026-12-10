import PrimeDirichletTM2.AffineCounting.CoupledSubsetLoopTM2
import PrimeDirichletTM2.AffineCounting.CoupledEvalError
import PrimeDirichletTM2.AffineCounting.MobiusInversionTM2
import PrimeDirichletTM2.AffineCounting.Corollaries45TM2
import PrimeDirichletTM2.SubexpLeastPrime.RatEncodeTM2

/-!
# Stage B2a: End-to-End `CoupledEvalOracleTM2`, Theorem 3, Corollary 4, and Corollary 5 (`CoupledEvalMachine`)

Assembles all Stage B2a components into the final unconditional-to-Oracle-2 `FinTM2` theorems:

1. **`tmCoupledStageB` & `tmCoupledStageB_poly`**: irreducible poly-time/space machine computing
   `(((L_M x.M)^r, coupledShiftEMax r (coupledM' M₀ x)), smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j))`.
2. **`tmCoupledStageC` & `tmCoupledStageC_cost`**: irreducible post-processing machine combining
   `ptmCoupledToRoundIn`, `tmRoundHalfUp`, `ptmCoupledPostRound`, and `tmEncodeRatEnc` to output
   the canonical reduced `optRatEnc` (= `Model.ratEnc`) bitstring in `poly(B)` time/space
   whenever `(coupledStageABEnc x).length + 1 ≤ B` and `E ≤ B`.
3. **`coupledEvalOracle_exists`**: combines `coupledTotalAccMachine_exists`,
   `coupledEmptyEvalMachine_exists`, `tmCoupledStageB`, and `tmCoupledStageC`, wrapped with
   `tm2SpecToStrictIO_perInstance` for `Model.TM2IODiscipline`, yielding
   `Nonempty (CoupledEvalOracleTM2 r hr)`.
4. **`theorem3_affineCounting`**, **`corollary4_piAP`**, and **`corollary5_twinTuples`**:
   end-to-end proofs of Paper Theorem 3 (`thm:affine`), Corollary 4 (`cor:pi-ap`), and
   Corollary 5 (`cor:twin`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Irreducible Stage B (`(L_M)^r`, `E_max`, `smallRootPeelAffine`) & Stage C -/

/-- `PTM2` extracting `p.val.1.M` from `encodeCoupledEvalInput p`. -/
private noncomputable def ptmEvalM (r : ℕ) (hr : 1 ≤ r) :
    PTM2 (encodeCoupledEvalInput (r := r)) natEnc (fun p => p.val.1.M) :=
  ((ptmEvalM' r 0 hr).comp (PTM2.subConst 1)).weaken (fun p => by unfold coupledM'; omega)

private abbrev CoupledStageAB := (ℤ × ℕ) × ((ℕ × ℕ) × ℕ)

private abbrev coupledStageABEnc : CoupledStageAB → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)

private noncomputable def coupledStageABVal {r : ℕ} (M₀ : ℕ) (hM16 : 16 ≤ M₀)
    (p : CoupledEvalInput r) : CoupledStageAB :=
  ((coupledTotalAccInt M₀ hM16 p, (coupledEmptySet p.val.1 p.val.2).card),
   (((L_M p.val.1.M) ^ r, coupledShiftEMax r (coupledM' M₀ p.val.1)),
    smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2)))

private def coupledStageCFn (x : CoupledStageAB) : RawRat :=
  reduceRawRat
    (roundHalfUp (x.1.1 * (x.2.1.1 : ℤ)) x.2.1.2 + (x.2.2 : ℤ) + (x.2.1.1 : ℤ) * (x.1.2 : ℤ))
    x.2.1.1

/-- Stage AB → `(acc * (L_r : ℤ), E_max)` input for `tmRoundHalfUp`. -/
private noncomputable def ptmCoupledToRoundIn :
    PTM2 coupledStageABEnc (pairBitEnc intBitEnc natEnc)
      (fun p => (p.1.1 * (p.2.1.1 : ℤ), p.2.1.2)) :=
  let mA := PTM2.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)
  let mB := PTM2.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)
  let mAcc := mA.comp (PTM2.fst intBitEnc natEnc)
  let mLE := mB.comp (PTM2.fst nat2Enc natEnc)
  let mL := mLE.comp (PTM2.fst natEnc natEnc)
  let mE := mLE.comp (PTM2.snd natEnc natEnc)
  let mScaled := (mAcc.pair (mL.comp PTM2.natToInt)).comp PTM2.intMul
  mScaled.pair mE

/-- Post-rounding assembler: given `(stageAB, rSig)`, computes
`reduceRawRat (rSig + (peel : ℤ) + (L_r : ℤ) * (empCard : ℤ)) L_r`. -/
private noncomputable def ptmCoupledPostRound :
    PTM2 (pairBitEnc coupledStageABEnc intBitEnc) rawRatEnc
      (fun p => reduceRawRat (p.2 + (p.1.2.2 : ℤ) + (p.1.2.1.1 : ℤ) * (p.1.1.2 : ℤ)) p.1.2.1.1) :=
  let mAB := PTM2.fst coupledStageABEnc intBitEnc
  let mRSig := PTM2.snd coupledStageABEnc intBitEnc
  let mA := mAB.comp (PTM2.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc))
  let mB := mAB.comp (PTM2.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc))
  let mEmp := mA.comp (PTM2.snd intBitEnc natEnc)
  let mLr := (mB.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.fst natEnc natEnc)
  let mPeel := mB.comp (PTM2.snd nat2Enc natEnc)
  let mSum1 := (mRSig.pair (mPeel.comp PTM2.natToInt)).comp PTM2.intAdd
  let mEmpTerm := ((mLr.comp PTM2.natToInt).pair (mEmp.comp PTM2.natToInt)).comp PTM2.intMul
  let mZTot := (mSum1.pair mEmpTerm).comp PTM2.intAdd
  (mZTot.pair mLr).comp ptmReduceRawRat

attribute [irreducible] ptmEvalM ptmCoupledToRoundIn ptmCoupledPostRound

/-- Irreducible machine computing `(L_M p.val.1.M) ^ r` from `encodeCoupledEvalInput p`. -/
private noncomputable def tmCoupledLPow (r : ℕ) (hr : 1 ≤ r) :
    TM2Spec (encodeCoupledEvalInput (r := r)) natEnc (fun p => (L_M p.val.1.M) ^ r) :=
  TM2Spec.comp (TM2Spec.comp (ptmEvalM r hr).spec tmLcmRange) (ptmNatPowConst r).spec

private lemma tmCoupledLPow_poly (r : ℕ) (hr : 1 ≤ r) :
    ∃ K_Lr D_Lr : ℕ, 1 ≤ K_Lr ∧ 4 ≤ D_Lr ∧ ∀ p : CoupledEvalInput r,
      (tmCoupledLPow r hr).timeOf p ≤ K_Lr * p.val.1.M ^ D_Lr ∧
      (tmCoupledLPow r hr).spaceOf p ≤ K_Lr * p.val.1.M ^ D_Lr := by
  rcases (ptmEvalM r hr).poly with ⟨Cm, dm, hPm⟩
  rcases (ptmNatPowConst r).poly with ⟨Cp, dp, hPp⟩
  set B_in : ℕ := 16 * r + 20
  set D_Lr : ℕ := max 4 (max dm dp)
  set K_L : ℕ := 20 * 10 ^ 19 + 20 * Cm * B_in ^ D_Lr + 2000
  set K_Lr : ℕ := 20 * K_L + 20 * Cp * 4 ^ D_Lr + 2000 * (r + 2)
  refine ⟨K_Lr, D_Lr, by dsimp only [K_Lr]; omega, le_max_left _ _, fun p => ?_⟩
  set M := p.val.1.M
  have hM3 : 3 ≤ M := p.val.1.hM_ge
  have hM1 : 1 ≤ M := by omega
  have h1D : 1 ≤ M ^ D_Lr := one_le_pow₀ hM1
  have hMD : M ≤ M ^ D_Lr := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D_Lr)
  have hM4 : M ^ 4 ≤ M ^ D_Lr := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hInL : (encodeCoupledEvalInput p).length + 1 ≤ B_in * M := by
    have h1 := encodeCoupledEvalInput_length_le p
    dsimp only [B_in]; nlinarith only [h1, hM3, hr]
  have hInD : (encodeCoupledEvalInput p).length ≤ B_in * M ^ D_Lr :=
    le_trans (by omega) (Nat.mul_le_mul_left B_in hMD)
  have hBin_r : B_in * M ^ D_Lr ≤ 20 * ((r + 2) * M ^ D_Lr) := by
    have : B_in ≤ 20 * (r + 2) := by dsimp only [B_in]; omega
    exact le_trans (Nat.mul_le_mul_right _ this) (by rw [mul_assoc])
  have h1r : M ^ D_Lr ≤ (r + 2) * M ^ D_Lr := Nat.le_mul_of_pos_left _ (by omega)
  have hPowIn : ((encodeCoupledEvalInput p).length + 1) ^ dm ≤ B_in ^ D_Lr * M ^ D_Lr := by
    calc _ ≤ (B_in * M) ^ dm := Nat.pow_le_pow_left hInL dm
      _ = B_in ^ dm * M ^ dm := mul_pow B_in M dm
      _ ≤ B_in ^ D_Lr * M ^ D_Lr := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by dsimp only [B_in]; omega) (by omega)) (Nat.pow_le_pow_right hM1 (by omega))
  have hPm_t : (ptmEvalM r hr).spec.timeOf p ≤ Cm * B_in ^ D_Lr * M ^ D_Lr := by
    simpa only [mul_assoc] using le_trans (hPm p).1 (Nat.mul_le_mul_left Cm hPowIn)
  have hPm_s : (ptmEvalM r hr).spec.spaceOf p ≤ Cm * B_in ^ D_Lr * M ^ D_Lr := by
    simpa only [mul_assoc] using le_trans (hPm p).2 (Nat.mul_le_mul_left Cm hPowIn)
  have hPm_o : (natEnc p.val.1.M).length ≤ Cm * B_in ^ D_Lr * M ^ D_Lr :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmEvalM r hr).spec p) hPm_s
  have hLcm_c := tmLcmRange_cost M
  have hM1p4 : (M + 1) ^ 4 ≤ 16 * M ^ D_Lr := by
    calc (M + 1) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * M ^ 4 := by ring
      _ ≤ 16 * M ^ D_Lr := Nat.mul_le_mul_left 16 hM4
  have hLcm_t : tmLcmRange.timeOf p.val.1.M ≤ 4 * 10 ^ 19 * M ^ D_Lr := by
    nlinarith only [hLcm_c.1, hM1p4, h1D]
  have hLcm_s : tmLcmRange.spaceOf p.val.1.M ≤ 2 * 10 ^ 8 * M ^ D_Lr := by
    nlinarith only [hLcm_c.2, hMD, h1D]
  have hL_o : (natEnc (lcmRange p.val.1.M)).length ≤ 2 * M + 1 :=
    natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hL_oD : (natEnc (lcmRange p.val.1.M)).length ≤ 3 * M ^ D_Lr :=
    le_trans hL_o (le_trans (by omega : 2 * M + 1 ≤ 3 * M) (Nat.mul_le_mul_left 3 hMD))
  let mL := TM2Spec.comp (ptmEvalM r hr).spec tmLcmRange
  have hKL_exp : K_L * M ^ D_Lr = 20 * 10 ^ 19 * M ^ D_Lr + 20 * (Cm * B_in ^ D_Lr * M ^ D_Lr) + 2000 * M ^ D_Lr := by
    dsimp only [K_L]; ring
  have hML_ts : mL.timeOf p ≤ K_L * M ^ D_Lr + 4 * (B_in * M ^ D_Lr) ∧
      mL.spaceOf p ≤ K_L * M ^ D_Lr + 2 * (B_in * M ^ D_Lr) := by
    have ht := tm2Spec_comp_timeOf (ptmEvalM r hr).spec tmLcmRange p
    have hs := tm2Spec_comp_spaceOf_le (ptmEvalM r hr).spec tmLcmRange p
    dsimp only [mL]; constructor
    · rw [ht]
      linarith only [hPm_t, hLcm_t, hInD, hPm_o, hL_oD, h1D, hKL_exp, Nat.zero_le (Cm * B_in ^ D_Lr * M ^ D_Lr)]
    · linarith only [hs, hPm_s, hLcm_s, hInD, hPm_o, hL_oD, h1D, hKL_exp, Nat.zero_le (Cm * B_in ^ D_Lr * M ^ D_Lr)]
  have hPowL : ((natEnc (lcmRange p.val.1.M)).length + 1) ^ dp ≤ 4 ^ D_Lr * M ^ D_Lr := by
    have hle : (natEnc (lcmRange p.val.1.M)).length + 1 ≤ 4 * M := by omega
    calc _ ≤ (4 * M) ^ dp := Nat.pow_le_pow_left hle dp
      _ = 4 ^ dp * M ^ dp := mul_pow 4 M dp
      _ ≤ 4 ^ D_Lr * M ^ D_Lr := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right hM1 (by omega))
  have hPp_t : (ptmNatPowConst r).spec.timeOf (lcmRange p.val.1.M) ≤ Cp * 4 ^ D_Lr * M ^ D_Lr := by
    simpa only [mul_assoc] using le_trans (hPp (lcmRange p.val.1.M)).1 (Nat.mul_le_mul_left Cp hPowL)
  have hPp_s : (ptmNatPowConst r).spec.spaceOf (lcmRange p.val.1.M) ≤ Cp * 4 ^ D_Lr * M ^ D_Lr := by
    simpa only [mul_assoc] using le_trans (hPp (lcmRange p.val.1.M)).2 (Nat.mul_le_mul_left Cp hPowL)
  have hPp_o : (natEnc ((lcmRange p.val.1.M) ^ r)).length ≤ Cp * 4 ^ D_Lr * M ^ D_Lr :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmNatPowConst r).spec (lcmRange p.val.1.M)) hPp_s
  have hKLr_exp : K_Lr * M ^ D_Lr = 20 * (K_L * M ^ D_Lr) + 20 * (Cp * 4 ^ D_Lr * M ^ D_Lr) + 2000 * ((r + 2) * M ^ D_Lr) := by
    dsimp only [K_Lr]; ring
  have ht := tm2Spec_comp_timeOf mL (ptmNatPowConst r).spec p
  have hs := tm2Spec_comp_spaceOf_le mL (ptmNatPowConst r).spec p
  unfold tmCoupledLPow; change (TM2Spec.comp mL (ptmNatPowConst r).spec).timeOf p ≤ _ ∧
    (TM2Spec.comp mL (ptmNatPowConst r).spec).spaceOf p ≤ _
  constructor
  · rw [ht]
    linarith only [hML_ts.1, hPp_t, hInD, hBin_r, hL_oD, hPp_o, h1D, h1r, hKLr_exp,
      Nat.zero_le (K_L * M ^ D_Lr), Nat.zero_le (Cp * 4 ^ D_Lr * M ^ D_Lr)]
  · linarith only [hs, hML_ts.2, hPp_s, hInD, hBin_r, hL_oD, hPp_o, h1D, h1r, hKLr_exp,
      Nat.zero_le (K_L * M ^ D_Lr), Nat.zero_le (Cp * 4 ^ D_Lr * M ^ D_Lr)]

attribute [irreducible] tmCoupledLPow

/-- Stage B machine computing `(((L_M x.M)^r, coupledShiftEMax r M'), smallRootPeelAffine ...)`. -/
private noncomputable def tmCoupledStageB (r M₀ : ℕ) (hr : 1 ≤ r) :
    TM2Spec (encodeCoupledEvalInput (r := r)) (pairBitEnc nat2Enc natEnc)
      (fun p => (((L_M p.val.1.M) ^ r, coupledShiftEMax r (coupledM' M₀ p.val.1)),
        smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2))) :=
  TM2Spec.pair (TM2Spec.pair (tmCoupledLPow r hr) (ptmCoupledShiftEMaxOfEval r M₀ hr).spec) (tmSmallRootPeelAffine r hr)

private lemma tmCoupledStageB_poly (r M₀ : ℕ) (hr : 1 ≤ r) :
    ∃ K_B D_B : ℕ, 1 ≤ K_B ∧ 4 ≤ D_B ∧ ∀ p : CoupledEvalInput r,
      (tmCoupledStageB r M₀ hr).timeOf p ≤ K_B * p.val.1.M ^ D_B ∧
      (tmCoupledStageB r M₀ hr).spaceOf p ≤ K_B * p.val.1.M ^ D_B := by
  rcases tmCoupledLPow_poly r hr with ⟨K_Lr, D_Lr, _, hDLr4, hLr⟩
  rcases (ptmCoupledShiftEMaxOfEval r M₀ hr).poly with ⟨Ce, de, hPe⟩
  rcases tmSmallRootPeelAffine_poly r hr with ⟨Csm, dsm, hPsm⟩
  set B_in : ℕ := 16 * r + 20
  set D_B : ℕ := max D_Lr (max de dsm)
  set K_B : ℕ := 40 * (K_Lr + Ce * B_in ^ D_B + Csm + 200 * (r + 2))
  refine ⟨K_B, D_B, by dsimp only [K_B]; omega, le_trans hDLr4 (le_max_left _ _), fun p => ?_⟩
  set M := p.val.1.M
  have hM3 : 3 ≤ M := p.val.1.hM_ge
  have hM1 : 1 ≤ M := by omega
  have h1DB : 1 ≤ M ^ D_B := one_le_pow₀ hM1
  have hMDB : M ≤ M ^ D_B := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D_B)
  have hInL : (encodeCoupledEvalInput p).length + 1 ≤ B_in * M := by
    have h1 := encodeCoupledEvalInput_length_le p
    dsimp only [B_in]; nlinarith only [h1, hM3, hr]
  have hInDB : (encodeCoupledEvalInput p).length ≤ 20 * ((r + 2) * M ^ D_B) := by
    have h1 : B_in ≤ 20 * (r + 2) := by dsimp only [B_in]; omega
    exact le_trans (by omega) (le_trans (Nat.mul_le_mul_left B_in hMDB)
      (by simpa only [mul_assoc] using Nat.mul_le_mul_right (M ^ D_B) h1))
  have hPowIn : ((encodeCoupledEvalInput p).length + 1) ^ de ≤ B_in ^ D_B * M ^ D_B := by
    calc _ ≤ (B_in * M) ^ de := Nat.pow_le_pow_left hInL de
      _ = B_in ^ de * M ^ de := mul_pow B_in M de
      _ ≤ B_in ^ D_B * M ^ D_B := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by dsimp only [B_in]; omega) (by omega)) (Nat.pow_le_pow_right hM1 (by omega))
  have hLr_t : (tmCoupledLPow r hr).timeOf p ≤ K_Lr * M ^ D_B :=
    le_trans (hLr p).1 (Nat.mul_le_mul_left K_Lr (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hLr_s : (tmCoupledLPow r hr).spaceOf p ≤ K_Lr * M ^ D_B :=
    le_trans (hLr p).2 (Nat.mul_le_mul_left K_Lr (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hLr_o : (natEnc ((L_M p.val.1.M) ^ r)).length ≤ K_Lr * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf (tmCoupledLPow r hr) p) hLr_s
  have hPe_t : (ptmCoupledShiftEMaxOfEval r M₀ hr).spec.timeOf p ≤ Ce * B_in ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPe p).1 (Nat.mul_le_mul_left Ce hPowIn)
  have hPe_s : (ptmCoupledShiftEMaxOfEval r M₀ hr).spec.spaceOf p ≤ Ce * B_in ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPe p).2 (Nat.mul_le_mul_left Ce hPowIn)
  have hPe_o : (natEnc (coupledShiftEMax r (coupledM' M₀ p.val.1))).length ≤ Ce * B_in ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmCoupledShiftEMaxOfEval r M₀ hr).spec p) hPe_s
  have hPsm_t : (tmSmallRootPeelAffine r hr).timeOf p ≤ Csm * M ^ D_B :=
    le_trans (hPsm p).1 (Nat.mul_le_mul_left Csm (Nat.pow_le_pow_right hM1 (by omega)))
  have hPsm_s : (tmSmallRootPeelAffine r hr).spaceOf p ≤ Csm * M ^ D_B :=
    le_trans (hPsm p).2 (Nat.mul_le_mul_left Csm (Nat.pow_le_pow_right hM1 (by omega)))
  have hPsm_o : (natEnc (smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2))).length ≤ Csm * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf (tmSmallRootPeelAffine r hr) p) hPsm_s
  have hPair1L : (pairBitEnc natEnc natEnc ((L_M p.val.1.M) ^ r, coupledShiftEMax r (coupledM' M₀ p.val.1))).length ≤
      2 * (K_Lr * M ^ D_B) + Ce * B_in ^ D_B * M ^ D_B + 2 := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hLr_o, hPe_o]
  have hPair1_t := tm2Spec_pair_timeOf (tmCoupledLPow r hr) (ptmCoupledShiftEMaxOfEval r M₀ hr).spec p
  have hPair1_s := tm2Spec_pair_spaceOf_le (tmCoupledLPow r hr) (ptmCoupledShiftEMaxOfEval r M₀ hr).spec p
  have hPair2_t := tm2Spec_pair_timeOf (TM2Spec.pair (tmCoupledLPow r hr) (ptmCoupledShiftEMaxOfEval r M₀ hr).spec) (tmSmallRootPeelAffine r hr) p
  have hPair2_s := tm2Spec_pair_spaceOf_le (TM2Spec.pair (tmCoupledLPow r hr) (ptmCoupledShiftEMaxOfEval r M₀ hr).spec) (tmSmallRootPeelAffine r hr) p
  have hKB_exp : K_B * M ^ D_B = 40 * (K_Lr * M ^ D_B) + 40 * (Ce * B_in ^ D_B * M ^ D_B) +
      40 * (Csm * M ^ D_B) + 8000 * ((r + 2) * M ^ D_B) := by dsimp only [K_B]; ring
  have h1r : M ^ D_B ≤ (r + 2) * M ^ D_B := Nat.le_mul_of_pos_left _ (by omega)
  unfold tmCoupledStageB
  constructor
  · rw [hPair2_t, hPair1_t]
    linarith only [hLr_t, hPe_t, hPsm_t, hInDB, hLr_o, hPe_o, hPair1L, hPsm_o, h1DB, h1r, hKB_exp,
      Nat.zero_le (K_Lr * M ^ D_B), Nat.zero_le (Ce * B_in ^ D_B * M ^ D_B), Nat.zero_le (Csm * M ^ D_B)]
  · linarith only [hPair2_s, hPair1_s, hLr_s, hPe_s, hPsm_s, hInDB, hLr_o, hPe_o, hPair1L, hPsm_o, h1DB, h1r, hKB_exp,
      Nat.zero_le (K_Lr * M ^ D_B), Nat.zero_le (Ce * B_in ^ D_B * M ^ D_B), Nat.zero_le (Csm * M ^ D_B)]

/-- Stage C machine: given `x : CoupledStageAB`, rounds `(acc * L_r, E_max)` via `tmRoundHalfUp`,
adds `peel + L_r * empCard`, GCD-reduces via `ptmCoupledPostRound`, and encodes to canonical `optRatEnc`. -/
private noncomputable def tmCoupledStageC : TM2Spec coupledStageABEnc optRatEnc coupledStageCFn :=
  let mRoundVal := TM2Spec.comp ptmCoupledToRoundIn.spec tmRoundHalfUp
  let mRed := TM2Spec.comp (TM2Spec.pair (TM2Spec.id coupledStageABEnc) mRoundVal) ptmCoupledPostRound.spec
  let mEnc := TM2Spec.comp mRed tmEncodeRatEnc
  mEnc.weaken (fun _ => rfl) mEnc.timeOf mEnc.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCoupledStageC_cost :
    ∃ K_C D_C : ℕ, 1 ≤ K_C ∧ 4 ≤ D_C ∧
      ∀ (x : CoupledStageAB) (B : ℕ), 1 ≤ B →
        (coupledStageABEnc x).length + 1 ≤ B → x.2.1.2 ≤ B →
        tmCoupledStageC.timeOf x ≤ K_C * B ^ D_C ∧ tmCoupledStageC.spaceOf x ≤ K_C * B ^ D_C := by
  rcases ptmCoupledToRoundIn.poly with ⟨Ctr, dtr, hPtr⟩
  rcases ptmCoupledPostRound.poly with ⟨Cpr, dpr, hPpr⟩
  set D_tr := max 1 dtr
  set D_rh := max 2 (2 * D_tr)
  set K_rh : ℕ := 24 * 10 ^ 7 * (Ctr + 2) ^ 2
  set K_c0 : ℕ := 20 * (Ctr + K_rh + 20)
  set D_C := max 4 (max D_rh (D_rh * dpr))
  set K_pr : ℕ := Cpr * (2 * K_c0 + 2) ^ dpr + 10
  set K_C : ℕ := 40 * (K_c0 + K_pr + 100)
  refine ⟨K_C, D_C, by dsimp only [K_C]; omega, le_max_left _ _, fun x B hB1 hXL hEB => ?_⟩
  have hBpow : ∀ d₁ d₂, d₁ ≤ d₂ → B ^ d₁ ≤ B ^ d₂ := fun d₁ d₂ hd => Nat.pow_le_pow_right hB1 hd
  have h1Dtr : 1 ≤ B ^ D_tr := one_le_pow₀ hB1
  have h1Drh : 1 ≤ B ^ D_rh := one_le_pow₀ hB1
  have h1DC : 1 ≤ B ^ D_C := one_le_pow₀ hB1
  have hB_Dtr : B ≤ B ^ D_tr := by simpa only [pow_one] using hBpow 1 D_tr (le_max_left _ _)
  have hDtr_Drh : B ^ D_tr ≤ B ^ D_rh := hBpow D_tr D_rh (by omega)
  have hDrh_DC : B ^ D_rh ≤ B ^ D_C := hBpow D_rh D_C (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB_Drh : B ≤ B ^ D_rh := le_trans hB_Dtr hDtr_Drh
  have hB_DC : B ≤ B ^ D_C := le_trans hB_Drh hDrh_DC
  have hTr_t : ptmCoupledToRoundIn.spec.timeOf x ≤ Ctr * B ^ D_tr :=
    le_trans (hPtr x).1 (Nat.mul_le_mul_left Ctr (le_trans (Nat.pow_le_pow_left hXL dtr) (hBpow dtr D_tr (le_max_right _ _))))
  have hTr_s : ptmCoupledToRoundIn.spec.spaceOf x ≤ Ctr * B ^ D_tr :=
    le_trans (hPtr x).2 (Nat.mul_le_mul_left Ctr (le_trans (Nat.pow_le_pow_left hXL dtr) (hBpow dtr D_tr (le_max_right _ _))))
  set scaled : ℤ := x.1.1 * (x.2.1.1 : ℤ)
  set E : ℕ := x.2.1.2
  have hTr_o : (pairBitEnc intBitEnc natEnc (scaled, E)).length ≤ Ctr * B ^ D_tr :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmCoupledToRoundIn.spec x) hTr_s
  have hScalLen : (natEnc scaled.natAbs).length ≤ Ctr * B ^ D_tr := by
    have h := hTr_o; rw [pairBitEnc_length, intBitEnc_length] at h; dsimp only at h; omega
  have hRh_W : (natEnc scaled.natAbs).length + E + 1 ≤ (Ctr + 2) * B ^ D_tr := by
    have hring : (Ctr + 2) * B ^ D_tr = Ctr * B ^ D_tr + B ^ D_tr + B ^ D_tr := by ring
    omega
  have hRh_W2 : ((natEnc scaled.natAbs).length + E + 1) ^ 2 ≤ (Ctr + 2) ^ 2 * B ^ D_rh := by
    calc _ ≤ ((Ctr + 2) * B ^ D_tr) ^ 2 := Nat.pow_le_pow_left hRh_W 2
      _ = (Ctr + 2) ^ 2 * B ^ (2 * D_tr) := by rw [mul_pow, ← pow_mul, mul_comm D_tr 2]
      _ ≤ (Ctr + 2) ^ 2 * B ^ D_rh := Nat.mul_le_mul_left _ (hBpow _ _ (le_max_right _ _))
  have hRh_c := tmRoundHalfUp_cost (scaled, E)
  dsimp only at hRh_c
  have hRh_ts : tmRoundHalfUp.timeOf (scaled, E) ≤ K_rh * B ^ D_rh ∧
      tmRoundHalfUp.spaceOf (scaled, E) ≤ K_rh * B ^ D_rh := by
    have h1 : 11 * 10 ^ 7 * ((natEnc scaled.natAbs).length + E + 1) ^ 2 ≤
        11 * 10 ^ 7 * ((Ctr + 2) ^ 2 * B ^ D_rh) := Nat.mul_le_mul_left _ hRh_W2
    have h2 : 10000 * ((natEnc scaled.natAbs).length + E + 1) ≤
        11 * 10 ^ 7 * ((Ctr + 2) ^ 2 * B ^ D_rh) :=
      le_trans (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _)) h1
    have h1P : 1 ≤ (Ctr + 2) ^ 2 * B ^ D_rh := Nat.mul_pos (Nat.pow_pos (by omega)) h1Drh
    have hKrh : K_rh * B ^ D_rh = 24 * 10 ^ 7 * ((Ctr + 2) ^ 2 * B ^ D_rh) := by dsimp only [K_rh]; ring
    exact ⟨by omega, by omega⟩
  have hRv_o : (intBitEnc (roundHalfUp scaled E)).length ≤ K_rh * B ^ D_rh :=
    le_trans (tm2Spec_output_length_le_spaceOf tmRoundHalfUp (scaled, E)) hRh_ts.2
  let mRoundVal := TM2Spec.comp ptmCoupledToRoundIn.spec tmRoundHalfUp
  let mPairC0 := TM2Spec.pair (TM2Spec.id coupledStageABEnc) mRoundVal
  have hTrt' : ptmCoupledToRoundIn.spec.timeOf x ≤ Ctr * B ^ D_rh := le_trans hTr_t (Nat.mul_le_mul_left _ hDtr_Drh)
  have hTrs' : ptmCoupledToRoundIn.spec.spaceOf x ≤ Ctr * B ^ D_rh := le_trans hTr_s (Nat.mul_le_mul_left _ hDtr_Drh)
  have hTro' : (pairBitEnc intBitEnc natEnc (scaled, E)).length ≤ Ctr * B ^ D_rh := le_trans hTr_o (Nat.mul_le_mul_left _ hDtr_Drh)
  have hRv_t : mRoundVal.timeOf x ≤ 6 * (Ctr * B ^ D_rh) + 6 * (K_rh * B ^ D_rh) + 4 * B ^ D_rh + 18 := by
    dsimp only [mRoundVal]; rw [tm2Spec_comp_timeOf]; dsimp only [scaled, E] at hTro' hRh_ts hRv_o ⊢; omega
  have hRv_s : mRoundVal.spaceOf x ≤ 2 * (Ctr * B ^ D_rh) + 3 * (K_rh * B ^ D_rh) + 2 * B ^ D_rh + 1 := by
    have h := tm2Spec_comp_spaceOf_le ptmCoupledToRoundIn.spec tmRoundHalfUp x
    dsimp only [mRoundVal]; dsimp only [scaled, E] at hTro' hRh_ts hRv_o h ⊢; omega
  have hKc0_exp : K_c0 * B ^ D_rh = 20 * (Ctr * B ^ D_rh) + 20 * (K_rh * B ^ D_rh) + 400 * B ^ D_rh := by
    dsimp only [K_c0]; ring
  have hPairC0_ts : mPairC0.timeOf x ≤ K_c0 * B ^ D_rh ∧ mPairC0.spaceOf x ≤ K_c0 * B ^ D_rh := by
    have ht := tm2Spec_pair_timeOf (TM2Spec.id coupledStageABEnc) mRoundVal x
    have hs := tm2Spec_pair_spaceOf_le (TM2Spec.id coupledStageABEnc) mRoundVal x
    rw [tm2Spec_id_timeOf] at ht; rw [tm2Spec_id_spaceOf] at hs
    have hP0L : (pairBitEnc coupledStageABEnc intBitEnc (x, roundHalfUp scaled E)).length ≤ 2 * B ^ D_rh + K_rh * B ^ D_rh + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    dsimp only [mPairC0] at ⊢; dsimp only [scaled, E] at hRv_o hP0L ht hs ⊢
    exact ⟨by rw [ht]; omega, by omega⟩
  set cMid : CoupledStageAB × ℤ := (x, roundHalfUp scaled E)
  have hCmid_o : (pairBitEnc coupledStageABEnc intBitEnc cMid).length ≤ K_c0 * B ^ D_rh :=
    le_trans (tm2Spec_output_length_le_spaceOf mPairC0 x) hPairC0_ts.2
  have hPowPr : ((pairBitEnc coupledStageABEnc intBitEnc cMid).length + 1) ^ dpr ≤ (2 * K_c0 + 2) ^ dpr * B ^ D_C := by
    have hle : (pairBitEnc coupledStageABEnc intBitEnc cMid).length + 1 ≤ (2 * K_c0 + 2) * B ^ D_rh := by
      have : (2 * K_c0 + 2) * B ^ D_rh = 2 * (K_c0 * B ^ D_rh) + 2 * B ^ D_rh := by ring
      omega
    calc _ ≤ ((2 * K_c0 + 2) * B ^ D_rh) ^ dpr := Nat.pow_le_pow_left hle dpr
      _ = (2 * K_c0 + 2) ^ dpr * B ^ (D_rh * dpr) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 * K_c0 + 2) ^ dpr * B ^ D_C :=
          Nat.mul_le_mul_left _ (hBpow _ _ (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPr_ts : ptmCoupledPostRound.spec.timeOf cMid ≤ K_pr * B ^ D_C ∧
      ptmCoupledPostRound.spec.spaceOf cMid ≤ K_pr * B ^ D_C := by
    have h1 := le_trans (hPpr cMid).1 (Nat.mul_le_mul_left Cpr hPowPr)
    have h2 := le_trans (hPpr cMid).2 (Nat.mul_le_mul_left Cpr hPowPr)
    have h3 : Cpr * ((2 * K_c0 + 2) ^ dpr * B ^ D_C) ≤ K_pr * B ^ D_C := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [K_pr]; omega)
    exact ⟨le_trans h1 h3, le_trans h2 h3⟩
  have hRed_o : (rawRatEnc (coupledStageCFn x)).length ≤ K_pr * B ^ D_C :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmCoupledPostRound.spec cMid) hPr_ts.2
  have hOpt_o : (optRatEnc (coupledStageCFn x)).length ≤ K_pr * B ^ D_C :=
    le_trans (optRatEnc_length_le_rawRatEnc (coupledStageCFn x)) hRed_o
  have hEnc_c := tmEncodeRatEnc_cost (coupledStageCFn x)
  let mRed := TM2Spec.comp mPairC0 ptmCoupledPostRound.spec
  have hPairC0_t' : mPairC0.timeOf x ≤ K_c0 * B ^ D_C := le_trans hPairC0_ts.1 (Nat.mul_le_mul_left _ hDrh_DC)
  have hPairC0_s' : mPairC0.spaceOf x ≤ K_c0 * B ^ D_C := le_trans hPairC0_ts.2 (Nat.mul_le_mul_left _ hDrh_DC)
  have hCmid_o' : (pairBitEnc coupledStageABEnc intBitEnc cMid).length ≤ K_c0 * B ^ D_C := le_trans hCmid_o (Nat.mul_le_mul_left _ hDrh_DC)
  have hRed_t : mRed.timeOf x ≤ 6 * (K_c0 * B ^ D_C) + 6 * (K_pr * B ^ D_C) + 4 * B ^ D_C + 18 := by
    dsimp only [mRed]; rw [tm2Spec_comp_timeOf]; dsimp only [cMid, scaled, E, coupledStageCFn] at hCmid_o' hPr_ts hRed_o ⊢; omega
  have hRed_s : mRed.spaceOf x ≤ 2 * (K_c0 * B ^ D_C) + 3 * (K_pr * B ^ D_C) + 2 * B ^ D_C + 1 := by
    have h := tm2Spec_comp_spaceOf_le mPairC0 ptmCoupledPostRound.spec x
    dsimp only [mRed]; dsimp only [cMid, scaled, E, coupledStageCFn] at hCmid_o' hPr_ts hRed_o h ⊢; omega
  have hKC_exp : K_C * B ^ D_C = 40 * (K_c0 * B ^ D_C) + 40 * (K_pr * B ^ D_C) + 4000 * B ^ D_C := by
    dsimp only [K_C]; ring
  have htEnc := tm2Spec_comp_timeOf mRed tmEncodeRatEnc x
  have hsEnc := tm2Spec_comp_spaceOf_le mRed tmEncodeRatEnc x
  dsimp only [coupledStageCFn] at hRed_o hOpt_o hEnc_c
  dsimp only [_root_.id] at htEnc hsEnc
  constructor
  · change (TM2Spec.comp mRed tmEncodeRatEnc).timeOf x ≤ _
    rw [htEnc]; omega
  · change (TM2Spec.comp mRed tmEncodeRatEnc).spaceOf x ≤ _
    omega

attribute [irreducible] tmCoupledStageB tmCoupledStageC

/-! ## Section 2: End-to-End `CoupledEvalOracleTM2` (`coupledEvalOracle_exists`) -/

private lemma coupledEval_time_real {M D_all A_s A_t t1 t2 tOut : ℕ} {c1 c2 : ℝ}
    (hc1 : 0 < c1) (hM2 : 2 ≤ M)
    (h1All : 1 ≤ M ^ D_all) (hAt : 32 + A_s ≤ A_t)
    (hNat : tOut ≤ 16 * t1 + 16 * t2 + A_s * M ^ D_all)
    (ht1 : (t1 : ℝ) ≤ (2 : ℝ) ^ (c1 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
    (ht2 : (t2 : ℝ) ≤ (2 : ℝ) ^ (c2 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) :
    (tOut : ℝ) ≤ (A_t : ℝ) * (M : ℝ) ^ D_all *
      (2 : ℝ) ^ (max c1 c2 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
  set C := max c1 c2
  have hCpos : 0 < C := lt_of_lt_of_le hc1 (le_max_left _ _)
  have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp hCpos hM2
  have hSqPos : 0 < Real.sqrt (Real.log (M : ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < M by omega)))
  have h1E : (t1 : ℝ) ≤ (2 : ℝ) ^ (C * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    le_trans ht1 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (le_of_lt hSqPos)))
  have h2E : (t2 : ℝ) ≤ (2 : ℝ) ^ (C * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    le_trans ht2 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (le_of_lt hSqPos)))
  have h1r : (1 : ℝ) ≤ (M : ℝ) ^ D_all := by exact_mod_cast h1All
  have hSplitR : (tOut : ℝ) ≤ 16 * (t1 : ℝ) + 16 * (t2 : ℝ) + (A_s : ℝ) * (M : ℝ) ^ D_all := by
    exact_mod_cast hNat
  have hAt_ge : 32 + (A_s : ℝ) ≤ (A_t : ℝ) := by exact_mod_cast hAt
  have hExp_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (C * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by positivity
  have hfac_nn : (0 : ℝ) ≤ (M : ℝ) ^ D_all * (2 : ℝ) ^ (C * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by positivity
  have hAs_nn : (0 : ℝ) ≤ (A_s : ℝ) * (M : ℝ) ^ D_all := by positivity
  nlinarith only [hSplitR, h1E, h2E, h1r, hExpGe1, hExp_nn, hAt_ge, hfac_nn, hAs_nn]

/-- **Stage B2a Master Evaluator (`coupledEvalOracle_exists`)**:
under `BTNOracleTM2`, `UnconditionalLinnik5`, and `TrefethenWeidemanInterface`, for every fixed
`r ≥ 1`, constructs a genuine `FinTM2` with `Model.TM2IODiscipline` computing the exact reduced
rational `PiAffine_rat p.val.1 p.val.2` on every `p : CoupledEvalInput r` in bit time
`A_t * M ^ d_t * 2^(c_t * M / √(log M))` and working space `A_s * M ^ d_s`. -/
theorem coupledEvalOracle_exists (r : ℕ) (hr : 1 ≤ r)
    (hBTN : Model.BTNOracleTM2)
    (hL : Model.UnconditionalLinnik5)
    (hTW : Model.TrefethenWeidemanInterface) :
    Nonempty (CoupledEvalOracleTM2 r hr) := by
  obtain ⟨M₀, hM₀, hrM₀, M_tot_raw, C_tTot, C_sTot, d_sTot, hCtTot_pos, hTot⟩ :=
    coupledTotalAccMachine_exists r hr hBTN hL
  obtain ⟨M_emp, C_tEmp, C_sEmp, d_sEmp, hCtEmp_pos, _hIOEmp, hEmp⟩ :=
    coupledEmptyEvalMachine_exists hBTN hL hr
  obtain ⟨K_B, D_B, _hKB1, hDB4, hStageB⟩ := tmCoupledStageB_poly r M₀ hr
  obtain ⟨K_C, D_C, _hKC1, hDC4, hStageC⟩ := tmCoupledStageC_cost
  have hM16 : 16 ≤ M₀ := by omega
  let M_tot : TM2Spec (encodeCoupledEvalInput (r := r)) intBitEnc (coupledTotalAccInt M₀ hM16) := M_tot_raw
  let M_A := TM2Spec.pair M_tot M_emp
  let M_AB : TM2Spec (encodeCoupledEvalInput (r := r)) coupledStageABEnc (coupledStageABVal M₀ hM16) :=
    TM2Spec.pair M_A (tmCoupledStageB r M₀ hr)
  let M_enc : TM2Spec (encodeCoupledEvalInput (r := r)) optRatEnc (fun p => coupledStageCFn (coupledStageABVal M₀ hM16 p)) :=
    TM2Spec.comp M_AB tmCoupledStageC
  have hExact : ∀ p : CoupledEvalInput r,
      optRatEnc (coupledStageCFn (coupledStageABVal M₀ hM16 p)) = Model.ratEnc (PiAffine_rat p.val.1 p.val.2) := by
    intro p
    have hEq := coupled_round_eq_exact hL hTW hr hM₀ hrM₀ p
    have hRed := reduceRawRat_eq_rat_num_den
      (z := roundHalfUp (coupledTotalAccInt M₀ hM16 p * (((L_M p.val.1.M) ^ r : ℕ) : ℤ))
          (coupledShiftEMax r (coupledM' M₀ p.val.1)) +
        (smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2) : ℤ) +
        (((L_M p.val.1.M) ^ r : ℕ) : ℤ) * ((coupledEmptySet p.val.1 p.val.2).card : ℤ))
      (pow_pos (L_M_pos p.val.1.M) r)
    dsimp only [coupledStageCFn, coupledStageABVal]
    rw [hRed, hEq]
    rfl
  let M_raw : TM2Spec (encodeCoupledEvalInput (r := r)) ratEnc (fun p => PiAffine_rat p.val.1 p.val.2) :=
    { tm := M_enc.tm
      inputAlphabet := M_enc.inputAlphabet
      outputAlphabet := M_enc.outputAlphabet
      timeOf := M_enc.timeOf
      spaceOf := M_enc.spaceOf
      runs := fun p => by
        have hr0 := M_enc.runs p
        dsimp only [M_enc] at hr0
        rwa [hExact p] at hr0 }
  let M_io := tm2SpecToStrictIO_perInstance M_raw
  set C_tMax : ℝ := max C_tTot C_tEmp
  have hCtMax_pos : 0 < C_tMax := lt_of_lt_of_le hCtTot_pos (le_max_left _ _)
  set D1 := max D_B (max d_sTot d_sEmp)
  set E_c := 8000 * r + 2000
  set K_AB : ℕ := 40 * (C_sTot + C_sEmp + K_B + 100 * (r + 2))
  set K_bnd : ℕ := K_AB + E_c * (r * (M₀ + 2)) ^ 2 + 10
  set D_all := D1 * D_C
  set A_s : ℕ := 40 * (K_AB + K_C * K_bnd ^ D_C + 100 * (r + 2))
  set A_t : ℕ := 100 * A_s + 200
  have hBounds : ∀ p : CoupledEvalInput r,
      (M_io.timeOf p : ℝ) ≤ (A_t : ℝ) * (p.val.1.M : ℝ) ^ D_all *
        (2 : ℝ) ^ (C_tMax * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
      M_io.spaceOf p ≤ A_s * p.val.1.M ^ D_all := by
    intro p
    set M := p.val.1.M
    have hM3 : 3 ≤ M := p.val.1.hM_ge
    have hM2 : 2 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hM'16 : 16 ≤ coupledM' M₀ p.val.1 := by unfold coupledM'; omega
    have hM'_le : coupledM' M₀ p.val.1 ≤ (M₀ + 2) * M := by
      have h1 : coupledM' M₀ p.val.1 = M + 1 + M₀ := rfl
      nlinarith only [h1, hM3]
    have h1D1 : 1 ≤ M ^ D1 := one_le_pow₀ hM1
    have hMD1 : M ≤ M ^ D1 := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D1)
    have hD1_All : M ^ D1 ≤ M ^ D_all :=
      Nat.pow_le_pow_right hM1 (Nat.le_mul_of_pos_right D1 (by omega))
    have h1All : 1 ≤ M ^ D_all := one_le_pow₀ hM1
    have hInL : (encodeCoupledEvalInput p).length ≤ (16 * r + 20) * M ^ D1 := by
      have h1 := encodeCoupledEvalInput_length_le p
      have h2 : (encodeCoupledEvalInput p).length ≤ (16 * r + 20) * M := by nlinarith only [h1, hM3, hr]
      exact le_trans h2 (Nat.mul_le_mul_left _ hMD1)
    have hTot_p := hTot p
    have hEmp_p := hEmp p
    have hB_p := hStageB p
    have hTot_s : M_tot.spaceOf p ≤ C_sTot * M ^ D1 :=
      le_trans hTot_p.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
    have hEmp_s : M_emp.spaceOf p ≤ C_sEmp * M ^ D1 :=
      le_trans hEmp_p.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
    have hTot_o : (intBitEnc (coupledTotalAccInt M₀ hM16 p)).length ≤ C_sTot * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_tot p) hTot_s
    have hEmp_o : (natEnc (coupledEmptySet p.val.1 p.val.2).card).length ≤ C_sEmp * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_emp p) hEmp_s
    have hB_t : (tmCoupledStageB r M₀ hr).timeOf p ≤ K_B * M ^ D1 :=
      le_trans hB_p.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
    have hB_s : (tmCoupledStageB r M₀ hr).spaceOf p ≤ K_B * M ^ D1 :=
      le_trans hB_p.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
    have hB_o : (pairBitEnc nat2Enc natEnc (((L_M p.val.1.M) ^ r, coupledShiftEMax r (coupledM' M₀ p.val.1)),
        smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2))).length ≤ K_B * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf (tmCoupledStageB r M₀ hr) p) hB_s
    have hInL_r : (encodeCoupledEvalInput p).length ≤ 20 * ((r + 2) * M ^ D1) := by
      have : 16 * r + 20 ≤ 20 * (r + 2) := by omega
      exact le_trans hInL (by simpa only [mul_assoc] using Nat.mul_le_mul_right (M ^ D1) this)
    have h1r1 : M ^ D1 ≤ (r + 2) * M ^ D1 := Nat.le_mul_of_pos_left _ (by omega)
    have hMA_s : M_A.spaceOf p ≤ 4 * (C_sTot * M ^ D1) + 4 * (C_sEmp * M ^ D1) + 100 * ((r + 2) * M ^ D1) := by
      have h := tm2Spec_pair_spaceOf_le M_tot M_emp p; dsimp only [M_A]
      linarith only [h, hTot_s, hEmp_s, hTot_o, hEmp_o, hInL_r, h1D1, h1r1,
        Nat.zero_le (C_sTot * M ^ D1), Nat.zero_le (C_sEmp * M ^ D1)]
    have hMA_o : (pairBitEnc intBitEnc natEnc (coupledTotalAccInt M₀ hM16 p, (coupledEmptySet p.val.1 p.val.2).card)).length ≤
        2 * (C_sTot * M ^ D1) + C_sEmp * M ^ D1 + 2 := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hTot_o, hEmp_o]
    have hKAB_exp : K_AB * M ^ D1 = 40 * (C_sTot * M ^ D1) + 40 * (C_sEmp * M ^ D1) +
        40 * (K_B * M ^ D1) + 4000 * ((r + 2) * M ^ D1) := by dsimp only [K_AB]; ring
    have hMAB_s : M_AB.spaceOf p ≤ K_AB * M ^ D1 := by
      have h := tm2Spec_pair_spaceOf_le M_A (tmCoupledStageB r M₀ hr) p; dsimp only [M_AB]
      linarith only [h, hMA_s, hB_s, hMA_o, hB_o, hInL_r, h1D1, h1r1, hKAB_exp,
        Nat.zero_le (C_sTot * M ^ D1), Nat.zero_le (C_sEmp * M ^ D1), Nat.zero_le (K_B * M ^ D1)]
    have hMAB_o : (coupledStageABEnc (coupledStageABVal M₀ hM16 p)).length ≤ K_AB * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_AB p) hMAB_s
    have hE_le : (coupledStageABVal M₀ hM16 p).2.1.2 ≤ E_c * (r * (M₀ + 2)) ^ 2 * M ^ D1 := by
      dsimp only [coupledStageABVal]
      have h1 : coupledShiftEMax r (coupledM' M₀ p.val.1) ≤ E_c * (r * coupledM' M₀ p.val.1) ^ 2 :=
        coupledShiftEMax_le hr hM'16
      have h2 : (r * coupledM' M₀ p.val.1) ^ 2 ≤ (r * (M₀ + 2)) ^ 2 * M ^ D1 := by
        calc (r * coupledM' M₀ p.val.1) ^ 2
            ≤ (r * ((M₀ + 2) * M)) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left r hM'_le) 2
          _ = (r * (M₀ + 2)) ^ 2 * M ^ 2 := by rw [← mul_assoc, mul_pow]
          _ ≤ (r * (M₀ + 2)) ^ 2 * M ^ D1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
      have h3 := Nat.mul_le_mul_left E_c h2
      rw [← mul_assoc] at h3; exact le_trans h1 h3
    set B := K_bnd * M ^ D1
    have hB1 : 1 ≤ B := Nat.mul_pos (by dsimp only [K_bnd]; omega) h1D1
    have hKbnd_exp : B = K_AB * M ^ D1 + E_c * (r * (M₀ + 2)) ^ 2 * M ^ D1 + 10 * M ^ D1 := by
      dsimp only [B, K_bnd]; ring
    have hC_p := hStageC (coupledStageABVal M₀ hM16 p) B hB1
      (by linarith only [hMAB_o, h1D1, hKbnd_exp, Nat.zero_le (E_c * (r * (M₀ + 2)) ^ 2 * M ^ D1)])
      (by linarith only [hE_le, hKbnd_exp, Nat.zero_le (K_AB * M ^ D1), Nat.zero_le (10 * M ^ D1)])
    have hBpowC : B ^ D_C = K_bnd ^ D_C * M ^ D_all := by
      dsimp only [B, D_all]; rw [mul_pow, ← pow_mul]
    have hC_t : tmCoupledStageC.timeOf (coupledStageABVal M₀ hM16 p) ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
      rw [hBpowC] at hC_p; simpa only [mul_assoc] using hC_p.1
    have hC_s : tmCoupledStageC.spaceOf (coupledStageABVal M₀ hM16 p) ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
      rw [hBpowC] at hC_p; simpa only [mul_assoc] using hC_p.2
    have hOpt_o : (optRatEnc (coupledStageCFn (coupledStageABVal M₀ hM16 p))).length ≤ K_C * K_bnd ^ D_C * M ^ D_all :=
      le_trans (tm2Spec_output_length_le_spaceOf tmCoupledStageC (coupledStageABVal M₀ hM16 p)) hC_s
    have hRat_o : (ratEnc (PiAffine_rat p.val.1 p.val.2)).length ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
      rw [← hExact p]; exact hOpt_o
    have hMAB_s' : M_AB.spaceOf p ≤ K_AB * M ^ D_all := le_trans hMAB_s (Nat.mul_le_mul_left _ hD1_All)
    have hMAB_o' : (coupledStageABEnc (coupledStageABVal M₀ hM16 p)).length ≤ K_AB * M ^ D_all :=
      le_trans hMAB_o (Nat.mul_le_mul_left _ hD1_All)
    have hIn_All : (encodeCoupledEvalInput p).length ≤ 20 * ((r + 2) * M ^ D_all) :=
      le_trans hInL_r (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left (r + 2) hD1_All))
    have h1rAll : M ^ D_all ≤ (r + 2) * M ^ D_all := Nat.le_mul_of_pos_left _ (by omega)
    have hAs_exp : A_s * M ^ D_all = 40 * (K_AB * M ^ D_all) + 40 * (K_C * K_bnd ^ D_C * M ^ D_all) +
        4000 * ((r + 2) * M ^ D_all) := by dsimp only [A_s]; ring
    have hSp : M_io.spaceOf p ≤ A_s * M ^ D_all := by
      have hCompS := tm2Spec_comp_spaceOf_le M_AB tmCoupledStageC p
      have hIoS : M_io.spaceOf p = max (M_enc.spaceOf p)
          (max (encodeCoupledEvalInput p).length (ratEnc (PiAffine_rat p.val.1 p.val.2)).length) + 1 := rfl
      have hEncS : M_enc.spaceOf p + 1 ≤ A_s * M ^ D_all := by
        dsimp only [M_enc]
        linarith only [hCompS, hMAB_s', hC_s, hIn_All, hMAB_o', hOpt_o, h1All, h1rAll, hAs_exp,
          Nat.zero_le (K_AB * M ^ D_all), Nat.zero_le (K_C * K_bnd ^ D_C * M ^ D_all)]
      have hInS : (encodeCoupledEvalInput p).length + 1 ≤ A_s * M ^ D_all := by
        linarith only [hIn_All, h1All, h1rAll, hAs_exp, Nat.zero_le (K_AB * M ^ D_all), Nat.zero_le (K_C * K_bnd ^ D_C * M ^ D_all)]
      have hRatS : (ratEnc (PiAffine_rat p.val.1 p.val.2)).length + 1 ≤ A_s * M ^ D_all := by
        linarith only [hRat_o, h1All, h1rAll, hAs_exp, Nat.zero_le (K_AB * M ^ D_all)]
      rw [hIoS]
      rcases max_choice (M_enc.spaceOf p) (max (encodeCoupledEvalInput p).length (ratEnc (PiAffine_rat p.val.1 p.val.2)).length) with h | h
      · rw [h]; exact hEncS
      · rw [h]
        rcases max_choice (encodeCoupledEvalInput p).length (ratEnc (PiAffine_rat p.val.1 p.val.2)).length with h2 | h2
        · rw [h2]; exact hInS
        · rw [h2]; exact hRatS
    have hMAB_t : M_AB.timeOf p ≤ 4 * M_tot.timeOf p + 4 * M_emp.timeOf p + 4 * (K_AB * M ^ D_all) := by
      have ht1 := tm2Spec_pair_timeOf M_tot M_emp p
      have ht2 := tm2Spec_pair_timeOf M_A (tmCoupledStageB r M₀ hr) p
      have hKAB_All : K_AB * M ^ D_all = 40 * (C_sTot * M ^ D_all) + 40 * (C_sEmp * M ^ D_all) +
          40 * (K_B * M ^ D_all) + 4000 * ((r + 2) * M ^ D_all) := by dsimp only [K_AB]; ring
      have hBt' : (tmCoupledStageB r M₀ hr).timeOf p ≤ K_B * M ^ D_all := le_trans hB_t (Nat.mul_le_mul_left _ hD1_All)
      have hBo' : (pairBitEnc nat2Enc natEnc (((L_M p.val.1.M) ^ r, coupledShiftEMax r (coupledM' M₀ p.val.1)),
          smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2))).length ≤ K_B * M ^ D_all :=
        le_trans hB_o (Nat.mul_le_mul_left _ hD1_All)
      have hSo' : (intBitEnc (coupledTotalAccInt M₀ hM16 p)).length ≤ C_sTot * M ^ D_all :=
        le_trans hTot_o (Nat.mul_le_mul_left _ hD1_All)
      have hEo' : (natEnc (coupledEmptySet p.val.1 p.val.2).card).length ≤ C_sEmp * M ^ D_all :=
        le_trans hEmp_o (Nat.mul_le_mul_left _ hD1_All)
      have hMAo' : (pairBitEnc intBitEnc natEnc (coupledTotalAccInt M₀ hM16 p, (coupledEmptySet p.val.1 p.val.2).card)).length ≤
          2 * (C_sTot * M ^ D_all) + C_sEmp * M ^ D_all + 2 := by
        have h1 : C_sTot * M ^ D1 ≤ C_sTot * M ^ D_all := Nat.mul_le_mul_left _ hD1_All
        have h2 : C_sEmp * M ^ D1 ≤ C_sEmp * M ^ D_all := Nat.mul_le_mul_left _ hD1_All
        linarith only [hMA_o, h1, h2]
      dsimp only [M_AB, M_A] at ht2 ⊢; rw [ht2, ht1]
      linarith only [hIn_All, hSo', hEo', hMAo', hBt', hBo', h1All, h1rAll, hKAB_All,
        Nat.zero_le (C_sTot * M ^ D_all), Nat.zero_le (C_sEmp * M ^ D_all), Nat.zero_le (K_B * M ^ D_all)]
    have hTmNat : M_io.timeOf p ≤ 16 * M_tot.timeOf p + 16 * M_emp.timeOf p + A_s * M ^ D_all := by
      have hIoT : M_io.timeOf p = 2 * M_enc.timeOf p + 4 * (encodeCoupledEvalInput p).length +
          4 * (ratEnc (PiAffine_rat p.val.1 p.val.2)).length + 12 := rfl
      have hCompT := tm2Spec_comp_timeOf M_AB tmCoupledStageC p
      rw [hIoT]; dsimp only [M_enc]; rw [hCompT]
      linarith only [hMAB_t, hC_t, hIn_All, hMAB_o', hOpt_o, hRat_o, h1All, h1rAll, hAs_exp,
        Nat.zero_le (K_AB * M ^ D_all), Nat.zero_le (K_C * K_bnd ^ D_C * M ^ D_all)]
    have hAt_ge_nat : 32 + A_s ≤ A_t := by
      dsimp only [A_t]; generalize A_s = Y; clear * -; omega
    exact ⟨coupledEval_time_real hCtTot_pos hM2 h1All hAt_ge_nat hTmNat hTot_p.1 hEmp_p.1, hSp⟩
  exact ⟨{
    machine := M_io.machine
    io := M_io.io
    c_t := C_tMax
    hc_t := hCtMax_pos
    A_t := A_t
    d_t := D_all
    A_s := A_s
    d_s := D_all
    timeFn := M_io.timeOf
    spaceFn := M_io.spaceOf
    hTime := fun p => (hBounds p).1
    hSpace := fun p => (hBounds p).2
    runs := fun p => ⟨M_io.runs p⟩ }⟩

/-! ## Section 3: End-to-End Paper Theorem 3, Corollary 4, and Corollary 5 -/

/-- **Theorem 3 (`thm:affine`)**: under Oracle 2 (`BTNOracleTM2`), Xylouris's unconditional Linnik
bound (`UnconditionalLinnik5`), and Trefethen–Weideman quadrature (`TrefethenWeidemanInterface`),
for every fixed `r ≥ 1`, there exist genuine `FinTM2` machines with `Model.TM2IODiscipline`
computing BOTH `piAffine x` and `PiAffine_rat x (fun _ => 1)` in bit time `2^(O_r(M / √(log M)))`
and working space `poly(M)`. -/
theorem theorem3_affineCounting (r : ℕ) (hr : 1 ≤ r) : Model.Theorem3_AffineCounting r hr :=
  theorem3_of_coupledEval r hr fun hBTN hL hTW =>
    Classical.choice (coupledEvalOracle_exists r hr hBTN hL hTW)

/-- **Corollary 4 (`cor:pi-ap`)**: exact prime counting in arithmetic progressions `π(N; q, k)`
in bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem corollary4_piAP : Model.Corollary4_PiAP :=
  corollary4_of_theorem3 (theorem3_affineCounting 1 le_rfl)

/-- **Corollary 5 (`cor:twin`)**: exact counting and dyadic least-tuple search for prime `r`-tuples
`(a_i n + b_i)` in bit time `2^(O_{r, a, b}(M / √(log M)))` and working space `poly(M)`. -/
theorem corollary5_twinTuples (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ) : Model.Corollary5_TwinTuples r hr a ha b :=
  corollary5_of_theorem3 r hr a ha b (theorem3_affineCounting r hr)

end PrimeDirichletTM2.TM2.AffineCounting
