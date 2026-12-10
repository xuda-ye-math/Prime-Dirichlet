import PrimeDirichletTM2.SubexpLeastPrime.PiJSigmaEvalTM2
import PrimeDirichletTM2.SubexpLeastPrime.Alg3SearchMachine

/-!
# Stage B1: End-to-End `PiJEvalOracleTM2` & `Model.Theorem2_BTNLeastPrime` (`PiJEvalMachine`)

Assembles all Stage B1 components into the final unconditional-to-Oracle-2 `FinTM2` theorem:

1. **`tmPiJStageB` & `tmPiJStageB_poly`**: irreducible poly-time/space machine computing
   `((L_M (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q)`.
2. **`tmPiJStageC` & `tmPiJStageC_cost`**: irreducible post-processing machine combining
   `ptmPiJToRoundIn`, `tmRoundHalfUp`, `ptmPiJPostRound`, and `tmEncodeRatEnc` to output
   the canonical reduced `optRatEnc` (= `Model.ratEnc`) bitstring in `poly(B)` time/space
   whenever `(stageABEnc x).length + 1 ≤ B` and `E ≤ B`.
3. **`piJEvalOracle_exists`**: combines `sigmaAccMachine_exists`, `s1AllMachine_exists`,
   `tmPiJStageB`, and `tmPiJStageC`, wrapped with `tm2SpecToStrictIO_perInstance` for
   `Model.TM2IODiscipline`, yielding `Nonempty PiJEvalOracleTM2`.
4. **`theorem2_btnLeastPrime : Model.Theorem2_BTNLeastPrime`**: end-to-end proof of Paper Theorem 2
   (`thm:btn-ap`) by combining `piJEvalOracle_exists` and `theorem2_of_piJEval`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Irreducible Stage B (`L_M`, `E`, `small23`) & Stage C (Rounding + Canonical `ratEnc`) -/

/-- `PTM2` computing `piJ_shiftE (piJ_M' M₀ q) = 4 * M' * piJ_P0 M' + 865 * M'`. -/
private noncomputable def ptmPiJShiftE (M₀ : ℕ) :
    PTM2 piJInEnc natEnc (fun q => piJ_shiftE (piJ_M' M₀ q)) :=
  let mM := ptmPiJM' M₀
  let m4M := ((PTM2.const piJInEnc natEnc 4).pair mM).comp PTM2.natMul
  let m20M := ((PTM2.const piJInEnc natEnc 20).pair mM).comp PTM2.natMul
  let mP0 := (mM.pair (m4M.pair m20M)).comp ⟨tmMcP0 1 3 840, polyTM2_mcP0 1 3 840⟩
  let m865M := ((PTM2.const piJInEnc natEnc 865).pair mM).comp PTM2.natMul
  (((m4M.pair mP0).comp PTM2.natMul).pair m865M).comp PTM2.natAdd |>.weaken (fun _ => rfl)

private abbrev StageAB := (ℤ × ℕ) × ((ℕ × ℕ) × ℕ)

private abbrev stageABEnc : StageAB → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)

private noncomputable def stageABVal (M₀ : ℕ) (hM16 : 16 ≤ M₀) (q : PiJInput) : StageAB :=
  ((sigmaTotalAccInt M₀ hM16 q, s1ValOfPiJ q),
   ((L_M (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q))

private def stageCFn (x : StageAB) : RawRat :=
  reduceRawRat
    (roundHalfUp (x.1.1 * (x.2.1.1 : ℤ)) x.2.1.2 + (x.2.1.1 : ℤ) * ((x.2.2 + x.1.2 : ℕ) : ℤ))
    x.2.1.1

/-- Stage AB → `(acc * (L : ℤ), E)` input for `tmRoundHalfUp`. -/
private noncomputable def ptmPiJToRoundIn :
    PTM2 stageABEnc (pairBitEnc intBitEnc natEnc)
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
`reduceRawRat (rSig + (L : ℤ) * ((small23 + s1 : ℕ) : ℤ)) L`. -/
private noncomputable def ptmPiJPostRound :
    PTM2 (pairBitEnc stageABEnc intBitEnc) rawRatEnc
      (fun p => reduceRawRat (p.2 + (p.1.2.1.1 : ℤ) * ((p.1.2.2 + p.1.1.2 : ℕ) : ℤ)) p.1.2.1.1) :=
  let mAB := PTM2.fst stageABEnc intBitEnc
  let mRSig := PTM2.snd stageABEnc intBitEnc
  let mA := mAB.comp (PTM2.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc))
  let mB := mAB.comp (PTM2.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc))
  let mS1 := mA.comp (PTM2.snd intBitEnc natEnc)
  let mL := (mB.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.fst natEnc natEnc)
  let mSm := mB.comp (PTM2.snd nat2Enc natEnc)
  let mSumNat := (mSm.pair mS1).comp PTM2.natAdd
  let mAddTerm := ((mL.comp PTM2.natToInt).pair (mSumNat.comp PTM2.natToInt)).comp PTM2.intMul
  let mZTot := (mRSig.pair mAddTerm).comp PTM2.intAdd
  (mZTot.pair mL).comp ptmReduceRawRat

attribute [irreducible] ptmPiJShiftE ptmPiJToRoundIn ptmPiJPostRound

private lemma piJ_shiftE_le {M' : ℕ} (hM' : 1024 ≤ M') :
    piJ_shiftE M' ≤ 10000 * M' ^ 2 := by
  have hP0 := (mcPRec_le (r := 1) (C₁ := 3) (C₂ := 840) (C₃ := 20)
    (M := M') (K := 4 * M') (P₁ := 20 * M') (s := M')
    le_rfl (by omega) (by omega) (by omega) (by omega)).1
  unfold piJ_shiftE piJ_P0
  have hsq : M' ≤ M' ^ 2 := by nlinarith
  have hmul : 4 * M' * mcP0 1 3 840 M' (4 * M') (20 * M') ≤ 4 * M' * (1729 * M') :=
    Nat.mul_le_mul_left (4 * M') (by omega)
  have hring : 4 * M' * (1729 * M') = 6916 * M' ^ 2 := by ring
  omega

/-- Stage B machine computing `((L_M (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q)`. -/
private noncomputable def tmPiJStageB (M₀ : ℕ) :
    TM2Spec piJInEnc (pairBitEnc nat2Enc natEnc)
      (fun q => ((L_M (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q)) :=
  let mL := TM2Spec.comp (ptmPiJM' M₀).spec tmLcmRange
  TM2Spec.pair (TM2Spec.pair mL (ptmPiJShiftE M₀).spec) ptmSmall23Count.spec

private lemma tmPiJStageB_poly (M₀ : ℕ) (hM₀ : 1024 ≤ M₀) :
    ∃ K_B D_B : ℕ, 1 ≤ K_B ∧ 4 ≤ D_B ∧ ∀ q : PiJInput,
      (tmPiJStageB M₀).timeOf q ≤ K_B * q.M_T ^ D_B ∧
      (tmPiJStageB M₀).spaceOf q ≤ K_B * q.M_T ^ D_B := by
  rcases (ptmPiJM' M₀).poly with ⟨Cm', dm', hPm'⟩
  rcases (ptmPiJShiftE M₀).poly with ⟨Ce, de, hPe⟩
  rcases ptmSmall23Count.poly with ⟨Csm, dsm, hPsm⟩
  set D_B := max 4 (max dm' (max de dsm))
  set K_L : ℕ := 20 * 10 ^ 18 * (M₀ + 4) ^ 4 + 20 * Cm' * 21 ^ D_B + 2000
  set K_B : ℕ := 40 * (K_L + Ce * 21 ^ D_B + Csm * 21 ^ D_B + 200)
  refine ⟨K_B, D_B, by dsimp only [K_B]; omega, le_max_left _ _, fun q => ?_⟩
  set M := q.M_T
  have hM2 : 2 ≤ M := by unfold M PiJInput.M_T; omega
  have hM1 : 1 ≤ M := by omega
  have h1DB : 1 ≤ M ^ D_B := one_le_pow₀ hM1
  have hMDB : M ≤ M ^ D_B := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D_B)
  have hM4DB : M ^ 4 ≤ M ^ D_B := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hInL : (piJInEnc q).length ≤ 20 * M := piJInEnc_length_le q
  have hIn1 : (piJInEnc q).length + 1 ≤ 21 * M := by omega
  have hPowIn : ∀ d ≤ D_B, ((piJInEnc q).length + 1) ^ d ≤ 21 ^ D_B * M ^ D_B := fun d hd => by
    calc _ ≤ (21 * M) ^ d := Nat.pow_le_pow_left hIn1 d
      _ = 21 ^ d * M ^ d := mul_pow 21 M d
      _ ≤ 21 ^ D_B * M ^ D_B := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (Nat.pow_le_pow_right hM1 hd)
  have hPm'_t : (ptmPiJM' M₀).spec.timeOf q ≤ Cm' * 21 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPm' q).1 (Nat.mul_le_mul_left Cm' (hPowIn dm' (by omega)))
  have hPm'_s : (ptmPiJM' M₀).spec.spaceOf q ≤ Cm' * 21 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPm' q).2 (Nat.mul_le_mul_left Cm' (hPowIn dm' (by omega)))
  have hPm'_o : (natEnc (piJ_M' M₀ q)).length ≤ Cm' * 21 ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmPiJM' M₀).spec q) hPm'_s
  have hM'1_le : piJ_M' M₀ q + 1 ≤ (M₀ + 4) * M := by
    have h1 : piJ_M' M₀ q ≤ 2 * M + (M₀ + 1) := by unfold M piJ_M' PiJInput.M_T; omega
    nlinarith only [h1, hM2]
  have hLcm_c := tmLcmRange_cost (piJ_M' M₀ q)
  have hM4_le : (M₀ + 4) * M ≤ (M₀ + 4) ^ 4 * M ^ D_B :=
    Nat.mul_le_mul (by simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ M₀ + 4 by omega) (by decide : 1 ≤ 4)) hMDB
  have h14 : 1 ≤ (M₀ + 4) ^ 4 * M ^ D_B := Nat.mul_pos (Nat.pow_pos (by omega)) h1DB
  have hLcm_t : tmLcmRange.timeOf (piJ_M' M₀ q) ≤ 4 * 10 ^ 18 * ((M₀ + 4) ^ 4 * M ^ D_B) := by
    have hp4 : (piJ_M' M₀ q + 1) ^ 4 ≤ (M₀ + 4) ^ 4 * M ^ D_B := by
      calc _ ≤ ((M₀ + 4) * M) ^ 4 := Nat.pow_le_pow_left hM'1_le 4
        _ = (M₀ + 4) ^ 4 * M ^ 4 := mul_pow _ _ 4
        _ ≤ (M₀ + 4) ^ 4 * M ^ D_B := Nat.mul_le_mul_left _ hM4DB
    have h1 := Nat.mul_le_mul_left (2 * 10 ^ 18) hp4
    omega
  have hLcm_s : tmLcmRange.spaceOf (piJ_M' M₀ q) ≤ 12 * 10 ^ 7 * ((M₀ + 4) ^ 4 * M ^ D_B) := by
    have h1 := Nat.mul_le_mul_left (6 * 10 ^ 7) (le_trans hM'1_le hM4_le)
    omega
  have hL_o : (natEnc (lcmRange (piJ_M' M₀ q))).length ≤ 4 * ((M₀ + 4) ^ 4 * M ^ D_B) := by
    have h1 := natEnc_lcmRange_length_le (piJ_M' M₀ q)
    omega
  let mL := TM2Spec.comp (ptmPiJM' M₀).spec tmLcmRange
  have hKL_exp : K_L * M ^ D_B = 20 * 10 ^ 18 * ((M₀ + 4) ^ 4 * M ^ D_B) +
      20 * (Cm' * 21 ^ D_B * M ^ D_B) + 2000 * M ^ D_B := by dsimp only [K_L]; ring
  have hML_ts : mL.timeOf q ≤ K_L * M ^ D_B ∧ mL.spaceOf q ≤ K_L * M ^ D_B := by
    have ht := tm2Spec_comp_timeOf (ptmPiJM' M₀).spec tmLcmRange q
    have hs := tm2Spec_comp_spaceOf_le (ptmPiJM' M₀).spec tmLcmRange q
    have hInDB : (piJInEnc q).length ≤ 20 * M ^ D_B := le_trans hInL (Nat.mul_le_mul_left 20 hMDB)
    dsimp only [mL]; constructor
    · rw [ht]; omega
    · omega
  have hPe_t : (ptmPiJShiftE M₀).spec.timeOf q ≤ Ce * 21 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPe q).1 (Nat.mul_le_mul_left Ce (hPowIn de (by omega)))
  have hPe_s : (ptmPiJShiftE M₀).spec.spaceOf q ≤ Ce * 21 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPe q).2 (Nat.mul_le_mul_left Ce (hPowIn de (by omega)))
  have hPe_o : (natEnc (piJ_shiftE (piJ_M' M₀ q))).length ≤ Ce * 21 ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmPiJShiftE M₀).spec q) hPe_s
  have hPsm_t : ptmSmall23Count.spec.timeOf q ≤ Csm * 21 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPsm q).1 (Nat.mul_le_mul_left Csm (hPowIn dsm (by omega)))
  have hPsm_s : ptmSmall23Count.spec.spaceOf q ≤ Csm * 21 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPsm q).2 (Nat.mul_le_mul_left Csm (hPowIn dsm (by omega)))
  have hPsm_o : (natEnc (small23Count q)).length ≤ Csm * 21 ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmSmall23Count.spec q) hPsm_s
  have hLo' : (natEnc (lcmRange (piJ_M' M₀ q))).length ≤ K_L * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf mL q) hML_ts.2
  have hPair1L : (pairBitEnc natEnc natEnc (lcmRange (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q))).length ≤
      2 * (K_L * M ^ D_B) + Ce * 21 ^ D_B * M ^ D_B + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPair2L : (pairBitEnc (pairBitEnc natEnc natEnc) natEnc
      ((lcmRange (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q)).length ≤
      4 * (K_L * M ^ D_B) + 2 * (Ce * 21 ^ D_B * M ^ D_B) + Csm * 21 ^ D_B * M ^ D_B + 6 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInDB : (piJInEnc q).length ≤ 20 * M ^ D_B := le_trans hInL (Nat.mul_le_mul_left 20 hMDB)
  have hKB_exp : K_B * M ^ D_B = 40 * (K_L * M ^ D_B) + 40 * (Ce * 21 ^ D_B * M ^ D_B) +
      40 * (Csm * 21 ^ D_B * M ^ D_B) + 8000 * M ^ D_B := by dsimp only [K_B]; ring
  have ht1 := tm2Spec_pair_timeOf mL (ptmPiJShiftE M₀).spec q
  have hs1 := tm2Spec_pair_spaceOf_le mL (ptmPiJShiftE M₀).spec q
  have ht2 := tm2Spec_pair_timeOf (TM2Spec.pair mL (ptmPiJShiftE M₀).spec) ptmSmall23Count.spec q
  have hs2 := tm2Spec_pair_spaceOf_le (TM2Spec.pair mL (ptmPiJShiftE M₀).spec) ptmSmall23Count.spec q
  have hPair1_t : (TM2Spec.pair mL (ptmPiJShiftE M₀).spec).timeOf q ≤
      12 * (K_L * M ^ D_B) + 8 * (Ce * 21 ^ D_B * M ^ D_B) + 200 * M ^ D_B + 40 := by
    rw [ht1]; omega
  have hPair1_s : (TM2Spec.pair mL (ptmPiJShiftE M₀).spec).spaceOf q ≤
      6 * (K_L * M ^ D_B) + 4 * (Ce * 21 ^ D_B * M ^ D_B) + 120 * M ^ D_B + 20 := by
    omega
  unfold tmPiJStageB; dsimp only
  change (TM2Spec.pair (TM2Spec.pair mL (ptmPiJShiftE M₀).spec) ptmSmall23Count.spec).timeOf q ≤ _ ∧
    (TM2Spec.pair (TM2Spec.pair mL (ptmPiJShiftE M₀).spec) ptmSmall23Count.spec).spaceOf q ≤ _
  constructor
  · rw [ht2]; omega
  · omega

/-- Stage C machine: given `x : StageAB`, rounds `(acc * L, E)` via `tmRoundHalfUp`, adds
`L * (small23 + s1)`, GCD-reduces via `ptmPiJPostRound`, and encodes to canonical `optRatEnc`. -/
private noncomputable def tmPiJStageC : TM2Spec stageABEnc optRatEnc stageCFn :=
  let mRoundVal := TM2Spec.comp ptmPiJToRoundIn.spec tmRoundHalfUp
  let mRed := TM2Spec.comp (TM2Spec.pair (TM2Spec.id stageABEnc) mRoundVal) ptmPiJPostRound.spec
  let mEnc := TM2Spec.comp mRed tmEncodeRatEnc
  mEnc.weaken (fun _ => rfl) mEnc.timeOf mEnc.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiJStageC_cost :
    ∃ K_C D_C : ℕ, 1 ≤ K_C ∧ 4 ≤ D_C ∧
      ∀ (x : StageAB) (B : ℕ), 1 ≤ B →
        (stageABEnc x).length + 1 ≤ B → x.2.1.2 ≤ B →
        tmPiJStageC.timeOf x ≤ K_C * B ^ D_C ∧ tmPiJStageC.spaceOf x ≤ K_C * B ^ D_C := by
  rcases ptmPiJToRoundIn.poly with ⟨Ctr, dtr, hPtr⟩
  rcases ptmPiJPostRound.poly with ⟨Cpr, dpr, hPpr⟩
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
  have hTr_t : ptmPiJToRoundIn.spec.timeOf x ≤ Ctr * B ^ D_tr :=
    le_trans (hPtr x).1 (Nat.mul_le_mul_left Ctr (le_trans (Nat.pow_le_pow_left hXL dtr) (hBpow dtr D_tr (le_max_right _ _))))
  have hTr_s : ptmPiJToRoundIn.spec.spaceOf x ≤ Ctr * B ^ D_tr :=
    le_trans (hPtr x).2 (Nat.mul_le_mul_left Ctr (le_trans (Nat.pow_le_pow_left hXL dtr) (hBpow dtr D_tr (le_max_right _ _))))
  set scaled : ℤ := x.1.1 * (x.2.1.1 : ℤ)
  set E : ℕ := x.2.1.2
  have hTr_o : (pairBitEnc intBitEnc natEnc (scaled, E)).length ≤ Ctr * B ^ D_tr :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmPiJToRoundIn.spec x) hTr_s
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
  let mRoundVal := TM2Spec.comp ptmPiJToRoundIn.spec tmRoundHalfUp
  let mPairC0 := TM2Spec.pair (TM2Spec.id stageABEnc) mRoundVal
  have hTrt' : ptmPiJToRoundIn.spec.timeOf x ≤ Ctr * B ^ D_rh := le_trans hTr_t (Nat.mul_le_mul_left _ hDtr_Drh)
  have hTrs' : ptmPiJToRoundIn.spec.spaceOf x ≤ Ctr * B ^ D_rh := le_trans hTr_s (Nat.mul_le_mul_left _ hDtr_Drh)
  have hTro' : (pairBitEnc intBitEnc natEnc (scaled, E)).length ≤ Ctr * B ^ D_rh := le_trans hTr_o (Nat.mul_le_mul_left _ hDtr_Drh)
  have hRv_t : mRoundVal.timeOf x ≤ 6 * (Ctr * B ^ D_rh) + 6 * (K_rh * B ^ D_rh) + 4 * B ^ D_rh + 18 := by
    dsimp only [mRoundVal]; rw [tm2Spec_comp_timeOf]; dsimp only [scaled, E] at hTro' hRh_ts hRv_o ⊢; omega
  have hRv_s : mRoundVal.spaceOf x ≤ 2 * (Ctr * B ^ D_rh) + 3 * (K_rh * B ^ D_rh) + 2 * B ^ D_rh + 1 := by
    have h := tm2Spec_comp_spaceOf_le ptmPiJToRoundIn.spec tmRoundHalfUp x
    dsimp only [mRoundVal]; dsimp only [scaled, E] at hTro' hRh_ts hRv_o h ⊢; omega
  have hKc0_exp : K_c0 * B ^ D_rh = 20 * (Ctr * B ^ D_rh) + 20 * (K_rh * B ^ D_rh) + 400 * B ^ D_rh := by
    dsimp only [K_c0]; ring
  have hPairC0_ts : mPairC0.timeOf x ≤ K_c0 * B ^ D_rh ∧ mPairC0.spaceOf x ≤ K_c0 * B ^ D_rh := by
    have ht := tm2Spec_pair_timeOf (TM2Spec.id stageABEnc) mRoundVal x
    have hs := tm2Spec_pair_spaceOf_le (TM2Spec.id stageABEnc) mRoundVal x
    rw [tm2Spec_id_timeOf] at ht; rw [tm2Spec_id_spaceOf] at hs
    have hP0L : (pairBitEnc stageABEnc intBitEnc (x, roundHalfUp scaled E)).length ≤ 2 * B ^ D_rh + K_rh * B ^ D_rh + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    dsimp only [mPairC0] at ⊢; dsimp only [scaled, E] at hRv_o hP0L ht hs ⊢
    exact ⟨by rw [ht]; omega, by omega⟩
  set cMid : StageAB × ℤ := (x, roundHalfUp scaled E)
  have hCmid_o : (pairBitEnc stageABEnc intBitEnc cMid).length ≤ K_c0 * B ^ D_rh :=
    le_trans (tm2Spec_output_length_le_spaceOf mPairC0 x) hPairC0_ts.2
  have hPowPr : ((pairBitEnc stageABEnc intBitEnc cMid).length + 1) ^ dpr ≤ (2 * K_c0 + 2) ^ dpr * B ^ D_C := by
    have hle : (pairBitEnc stageABEnc intBitEnc cMid).length + 1 ≤ (2 * K_c0 + 2) * B ^ D_rh := by
      have : (2 * K_c0 + 2) * B ^ D_rh = 2 * (K_c0 * B ^ D_rh) + 2 * B ^ D_rh := by ring
      omega
    calc _ ≤ ((2 * K_c0 + 2) * B ^ D_rh) ^ dpr := Nat.pow_le_pow_left hle dpr
      _ = (2 * K_c0 + 2) ^ dpr * B ^ (D_rh * dpr) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 * K_c0 + 2) ^ dpr * B ^ D_C :=
          Nat.mul_le_mul_left _ (hBpow _ _ (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPr_ts : ptmPiJPostRound.spec.timeOf cMid ≤ K_pr * B ^ D_C ∧
      ptmPiJPostRound.spec.spaceOf cMid ≤ K_pr * B ^ D_C := by
    have h1 := le_trans (hPpr cMid).1 (Nat.mul_le_mul_left Cpr hPowPr)
    have h2 := le_trans (hPpr cMid).2 (Nat.mul_le_mul_left Cpr hPowPr)
    have h3 : Cpr * ((2 * K_c0 + 2) ^ dpr * B ^ D_C) ≤ K_pr * B ^ D_C := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [K_pr]; omega)
    exact ⟨le_trans h1 h3, le_trans h2 h3⟩
  have hRed_o : (rawRatEnc (stageCFn x)).length ≤ K_pr * B ^ D_C :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmPiJPostRound.spec cMid) hPr_ts.2
  have hOpt_o : (optRatEnc (stageCFn x)).length ≤ K_pr * B ^ D_C :=
    le_trans (optRatEnc_length_le_rawRatEnc (stageCFn x)) hRed_o
  have hEnc_c := tmEncodeRatEnc_cost (stageCFn x)
  let mRed := TM2Spec.comp mPairC0 ptmPiJPostRound.spec
  have hPairC0_t' : mPairC0.timeOf x ≤ K_c0 * B ^ D_C := le_trans hPairC0_ts.1 (Nat.mul_le_mul_left _ hDrh_DC)
  have hPairC0_s' : mPairC0.spaceOf x ≤ K_c0 * B ^ D_C := le_trans hPairC0_ts.2 (Nat.mul_le_mul_left _ hDrh_DC)
  have hCmid_o' : (pairBitEnc stageABEnc intBitEnc cMid).length ≤ K_c0 * B ^ D_C := le_trans hCmid_o (Nat.mul_le_mul_left _ hDrh_DC)
  have hRed_t : mRed.timeOf x ≤ 6 * (K_c0 * B ^ D_C) + 6 * (K_pr * B ^ D_C) + 4 * B ^ D_C + 18 := by
    dsimp only [mRed]; rw [tm2Spec_comp_timeOf]; dsimp only [cMid, scaled, E, stageCFn] at hCmid_o' hPr_ts hRed_o ⊢; omega
  have hRed_s : mRed.spaceOf x ≤ 2 * (K_c0 * B ^ D_C) + 3 * (K_pr * B ^ D_C) + 2 * B ^ D_C + 1 := by
    have h := tm2Spec_comp_spaceOf_le mPairC0 ptmPiJPostRound.spec x
    dsimp only [mRed]; dsimp only [cMid, scaled, E, stageCFn] at hCmid_o' hPr_ts hRed_o h ⊢; omega
  have hKC_exp : K_C * B ^ D_C = 40 * (K_c0 * B ^ D_C) + 40 * (K_pr * B ^ D_C) + 4000 * B ^ D_C := by
    dsimp only [K_C]; ring
  have htEnc := tm2Spec_comp_timeOf mRed tmEncodeRatEnc x
  have hsEnc := tm2Spec_comp_spaceOf_le mRed tmEncodeRatEnc x
  dsimp only [stageCFn] at hRed_o hOpt_o hEnc_c
  dsimp only [_root_.id] at htEnc hsEnc
  constructor
  · change (TM2Spec.comp mRed tmEncodeRatEnc).timeOf x ≤ _
    rw [htEnc]; omega
  · change (TM2Spec.comp mRed tmEncodeRatEnc).spaceOf x ≤ _
    omega

attribute [irreducible] tmPiJStageB tmPiJStageC

/-! ## Section 2: End-to-End `PiJEvalOracleTM2` (`piJEvalOracle_exists`) -/

/-- **Stage B1 Master Evaluator (`piJEvalOracle_exists`)**:
under `BTNOracleTM2`, `UnconditionalLinnik5`, and `TrefethenWeidemanInterface`, constructs a
genuine `FinTM2` with `Model.TM2IODiscipline` computing the exact reduced rational
`Pi_j_rat q.j q.T q.N q.k` on every `q : PiJInput` in bit time `2^(O(M_T / √(log M_T)))` and
working space `poly(M_T)`. -/
theorem piJEvalOracle_exists
    (hBTN : Model.BTNOracleTM2)
    (hL : Model.UnconditionalLinnik5)
    (hTW : Model.TrefethenWeidemanInterface) :
    Nonempty PiJEvalOracleTM2 := by
  obtain ⟨M₀, hM₀, M_sig, C_tSig, C_sSig, d_sSig, hCtSig_pos, hSig⟩ :=
    sigmaAccMachine_exists hBTN hL
  obtain ⟨M_s1, C_tS1, C_sS1, d_sS1, hCtS1_pos, hS1⟩ :=
    s1AllMachine_exists hBTN hL
  obtain ⟨K_B, D_B, _hKB1, hDB4, hStageB⟩ := tmPiJStageB_poly M₀ hM₀
  obtain ⟨K_C, D_C, _hKC1, hDC4, hStageC⟩ := tmPiJStageC_cost
  have hM16 : 16 ≤ M₀ := by omega
  let M_A := TM2Spec.pair M_sig M_s1
  let M_AB : TM2Spec piJInEnc stageABEnc (stageABVal M₀ hM16) :=
    TM2Spec.pair M_A (tmPiJStageB M₀)
  let M_enc : TM2Spec piJInEnc optRatEnc (fun q => stageCFn (stageABVal M₀ hM16 q)) :=
    TM2Spec.comp M_AB tmPiJStageC
  have hExact : ∀ q : PiJInput,
      optRatEnc (stageCFn (stageABVal M₀ hM16 q)) = Model.ratEnc (Pi_j_rat_of_input q) := by
    intro q
    have hEq := piJ_round_eq_exact hL hTW hM₀ q
    have hRed := reduceRawRat_eq_rat_num_den
      (z := roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L_M (piJ_M' M₀ q) : ℤ)) (piJ_shiftE (piJ_M' M₀ q)) +
        (L_M (piJ_M' M₀ q) : ℤ) * ((small23Count q + s1ValOfPiJ q : ℕ) : ℤ))
      (L_M_pos (piJ_M' M₀ q))
    dsimp only [stageCFn, stageABVal]
    rw [hRed, hEq]
    rfl
  let M_raw : TM2Spec piJInEnc ratEnc Pi_j_rat_of_input :=
    { tm := M_enc.tm
      inputAlphabet := M_enc.inputAlphabet
      outputAlphabet := M_enc.outputAlphabet
      timeOf := M_enc.timeOf
      spaceOf := M_enc.spaceOf
      runs := fun q => by
        have hr := M_enc.runs q
        dsimp only [M_enc] at hr
        rwa [hExact q] at hr }
  let M_io := tm2SpecToStrictIO_perInstance M_raw
  let M_Pi : TM2Spec piJInEnc ratEnc Pi_j_rat_of_input :=
    TM2Spec.of_perInstanceOutputs M_io.machine M_io.io M_io.timeOf M_io.spaceOf (fun q => ⟨M_io.runs q⟩)
  set C_tMax : ℝ := max C_tSig C_tS1
  have hCtMax_pos : 0 < C_tMax := lt_of_lt_of_le hCtSig_pos (le_max_left _ _)
  set D1 := max D_B (max d_sSig d_sS1)
  set K_AB : ℕ := 40 * (C_sSig + C_sS1 + K_B + 100)
  set K_bnd : ℕ := K_AB + 10000 * (M₀ + 4) ^ 2 + 10
  set D_all := D1 * D_C
  set A_s : ℕ := 40 * (K_AB + K_C * K_bnd ^ D_C + 100)
  set A_t : ℕ := 100 * A_s + 200
  refine ⟨{
    M_Pi := M_Pi
    io := M_io.io
    c_t := C_tMax
    hc_pos := hCtMax_pos
    A_t := A_t
    d_t := D_all
    A_s := A_s
    d_s := D_all
    hAt := by dsimp only [A_t]; omega
    hAs := by dsimp only [A_s]; omega
    bound := fun q => ?_ }⟩
  set M := q.M_T
  have hM2 : 2 ≤ M := by unfold M PiJInput.M_T; omega
  have hM1 : 1 ≤ M := by omega
  have hM'_ge : 1024 ≤ piJ_M' M₀ q := by unfold piJ_M'; omega
  have hM'_le : piJ_M' M₀ q ≤ (M₀ + 4) * M := by
    have h1 : piJ_M' M₀ q ≤ 2 * M + (M₀ + 1) := by unfold M piJ_M' PiJInput.M_T; omega
    nlinarith only [h1, hM2]
  have h1D1 : 1 ≤ M ^ D1 := one_le_pow₀ hM1
  have hMD1 : M ≤ M ^ D1 := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D1)
  have hD1_All : M ^ D1 ≤ M ^ D_all :=
    Nat.pow_le_pow_right hM1 (Nat.le_mul_of_pos_right D1 (by omega))
  have h1All : 1 ≤ M ^ D_all := one_le_pow₀ hM1
  have hInL : (piJInEnc q).length ≤ 20 * M ^ D1 :=
    le_trans (piJInEnc_length_le q) (Nat.mul_le_mul_left 20 hMD1)
  have hSig_q := hSig q
  have hS1_q := hS1 q
  have hB_q := hStageB q
  have hSig_s : M_sig.spaceOf q ≤ C_sSig * M ^ D1 :=
    le_trans hSig_q.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
  have hS1_s : M_s1.spaceOf q ≤ C_sS1 * M ^ D1 :=
    le_trans hS1_q.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
  have hSig_o : (intBitEnc (sigmaTotalAccInt M₀ hM16 q)).length ≤ C_sSig * M ^ D1 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_sig q) hSig_s
  have hS1_o : (natEnc (s1ValOfPiJ q)).length ≤ C_sS1 * M ^ D1 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_s1 q) hS1_s
  have hB_t : (tmPiJStageB M₀).timeOf q ≤ K_B * M ^ D1 :=
    le_trans hB_q.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hB_s : (tmPiJStageB M₀).spaceOf q ≤ K_B * M ^ D1 :=
    le_trans hB_q.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
  have hB_o : (pairBitEnc nat2Enc natEnc ((L_M (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q)).length ≤ K_B * M ^ D1 :=
    le_trans (tm2Spec_output_length_le_spaceOf (tmPiJStageB M₀) q) hB_s
  have hMA_s : M_A.spaceOf q ≤ 4 * (C_sSig * M ^ D1) + 4 * (C_sS1 * M ^ D1) + 100 * M ^ D1 := by
    have h := tm2Spec_pair_spaceOf_le M_sig M_s1 q; dsimp only [M_A]; omega
  have hMA_o : (pairBitEnc intBitEnc natEnc (sigmaTotalAccInt M₀ hM16 q, s1ValOfPiJ q)).length ≤
      2 * (C_sSig * M ^ D1) + C_sS1 * M ^ D1 + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hKAB_exp : K_AB * M ^ D1 = 40 * (C_sSig * M ^ D1) + 40 * (C_sS1 * M ^ D1) +
      40 * (K_B * M ^ D1) + 4000 * M ^ D1 := by dsimp only [K_AB]; ring
  have hMAB_s : M_AB.spaceOf q ≤ K_AB * M ^ D1 := by
    have h := tm2Spec_pair_spaceOf_le M_A (tmPiJStageB M₀) q; dsimp only [M_AB]; omega
  have hMAB_o : (stageABEnc (stageABVal M₀ hM16 q)).length ≤ K_AB * M ^ D1 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_AB q) hMAB_s
  have hE_le : (stageABVal M₀ hM16 q).2.1.2 ≤ 10000 * (M₀ + 4) ^ 2 * M ^ D1 := by
    dsimp only [stageABVal]
    have h1 := piJ_shiftE_le hM'_ge
    have h2 : (piJ_M' M₀ q) ^ 2 ≤ (M₀ + 4) ^ 2 * M ^ D1 := by
      calc _ ≤ ((M₀ + 4) * M) ^ 2 := Nat.pow_le_pow_left hM'_le 2
        _ = (M₀ + 4) ^ 2 * M ^ 2 := mul_pow _ _ 2
        _ ≤ (M₀ + 4) ^ 2 * M ^ D1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
    have h3 := Nat.mul_le_mul_left 10000 h2
    rw [← mul_assoc] at h3; exact le_trans h1 h3
  set B := K_bnd * M ^ D1
  have hB1 : 1 ≤ B := Nat.mul_pos (by dsimp only [K_bnd]; omega) h1D1
  have hKbnd_exp : B = K_AB * M ^ D1 + 10000 * (M₀ + 4) ^ 2 * M ^ D1 + 10 * M ^ D1 := by
    dsimp only [B, K_bnd]; ring
  have hC_q := hStageC (stageABVal M₀ hM16 q) B hB1 (by omega) (by omega)
  have hBpowC : B ^ D_C = K_bnd ^ D_C * M ^ D_all := by
    dsimp only [B, D_all]; rw [mul_pow, ← pow_mul]
  have hC_t : tmPiJStageC.timeOf (stageABVal M₀ hM16 q) ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
    rw [hBpowC] at hC_q; simpa only [mul_assoc] using hC_q.1
  have hC_s : tmPiJStageC.spaceOf (stageABVal M₀ hM16 q) ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
    rw [hBpowC] at hC_q; simpa only [mul_assoc] using hC_q.2
  have hOpt_o : (optRatEnc (stageCFn (stageABVal M₀ hM16 q))).length ≤ K_C * K_bnd ^ D_C * M ^ D_all :=
    le_trans (tm2Spec_output_length_le_spaceOf tmPiJStageC (stageABVal M₀ hM16 q)) hC_s
  have hRat_o : (ratEnc (Pi_j_rat_of_input q)).length ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
    rw [← hExact q]; exact hOpt_o
  have hMAB_s' : M_AB.spaceOf q ≤ K_AB * M ^ D_all := le_trans hMAB_s (Nat.mul_le_mul_left _ hD1_All)
  have hMAB_o' : (stageABEnc (stageABVal M₀ hM16 q)).length ≤ K_AB * M ^ D_all := le_trans hMAB_o (Nat.mul_le_mul_left _ hD1_All)
  have hIn_All : (piJInEnc q).length ≤ 20 * M ^ D_all := le_trans hInL (Nat.mul_le_mul_left 20 hD1_All)
  have hAs_exp : A_s * M ^ D_all = 40 * (K_AB * M ^ D_all) + 40 * (K_C * K_bnd ^ D_C * M ^ D_all) +
      4000 * M ^ D_all := by dsimp only [A_s]; ring
  have hSp : M_Pi.spaceOf q ≤ A_s * M ^ D_all := by
    have hCompS := tm2Spec_comp_spaceOf_le M_AB tmPiJStageC q
    have hPiS : M_Pi.spaceOf q = max (M_enc.spaceOf q) (max (piJInEnc q).length (ratEnc (Pi_j_rat_of_input q)).length) + 1 +
        (piJInEnc q).length + (ratEnc (Pi_j_rat_of_input q)).length := rfl
    dsimp only [M_enc] at hPiS ⊢; omega
  have hMAB_t : M_AB.timeOf q ≤ 4 * M_sig.timeOf q + 4 * M_s1.timeOf q + 4 * (K_AB * M ^ D_all) := by
    have ht1 := tm2Spec_pair_timeOf M_sig M_s1 q
    have ht2 := tm2Spec_pair_timeOf M_A (tmPiJStageB M₀) q
    have hKAB_All : K_AB * M ^ D_all = 40 * (C_sSig * M ^ D_all) + 40 * (C_sS1 * M ^ D_all) +
        40 * (K_B * M ^ D_all) + 4000 * M ^ D_all := by dsimp only [K_AB]; ring
    have hBt' : (tmPiJStageB M₀).timeOf q ≤ K_B * M ^ D_all := le_trans hB_t (Nat.mul_le_mul_left _ hD1_All)
    have hBo' : (pairBitEnc nat2Enc natEnc ((L_M (piJ_M' M₀ q), piJ_shiftE (piJ_M' M₀ q)), small23Count q)).length ≤
        K_B * M ^ D_all := le_trans hB_o (Nat.mul_le_mul_left _ hD1_All)
    have hSo' : (intBitEnc (sigmaTotalAccInt M₀ hM16 q)).length ≤ C_sSig * M ^ D_all := le_trans hSig_o (Nat.mul_le_mul_left _ hD1_All)
    have hS1o' : (natEnc (s1ValOfPiJ q)).length ≤ C_sS1 * M ^ D_all := le_trans hS1_o (Nat.mul_le_mul_left _ hD1_All)
    have hMAo' : (pairBitEnc intBitEnc natEnc (sigmaTotalAccInt M₀ hM16 q, s1ValOfPiJ q)).length ≤
        2 * (C_sSig * M ^ D_all) + C_sS1 * M ^ D_all + 2 := by
      have h1 : C_sSig * M ^ D1 ≤ C_sSig * M ^ D_all := Nat.mul_le_mul_left _ hD1_All
      have h2 : C_sS1 * M ^ D1 ≤ C_sS1 * M ^ D_all := Nat.mul_le_mul_left _ hD1_All
      omega
    dsimp only [M_AB, M_A] at ht2 ⊢; rw [ht2, ht1]; omega
  have hTmNat : M_Pi.timeOf q ≤ 16 * M_sig.timeOf q + 16 * M_s1.timeOf q + A_s * M ^ D_all := by
    have hPiT : M_Pi.timeOf q = 2 * M_enc.timeOf q + 4 * (piJInEnc q).length +
        4 * (ratEnc (Pi_j_rat_of_input q)).length + 12 := rfl
    have hCompT := tm2Spec_comp_timeOf M_AB tmPiJStageC q
    rw [hPiT]; dsimp only [M_enc]; rw [hCompT]; omega
  have hTmR : (M_Pi.timeOf q : ℝ) ≤ (A_t : ℝ) * (M : ℝ) ^ D_all *
      (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
    have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      one_le_two_rpow_subexp hCtMax_pos hM2
    have hLogPos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    have hSqPos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hLogPos
    have hSigE : (M_sig.timeOf q : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      le_trans hSig_q.1 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (le_of_lt hSqPos)))
    have hS1E : (M_s1.timeOf q : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      le_trans hS1_q.1 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (le_of_lt hSqPos)))
    have h1r : (1 : ℝ) ≤ (M : ℝ) ^ D_all := by exact_mod_cast h1All
    have hSplitR : (M_Pi.timeOf q : ℝ) ≤ 16 * (M_sig.timeOf q : ℝ) + 16 * (M_s1.timeOf q : ℝ) + (A_s : ℝ) * (M : ℝ) ^ D_all := by
      exact_mod_cast hTmNat
    have hExp_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by positivity
    have hAt_ge_nat : 32 + A_s ≤ A_t := by
      dsimp only [A_t]; generalize A_s = Y; clear * -; omega
    have hAt_ge : 32 + (A_s : ℝ) ≤ (A_t : ℝ) := by exact_mod_cast hAt_ge_nat
    have hfac_nn : (0 : ℝ) ≤ (M : ℝ) ^ D_all * (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by positivity
    have hAs_nn : (0 : ℝ) ≤ (A_s : ℝ) * (M : ℝ) ^ D_all := by positivity
    nlinarith only [hSplitR, hSigE, hS1E, h1r, hExpGe1, hExp_nn, hAt_ge, hfac_nn, hAs_nn]
  exact ⟨hTmR, hSp⟩

/-! ## Section 3: End-to-End Paper Theorem 2 (`Model.Theorem2_BTNLeastPrime`) -/

/-- **Theorem 2 (`thm:btn-ap`)**: under Oracle 2 (`BTNOracleTM2`), Xylouris's unconditional Linnik
bound (`UnconditionalLinnik5`), and Trefethen–Weideman quadrature (`TrefethenWeidemanInterface`),
there exists a genuine `FinTM2` with `Model.TM2IODiscipline` computing the least prime `p(N, k)`
in bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem theorem2_btnLeastPrime : Model.Theorem2_BTNLeastPrime := by
  intro hBTN hL hTW
  obtain ⟨O⟩ := piJEvalOracle_exists hBTN hL hTW
  exact theorem2_of_piJEval hL O

end PrimeDirichletTM2.TM2.SubexpLeastPrime
