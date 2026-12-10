import PrimeDirichletTM2.AffineCounting.GoldbachSubsetLoopTM2
import PrimeDirichletTM2.AffineCounting.GoldbachSearchTM2
import PrimeDirichletTM2.SubexpLeastPrime.RatEncodeTM2

/-!
# Stage B2b: End-to-End `GoldbachEvalOracleTM2` & `Model.Corollary6_Goldbach` (`GoldbachEvalMachine`)

Assembles all Stage B2b components into the final unconditional-to-Oracle-2 `FinTM2` theorem for
Paper Corollary 6 (`cor:goldbach`):

1. **`tmGBStageB` & `tmGBStageB_poly`**: irreducible poly-time/space machine computing
   `(((L_M x.M)^2, gbShiftE (gbM' M₀ p)), smallRootPeelGoldbach (L_M x.M) x.N x.N₀ j₁ j₂)`.
2. **`tmGBStageC` & `tmGBStageC_cost`**: irreducible post-processing machine combining
   `ptmGBToRoundIn`, `tmRoundHalfUp`, `ptmGBPostRound`, and `tmEncodeRatEnc` to output
   the canonical reduced `optRatEnc` (`= Model.ratEnc`) bitstring in `poly(B)` time/space
   whenever `(gbStageABEnc x).length + 1 ≤ B` and `E ≤ B`.
3. **`goldbachEvalOracle_exists`**: combines `gbTotalAccMachine_exists`,
   `goldbachEmptyEvalMachine_exists`, `tmGBStageB`, and `tmGBStageC`, wrapped with
   `tm2SpecToStrictIO_perInstance` for `Model.TM2IODiscipline`, yielding
   `Nonempty GoldbachEvalOracleTM2`.
4. **`corollary6_goldbach : Model.Corollary6_Goldbach`**: end-to-end proof of Paper Corollary 6
   (`cor:goldbach`) by combining `goldbachEvalOracle_exists` and `corollary6_of_goldbachEval`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Irreducible Stage B (`(L_M)^2`, `E_*`, `smallRootPeel`) & Stage C (Rounding + `ratEnc`) -/

/-- `PTM2` computing `n ↦ n ^ 2 = n * n`. -/
private noncomputable def ptmNatSq : PTM2 natEnc natEnc (fun n : ℕ => n ^ 2) :=
  (((PTM2.id natEnc).pair (PTM2.id natEnc)).comp PTM2.natMul).weaken (fun n => by simp [sq])

/-- `PTM2` computing `gbShiftE (gbM' M₀ p) = 8 * M' * gbP0 M' (8 * M') + 5480 * M'`. -/
private noncomputable def ptmGBShiftE (M₀ : ℕ) :
    PTM2 encodeGoldbachEvalInput natEnc (fun p => gbShiftE (gbM' M₀ p)) :=
  let mM := ptmGBM' M₀
  let m8M := ((PTM2.const encodeGoldbachEvalInput natEnc 8).pair mM).comp PTM2.natMul
  let m40M := ((PTM2.const encodeGoldbachEvalInput natEnc 40).pair mM).comp PTM2.natMul
  let mP0 := (mM.pair (m8M.pair m40M)).comp ⟨tmMcP0 2 3 672, polyTM2_mcP0 2 3 672⟩
  let m5480M := ((PTM2.const encodeGoldbachEvalInput natEnc 5480).pair mM).comp PTM2.natMul
  (((m8M.pair mP0).comp PTM2.natMul).pair m5480M).comp PTM2.natAdd |>.weaken (fun _ => rfl)

private abbrev GBStageAB := (ℤ × ℕ) × ((ℕ × ℕ) × ℕ)

private abbrev gbStageABEnc : GBStageAB → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)

private noncomputable def gbStageABVal (M₀ : ℕ) (hM16 : 16 ≤ M₀) (p : GoldbachEvalInput) : GBStageAB :=
  ((gbTotalAccInt M₀ hM16 p, (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card),
   (((L_M p.val.1.M) ^ 2, gbShiftE (gbM' M₀ p)),
    smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2))

private def gbStageCFn (x : GBStageAB) : RawRat :=
  reduceRawRat
    (roundHalfUp (x.1.1 * (x.2.1.1 : ℤ)) x.2.1.2 + (x.2.2 : ℤ) + (x.2.1.1 : ℤ) * (x.1.2 : ℤ))
    x.2.1.1

/-- Stage AB → `(acc * (Lsq : ℤ), E_*)` input for `tmRoundHalfUp`. -/
private noncomputable def ptmGBToRoundIn :
    PTM2 gbStageABEnc (pairBitEnc intBitEnc natEnc)
      (fun x => (x.1.1 * (x.2.1.1 : ℤ), x.2.1.2)) :=
  let mA := PTM2.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)
  let mB := PTM2.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc)
  let mAcc := mA.comp (PTM2.fst intBitEnc natEnc)
  let mLE := mB.comp (PTM2.fst nat2Enc natEnc)
  let mLsq := mLE.comp (PTM2.fst natEnc natEnc)
  let mE := mLE.comp (PTM2.snd natEnc natEnc)
  let mScaled := (mAcc.pair (mLsq.comp PTM2.natToInt)).comp PTM2.intMul
  mScaled.pair mE

/-- Post-rounding assembler: given `(stageAB, rSig)`, computes
`reduceRawRat (rSig + (peel : ℤ) + (Lsq : ℤ) * (emptyCard : ℤ)) Lsq`. -/
private noncomputable def ptmGBPostRound :
    PTM2 (pairBitEnc gbStageABEnc intBitEnc) rawRatEnc
      (fun p => reduceRawRat (p.2 + (p.1.2.2 : ℤ) + (p.1.2.1.1 : ℤ) * (p.1.1.2 : ℤ)) p.1.2.1.1) :=
  let mAB := PTM2.fst gbStageABEnc intBitEnc
  let mRSig := PTM2.snd gbStageABEnc intBitEnc
  let mA := mAB.comp (PTM2.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc))
  let mB := mAB.comp (PTM2.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc nat2Enc natEnc))
  let mEmp := mA.comp (PTM2.snd intBitEnc natEnc)
  let mLsq := (mB.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.fst natEnc natEnc)
  let mPeel := mB.comp (PTM2.snd nat2Enc natEnc)
  let mZ1 := (mRSig.pair (mPeel.comp PTM2.natToInt)).comp PTM2.intAdd
  let mEmpTerm := ((mLsq.comp PTM2.natToInt).pair (mEmp.comp PTM2.natToInt)).comp PTM2.intMul
  let mZTot := (mZ1.pair mEmpTerm).comp PTM2.intAdd
  (mZTot.pair mLsq).comp ptmReduceRawRat

attribute [irreducible] ptmNatSq ptmGBShiftE ptmGBToRoundIn ptmGBPostRound

/-- Stage B machine computing
`(((L_M x.M)^2, gbShiftE (gbM' M₀ p)), smallRootPeelGoldbach (L_M x.M) x.N x.N₀ j₁ j₂)`. -/
private noncomputable def tmGBStageB (M₀ : ℕ) :
    TM2Spec encodeGoldbachEvalInput (pairBitEnc nat2Enc natEnc)
      (fun p => (((L_M p.val.1.M) ^ 2, gbShiftE (gbM' M₀ p)),
        smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)) :=
  let mL := TM2Spec.comp ptmGBM.spec tmLcmRange
  let mLsq := TM2Spec.comp mL ptmNatSq.spec
  TM2Spec.pair (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec) tmSmallRootPeelGoldbach

private lemma tmGBStageB_poly (M₀ : ℕ) :
    ∃ K_B D_B : ℕ, 1 ≤ K_B ∧ 4 ≤ D_B ∧ ∀ p : GoldbachEvalInput,
      (tmGBStageB M₀).timeOf p ≤ K_B * p.val.1.M ^ D_B ∧
      (tmGBStageB M₀).spaceOf p ≤ K_B * p.val.1.M ^ D_B := by
  rcases ptmGBM.poly with ⟨Cm, dm, hPm⟩
  rcases ptmNatSq.poly with ⟨Csq, dsq, hPsq⟩
  rcases (ptmGBShiftE M₀).poly with ⟨Ce, de, hPe⟩
  rcases tmSmallRootPeelGoldbach_poly with ⟨Csm, dsm, hPsm⟩
  set D_B := max 4 (max dm (max dsq (max de dsm)))
  set K_L : ℕ := 20 * 10 ^ 19 + 20 * Cm * 17 ^ D_B + 2000
  set K_Lsq : ℕ := 20 * (K_L + Csq * 4 ^ D_B + 100)
  set K_B : ℕ := 40 * (K_Lsq + Ce * 17 ^ D_B + Csm + 200)
  refine ⟨K_B, D_B, by dsimp only [K_B]; omega, le_max_left _ _, fun p => ?_⟩
  set M := p.val.1.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 p.val.1
  have hM1 : 1 ≤ M := by omega
  have h1DB : 1 ≤ M ^ D_B := one_le_pow₀ hM1
  have hMDB : M ≤ M ^ D_B := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D_B)
  have hM4DB : M ^ 4 ≤ M ^ D_B := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hInL : (encodeGoldbachEvalInput p).length ≤ 16 * M := by
    have h1 := encodeGoldbachEvalInput_length_le p; omega
  have hIn1 : (encodeGoldbachEvalInput p).length + 1 ≤ 17 * M := by omega
  have hPowIn : ∀ d ≤ D_B, ((encodeGoldbachEvalInput p).length + 1) ^ d ≤ 17 ^ D_B * M ^ D_B := fun d hd => by
    calc _ ≤ (17 * M) ^ d := Nat.pow_le_pow_left hIn1 d
      _ = 17 ^ d * M ^ d := mul_pow 17 M d
      _ ≤ 17 ^ D_B * M ^ D_B := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (Nat.pow_le_pow_right hM1 hd)
  have hPm_t : ptmGBM.spec.timeOf p ≤ Cm * 17 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPm p).1 (Nat.mul_le_mul_left Cm (hPowIn dm (by omega)))
  have hPm_s : ptmGBM.spec.spaceOf p ≤ Cm * 17 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPm p).2 (Nat.mul_le_mul_left Cm (hPowIn dm (by omega)))
  have hPm_o : (natEnc M).length ≤ Cm * 17 ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmGBM.spec p) hPm_s
  have hLcm_c := tmLcmRange_cost M
  have hLcm_t : tmLcmRange.timeOf M ≤ 4 * 10 ^ 19 * M ^ D_B := by
    have hp4 : (M + 1) ^ 4 ≤ 16 * M ^ D_B := by
      calc (M + 1) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 16 * M ^ 4 := by ring
        _ ≤ 16 * M ^ D_B := Nat.mul_le_mul_left 16 hM4DB
    nlinarith only [hLcm_c.1, hp4, h1DB]
  have hLcm_s : tmLcmRange.spaceOf M ≤ 2 * 10 ^ 8 * M ^ D_B := by
    nlinarith only [hLcm_c.2, hMDB, h1DB]
  have hL_o : (natEnc (lcmRange M)).length ≤ 3 * M := by
    have h1 : (natEnc (lcmRange M)).length ≤ 2 * M + 1 :=
      natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
    omega
  let mL := TM2Spec.comp ptmGBM.spec tmLcmRange
  have hInDB : (encodeGoldbachEvalInput p).length ≤ 16 * M ^ D_B := le_trans hInL (Nat.mul_le_mul_left 16 hMDB)
  have hKL_exp : K_L * M ^ D_B = 20 * 10 ^ 19 * M ^ D_B + 20 * (Cm * 17 ^ D_B * M ^ D_B) + 2000 * M ^ D_B := by
    dsimp only [K_L]; ring
  have hM_eq : p.val.1.M = M := rfl
  have hML_ts : mL.timeOf p ≤ K_L * M ^ D_B ∧ mL.spaceOf p ≤ K_L * M ^ D_B := by
    have ht := tm2Spec_comp_timeOf ptmGBM.spec tmLcmRange p
    have hs := tm2Spec_comp_spaceOf_le ptmGBM.spec tmLcmRange p
    have hLo' : (natEnc (lcmRange M)).length ≤ 3 * M ^ D_B := le_trans hL_o (Nat.mul_le_mul_left 3 hMDB)
    dsimp only [mL]; rw [hM_eq] at ht hs
    constructor <;> [rw [ht]; skip] <;> omega
  have hPowSq : ((natEnc (lcmRange M)).length + 1) ^ dsq ≤ 4 ^ D_B * M ^ D_B := by
    have h1 : (natEnc (lcmRange M)).length + 1 ≤ 4 * M := by omega
    calc _ ≤ (4 * M) ^ dsq := Nat.pow_le_pow_left h1 dsq
      _ = 4 ^ dsq * M ^ dsq := mul_pow 4 M dsq
      _ ≤ 4 ^ D_B * M ^ D_B := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right hM1 (by omega))
  have hSq_t : ptmNatSq.spec.timeOf (lcmRange M) ≤ Csq * 4 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPsq (lcmRange M)).1 (Nat.mul_le_mul_left Csq hPowSq)
  have hSq_s : ptmNatSq.spec.spaceOf (lcmRange M) ≤ Csq * 4 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPsq (lcmRange M)).2 (Nat.mul_le_mul_left Csq hPowSq)
  have hSq_o : (natEnc ((lcmRange M) ^ 2)).length ≤ Csq * 4 ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmNatSq.spec (lcmRange M)) hSq_s
  let mLsq := TM2Spec.comp mL ptmNatSq.spec
  have hKLsq_exp : K_Lsq * M ^ D_B = 20 * (K_L * M ^ D_B) + 20 * (Csq * 4 ^ D_B * M ^ D_B) + 2000 * M ^ D_B := by
    dsimp only [K_Lsq]; ring
  have hMLsq_ts : mLsq.timeOf p ≤ K_Lsq * M ^ D_B ∧ mLsq.spaceOf p ≤ K_Lsq * M ^ D_B := by
    have ht := tm2Spec_comp_timeOf mL ptmNatSq.spec p
    have hs := tm2Spec_comp_spaceOf_le mL ptmNatSq.spec p
    have hLo' : (natEnc (lcmRange M)).length ≤ K_L * M ^ D_B :=
      le_trans (tm2Spec_output_length_le_spaceOf mL p) hML_ts.2
    dsimp only [mLsq]; rw [hM_eq] at ht hs
    constructor <;> [rw [ht]; skip] <;> omega
  have hPe_t : (ptmGBShiftE M₀).spec.timeOf p ≤ Ce * 17 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPe p).1 (Nat.mul_le_mul_left Ce (hPowIn de (by omega)))
  have hPe_s : (ptmGBShiftE M₀).spec.spaceOf p ≤ Ce * 17 ^ D_B * M ^ D_B := by
    simpa only [mul_assoc] using le_trans (hPe p).2 (Nat.mul_le_mul_left Ce (hPowIn de (by omega)))
  have hPe_o : (natEnc (gbShiftE (gbM' M₀ p))).length ≤ Ce * 17 ^ D_B * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmGBShiftE M₀).spec p) hPe_s
  have hPsm_t : tmSmallRootPeelGoldbach.timeOf p ≤ Csm * M ^ D_B :=
    le_trans (hPsm p).1 (Nat.mul_le_mul_left Csm (Nat.pow_le_pow_right hM1 (by omega)))
  have hPsm_s : tmSmallRootPeelGoldbach.spaceOf p ≤ Csm * M ^ D_B :=
    le_trans (hPsm p).2 (Nat.mul_le_mul_left Csm (Nat.pow_le_pow_right hM1 (by omega)))
  have hPsm_o : (natEnc (smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤ Csm * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf tmSmallRootPeelGoldbach p) hPsm_s
  have hLsq_o : (natEnc ((lcmRange p.val.1.M) ^ 2)).length ≤ K_Lsq * M ^ D_B :=
    le_trans (tm2Spec_output_length_le_spaceOf mLsq p) hMLsq_ts.2
  have hPair1L : (pairBitEnc natEnc natEnc ((lcmRange p.val.1.M) ^ 2, gbShiftE (gbM' M₀ p))).length ≤
      2 * (K_Lsq * M ^ D_B) + Ce * 17 ^ D_B * M ^ D_B + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hKB_exp : K_B * M ^ D_B = 40 * (K_Lsq * M ^ D_B) + 40 * (Ce * 17 ^ D_B * M ^ D_B) +
      40 * (Csm * M ^ D_B) + 8000 * M ^ D_B := by dsimp only [K_B]; ring
  have ht1 := tm2Spec_pair_timeOf mLsq (ptmGBShiftE M₀).spec p
  have hs1 := tm2Spec_pair_spaceOf_le mLsq (ptmGBShiftE M₀).spec p
  have ht2 := tm2Spec_pair_timeOf (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec) tmSmallRootPeelGoldbach p
  have hs2 := tm2Spec_pair_spaceOf_le (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec) tmSmallRootPeelGoldbach p
  have hPair1_t : (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec).timeOf p ≤
      12 * (K_Lsq * M ^ D_B) + 8 * (Ce * 17 ^ D_B * M ^ D_B) + 200 * M ^ D_B + 40 := by
    rw [ht1]; omega
  have hPair1_s : (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec).spaceOf p ≤
      6 * (K_Lsq * M ^ D_B) + 4 * (Ce * 17 ^ D_B * M ^ D_B) + 120 * M ^ D_B + 20 := by
    omega
  unfold tmGBStageB; dsimp only
  change (TM2Spec.pair (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec) tmSmallRootPeelGoldbach).timeOf p ≤ _ ∧
    (TM2Spec.pair (TM2Spec.pair mLsq (ptmGBShiftE M₀).spec) tmSmallRootPeelGoldbach).spaceOf p ≤ _
  constructor <;> [rw [ht2]; skip] <;> omega

/-- Stage C machine: given `x : GBStageAB`, rounds `(acc * Lsq, E_*)` via `tmRoundHalfUp`, adds
`peel + Lsq * emptyCard`, GCD-reduces against `Lsq` via `ptmGBPostRound`, and encodes to `optRatEnc`. -/
private noncomputable def tmGBStageC : TM2Spec gbStageABEnc optRatEnc gbStageCFn :=
  let mRoundVal := TM2Spec.comp ptmGBToRoundIn.spec tmRoundHalfUp
  let mRed := TM2Spec.comp (TM2Spec.pair (TM2Spec.id gbStageABEnc) mRoundVal) ptmGBPostRound.spec
  let mEnc := TM2Spec.comp mRed tmEncodeRatEnc
  mEnc.weaken (fun _ => rfl) mEnc.timeOf mEnc.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBStageC_cost :
    ∃ K_C D_C : ℕ, 1 ≤ K_C ∧ 4 ≤ D_C ∧
      ∀ (x : GBStageAB) (B : ℕ), 1 ≤ B →
        (gbStageABEnc x).length + 1 ≤ B → x.2.1.2 ≤ B →
        tmGBStageC.timeOf x ≤ K_C * B ^ D_C ∧ tmGBStageC.spaceOf x ≤ K_C * B ^ D_C := by
  rcases ptmGBToRoundIn.poly with ⟨Ctr, dtr, hPtr⟩
  rcases ptmGBPostRound.poly with ⟨Cpr, dpr, hPpr⟩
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
  have hTr_t : ptmGBToRoundIn.spec.timeOf x ≤ Ctr * B ^ D_tr :=
    le_trans (hPtr x).1 (Nat.mul_le_mul_left Ctr (le_trans (Nat.pow_le_pow_left hXL dtr) (hBpow dtr D_tr (le_max_right _ _))))
  have hTr_s : ptmGBToRoundIn.spec.spaceOf x ≤ Ctr * B ^ D_tr :=
    le_trans (hPtr x).2 (Nat.mul_le_mul_left Ctr (le_trans (Nat.pow_le_pow_left hXL dtr) (hBpow dtr D_tr (le_max_right _ _))))
  set scaled : ℤ := x.1.1 * (x.2.1.1 : ℤ)
  set E : ℕ := x.2.1.2
  have hTr_o : (pairBitEnc intBitEnc natEnc (scaled, E)).length ≤ Ctr * B ^ D_tr :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmGBToRoundIn.spec x) hTr_s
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
  let mRoundVal := TM2Spec.comp ptmGBToRoundIn.spec tmRoundHalfUp
  let mPairC0 := TM2Spec.pair (TM2Spec.id gbStageABEnc) mRoundVal
  have hTrt' : ptmGBToRoundIn.spec.timeOf x ≤ Ctr * B ^ D_rh := le_trans hTr_t (Nat.mul_le_mul_left _ hDtr_Drh)
  have hTrs' : ptmGBToRoundIn.spec.spaceOf x ≤ Ctr * B ^ D_rh := le_trans hTr_s (Nat.mul_le_mul_left _ hDtr_Drh)
  have hTro' : (pairBitEnc intBitEnc natEnc (scaled, E)).length ≤ Ctr * B ^ D_rh := le_trans hTr_o (Nat.mul_le_mul_left _ hDtr_Drh)
  have hRv_t : mRoundVal.timeOf x ≤ 6 * (Ctr * B ^ D_rh) + 6 * (K_rh * B ^ D_rh) + 4 * B ^ D_rh + 18 := by
    dsimp only [mRoundVal]; rw [tm2Spec_comp_timeOf]; dsimp only [scaled, E] at hTro' hRh_ts hRv_o ⊢; omega
  have hRv_s : mRoundVal.spaceOf x ≤ 2 * (Ctr * B ^ D_rh) + 3 * (K_rh * B ^ D_rh) + 2 * B ^ D_rh + 1 := by
    have h := tm2Spec_comp_spaceOf_le ptmGBToRoundIn.spec tmRoundHalfUp x
    dsimp only [mRoundVal]; dsimp only [scaled, E] at hTro' hRh_ts hRv_o h ⊢; omega
  have hKc0_exp : K_c0 * B ^ D_rh = 20 * (Ctr * B ^ D_rh) + 20 * (K_rh * B ^ D_rh) + 400 * B ^ D_rh := by
    dsimp only [K_c0]; ring
  have hPairC0_ts : mPairC0.timeOf x ≤ K_c0 * B ^ D_rh ∧ mPairC0.spaceOf x ≤ K_c0 * B ^ D_rh := by
    have ht := tm2Spec_pair_timeOf (TM2Spec.id gbStageABEnc) mRoundVal x
    have hs := tm2Spec_pair_spaceOf_le (TM2Spec.id gbStageABEnc) mRoundVal x
    rw [tm2Spec_id_timeOf] at ht; rw [tm2Spec_id_spaceOf] at hs
    have hP0L : (pairBitEnc gbStageABEnc intBitEnc (x, roundHalfUp scaled E)).length ≤ 2 * B ^ D_rh + K_rh * B ^ D_rh + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    dsimp only [mPairC0] at ⊢; dsimp only [scaled, E] at hRv_o hP0L ht hs ⊢
    exact ⟨by rw [ht]; omega, by omega⟩
  set cMid : GBStageAB × ℤ := (x, roundHalfUp scaled E)
  have hCmid_o : (pairBitEnc gbStageABEnc intBitEnc cMid).length ≤ K_c0 * B ^ D_rh :=
    le_trans (tm2Spec_output_length_le_spaceOf mPairC0 x) hPairC0_ts.2
  have hPowPr : ((pairBitEnc gbStageABEnc intBitEnc cMid).length + 1) ^ dpr ≤ (2 * K_c0 + 2) ^ dpr * B ^ D_C := by
    have hle : (pairBitEnc gbStageABEnc intBitEnc cMid).length + 1 ≤ (2 * K_c0 + 2) * B ^ D_rh := by
      have : (2 * K_c0 + 2) * B ^ D_rh = 2 * (K_c0 * B ^ D_rh) + 2 * B ^ D_rh := by ring
      omega
    calc _ ≤ ((2 * K_c0 + 2) * B ^ D_rh) ^ dpr := Nat.pow_le_pow_left hle dpr
      _ = (2 * K_c0 + 2) ^ dpr * B ^ (D_rh * dpr) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 * K_c0 + 2) ^ dpr * B ^ D_C :=
          Nat.mul_le_mul_left _ (hBpow _ _ (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPr_ts : ptmGBPostRound.spec.timeOf cMid ≤ K_pr * B ^ D_C ∧
      ptmGBPostRound.spec.spaceOf cMid ≤ K_pr * B ^ D_C := by
    have h1 := le_trans (hPpr cMid).1 (Nat.mul_le_mul_left Cpr hPowPr)
    have h2 := le_trans (hPpr cMid).2 (Nat.mul_le_mul_left Cpr hPowPr)
    have h3 : Cpr * ((2 * K_c0 + 2) ^ dpr * B ^ D_C) ≤ K_pr * B ^ D_C := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [K_pr]; omega)
    exact ⟨le_trans h1 h3, le_trans h2 h3⟩
  have hRed_o : (rawRatEnc (gbStageCFn x)).length ≤ K_pr * B ^ D_C :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmGBPostRound.spec cMid) hPr_ts.2
  have hOpt_o : (optRatEnc (gbStageCFn x)).length ≤ K_pr * B ^ D_C :=
    le_trans (optRatEnc_length_le_rawRatEnc (gbStageCFn x)) hRed_o
  have hEnc_c := tmEncodeRatEnc_cost (gbStageCFn x)
  let mRed := TM2Spec.comp mPairC0 ptmGBPostRound.spec
  have hPairC0_t' : mPairC0.timeOf x ≤ K_c0 * B ^ D_C := le_trans hPairC0_ts.1 (Nat.mul_le_mul_left _ hDrh_DC)
  have hPairC0_s' : mPairC0.spaceOf x ≤ K_c0 * B ^ D_C := le_trans hPairC0_ts.2 (Nat.mul_le_mul_left _ hDrh_DC)
  have hCmid_o' : (pairBitEnc gbStageABEnc intBitEnc cMid).length ≤ K_c0 * B ^ D_C := le_trans hCmid_o (Nat.mul_le_mul_left _ hDrh_DC)
  have hRed_t : mRed.timeOf x ≤ 6 * (K_c0 * B ^ D_C) + 6 * (K_pr * B ^ D_C) + 4 * B ^ D_C + 18 := by
    dsimp only [mRed]; rw [tm2Spec_comp_timeOf]; dsimp only [cMid, scaled, E, gbStageCFn] at hCmid_o' hPr_ts hRed_o ⊢; omega
  have hRed_s : mRed.spaceOf x ≤ 2 * (K_c0 * B ^ D_C) + 3 * (K_pr * B ^ D_C) + 2 * B ^ D_C + 1 := by
    have h := tm2Spec_comp_spaceOf_le mPairC0 ptmGBPostRound.spec x
    dsimp only [mRed]; dsimp only [cMid, scaled, E, gbStageCFn] at hCmid_o' hPr_ts hRed_o h ⊢; omega
  have hKC_exp : K_C * B ^ D_C = 40 * (K_c0 * B ^ D_C) + 40 * (K_pr * B ^ D_C) + 4000 * B ^ D_C := by
    dsimp only [K_C]; ring
  have htEnc := tm2Spec_comp_timeOf mRed tmEncodeRatEnc x
  have hsEnc := tm2Spec_comp_spaceOf_le mRed tmEncodeRatEnc x
  dsimp only [gbStageCFn] at hRed_o hOpt_o hEnc_c
  dsimp only [_root_.id] at htEnc hsEnc
  constructor
  · change (TM2Spec.comp mRed tmEncodeRatEnc).timeOf x ≤ _
    rw [htEnc]; omega
  · change (TM2Spec.comp mRed tmEncodeRatEnc).spaceOf x ≤ _
    omega

attribute [irreducible] tmGBStageB tmGBStageC

/-! ## Section 2: End-to-End `GoldbachEvalOracleTM2` (`goldbachEvalOracle_exists`) -/

/-- **Stage B2b Master Evaluator (`goldbachEvalOracle_exists`)**:
under `BTNOracleTM2`, `UnconditionalLinnik5`, and `TrefethenWeidemanInterface`, constructs a
genuine `FinTM2` with `Model.TM2IODiscipline` computing the exact reduced rational
`PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2` on every `p : GoldbachEvalInput`
in bit time `A_t * M^d_t * 2^(c_t * M / √(log M))` and working space `A_s * M^d_s`. -/
theorem goldbachEvalOracle_exists
    (hBTN : Model.BTNOracleTM2)
    (hL : Model.UnconditionalLinnik5)
    (hTW : Model.TrefethenWeidemanInterface) :
    Nonempty GoldbachEvalOracleTM2 := by
  obtain ⟨M₀, hM₀, M_tot, C_tTot, C_sTot, d_sTot, hCtTot_pos, hTot⟩ :=
    gbTotalAccMachine_exists hBTN hL
  obtain ⟨M_emp, C_tEmp, C_sEmp, d_sEmp, hCtEmp_pos, _, hEmp⟩ :=
    goldbachEmptyEvalMachine_exists hBTN hL
  obtain ⟨K_B, D_B, _hKB1, hDB4, hStageB⟩ := tmGBStageB_poly M₀
  obtain ⟨K_C, D_C, _hKC1, hDC4, hStageC⟩ := tmGBStageC_cost
  have hM16 : 16 ≤ M₀ := by omega
  let M_A := TM2Spec.pair M_tot M_emp
  let M_AB : TM2Spec encodeGoldbachEvalInput gbStageABEnc (gbStageABVal M₀ hM16) :=
    TM2Spec.pair M_A (tmGBStageB M₀)
  let M_enc : TM2Spec encodeGoldbachEvalInput optRatEnc (fun p => gbStageCFn (gbStageABVal M₀ hM16 p)) :=
    TM2Spec.comp M_AB tmGBStageC
  have hExact : ∀ p : GoldbachEvalInput,
      optRatEnc (gbStageCFn (gbStageABVal M₀ hM16 p)) =
        Model.ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2) := by
    intro p
    have hLsq_pos : 0 < (L_M p.val.1.M) ^ 2 := pow_pos (L_M_pos p.val.1.M) 2
    have hEq := gb_round_eq_exact hL hTW hM₀ p
    have hDiv : ((roundHalfUp (gbTotalAccInt M₀ hM16 p * (((L_M p.val.1.M) ^ 2 : ℕ) : ℤ)) (gbShiftE (gbM' M₀ p)) +
        (smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2 : ℤ) +
        (((L_M p.val.1.M) ^ 2 : ℕ) : ℤ) * ((goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card : ℤ) : ℤ) : ℚ) /
        (((L_M p.val.1.M) ^ 2 : ℕ) : ℚ) =
        PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2 := by
      have hne : (((L_M p.val.1.M) ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hLsq_pos
      rw [hEq, mul_div_cancel_left₀ _ hne]
    have hRed := reduceRawRat_eq_rat_num_den
      (z := roundHalfUp (gbTotalAccInt M₀ hM16 p * (((L_M p.val.1.M) ^ 2 : ℕ) : ℤ)) (gbShiftE (gbM' M₀ p)) +
        (smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2 : ℤ) +
        (((L_M p.val.1.M) ^ 2 : ℕ) : ℤ) * ((goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card : ℤ))
      hLsq_pos
    dsimp only [gbStageCFn, gbStageABVal]
    rw [hRed, hDiv]
    rfl
  let M_raw : TM2Spec encodeGoldbachEvalInput ratEnc
      (fun p => PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2) :=
    { tm := M_enc.tm
      inputAlphabet := M_enc.inputAlphabet
      outputAlphabet := M_enc.outputAlphabet
      timeOf := M_enc.timeOf
      spaceOf := M_enc.spaceOf
      runs := fun p => by
        have hr := M_enc.runs p
        dsimp only [M_enc] at hr
        rwa [hExact p] at hr }
  let M_io := tm2SpecToStrictIO_perInstance M_raw
  set C_tMax : ℝ := max C_tTot C_tEmp
  have hCtMax_pos : 0 < C_tMax := lt_of_lt_of_le hCtTot_pos (le_max_left _ _)
  set D1 := max D_B (max d_sTot d_sEmp)
  set K_AB : ℕ := 40 * (C_sTot + C_sEmp + K_B + 100)
  set K_bnd : ℕ := K_AB + 50000 * (M₀ + 2) ^ 2 + 10
  set D_all := D1 * D_C
  set A_s : ℕ := 40 * (K_AB + K_C * K_bnd ^ D_C + 100)
  set A_t : ℕ := 100 * A_s + 200
  have hBounds : ∀ p : GoldbachEvalInput,
      (M_io.timeOf p : ℝ) ≤ (A_t : ℝ) * (p.val.1.M : ℝ) ^ D_all *
        (2 : ℝ) ^ (C_tMax * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
      M_io.spaceOf p ≤ A_s * p.val.1.M ^ D_all := fun p => by
    set M := p.val.1.M
    have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 p.val.1
    have hM1 : 1 ≤ M := by omega
    have hM'_ge : 1024 ≤ gbM' M₀ p := by unfold gbM'; omega
    have hM'_le : gbM' M₀ p ≤ (M₀ + 2) * M := by
      have h1 : gbM' M₀ p = M + 1 + M₀ := rfl
      nlinarith only [h1, hM3]
    have h1D1 : 1 ≤ M ^ D1 := one_le_pow₀ hM1
    have hMD1 : M ≤ M ^ D1 := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D1)
    have hD1_All : M ^ D1 ≤ M ^ D_all := Nat.pow_le_pow_right hM1 (Nat.le_mul_of_pos_right D1 (by omega))
    have h1All : 1 ≤ M ^ D_all := one_le_pow₀ hM1
    have hInL : (encodeGoldbachEvalInput p).length ≤ 16 * M ^ D1 := by
      have h1 := encodeGoldbachEvalInput_length_le p
      have h2 : (encodeGoldbachEvalInput p).length ≤ 16 * M := by omega
      exact le_trans h2 (Nat.mul_le_mul_left 16 hMD1)
    have hTot_p := hTot p
    have hEmp_p := hEmp p
    have hB_p := hStageB p
    have hTot_s : M_tot.spaceOf p ≤ C_sTot * M ^ D1 :=
      le_trans hTot_p.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
    have hEmp_s : M_emp.spaceOf p ≤ C_sEmp * M ^ D1 :=
      le_trans hEmp_p.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
    have hTot_o : (intBitEnc (gbTotalAccInt M₀ hM16 p)).length ≤ C_sTot * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_tot p) hTot_s
    have hEmp_o : (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length ≤ C_sEmp * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_emp p) hEmp_s
    have hB_t : (tmGBStageB M₀).timeOf p ≤ K_B * M ^ D1 :=
      le_trans hB_p.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
    have hB_s : (tmGBStageB M₀).spaceOf p ≤ K_B * M ^ D1 :=
      le_trans hB_p.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
    have hB_o : (pairBitEnc nat2Enc natEnc (((L_M p.val.1.M) ^ 2, gbShiftE (gbM' M₀ p)),
        smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤ K_B * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf (tmGBStageB M₀) p) hB_s
    have hMA_s : M_A.spaceOf p ≤ 4 * (C_sTot * M ^ D1) + 4 * (C_sEmp * M ^ D1) + 100 * M ^ D1 := by
      have h := tm2Spec_pair_spaceOf_le M_tot M_emp p; dsimp only [M_A]; omega
    have hMA_o : (pairBitEnc intBitEnc natEnc (gbTotalAccInt M₀ hM16 p,
        (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card)).length ≤
        2 * (C_sTot * M ^ D1) + C_sEmp * M ^ D1 + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hKAB_exp : K_AB * M ^ D1 = 40 * (C_sTot * M ^ D1) + 40 * (C_sEmp * M ^ D1) +
        40 * (K_B * M ^ D1) + 4000 * M ^ D1 := by dsimp only [K_AB]; ring
    have hMAB_s : M_AB.spaceOf p ≤ K_AB * M ^ D1 := by
      have h := tm2Spec_pair_spaceOf_le M_A (tmGBStageB M₀) p; dsimp only [M_AB]; omega
    have hMAB_o : (gbStageABEnc (gbStageABVal M₀ hM16 p)).length ≤ K_AB * M ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_AB p) hMAB_s
    have hE_le : (gbStageABVal M₀ hM16 p).2.1.2 ≤ 50000 * (M₀ + 2) ^ 2 * M ^ D1 := by
      dsimp only [gbStageABVal]
      have h1 := gbShiftE_le hM'_ge
      have h2 : (gbM' M₀ p) ^ 2 ≤ (M₀ + 2) ^ 2 * M ^ D1 := by
        calc _ ≤ ((M₀ + 2) * M) ^ 2 := Nat.pow_le_pow_left hM'_le 2
          _ = (M₀ + 2) ^ 2 * M ^ 2 := mul_pow _ _ 2
          _ ≤ (M₀ + 2) ^ 2 * M ^ D1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
      have h3 := Nat.mul_le_mul_left 50000 h2
      rw [← mul_assoc] at h3; exact le_trans h1 h3
    set B := K_bnd * M ^ D1
    have hB1 : 1 ≤ B := Nat.mul_pos (by dsimp only [K_bnd]; omega) h1D1
    have hKbnd_exp : B = K_AB * M ^ D1 + 50000 * (M₀ + 2) ^ 2 * M ^ D1 + 10 * M ^ D1 := by
      dsimp only [B, K_bnd]; ring
    have hC_p := hStageC (gbStageABVal M₀ hM16 p) B hB1 (by omega) (by omega)
    have hBpowC : B ^ D_C = K_bnd ^ D_C * M ^ D_all := by
      dsimp only [B, D_all]; rw [mul_pow, ← pow_mul]
    have hC_t : tmGBStageC.timeOf (gbStageABVal M₀ hM16 p) ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
      rw [hBpowC] at hC_p; simpa only [mul_assoc] using hC_p.1
    have hC_s : tmGBStageC.spaceOf (gbStageABVal M₀ hM16 p) ≤ K_C * K_bnd ^ D_C * M ^ D_all := by
      rw [hBpowC] at hC_p; simpa only [mul_assoc] using hC_p.2
    have hOpt_o : (optRatEnc (gbStageCFn (gbStageABVal M₀ hM16 p))).length ≤ K_C * K_bnd ^ D_C * M ^ D_all :=
      le_trans (tm2Spec_output_length_le_spaceOf tmGBStageC (gbStageABVal M₀ hM16 p)) hC_s
    have hRat_o : (ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤
        K_C * K_bnd ^ D_C * M ^ D_all := by
      rw [← hExact p]; exact hOpt_o
    have hMAB_s' : M_AB.spaceOf p ≤ K_AB * M ^ D_all := le_trans hMAB_s (Nat.mul_le_mul_left _ hD1_All)
    have hMAB_o' : (gbStageABEnc (gbStageABVal M₀ hM16 p)).length ≤ K_AB * M ^ D_all := le_trans hMAB_o (Nat.mul_le_mul_left _ hD1_All)
    have hIn_All : (encodeGoldbachEvalInput p).length ≤ 16 * M ^ D_all := le_trans hInL (Nat.mul_le_mul_left 16 hD1_All)
    have hAs_exp : A_s * M ^ D_all = 40 * (K_AB * M ^ D_all) + 40 * (K_C * K_bnd ^ D_C * M ^ D_all) +
        4000 * M ^ D_all := by dsimp only [A_s]; ring
    have hSp : M_io.spaceOf p ≤ A_s * M ^ D_all := by
      have hCompS := tm2Spec_comp_spaceOf_le M_AB tmGBStageC p
      have hIoS : M_io.spaceOf p = max (M_enc.spaceOf p)
          (max (encodeGoldbachEvalInput p).length
            (ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length) + 1 := rfl
      dsimp only [M_enc] at hIoS ⊢; omega
    have hMAB_t : M_AB.timeOf p ≤ 4 * M_tot.timeOf p + 4 * M_emp.timeOf p + 4 * (K_AB * M ^ D_all) := by
      have ht1 := tm2Spec_pair_timeOf M_tot M_emp p
      have ht2 := tm2Spec_pair_timeOf M_A (tmGBStageB M₀) p
      have hKAB_All : K_AB * M ^ D_all = 40 * (C_sTot * M ^ D_all) + 40 * (C_sEmp * M ^ D_all) +
          40 * (K_B * M ^ D_all) + 4000 * M ^ D_all := by dsimp only [K_AB]; ring
      have hBt' : (tmGBStageB M₀).timeOf p ≤ K_B * M ^ D_all := le_trans hB_t (Nat.mul_le_mul_left _ hD1_All)
      have hBo' : (pairBitEnc nat2Enc natEnc (((L_M p.val.1.M) ^ 2, gbShiftE (gbM' M₀ p)),
          smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤
          K_B * M ^ D_all := le_trans hB_o (Nat.mul_le_mul_left _ hD1_All)
      have hTo' : (intBitEnc (gbTotalAccInt M₀ hM16 p)).length ≤ C_sTot * M ^ D_all := le_trans hTot_o (Nat.mul_le_mul_left _ hD1_All)
      have hEo' : (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length ≤ C_sEmp * M ^ D_all := le_trans hEmp_o (Nat.mul_le_mul_left _ hD1_All)
      have hMAo' : (pairBitEnc intBitEnc natEnc (gbTotalAccInt M₀ hM16 p,
          (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card)).length ≤
          2 * (C_sTot * M ^ D_all) + C_sEmp * M ^ D_all + 2 := by
        have h1 : C_sTot * M ^ D1 ≤ C_sTot * M ^ D_all := Nat.mul_le_mul_left _ hD1_All
        have h2 : C_sEmp * M ^ D1 ≤ C_sEmp * M ^ D_all := Nat.mul_le_mul_left _ hD1_All
        omega
      dsimp only [M_AB, M_A] at ht2 ⊢; rw [ht2, ht1]; omega
    have hTmNat : M_io.timeOf p ≤ 16 * M_tot.timeOf p + 16 * M_emp.timeOf p + A_s * M ^ D_all := by
      have hIoT : M_io.timeOf p = 2 * M_enc.timeOf p + 4 * (encodeGoldbachEvalInput p).length +
          4 * (ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length + 12 := rfl
      have hCompT := tm2Spec_comp_timeOf M_AB tmGBStageC p
      rw [hIoT]; dsimp only [M_enc]; rw [hCompT]; omega
    have hTmR : (M_io.timeOf p : ℝ) ≤ (A_t : ℝ) * (M : ℝ) ^ D_all *
        (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
      have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
        one_le_two_rpow_subexp hCtMax_pos (by omega)
      have hLogPos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      have hSqPos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hLogPos
      have hTotE : (M_tot.timeOf p : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
        le_trans hTot_p.1 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (le_of_lt hSqPos)))
      have hEmpE : (M_emp.timeOf p : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
        le_trans hEmp_p.1 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (le_of_lt hSqPos)))
      have h1r : (1 : ℝ) ≤ (M : ℝ) ^ D_all := by exact_mod_cast h1All
      have hSplitR : (M_io.timeOf p : ℝ) ≤ 16 * (M_tot.timeOf p : ℝ) + 16 * (M_emp.timeOf p : ℝ) +
          (A_s : ℝ) * (M : ℝ) ^ D_all := by exact_mod_cast hTmNat
      have hExp_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by positivity
      have hAt_ge_nat : 32 + A_s ≤ A_t := by
        dsimp only [A_t]; generalize A_s = Y; clear * -; omega
      have hAt_ge : 32 + (A_s : ℝ) ≤ (A_t : ℝ) := by exact_mod_cast hAt_ge_nat
      have hfac_nn : (0 : ℝ) ≤ (M : ℝ) ^ D_all * (2 : ℝ) ^ (C_tMax * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by positivity
      have hAs_nn : (0 : ℝ) ≤ (A_s : ℝ) * (M : ℝ) ^ D_all := by positivity
      nlinarith only [hSplitR, hTotE, hEmpE, h1r, hExpGe1, hExp_nn, hAt_ge, hfac_nn, hAs_nn]
    exact ⟨hTmR, hSp⟩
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

/-! ## Section 3: End-to-End Paper Corollary 6 (`Model.Corollary6_Goldbach`) -/

/-- **Corollary 6 (`cor:goldbach`)**: under Oracle 2 (`BTNOracleTM2`), Xylouris's unconditional
Linnik bound (`UnconditionalLinnik5`), and Trefethen–Weideman quadrature
(`TrefethenWeidemanInterface`), there exist genuine `FinTM2` machines with
`Model.TM2IODiscipline` computing:
1. the Goldbach prefix sum `goldbachPrefix N N₀`,
2. the Goldbach representation count `goldbachCount N`, and
3. the least Goldbach pair `leastGoldbachPair N`,
each in bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem corollary6_goldbach : Model.Corollary6_Goldbach :=
  corollary6_of_goldbachEval (fun hBTN hL hTW =>
    Classical.choice (goldbachEvalOracle_exists hBTN hL hTW))

end PrimeDirichletTM2.TM2.AffineCounting
