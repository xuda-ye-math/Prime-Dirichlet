import PrimeDirichletTM2.SubexpLeastPrime.PiJTermEvalTM2
import PrimeDirichletTM2.SubexpLeastPrime.RatEncodeTM2

/-!
# Double-Loop Subexponential `FinTM2` Evaluator for `sigmaTotalAccInt` (`PiJSigmaEvalTM2`)

Builds a clean generic subexponential summation-loop combinator `subexp_sumLoop_tm2`
(storing the loop limit `N c` in the state so every loop-control helper is an irreducible `PTM2`)
and applies it twice:
1. **Inner loop (`sigmaBoxAccMachine_exists`)**: iterates `sigmaTermMachine_exists` over all
   `idx < quadTupleCard a.ℓ_d (10 * a.M')` to compute `sigmaBoxAccInt a`.
2. **Outer loop (`sigmaAccMachine_exists`)**: iterates `sigmaBoxAccMachine_exists` over all
   `bIdx < boxTotalCount (piJ_M' M₀ q)` to compute `sigmaTotalAccInt M₀ _ q`, absorbing
   `M' = piJ_M' M₀ q = O(q.M_T)` via `subexp_time_absorb`.
-/

open scoped BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Generic Subexponential `ℤ`-Summation Loop (`subexp_sumLoop_tm2`) -/

/-- Valid indexed query `(ctx, i)` with `i < N ctx`. -/
abbrev SumQuery (Ctx : Type) (N : Ctx → ℕ) := { p : Ctx × ℕ // p.2 < N p.1 }

def sumQueryEnc {Ctx : Type} (eCtx : Ctx → List Bool) (N : Ctx → ℕ) :
    SumQuery Ctx N → List Bool :=
  fun p => pairBitEnc eCtx natEnc p.val

/-- Loop state `(ctx, ((i, nLim), acc))` with `nLim = N ctx` and `i ≤ nLim`. -/
abbrev SumLoopRaw (Ctx : Type) := Ctx × ((ℕ × ℕ) × ℤ)

abbrev sumLoopRawEnc {Ctx : Type} (eCtx : Ctx → List Bool) : SumLoopRaw Ctx → List Bool :=
  pairBitEnc eCtx (pairBitEnc nat2Enc intBitEnc)

abbrev SumLoopSt (Ctx : Type) (N : Ctx → ℕ) :=
  { s : SumLoopRaw Ctx // s.2.1.2 = N s.1 ∧ s.2.1.1 ≤ N s.1 }

def sumLoopEnc {Ctx : Type} (eCtx : Ctx → List Bool) (N : Ctx → ℕ) :
    SumLoopSt Ctx N → List Bool :=
  fun s => sumLoopRawEnc eCtx s.val

private lemma natEnc_len_mul_two_pow (a b : ℕ) :
    (natEnc (a * 2 ^ b)).length ≤ (natEnc a).length + b + 2 := by
  by_cases ha : a = 0
  · simp [ha, natEnc_length_zero]
  · have hlt : a * 2 ^ b < 2 ^ ((natEnc a).length + b) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (lt_two_pow_natEnc_length a) (Nat.two_pow_pos b)
    have hpos : a * 2 ^ b ≠ 0 := Nat.mul_ne_zero ha (Nat.ne_of_gt (Nat.two_pow_pos b))
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hpos).mpr hlt
    have h1 := natEnc_length_le_log2_add_one (a * 2 ^ b)
    omega

private lemma intBitEnc_len_of_natAbs_le_add_mul_two_pow {z : ℤ} {a k B : ℕ}
    (h : z.natAbs ≤ a + k * 2 ^ B) :
    (intBitEnc z).length ≤ (natEnc a).length + (natEnc k).length + B + 5 := by
  rw [intBitEnc_length]
  have h1 := natEnc_length_mono h
  have h2 := natEnc_length_add_le a (k * 2 ^ B)
  have h3 := natEnc_len_mul_two_pow k B
  omega

private lemma natAbs_lt_two_pow_of_intBitEnc_le {z : ℤ} {B : ℕ}
    (h : (intBitEnc z).length ≤ B) : z.natAbs < 2 ^ B := by
  rw [intBitEnc_length] at h
  exact lt_of_lt_of_le (lt_two_pow_natEnc_length z.natAbs)
    (Nat.pow_le_pow_right (by decide) (by omega))

private noncomputable def ptmSumDone {Ctx : Type} (eCtx : Ctx → List Bool) :
    PTM2 (sumLoopRawEnc eCtx) boolBitEnc (fun s => decide (s.2.1.2 ≤ s.2.1.1)) :=
  let mIN := (PTM2.snd eCtx (pairBitEnc nat2Enc intBitEnc)).comp (PTM2.fst nat2Enc intBitEnc)
  let mI := mIN.comp (PTM2.fst natEnc natEnc)
  let mN := mIN.comp (PTM2.snd natEnc natEnc)
  (mN.pair mI).comp PTM2.natLe

private noncomputable def ptmSumQry {Ctx : Type} (eCtx : Ctx → List Bool) :
    PTM2 (sumLoopRawEnc eCtx) (pairBitEnc eCtx natEnc)
      (fun s => (s.1, if decide (s.2.1.1 < s.2.1.2) then s.2.1.1 else 0)) :=
  let mCtx := PTM2.fst eCtx (pairBitEnc nat2Enc intBitEnc)
  let mIN := (PTM2.snd eCtx (pairBitEnc nat2Enc intBitEnc)).comp (PTM2.fst nat2Enc intBitEnc)
  let mI := mIN.comp (PTM2.fst natEnc natEnc)
  let mN := mIN.comp (PTM2.snd natEnc natEnc)
  let mIdx := ((mI.pair mN).comp PTM2.natLt).cond mI (PTM2.const (sumLoopRawEnc eCtx) natEnc 0)
  mCtx.pair mIdx

private noncomputable def ptmSumExit {Ctx : Type} (eCtx : Ctx → List Bool) :
    PTM2 (sumLoopRawEnc eCtx) (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc) (fun s => Sum.inr s.2.2) :=
  ((PTM2.snd eCtx (pairBitEnc nat2Enc intBitEnc)).comp (PTM2.snd nat2Enc intBitEnc)).comp
    (PTM2.inr (sumLoopRawEnc eCtx) intBitEnc)

private noncomputable def ptmSumPost {Ctx : Type} (eCtx : Ctx → List Bool) :
    PTM2 (pairBitEnc (sumLoopRawEnc eCtx) intBitEnc)
      (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc)
      (fun p => Sum.inl (p.1.1, ((p.1.2.1.1 + 1, p.1.2.1.2), p.1.2.2 + p.2))) :=
  let peSt := sumLoopRawEnc eCtx
  let mSt := PTM2.fst peSt intBitEnc
  let mVal := PTM2.snd peSt intBitEnc
  let mCtx := mSt.comp (PTM2.fst eCtx (pairBitEnc nat2Enc intBitEnc))
  let mRest := mSt.comp (PTM2.snd eCtx (pairBitEnc nat2Enc intBitEnc))
  let mIN := mRest.comp (PTM2.fst nat2Enc intBitEnc)
  let mI := mIN.comp (PTM2.fst natEnc natEnc)
  let mN := mIN.comp (PTM2.snd natEnc natEnc)
  let mAcc := mRest.comp (PTM2.snd nat2Enc intBitEnc)
  (mCtx.pair (((mI.comp (PTM2.addConst 1)).pair mN).pair ((mAcc.pair mVal).comp PTM2.intAdd))).comp
    (PTM2.inl peSt intBitEnc)

private noncomputable def ptmSumMkInit {Ctx : Type} (eCtx : Ctx → List Bool) :
    PTM2 (pairBitEnc eCtx natEnc) (sumLoopRawEnc eCtx) (fun p => (p.1, ((0, p.2), (0 : ℤ)))) :=
  let mC := PTM2.fst eCtx natEnc
  let mN := PTM2.snd eCtx natEnc
  let m0 := PTM2.const (pairBitEnc eCtx natEnc) natEnc 0
  let mZ := PTM2.const (pairBitEnc eCtx natEnc) intBitEnc (0 : ℤ)
  mC.pair ((m0.pair mN).pair mZ)

attribute [irreducible] ptmSumDone ptmSumQry ptmSumExit ptmSumPost ptmSumMkInit

private lemma fin_sum_split_first {n : ℕ} (f : Fin (n + 1) → ℤ) :
    ∑ i : Fin (n + 1), f i = f ⟨0, Nat.succ_pos n⟩ + ∑ j : Fin n, f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ :=
  Fin.sum_univ_succ f

private def sumLoopClamp {Ctx : Type} {N : Ctx → ℕ} (hN_pos : ∀ c, 1 ≤ N c)
    (s : SumLoopSt Ctx N) : SumQuery Ctx N :=
  if h : s.val.2.1.1 < s.val.2.1.2 then ⟨(s.val.1, s.val.2.1.1), by rw [← s.property.1]; exact h⟩
  else ⟨(s.val.1, 0), hN_pos s.val.1⟩

private def sumLoopStepFn {Ctx : Type} {N : Ctx → ℕ} (hN_pos : ∀ c, 1 ≤ N c)
    (termFn : SumQuery Ctx N → ℤ) (s : SumLoopSt Ctx N) : SumLoopSt Ctx N ⊕ ℤ :=
  if h : s.val.2.1.2 ≤ s.val.2.1.1 then .inr s.val.2.2
  else .inl ⟨(s.val.1, ((s.val.2.1.1 + 1, s.val.2.1.2), s.val.2.2 + termFn (sumLoopClamp hN_pos s))),
    ⟨s.property.1, by dsimp only; have := s.property.1; omega⟩⟩

private lemma sumLoopStep_exists {Ctx : Type} (eCtx : Ctx → List Bool)
    (size : Ctx → ℕ)
    (N : Ctx → ℕ) (hN_pos : ∀ c, 1 ≤ N c)
    (termFn : SumQuery Ctx N → ℤ)
    (M_term : TM2Spec (sumQueryEnc eCtx N) intBitEnc termFn)
    (c_t : ℝ) (A_t d_t A_s d_s : ℕ)
    (hTerm : ∀ q : SumQuery Ctx N,
      (M_term.timeOf q : ℝ) ≤ (A_t : ℝ) * (size q.val.1 : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) ∧
      M_term.spaceOf q ≤ A_s * (size q.val.1) ^ d_s) :
    ∃ (mStep : TM2Spec (sumLoopEnc eCtx N) (sumBitEnc (sumLoopEnc eCtx N) intBitEnc)
        (sumLoopStepFn hN_pos termFn))
      (Cst dst : ℕ), 1 ≤ dst ∧
      ∀ (s : SumLoopSt Ctx N) (B : ℕ),
        1 ≤ B →
        (sumLoopEnc eCtx N s).length + 1 ≤ B →
        A_s * (size s.val.1) ^ d_s ≤ B →
        mStep.timeOf s ≤ Cst * B ^ dst * expBudget c_t A_t d_t (size s.val.1) ∧
        mStep.spaceOf s ≤ Cst * B ^ dst := by
  let clampFn := sumLoopClamp hN_pos
  let stepFn := sumLoopStepFn hN_pos termFn
  let mDone : TM2Spec (sumLoopEnc eCtx N) boolBitEnc (fun s => decide (s.val.2.1.2 ≤ s.val.2.1.1)) :=
    { tm := (ptmSumDone eCtx).spec.tm, inputAlphabet := (ptmSumDone eCtx).spec.inputAlphabet,
      outputAlphabet := (ptmSumDone eCtx).spec.outputAlphabet,
      timeOf := fun s => (ptmSumDone eCtx).spec.timeOf s.val,
      spaceOf := fun s => (ptmSumDone eCtx).spec.spaceOf s.val,
      runs := fun s => (ptmSumDone eCtx).spec.runs s.val }
  let mQry : TM2Spec (sumLoopEnc eCtx N) (sumQueryEnc eCtx N) clampFn :=
    { tm := (ptmSumQry eCtx).spec.tm, inputAlphabet := (ptmSumQry eCtx).spec.inputAlphabet,
      outputAlphabet := (ptmSumQry eCtx).spec.outputAlphabet,
      timeOf := fun s => (ptmSumQry eCtx).spec.timeOf s.val,
      spaceOf := fun s => (ptmSumQry eCtx).spec.spaceOf s.val,
      runs := fun s => by
        have hr := (ptmSumQry eCtx).spec.runs s.val
        have henc : pairBitEnc eCtx natEnc (s.val.1, if decide (s.val.2.1.1 < s.val.2.1.2) then s.val.2.1.1 else 0) =
            sumQueryEnc eCtx N (clampFn s) := by
          dsimp only [clampFn, sumLoopClamp, sumQueryEnc]; by_cases h : s.val.2.1.1 < s.val.2.1.2 <;> simp [h]
        rwa [henc] at hr }
  let mExitRaw : TM2Spec (sumLoopEnc eCtx N) (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc) (fun s => Sum.inr s.val.2.2) :=
    { tm := (ptmSumExit eCtx).spec.tm, inputAlphabet := (ptmSumExit eCtx).spec.inputAlphabet,
      outputAlphabet := (ptmSumExit eCtx).spec.outputAlphabet,
      timeOf := fun s => (ptmSumExit eCtx).spec.timeOf s.val,
      spaceOf := fun s => (ptmSumExit eCtx).spec.spaceOf s.val,
      runs := fun s => (ptmSumExit eCtx).spec.runs s.val }
  let mWithVal := TM2Spec.pair (TM2Spec.id (sumLoopEnc eCtx N)) (TM2Spec.comp mQry M_term)
  let mPostRaw : TM2Spec (pairBitEnc (sumLoopEnc eCtx N) intBitEnc)
      (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc)
      (fun p => Sum.inl (p.1.val.1, ((p.1.val.2.1.1 + 1, p.1.val.2.1.2), p.1.val.2.2 + p.2))) :=
    { tm := (ptmSumPost eCtx).spec.tm, inputAlphabet := (ptmSumPost eCtx).spec.inputAlphabet,
      outputAlphabet := (ptmSumPost eCtx).spec.outputAlphabet,
      timeOf := fun p => (ptmSumPost eCtx).spec.timeOf (p.1.val, p.2),
      spaceOf := fun p => (ptmSumPost eCtx).spec.spaceOf (p.1.val, p.2),
      runs := fun p => (ptmSumPost eCtx).spec.runs (p.1.val, p.2) }
  let mBodyRaw := TM2Spec.comp mWithVal mPostRaw
  let mCondRaw := TM2Spec.cond mDone mExitRaw mBodyRaw
  let mStep : TM2Spec (sumLoopEnc eCtx N) (sumBitEnc (sumLoopEnc eCtx N) intBitEnc) stepFn :=
    { tm := mCondRaw.tm, inputAlphabet := mCondRaw.inputAlphabet, outputAlphabet := mCondRaw.outputAlphabet,
      timeOf := mCondRaw.timeOf, spaceOf := mCondRaw.spaceOf,
      runs := fun s => by
        have hr := mCondRaw.runs s
        have henc : sumBitEnc (sumLoopRawEnc eCtx) intBitEnc
            (if decide (s.val.2.1.2 ≤ s.val.2.1.1) then .inr s.val.2.2
             else .inl (s.val.1, ((s.val.2.1.1 + 1, s.val.2.1.2), s.val.2.2 + termFn (clampFn s)))) =
            sumBitEnc (sumLoopEnc eCtx N) intBitEnc (stepFn s) := by
          dsimp only [stepFn, sumLoopStepFn, clampFn]; by_cases h : s.val.2.1.2 ≤ s.val.2.1.1 <;> simp [h, sumBitEnc, sumLoopEnc]
        rwa [henc] at hr }
  rcases (ptmSumDone eCtx).poly with ⟨Cd, dd, hDb⟩
  rcases (ptmSumQry eCtx).poly with ⟨Cq, dq, hQb⟩
  rcases (ptmSumExit eCtx).poly with ⟨Ce, de, hEb⟩
  rcases (ptmSumPost eCtx).poly with ⟨Cp, dp, hPb⟩
  set dst := max 1 (max dd (max dq (max de dp)))
  set Cst := 80 * (Cd + Cq + Ce + Cp * 4 ^ dp + 50)
  refine ⟨mStep, Cst, dst, le_max_left _ _, fun s B hB1 hSL hAsB => ?_⟩
  have hEB1 : 1 ≤ expBudget c_t A_t d_t (size s.val.1) := by unfold expBudget; omega
  have hB_pow : ∀ d ≤ dst, B ^ d ≤ B ^ dst := fun d hd => Nat.pow_le_pow_right hB1 hd
  have hBD : B ≤ B ^ dst := by simpa only [pow_one] using hB_pow 1 (le_max_left _ _)
  have h1D : 1 ≤ B ^ dst := one_le_pow₀ hB1
  have hTerm_t : M_term.timeOf (clampFn s) ≤ expBudget c_t A_t d_t (size s.val.1) := by
    have h1 := (hTerm (clampFn s)).1
    have hsz : (clampFn s).val.1 = s.val.1 := by dsimp only [clampFn, sumLoopClamp]; split_ifs <;> rfl
    rw [hsz] at h1
    have h2 : (M_term.timeOf (clampFn s) : ℝ) ≤ (expBudget c_t A_t d_t (size s.val.1) : ℝ) := by
      unfold expBudget
      have := Nat.le_ceil ((A_t : ℝ) * (size s.val.1 : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (size s.val.1 : ℝ) / Real.sqrt (Real.log (size s.val.1 : ℝ))))
      push_cast; linarith
    exact Nat.cast_le.mp h2
  have hTerm_s : M_term.spaceOf (clampFn s) ≤ B := by
    have h1 := (hTerm (clampFn s)).2
    have hsz : (clampFn s).val.1 = s.val.1 := by dsimp only [clampFn, sumLoopClamp]; split_ifs <;> rfl
    rw [hsz] at h1; omega
  have hVal_l : (intBitEnc (termFn (clampFn s))).length ≤ B :=
    le_trans (tm2Spec_output_length_le_spaceOf M_term (clampFn s)) hTerm_s
  have hD_t : mDone.timeOf s ≤ Cd * B ^ dst :=
    le_trans (hDb s.val).1 (Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left hSL dd) (hB_pow dd (by omega))))
  have hD_s : mDone.spaceOf s ≤ Cd * B ^ dst :=
    le_trans (hDb s.val).2 (Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left hSL dd) (hB_pow dd (by omega))))
  have hQ_t : mQry.timeOf s ≤ Cq * B ^ dst :=
    le_trans (hQb s.val).1 (Nat.mul_le_mul_left Cq (le_trans (Nat.pow_le_pow_left hSL dq) (hB_pow dq (by omega))))
  have hQ_s : mQry.spaceOf s ≤ Cq * B ^ dst :=
    le_trans (hQb s.val).2 (Nat.mul_le_mul_left Cq (le_trans (Nat.pow_le_pow_left hSL dq) (hB_pow dq (by omega))))
  have hQ_o : (sumQueryEnc eCtx N (clampFn s)).length ≤ Cq * B ^ dst :=
    le_trans (tm2Spec_output_length_le_spaceOf mQry s) hQ_s
  have hE_t : mExitRaw.timeOf s ≤ Ce * B ^ dst :=
    le_trans (hEb s.val).1 (Nat.mul_le_mul_left Ce (le_trans (Nat.pow_le_pow_left hSL de) (hB_pow de (by omega))))
  have hE_s : mExitRaw.spaceOf s ≤ Ce * B ^ dst :=
    le_trans (hEb s.val).2 (Nat.mul_le_mul_left Ce (le_trans (Nat.pow_le_pow_left hSL de) (hB_pow de (by omega))))
  have hWV_l : (pairBitEnc (sumLoopEnc eCtx N) intBitEnc (s, termFn (clampFn s))).length + 1 ≤ 4 * B := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hP_pow : ((pairBitEnc (sumLoopEnc eCtx N) intBitEnc (s, termFn (clampFn s))).length + 1) ^ dp ≤
      4 ^ dp * B ^ dst := by
    calc _ ≤ (4 * B) ^ dp := Nat.pow_le_pow_left hWV_l dp
      _ = 4 ^ dp * B ^ dp := mul_pow 4 B dp
      _ ≤ 4 ^ dp * B ^ dst := Nat.mul_le_mul_left _ (hB_pow dp (by omega))
  have hP_t : mPostRaw.timeOf (s, termFn (clampFn s)) ≤ Cp * 4 ^ dp * B ^ dst := by
    simpa only [mul_assoc] using le_trans (hPb (s.val, termFn (clampFn s))).1 (Nat.mul_le_mul_left Cp hP_pow)
  have hP_s : mPostRaw.spaceOf (s, termFn (clampFn s)) ≤ Cp * 4 ^ dp * B ^ dst := by
    simpa only [mul_assoc] using le_trans (hPb (s.val, termFn (clampFn s))).2 (Nat.mul_le_mul_left Cp hP_pow)
  have hP_o : (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc
      (Sum.inl (s.val.1, ((s.val.2.1.1 + 1, s.val.2.1.2), s.val.2.2 + termFn (clampFn s))))).length ≤
      Cp * 4 ^ dp * B ^ dst :=
    le_trans (tm2Spec_output_length_le_spaceOf mPostRaw (s, termFn (clampFn s))) hP_s
  have hE_o : (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc (Sum.inr s.val.2.2)).length ≤ Ce * B ^ dst :=
    le_trans (tm2Spec_output_length_le_spaceOf mExitRaw s) hE_s
  have hQM_t : (TM2Spec.comp mQry M_term).timeOf s ≤
      2 * (Cq * B ^ dst) + 2 * expBudget c_t A_t d_t (size s.val.1) + 4 * (Cq * B ^ dst) + 4 * B + 4 * B + 18 := by
    rw [tm2Spec_comp_timeOf]; omega
  have hQM_s : (TM2Spec.comp mQry M_term).spaceOf s ≤ 2 * (Cq * B ^ dst) + 5 * B + 1 := by
    have := tm2Spec_comp_spaceOf_le mQry M_term s; omega
  have hWV_t : mWithVal.timeOf s ≤
      4 * expBudget c_t A_t d_t (size s.val.1) + 12 * (Cq * B ^ dst) + 40 * B + 80 := by
    dsimp only [mWithVal]; rw [tm2Spec_pair_timeOf, tm2Spec_id_timeOf]; omega
  have hWV_s : mWithVal.spaceOf s ≤ 2 * (Cq * B ^ dst) + 16 * B + 5 := by
    have h := tm2Spec_pair_spaceOf_le (TM2Spec.id (sumLoopEnc eCtx N)) (TM2Spec.comp mQry M_term) s
    dsimp only [mWithVal]; rw [tm2Spec_id_spaceOf] at h; omega
  have hBody_t : mBodyRaw.timeOf s ≤
      8 * expBudget c_t A_t d_t (size s.val.1) + 24 * (Cq * B ^ dst) + 6 * (Cp * 4 ^ dp * B ^ dst) + 100 * B + 200 := by
    dsimp only [mBodyRaw]; rw [tm2Spec_comp_timeOf]; dsimp only; omega
  have hBody_s : mBodyRaw.spaceOf s ≤ 2 * (Cq * B ^ dst) + 3 * (Cp * 4 ^ dp * B ^ dst) + 24 * B + 10 := by
    have h := tm2Spec_comp_spaceOf_le mWithVal mPostRaw s; dsimp only [mBodyRaw] at ⊢; dsimp only at h; omega
  have hOutCond_l : (sumBitEnc (sumLoopRawEnc eCtx) intBitEnc
      (if decide (s.val.2.1.2 ≤ s.val.2.1.1) then .inr s.val.2.2
       else .inl (s.val.1, ((s.val.2.1.1 + 1, s.val.2.1.2), s.val.2.2 + termFn (clampFn s))))).length ≤
      Ce * B ^ dst + Cp * 4 ^ dp * B ^ dst := by
    split_ifs <;> omega
  have hCond_t := tm2Spec_cond_timeOf mDone mExitRaw mBodyRaw s
  have hCond_s := tm2Spec_cond_spaceOf_le mDone mExitRaw mBodyRaw s
  dsimp only at hCond_t hCond_s
  have hCst_eq : Cst * B ^ dst = 80 * (Cd * B ^ dst) + 80 * (Cq * B ^ dst) +
      80 * (Ce * B ^ dst) + 80 * (Cp * 4 ^ dp * B ^ dst) + 4000 * B ^ dst := by
    dsimp only [Cst]; ring
  have hSplit : Cst * B ^ dst * expBudget c_t A_t d_t (size s.val.1) =
      (Cst - 20) * B ^ dst * expBudget c_t A_t d_t (size s.val.1) +
      20 * B ^ dst * expBudget c_t A_t d_t (size s.val.1) := by
    have : 20 ≤ Cst := by dsimp only [Cst]; omega
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel this]
  have h20 : 16 * expBudget c_t A_t d_t (size s.val.1) ≤
      20 * B ^ dst * expBudget c_t A_t d_t (size s.val.1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hRest : (Cst - 20) * B ^ dst ≤ (Cst - 20) * B ^ dst * expBudget c_t A_t d_t (size s.val.1) :=
    Nat.le_mul_of_pos_right _ hEB1
  have hCst20 : (Cst - 20) * B ^ dst + 20 * B ^ dst = Cst * B ^ dst := by
    have : 20 ≤ Cst := by dsimp only [Cst]; omega
    rw [← Nat.add_mul, Nat.sub_add_cancel this]
  have hBranchT : (if decide (s.val.2.1.2 ≤ s.val.2.1.1) then mExitRaw.timeOf s else mBodyRaw.timeOf s) ≤
      mExitRaw.timeOf s + mBodyRaw.timeOf s := by split_ifs <;> omega
  have hBranchS : (if decide (s.val.2.1.2 ≤ s.val.2.1.1) then mExitRaw.spaceOf s else mBodyRaw.spaceOf s) ≤
      mExitRaw.spaceOf s + mBodyRaw.spaceOf s := by split_ifs <;> omega
  constructor
  · change mCondRaw.timeOf s ≤ _; dsimp only [mCondRaw]; rw [hCond_t]; omega
  · change mCondRaw.spaceOf s ≤ _; dsimp only [mCondRaw]; omega

/-- **Generic Subexponential `ℤ`-Summation Loop**: iterates any subexponential-time,
polynomial-space `M_term` over `i = 0 .. N c - 1` (with `1 ≤ N c ≤ poly(size c)`) to compute
`∑ i : Fin (N c), termFn ⟨(c, i.val), i.isLt⟩`. -/
theorem subexp_sumLoop_tm2
    {Ctx : Type} {eCtx : Ctx → List Bool} (size : Ctx → ℕ)
    (hSize : ∀ c, 2 ≤ size c)
    {cIn dIn : ℕ} (hIn : ∀ c, (eCtx c).length ≤ cIn * (size c) ^ dIn)
    (N : Ctx → ℕ) (hN_pos : ∀ c, 1 ≤ N c)
    {cN dN : ℕ} (hN_le : ∀ c, N c ≤ cN * (size c) ^ dN)
    (M_N : TM2Spec eCtx natEnc N) (hMN : PolySize size M_N)
    (termFn : SumQuery Ctx N → ℤ)
    (M_term : TM2Spec (sumQueryEnc eCtx N) intBitEnc termFn)
    {c_t : ℝ} {A_t d_t A_s d_s : ℕ}
    (hc : 0 < c_t) (hAt : 1 ≤ A_t) (hAs : 1 ≤ A_s)
    (hTerm : ∀ q : SumQuery Ctx N,
      (M_term.timeOf q : ℝ) ≤ (A_t : ℝ) * (size q.val.1 : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) ∧
      M_term.spaceOf q ≤ A_s * (size q.val.1) ^ d_s) :
    ∃ (M_sum : TM2Spec eCtx intBitEnc (fun c => ∑ i : Fin (N c), termFn ⟨(c, i.val), i.isLt⟩))
      (A_t' d_t' A_s' d_s' : ℕ),
      1 ≤ A_t' ∧ 1 ≤ A_s' ∧
      ∀ c : Ctx,
        (M_sum.timeOf c : ℝ) ≤ (A_t' : ℝ) * (size c : ℝ) ^ d_t' *
          (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) ∧
        M_sum.spaceOf c ≤ A_s' * (size c) ^ d_s' := by
  let clampFn := sumLoopClamp hN_pos
  let stepFn := sumLoopStepFn hN_pos termFn
  let finalFn : SumLoopSt Ctx N → ℤ := fun s =>
    s.val.2.2 + ∑ i : Fin (N s.val.1 - s.val.2.1.1), termFn ⟨(s.val.1, s.val.2.1.1 + i.val), by dsimp only; have := i.isLt; omega⟩
  obtain ⟨mStep, Cst, dst, _hdst1, hSt⟩ :=
    sumLoopStep_exists eCtx size N hN_pos termFn M_term c_t A_t d_t A_s d_s hTerm
  -- 3. `tmLoopBounded` with bit-length invariant on `acc.natAbs ≤ s0.acc.natAbs + (i - i0) * 2^B_term`.
  let B_term : Ctx → ℕ := fun c => A_s * (size c) ^ d_s
  let B0 : SumLoopSt Ctx N → ℕ := fun s0 =>
    4 * (sumLoopEnc eCtx N s0).length + 10 * (natEnc (N s0.val.1)).length + 4 * B_term s0.val.1 + 80
  let stepT : SumLoopSt Ctx N → ℕ := fun s0 =>
    6 * Cst * (B0 s0) ^ dst * expBudget c_t A_t d_t (size s0.val.1) + 40 * B0 s0 + 40
  let stepS : SumLoopSt Ctx N → ℕ := fun s0 =>
    Cst * (B0 s0) ^ dst + 8 * B0 s0 + 20
  let M_loop : TM2Spec (sumLoopEnc eCtx N) intBitEnc finalFn :=
    tmLoopBounded finalFn mStep
      (fun s0 => (N s0.val.1 - s0.val.2.1.1 + 1) * stepT s0) stepS
      (fun s0 => by
        refine loopTrace_of_measure_le
          (fun s : SumLoopSt Ctx N =>
            s.val.1 = s0.val.1 ∧
            s0.val.2.1.1 ≤ s.val.2.1.1 ∧
            s.val.2.2.natAbs ≤ s0.val.2.2.natAbs + (s.val.2.1.1 - s0.val.2.1.1) * 2 ^ B_term s0.val.1)
          (fun s => N s.val.1 - s.val.2.1.1) finalFn
          (N s0.val.1 - s0.val.2.1.1 + 1) (stepT s0) (stepS s0)
          (fun s ⟨hcEq, hiLe, hAbs⟩ => by
            have hB1 : 1 ≤ B0 s0 := by dsimp only [B0]; omega
            have hILen : (natEnc s.val.2.1.1).length ≤ (natEnc (N s0.val.1)).length :=
              natEnc_length_mono (by rw [← hcEq]; exact s.property.2)
            have hNLen : (natEnc s.val.2.1.2).length = (natEnc (N s0.val.1)).length := by
              rw [s.property.1, hcEq]
            have hAcc0Len : (intBitEnc s0.val.2.2).length = (natEnc s0.val.2.2.natAbs).length + 1 :=
              intBitEnc_length s0.val.2.2
            have hAccLen : (intBitEnc s.val.2.2).length ≤ (intBitEnc s0.val.2.2).length +
                (natEnc (N s0.val.1)).length + B_term s0.val.1 + 5 := by
              have h1 : s.val.2.2.natAbs ≤ s0.val.2.2.natAbs + N s0.val.1 * 2 ^ B_term s0.val.1 :=
                le_trans hAbs (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := s.property.2; rw [hcEq] at this; omega)) _)
              have h2 := intBitEnc_len_of_natAbs_le_add_mul_two_pow h1
              omega
            have hCtx0 : (eCtx s0.val.1).length + (intBitEnc s0.val.2.2).length ≤ (sumLoopEnc eCtx N s0).length := by
              simp only [sumLoopEnc, sumLoopRawEnc, pairBitEnc_length, nat2Enc]; omega
            have hSL : (sumLoopEnc eCtx N s).length + 1 ≤ B0 s0 := by
              simp only [sumLoopEnc, sumLoopRawEnc, pairBitEnc_length, nat2Enc, hcEq, hNLen]
              dsimp only [B0]; omega
            have hAs : A_s * (size s.val.1) ^ d_s ≤ B0 s0 := by
              rw [hcEq]; dsimp only [B0, B_term]; omega
            have hcost := hSt s (B0 s0) hB1 hSL hAs
            rw [hcEq] at hcost
            have hOut : (match stepFn s with
                | .inl x' => (sumLoopEnc eCtx N x').length
                | .inr b => (intBitEnc b).length) ≤ 4 * B0 s0 := by
              dsimp only [stepFn, sumLoopStepFn]
              split_ifs with hd
              · dsimp only; simp only [sumLoopEnc, sumLoopRawEnc, pairBitEnc_length] at hSL; omega
              · dsimp only
                have hTermLen : (intBitEnc (termFn (clampFn s))).length ≤ B_term s0.val.1 := by
                  have h1 := tm2Spec_output_length_le_spaceOf M_term (clampFn s)
                  have h2 := (hTerm (clampFn s)).2
                  have hsz : (clampFn s).val.1 = s0.val.1 := by
                    dsimp only [clampFn, sumLoopClamp]; split_ifs <;> exact hcEq
                  rw [hsz] at h2; exact le_trans h1 h2
                have hValLt : (termFn (clampFn s)).natAbs < 2 ^ B_term s0.val.1 :=
                  natAbs_lt_two_pow_of_intBitEnc_le hTermLen
                have hAddAbs : (s.val.2.2 + termFn (clampFn s)).natAbs ≤
                    s0.val.2.2.natAbs + (N s0.val.1) * 2 ^ B_term s0.val.1 := by
                  have htri := Int.natAbs_add_le s.val.2.2 (termFn (clampFn s))
                  have hleN : (s.val.2.1.1 - s0.val.2.1.1) + 1 ≤ N s0.val.1 := by
                    have := s.property.1; rw [hcEq] at this; omega
                  have hmul : ((s.val.2.1.1 - s0.val.2.1.1) + 1) * 2 ^ B_term s0.val.1 ≤
                      N s0.val.1 * 2 ^ B_term s0.val.1 := Nat.mul_le_mul_right _ hleN
                  rw [Nat.add_mul, one_mul] at hmul; omega
                have hAcc' : (intBitEnc (s.val.2.2 + termFn (clampFn s))).length ≤
                    (intBitEnc s0.val.2.2).length + (natEnc (N s0.val.1)).length + B_term s0.val.1 + 5 := by
                  have h2 := intBitEnc_len_of_natAbs_le_add_mul_two_pow hAddAbs
                  omega
                have hI' : (natEnc (s.val.2.1.1 + 1)).length ≤ (natEnc (N s0.val.1)).length :=
                  natEnc_length_mono (by have := s.property.1; rw [hcEq] at this; omega)
                have hL1 : (sumLoopEnc eCtx N
                    ⟨(s.val.1, ((s.val.2.1.1 + 1, s.val.2.1.2), s.val.2.2 + termFn (clampFn s))),
                      ⟨s.property.1, by dsimp only; have := s.property.1; omega⟩⟩).length =
                    2 * (eCtx s0.val.1).length + 4 * (natEnc (s.val.2.1.1 + 1)).length +
                    2 * (natEnc (N s0.val.1)).length + (intBitEnc (s.val.2.2 + termFn (clampFn s))).length + 8 := by
                  simp only [sumLoopEnc, sumLoopRawEnc, pairBitEnc_length, nat2Enc, hcEq, hNLen]; ring
                rw [hL1]; dsimp only [B0]; omega
            have hOutInr : ∀ b, sumLoopStepFn hN_pos termFn s = .inr b → (intBitEnc b).length ≤ 4 * B0 s0 := by
              intro b hb; have := hOut; dsimp only [stepFn] at this; rw [hb] at this; exact this
            have hOutInl : ∀ x', sumLoopStepFn hN_pos termFn s = .inl x' → (sumLoopEnc eCtx N x').length ≤ 4 * B0 s0 := by
              intro x' hx'; have := hOut; dsimp only [stepFn] at this; rw [hx'] at this; exact this
            have h6 : 6 * Cst * (B0 s0) ^ dst * expBudget c_t A_t d_t (size s0.val.1) =
                6 * (Cst * (B0 s0) ^ dst * expBudget c_t A_t d_t (size s0.val.1)) := by ring
            refine ⟨?_, ?_, ?_⟩
            · cases hst : sumLoopStepFn hN_pos termFn s with
              | inl x' => have := hOutInl x' hst; dsimp only [stepT]; omega
              | inr b => have := hOutInr b hst; dsimp only [stepT]; omega
            · cases hst : sumLoopStepFn hN_pos termFn s with
              | inl x' => have := hOutInl x' hst; dsimp only [stepS]; omega
              | inr b => have := hOutInr b hst; dsimp only [stepS]; omega
            by_cases hdone : s.val.2.1.2 ≤ s.val.2.1.1
            · have hstEq : sumLoopStepFn hN_pos termFn s = .inr s.val.2.2 := by dsimp only [sumLoopStepFn]; simp [hdone]
              rw [hstEq]; dsimp only
              have heq : s.val.2.1.1 = N s.val.1 := by have := s.property.1; have := s.property.2; omega
              dsimp only [finalFn]; simp [heq]
            · have hlt : s.val.2.1.1 < N s.val.1 := by have := s.property.1; omega
              let sNext : SumLoopSt Ctx N :=
                ⟨(s.val.1, ((s.val.2.1.1 + 1, s.val.2.1.2), s.val.2.2 + termFn (clampFn s))),
                  ⟨s.property.1, by dsimp only; have := s.property.1; omega⟩⟩
              have hstEq : sumLoopStepFn hN_pos termFn s = .inl sNext := by dsimp only [sumLoopStepFn, sNext, clampFn]; simp [hdone]
              rw [hstEq]; dsimp only
              have hclamp : clampFn s = ⟨(s.val.1, s.val.2.1.1), hlt⟩ := by
                dsimp only [clampFn, sumLoopClamp]
                have hlt' : s.val.2.1.1 < s.val.2.1.2 := by omega
                simp [hlt']
              have hTermLen : (intBitEnc (termFn (clampFn s))).length ≤ B_term s0.val.1 := by
                have h1 := tm2Spec_output_length_le_spaceOf M_term (clampFn s)
                have h2 := (hTerm (clampFn s)).2
                have hsz : (clampFn s).val.1 = s0.val.1 := by rw [hclamp]; exact hcEq
                rw [hsz] at h2; exact le_trans h1 h2
              have hValLt : (termFn (clampFn s)).natAbs < 2 ^ B_term s0.val.1 :=
                natAbs_lt_two_pow_of_intBitEnc_le hTermLen
              have hAbs' : (s.val.2.2 + termFn (clampFn s)).natAbs ≤
                  s0.val.2.2.natAbs + (s.val.2.1.1 + 1 - s0.val.2.1.1) * 2 ^ B_term s0.val.1 := by
                have htri := Int.natAbs_add_le s.val.2.2 (termFn (clampFn s))
                have hsub : s.val.2.1.1 + 1 - s0.val.2.1.1 = (s.val.2.1.1 - s0.val.2.1.1) + 1 := by omega
                rw [hsub, Nat.add_mul, one_mul]; omega
              have hFin' : finalFn sNext = finalFn s := by
                dsimp only [finalFn, sNext]
                set k := N s.val.1 - (s.val.2.1.1 + 1)
                have hk : N s.val.1 - s.val.2.1.1 = k + 1 := by omega
                have hsplit : ∑ i : Fin (N s.val.1 - s.val.2.1.1), termFn ⟨(s.val.1, s.val.2.1.1 + i.val), by dsimp only; have := i.isLt; omega⟩ =
                    termFn ⟨(s.val.1, s.val.2.1.1), hlt⟩ +
                    ∑ j : Fin k, termFn ⟨(s.val.1, (s.val.2.1.1 + 1) + j.val), by dsimp only; have := j.isLt; omega⟩ := by
                  have heq := Fin.sum_univ_succ (n := k) (fun i : Fin (k + 1) =>
                    termFn ⟨(s.val.1, s.val.2.1.1 + i.val), by dsimp only; have := i.isLt; omega⟩)
                  have hcast : ∑ i : Fin (N s.val.1 - s.val.2.1.1), termFn ⟨(s.val.1, s.val.2.1.1 + i.val), by dsimp only; have := i.isLt; omega⟩ =
                      ∑ i : Fin (k + 1), termFn ⟨(s.val.1, s.val.2.1.1 + i.val), by dsimp only; have := i.isLt; omega⟩ := by
                    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
                      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
                  rw [hcast, heq]
                  exact congrArg₂ (· + ·)
                    (congrArg termFn (Subtype.ext (Prod.ext rfl (Nat.add_zero _))))
                    (Finset.sum_congr rfl fun j _ =>
                      congrArg termFn (Subtype.ext (Prod.ext rfl (by simp only [Fin.val_succ]; omega))))
                rw [hsplit, hclamp]; ring
              exact ⟨⟨hcEq, by dsimp only [sNext]; omega, hAbs'⟩, hFin', by dsimp only [sNext]; omega⟩)
          s0 ⟨rfl, le_rfl, by simp⟩ (le_rfl))
  -- 4. Build initializer `c ↦ initSt c = ⟨(c, ((0, N c), 0)), ⟨rfl, Nat.zero_le _⟩⟩` and compose.
  let initSt : Ctx → SumLoopSt Ctx N := fun c => ⟨(c, ((0, N c), (0 : ℤ))), ⟨rfl, Nat.zero_le _⟩⟩
  let mInitRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.id eCtx) M_N) (ptmSumMkInit eCtx).spec
  let mInit : TM2Spec eCtx (sumLoopEnc eCtx N) initSt :=
    { tm := mInitRaw.tm, inputAlphabet := mInitRaw.inputAlphabet, outputAlphabet := mInitRaw.outputAlphabet,
      timeOf := mInitRaw.timeOf, spaceOf := mInitRaw.spaceOf,
      runs := fun c => mInitRaw.runs c }
  have hInitPoly : PolySize size mInit := by
    have hp1 : PolySize size (TM2Spec.pair (TM2Spec.id eCtx) M_N) :=
      polySize_pair hSize hIn (polySize_of_polyTM2 hSize (PolyTM2.id eCtx) hIn) hMN
    exact polySize_comp_polyTM2 hSize hIn hp1 (ptmSumMkInit eCtx).poly
  let M_raw := TM2Spec.comp mInit M_loop
  have hFinalInit : ∀ c : Ctx, finalFn (initSt c) = ∑ i : Fin (N c), termFn ⟨(c, i.val), i.isLt⟩ := by
    intro c; dsimp only [finalFn, initSt]; rw [zero_add]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => by simp)
  let M_sum : TM2Spec eCtx intBitEnc (fun c => ∑ i : Fin (N c), termFn ⟨(c, i.val), i.isLt⟩) :=
    M_raw.weaken hFinalInit M_raw.timeOf M_raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  -- 5. Combine polynomial bounds on `mInit` and `M_loop` into `A_t' * s^d_t' * 2^(c_t * s / √(log s))` and `A_s' * s^d_s'`.
  rcases hInitPoly with ⟨Ci, di, hInitB⟩
  set DB := max dIn (max dN (max d_s di))
  set CB := 16 * (cIn + cN + A_s + Ci + 10)
  set D_s' := max DB (DB * dst)
  set C_lpS := Cst * CB ^ dst + 8 * CB + 20
  set A_s' := 20 * (cIn + Ci + C_lpS + 20)
  set D_t' := max D_s' (dN + D_s' + d_t)
  set C_lpT := 6 * Cst * CB ^ dst + 40 * CB + 40
  set A_t' := 20 * ((cN + 1) * C_lpT * (A_t + 2) + A_s' + 20)
  refine ⟨M_sum, A_t', D_t', A_s', D_s', by dsimp only [A_t']; omega, by dsimp only [A_s']; omega, fun c => ?_⟩
  have hs2 : 2 ≤ size c := hSize c
  have hs1 : 1 ≤ size c := by omega
  have h1DB : 1 ≤ (size c) ^ DB := one_le_pow₀ hs1
  have h1Ds : 1 ≤ (size c) ^ D_s' := one_le_pow₀ hs1
  have h1Dt : 1 ≤ (size c) ^ D_t' := one_le_pow₀ hs1
  have hIn_DB : (eCtx c).length ≤ cIn * (size c) ^ DB :=
    le_trans (hIn c) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _)))
  have hN_DB : N c ≤ cN * (size c) ^ DB :=
    le_trans (hN_le c) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hNLen_DB : (natEnc (N c)).length ≤ cN * (size c) ^ DB :=
    le_trans (natEnc_length_le_self (N c)) hN_DB
  have hBt_DB : B_term c ≤ A_s * (size c) ^ DB :=
    Nat.mul_le_mul_left A_s (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hInit_t : mInit.timeOf c ≤ Ci * (size c) ^ DB :=
    le_trans (hInitB c).1 (Nat.mul_le_mul_left Ci (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hInit_s : mInit.spaceOf c ≤ Ci * (size c) ^ DB :=
    le_trans (hInitB c).2 (Nat.mul_le_mul_left Ci (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hInit_o : (sumLoopEnc eCtx N (initSt c)).length ≤ Ci * (size c) ^ DB :=
    le_trans (tm2Spec_output_length_le_spaceOf mInit c) hInit_s
  have hInitVal : (initSt c).val.1 = c := rfl
  have hB0_le : B0 (initSt c) ≤ CB * (size c) ^ DB := by
    have hCB : CB * (size c) ^ DB = 16 * (cIn * (size c) ^ DB) + 16 * (cN * (size c) ^ DB) +
        16 * (A_s * (size c) ^ DB) + 16 * (Ci * (size c) ^ DB) + 160 * (size c) ^ DB := by
      dsimp only [CB]; ring
    dsimp only [B0]; rw [hInitVal]; omega
  have hB0_pow : (B0 (initSt c)) ^ dst ≤ CB ^ dst * (size c) ^ D_s' := by
    calc _ ≤ (CB * (size c) ^ DB) ^ dst := Nat.pow_le_pow_left hB0_le dst
      _ = CB ^ dst * (size c) ^ (DB * dst) := by rw [mul_pow, ← pow_mul]
      _ ≤ CB ^ dst * (size c) ^ D_s' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have hDB_Ds : (size c) ^ DB ≤ (size c) ^ D_s' := Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hB0_Ds : B0 (initSt c) ≤ CB * (size c) ^ D_s' := le_trans hB0_le (Nat.mul_le_mul_left _ hDB_Ds)
  have hStepS_le : stepS (initSt c) ≤ C_lpS * (size c) ^ D_s' := by
    have h1 : C_lpS * (size c) ^ D_s' = Cst * (CB ^ dst * (size c) ^ D_s') +
        8 * (CB * (size c) ^ D_s') + 20 * (size c) ^ D_s' := by dsimp only [C_lpS]; ring
    have hCstB0 : Cst * (B0 (initSt c)) ^ dst ≤ Cst * (CB ^ dst * (size c) ^ D_s') :=
      Nat.mul_le_mul_left Cst hB0_pow
    dsimp only [stepS]; omega
  have hSumAbs : (finalFn (initSt c)).natAbs ≤ N c * 2 ^ B_term c := by
    rw [hFinalInit c]
    have h1 : (∑ i : Fin (N c), termFn ⟨(c, i.val), i.isLt⟩).natAbs ≤
        ∑ i : Fin (N c), (termFn ⟨(c, i.val), i.isLt⟩).natAbs := by
      have hcast : ∀ s : Finset (Fin (N c)),
          ((∑ i ∈ s, termFn ⟨(c, i.val), i.isLt⟩).natAbs : ℤ) ≤
          ∑ i ∈ s, ((termFn ⟨(c, i.val), i.isLt⟩).natAbs : ℤ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have htri : ((termFn ⟨(c, a.val), a.isLt⟩ + ∑ i ∈ s, termFn ⟨(c, i.val), i.isLt⟩).natAbs : ℤ) ≤
              ((termFn ⟨(c, a.val), a.isLt⟩).natAbs : ℤ) + ((∑ i ∈ s, termFn ⟨(c, i.val), i.isLt⟩).natAbs : ℤ) := by
            exact_mod_cast Int.natAbs_add_le _ _
          omega
      exact_mod_cast hcast Finset.univ
    refine le_trans h1 ?_
    calc ∑ i : Fin (N c), (termFn ⟨(c, i.val), i.isLt⟩).natAbs
        ≤ ∑ _i : Fin (N c), 2 ^ B_term c := Finset.sum_le_sum fun i _ =>
          le_of_lt (natAbs_lt_two_pow_of_intBitEnc_le
            (le_trans (tm2Spec_output_length_le_spaceOf M_term ⟨(c, i.val), i.isLt⟩) (hTerm ⟨(c, i.val), i.isLt⟩).2))
      _ = N c * 2 ^ B_term c := by simp
  have hOut_l : (intBitEnc (finalFn (initSt c))).length ≤ C_lpS * (size c) ^ D_s' := by
    have h1 := intBitEnc_len_of_natAbs_le_add_mul_two_pow (a := 0) (by simpa using hSumAbs)
    have hCB : CB * (size c) ^ D_s' = 16 * (cIn * (size c) ^ D_s') + 16 * (cN * (size c) ^ D_s') +
        16 * (A_s * (size c) ^ D_s') + 16 * (Ci * (size c) ^ D_s') + 160 * (size c) ^ D_s' := by
      dsimp only [CB]; ring
    have hC_lpS : C_lpS * (size c) ^ D_s' = Cst * (CB ^ dst * (size c) ^ D_s') +
        8 * (CB * (size c) ^ D_s') + 20 * (size c) ^ D_s' := by dsimp only [C_lpS]; ring
    have hN_Ds : (natEnc (N c)).length ≤ cN * (size c) ^ D_s' := le_trans hNLen_DB (Nat.mul_le_mul_left _ hDB_Ds)
    have hB_Ds : B_term c ≤ A_s * (size c) ^ D_s' := le_trans hBt_DB (Nat.mul_le_mul_left _ hDB_Ds)
    simp only [natEnc_length_zero] at h1; omega
  have hLoop_s : M_loop.spaceOf (initSt c) ≤ C_lpS * (size c) ^ D_s' + 4 * (Ci * (size c) ^ D_s') + 4 * (C_lpS * (size c) ^ D_s') + 12 := by
    have h : M_loop.spaceOf (initSt c) = max (stepS (initSt c))
        (max (sumLoopEnc eCtx N (initSt c)).length (intBitEnc (finalFn (initSt c))).length) + 1 +
        (sumLoopEnc eCtx N (initSt c)).length + (intBitEnc (finalFn (initSt c))).length := rfl
    have hIo : (sumLoopEnc eCtx N (initSt c)).length ≤ Ci * (size c) ^ D_s' := le_trans hInit_o (Nat.mul_le_mul_left _ hDB_Ds)
    omega
  have hComp_s := tm2Spec_comp_spaceOf_le mInit M_loop c
  have hAs_exp : A_s' * (size c) ^ D_s' = 20 * (cIn * (size c) ^ D_s') + 20 * (Ci * (size c) ^ D_s') +
      20 * (C_lpS * (size c) ^ D_s') + 400 * (size c) ^ D_s' := by dsimp only [A_s']; ring
  have hSp : M_sum.spaceOf c ≤ A_s' * (size c) ^ D_s' := by
    have hIn_Ds : (eCtx c).length ≤ cIn * (size c) ^ D_s' := le_trans hIn_DB (Nat.mul_le_mul_left _ hDB_Ds)
    have hIs_Ds : mInit.spaceOf c ≤ Ci * (size c) ^ D_s' := le_trans hInit_s (Nat.mul_le_mul_left _ hDB_Ds)
    have hIo_Ds : (sumLoopEnc eCtx N (initSt c)).length ≤ Ci * (size c) ^ D_s' := le_trans hInit_o (Nat.mul_le_mul_left _ hDB_Ds)
    change M_raw.spaceOf c ≤ _; dsimp only [M_raw]; omega
  -- Time bound.
  have hEB1 : 1 ≤ expBudget c_t A_t d_t (size c) := by unfold expBudget; omega
  have hStepT_le : stepT (initSt c) ≤ C_lpT * (size c) ^ D_s' * expBudget c_t A_t d_t (size c) := by
    have hClpT : C_lpT * (size c) ^ D_s' = 6 * Cst * (CB ^ dst * (size c) ^ D_s') +
        40 * (CB * (size c) ^ D_s') + 40 * (size c) ^ D_s' := by dsimp only [C_lpT]; ring
    have h1a : 40 * B0 (initSt c) + 40 ≤ 40 * (CB * (size c) ^ D_s') + 40 * (size c) ^ D_s' :=
      Nat.add_le_add (Nat.mul_le_mul_left 40 hB0_Ds) (by simpa only [mul_one] using Nat.mul_le_mul_left 40 h1Ds)
    have h1 : 40 * B0 (initSt c) + 40 ≤ (40 * (CB * (size c) ^ D_s') + 40 * (size c) ^ D_s') * expBudget c_t A_t d_t (size c) :=
      le_trans h1a (Nat.le_mul_of_pos_right _ hEB1)
    have h2 : 6 * Cst * (B0 (initSt c)) ^ dst * expBudget c_t A_t d_t (size c) ≤
        6 * Cst * (CB ^ dst * (size c) ^ D_s') * expBudget c_t A_t d_t (size c) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (6 * Cst) hB0_pow)
    have hdist : C_lpT * (size c) ^ D_s' * expBudget c_t A_t d_t (size c) =
        6 * Cst * (CB ^ dst * (size c) ^ D_s') * expBudget c_t A_t d_t (size c) +
        (40 * (CB * (size c) ^ D_s') + 40 * (size c) ^ D_s') * expBudget c_t A_t d_t (size c) := by
      rw [hClpT, Nat.add_mul, Nat.add_mul]; ring
    dsimp only [stepT]; rw [hInitVal, hdist, Nat.add_assoc]
    exact Nat.add_le_add h2 h1
  have hN1_le : N c + 1 ≤ (cN + 1) * (size c) ^ dN := by
    have h1 : 1 ≤ (size c) ^ dN := one_le_pow₀ hs1
    have h2 := hN_le c; rw [Nat.add_mul, one_mul]; omega
  have hLoop_t : M_loop.timeOf (initSt c) ≤
      (cN + 1) * C_lpT * (size c) ^ (dN + D_s') * expBudget c_t A_t d_t (size c) +
      4 * (Ci * (size c) ^ D_s') + 4 * (C_lpS * (size c) ^ D_s') + 14 := by
    have h : M_loop.timeOf (initSt c) = 4 * (sumLoopEnc eCtx N (initSt c)).length +
        (N (initSt c).val.1 - (initSt c).val.2.1.1 + 1) * stepT (initSt c) +
        4 * (intBitEnc (finalFn (initSt c))).length + 14 := rfl
    have hIo : (sumLoopEnc eCtx N (initSt c)).length ≤ Ci * (size c) ^ D_s' := le_trans hInit_o (Nat.mul_le_mul_left _ hDB_Ds)
    have hmul : (N (initSt c).val.1 - (initSt c).val.2.1.1 + 1) * stepT (initSt c) ≤
        (cN + 1) * C_lpT * (size c) ^ (dN + D_s') * expBudget c_t A_t d_t (size c) := by
      have hi0 : (initSt c).val.2.1.1 = 0 := rfl
      rw [hInitVal, hi0, Nat.sub_zero]
      calc (N c + 1) * stepT (initSt c)
          ≤ ((cN + 1) * (size c) ^ dN) * (C_lpT * (size c) ^ D_s' * expBudget c_t A_t d_t (size c)) :=
            Nat.mul_le_mul hN1_le hStepT_le
        _ = (cN + 1) * C_lpT * ((size c) ^ dN * (size c) ^ D_s') * expBudget c_t A_t d_t (size c) := by ring
        _ = (cN + 1) * C_lpT * (size c) ^ (dN + D_s') * expBudget c_t A_t d_t (size c) := by rw [pow_add]
    omega
  have hComp_t := tm2Spec_comp_timeOf mInit M_loop c
  have hTmNat : M_sum.timeOf c ≤
      2 * ((cN + 1) * C_lpT * (size c) ^ (dN + D_s') * expBudget c_t A_t d_t (size c)) +
      A_s' * (size c) ^ D_s' := by
    have hIn_Ds : (eCtx c).length ≤ cIn * (size c) ^ D_s' := le_trans hIn_DB (Nat.mul_le_mul_left _ hDB_Ds)
    have hIt_Ds : mInit.timeOf c ≤ Ci * (size c) ^ D_s' := le_trans hInit_t (Nat.mul_le_mul_left _ hDB_Ds)
    have hIo_Ds : (sumLoopEnc eCtx N (initSt c)).length ≤ Ci * (size c) ^ D_s' := le_trans hInit_o (Nat.mul_le_mul_left _ hDB_Ds)
    change M_raw.timeOf c ≤ _; dsimp only [M_raw]; rw [hComp_t]; omega
  have hTmR : (M_sum.timeOf c : ℝ) ≤ (A_t' : ℝ) * (size c : ℝ) ^ D_t' *
      (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) := by
    have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) :=
      one_le_two_rpow_subexp hc hs2
    have hEB := expBudget_le_real hc (A_t := A_t) (d_t := d_t) hs2
    have hSr1 : (1 : ℝ) ≤ (size c : ℝ) := by exact_mod_cast hs1
    have hP1 : (size c : ℝ) ^ (dN + D_s' + d_t) ≤ (size c : ℝ) ^ D_t' := pow_le_pow_right₀ hSr1 (le_max_right _ _)
    have hP2 : (size c : ℝ) ^ D_s' ≤ (size c : ℝ) ^ D_t' := pow_le_pow_right₀ hSr1 (le_max_left _ _)
    have hSplitR : (M_sum.timeOf c : ℝ) ≤
        2 * (((cN + 1) * C_lpT : ℕ) : ℝ) * (size c : ℝ) ^ (dN + D_s') * (expBudget c_t A_t d_t (size c) : ℝ) +
        (A_s' : ℝ) * (size c : ℝ) ^ D_s' := by
      have := (Nat.cast_le (α := ℝ)).mpr hTmNat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using this
    have hTerm1 : (((cN + 1) * C_lpT : ℕ) : ℝ) * (size c : ℝ) ^ (dN + D_s') * (expBudget c_t A_t d_t (size c) : ℝ) ≤
        (((cN + 1) * C_lpT * (A_t + 2) : ℕ) : ℝ) * (size c : ℝ) ^ D_t' *
          (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) := by
      calc _ ≤ (((cN + 1) * C_lpT : ℕ) : ℝ) * (size c : ℝ) ^ (dN + D_s') *
              (((A_t + 2 : ℕ) : ℝ) * (size c : ℝ) ^ d_t *
                (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ)))) :=
            mul_le_mul_of_nonneg_left hEB (by positivity)
        _ = (((cN + 1) * C_lpT * (A_t + 2) : ℕ) : ℝ) * (size c : ℝ) ^ (dN + D_s' + d_t) *
              (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) := by
            push_cast; rw [pow_add]; ring
        _ ≤ (((cN + 1) * C_lpT * (A_t + 2) : ℕ) : ℝ) * (size c : ℝ) ^ D_t' *
              (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 (by positivity)) (by positivity)
    have hTerm2 : (A_s' : ℝ) * (size c : ℝ) ^ D_s' ≤ (A_s' : ℝ) * (size c : ℝ) ^ D_t' *
        (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ (A_s' : ℝ))
      have hnn : (0 : ℝ) ≤ (A_s' : ℝ) * (size c : ℝ) ^ D_t' := by positivity
      nlinarith only [h1, hExpGe1, hnn]
    have hAt'_ge_nat : 2 * ((cN + 1) * C_lpT * (A_t + 2)) + A_s' ≤ A_t' := by
      dsimp only [A_t']
      generalize (cN + 1) * C_lpT * (A_t + 2) = X
      generalize A_s' = Y
      clear * -; omega
    have hAt'_ge : 2 * (((cN + 1) * C_lpT * (A_t + 2) : ℕ) : ℝ) + (A_s' : ℝ) ≤ (A_t' : ℝ) := by
      exact_mod_cast hAt'_ge_nat
    have hfac_nn : (0 : ℝ) ≤ (size c : ℝ) ^ D_t' * (2 : ℝ) ^ (c_t * (size c : ℝ) / Real.sqrt (Real.log (size c : ℝ))) := by
      positivity
    nlinarith only [hSplitR, hTerm1, hTerm2, hAt'_ge, hfac_nn]
  exact ⟨hTmR, hSp⟩

/-! ## Section 2: Inner Loop — `sigmaBoxAccInt` Machine (`sigmaBoxAccMachine_exists`) -/

private abbrev boxMetaEnc :=
  pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc)

private noncomputable def ptmBoxQuadCard (M₀ : ℕ) :
    PTM2 (eSigmaBoxInst (M₀ := M₀)) natEnc (fun a => quadTupleCard a.ℓ_d (10 * a.M')) :=
  let mHead : PTM2 (eSigmaBoxInst (M₀ := M₀)) boxMetaEnc
      (fun a => (((a.j, a.U), (a.N, (a.k, a.M'))), (a.ℓ_d, (a.ℓ_m, a.ℓ_n)))) :=
    PTM2.pullback (PTM2.fst boxMetaEnc boolListBitEnc)
      (fun a : SigmaBoxInstance M₀ =>
        ((((a.j, a.U), (a.N, (a.k, a.M'))), (a.ℓ_d, (a.ℓ_m, a.ℓ_n))), List.replicate a.M' false))
      _ (fun _ => rfl)
  let mM' := (((mHead.comp (PTM2.fst (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) nat3Enc)).comp
    (PTM2.snd nat2Enc (pairBitEnc natEnc nat2Enc))).comp (PTM2.snd natEnc nat2Enc)).comp
    (PTM2.snd natEnc natEnc)
  let mLd := (mHead.comp (PTM2.snd (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) nat3Enc)).comp
    (PTM2.fst natEnc nat2Enc)
  let mPq := ((PTM2.const (eSigmaBoxInst (M₀ := M₀)) natEnc 10).pair mM').comp PTM2.natMul
  (mLd.pair mPq).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩

attribute [irreducible] ptmBoxQuadCard

private lemma quadTupleCard_pos {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    1 ≤ quadTupleCard a.ℓ_d (10 * a.M') := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  unfold quadTupleCard phaseTupleCard logTupleCard cauchyL1 laplaceL0
  have h1 : 1 ≤ 24 * (10 * a.M') := by omega
  have h2 : 1 ≤ 4 * (10 * a.M') ^ 2 := by nlinarith
  have h3 : 1 ≤ a.ℓ_d + 2 := by omega
  have h4 : 1 ≤ (a.ℓ_d + 2) * (4 * (10 * a.M') ^ 2) := Nat.mul_pos h3 h2
  have h5 : 1 ≤ 24 * (10 * a.M') * ((a.ℓ_d + 2) * (4 * (10 * a.M') ^ 2)) := Nat.mul_pos h1 h4
  have h6 : 1 ≤ 24 * (10 * a.M') * (4 * (10 * a.M') ^ 2) := Nat.mul_pos h1 h2
  exact Nat.mul_pos h5 (Nat.mul_pos h6 h6)

/-- Inner-loop machine computing `sigmaBoxAccInt a` for every dyadic box `a : SigmaBoxInstance M₀`. -/
theorem sigmaBoxAccMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ), 1024 ≤ M₀ ∧
      ∃ (M_box : TM2Spec (eSigmaBoxInst (M₀ := M₀)) intBitEnc sigmaBoxAccInt)
        (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
        0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
        ∀ a : SigmaBoxInstance M₀,
          (M_box.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) ∧
          M_box.spaceOf a ≤ A_s * a.M' ^ d_s := by
  obtain ⟨M₀, hM₀, M_term, c_t, A_t0, d_t0, A_s0, d_s0, hc, hAt0, hAs0, hTerm⟩ :=
    sigmaTermMachine_exists hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let N : SigmaBoxInstance M₀ → ℕ := fun a => quadTupleCard a.ℓ_d (10 * a.M')
  let toSQ : SumQuery (SigmaBoxInstance M₀) N → SigmaQuadQuery M₀ := fun p => ⟨p.val.1, p.val.2, p.property⟩
  let M_term' : TM2Spec (sumQueryEnc eSigmaBoxInst N) intBitEnc (fun p => sigmaTermInt p.val.1 p.val.2) :=
    { tm := M_term.tm, inputAlphabet := M_term.inputAlphabet, outputAlphabet := M_term.outputAlphabet,
      timeOf := fun p => M_term.timeOf (toSQ p), spaceOf := fun p => M_term.spaceOf (toSQ p),
      runs := fun p => M_term.runs (toSQ p) }
  have hSize : ∀ a : SigmaBoxInstance M₀, 2 ≤ a.M' := fun a => by have := le_trans hM₀ a.hM'; omega
  have hIn : ∀ a : SigmaBoxInstance M₀, (eSigmaBoxInst a).length ≤ 140 * a.M' ^ 1 := fun a => by
    simpa only [pow_one] using (eSigmaBoxInst_len_bounds hM16 a).2
  have hMN : PolySize (fun a : SigmaBoxInstance M₀ => a.M') (ptmBoxQuadCard M₀).spec :=
    polySize_of_polyTM2 hSize (ptmBoxQuadCard M₀).poly hIn
  obtain ⟨M_sum, A_t', d_t', A_s', d_s', hAt', hAs', hSum⟩ :=
    subexp_sumLoop_tm2 (fun a : SigmaBoxInstance M₀ => a.M') hSize hIn N
      (fun a => quadTupleCard_pos hM16 a) (fun a => quadTupleCard_le_poly hM16 a)
      (ptmBoxQuadCard M₀).spec hMN (fun p => sigmaTermInt p.val.1 p.val.2) M_term'
      hc hAt0 hAs0 (fun p => hTerm (toSQ p))
  exact ⟨M₀, hM₀, M_sum, c_t, A_t', d_t', A_s', d_s', hc, hAt', hAs', hSum⟩

/-! ## Section 3: Outer Loop — `sigmaTotalAccInt` Machine (`sigmaAccMachine_exists`) -/

/-- `PTM2` computing `piJ_M' M₀ q` from `piJInEnc q`. -/
noncomputable def ptmPiJM' (M₀ : ℕ) : PTM2 piJInEnc natEnc (piJ_M' M₀) :=
  let mJT := PTM2.pullback (PTM2.fst nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mNK := PTM2.pullback (PTM2.snd nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mT := mJT.comp (PTM2.snd natEnc natEnc)
  let mN := mNK.comp (PTM2.fst natEnc natEnc)
  ((((mN.comp PTM2.natBitLen).pair (mT.comp PTM2.natBitLen)).comp PTM2.natAdd).comp
    (PTM2.addConst (M₀ + 1))).weaken (fun _ => rfl)

private noncomputable def ptmBoxTotalCount (M₀ : ℕ) :
    PTM2 piJInEnc natEnc (fun q => boxTotalCount (piJ_M' M₀ q)) :=
  let mM := ptmPiJM' M₀
  let m1 := mM.comp (PTM2.subConst 1)
  let m2 := mM.comp (PTM2.subConst 2)
  (m1.pair ((m1.pair m2).comp PTM2.natMul)).comp PTM2.natMul

private noncomputable def ptmBoxOfFlatIdxRaw (M₀ : ℕ) :
    PTM2 (pairBitEnc piJInEnc natEnc) (pairBitEnc boxMetaEnc boolListBitEnc)
      (fun p =>
        let q := p.1; let bIdx := p.2
        let M' := piJ_M' M₀ q
        let t := boxTriplesOfIdx M' bIdx
        ((((q.j, intRoot q.T q.j), (q.N, (q.k, M'))), t), List.replicate M' false)) :=
  let pe := pairBitEnc piJInEnc natEnc
  let mQ := PTM2.fst piJInEnc natEnc
  let mIdx := PTM2.snd piJInEnc natEnc
  let mJT := mQ.comp (PTM2.pullback (PTM2.fst nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl))
  let mNK := mQ.comp (PTM2.pullback (PTM2.snd nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl))
  let mJ := mJT.comp (PTM2.fst natEnc natEnc)
  let mT := mJT.comp (PTM2.snd natEnc natEnc)
  let mN := mNK.comp (PTM2.fst natEnc natEnc)
  let mK := mNK.comp (PTM2.snd natEnc natEnc)
  let mU := (mT.pair mJ).comp ptmIntRoot
  let mM' := mQ.comp (ptmPiJM' M₀)
  let mS2 := mM'.comp (PTM2.subConst 2)
  let mS1 := ((mM'.comp (PTM2.subConst 1)).pair mS2).comp PTM2.natMul
  let mLd := ((mIdx.pair mS1).comp PTM2.natDiv).comp (PTM2.addConst 1)
  let mRem := (mIdx.pair mS1).comp PTM2.natMod
  let mLm := ((mRem.pair mS2).comp PTM2.natDiv).comp (PTM2.addConst 1)
  let mLn := ((mRem.pair mS2).comp PTM2.natMod).comp (PTM2.addConst 2)
  let mZ1 := mN.comp ptmZerosOfNat
  let mZ2 := mT.comp ptmZerosOfNat
  let mZ3 := PTM2.const pe boolListBitEnc (List.replicate (M₀ + 1) false)
  let mPad := (((mZ1.pair mZ2).comp (PTM2.listAppend boolBitEnc false)).pair mZ3).comp
    (PTM2.listAppend boolBitEnc false)
  let mMeta := ((mJ.pair mU).pair (mN.pair (mK.pair mM'))).pair (mLd.pair (mLm.pair mLn))
  (mMeta.pair mPad).weaken (fun p => by
    simp only [piJ_M', boxTriplesOfIdx, Nat.add_assoc, List.replicate_add, List.append_assoc])

attribute [irreducible] ptmPiJM' ptmBoxTotalCount ptmBoxOfFlatIdxRaw

/-- **Outer-loop `Σ`-Accumulator Machine**: computes `sigmaTotalAccInt M₀ _ q` for every
`q : PiJInput` in subexponential bit time `2^(C_t * q.M_T / √(log q.M_T))` and polynomial space
`C_s * q.M_T ^ d_s`. -/
theorem sigmaAccMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ) (hM₀ : 1024 ≤ M₀)
      (M_sig : TM2Spec piJInEnc intBitEnc (sigmaTotalAccInt M₀ (by omega)))
      (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      ∀ q : PiJInput,
        (M_sig.timeOf q : ℝ) ≤ (2 : ℝ) ^ (C_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) ∧
        M_sig.spaceOf q ≤ C_s * q.M_T ^ d_s := by
  obtain ⟨M₀, hM₀, M_box, c_t, A_tb, d_tb, A_sb, d_sb, hc, hAtb, hAsb, hBox⟩ :=
    sigmaBoxAccMachine_exists hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let size : PiJInput → ℕ := piJ_M' M₀
  have hSize1024 : ∀ q : PiJInput, 1024 ≤ size q := fun q => by unfold size piJ_M'; omega
  have hSize2 : ∀ q : PiJInput, 2 ≤ size q := fun q => by have := hSize1024 q; omega
  have hIn : ∀ q : PiJInput, (piJInEnc q).length ≤ 20 * (size q) ^ 1 := fun q => by
    have h1 := piJInEnc_length_le q
    have h2 : q.M_T ≤ size q := by unfold PiJInput.M_T size piJ_M'; omega
    rw [pow_one]; omega
  let N : PiJInput → ℕ := fun q => boxTotalCount (size q)
  have hN_pos : ∀ q : PiJInput, 1 ≤ N q := fun q => by
    have hM := hSize1024 q; unfold N boxTotalCount
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hN_le : ∀ q : PiJInput, N q ≤ 1 * (size q) ^ 3 := fun q => by
    unfold N boxTotalCount; rw [one_mul, pow_succ, pow_succ, pow_one, mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have hMN : PolySize size (ptmBoxTotalCount M₀).spec :=
    polySize_of_polyTM2 hSize2 (ptmBoxTotalCount M₀).poly hIn
  -- Lift `ptmBoxOfFlatIdxRaw` to `SumQuery PiJInput N → SigmaBoxInstance M₀` and compose with `M_box`.
  let mkBox : SumQuery PiJInput N → SigmaBoxInstance M₀ := fun p =>
    boxOfFlatIdx M₀ hM16 p.val.1 ⟨p.val.2, p.property⟩
  let mMkBox : TM2Spec (sumQueryEnc piJInEnc N) (eSigmaBoxInst (M₀ := M₀)) mkBox :=
    { tm := (ptmBoxOfFlatIdxRaw M₀).spec.tm
      inputAlphabet := (ptmBoxOfFlatIdxRaw M₀).spec.inputAlphabet
      outputAlphabet := (ptmBoxOfFlatIdxRaw M₀).spec.outputAlphabet
      timeOf := fun p => (ptmBoxOfFlatIdxRaw M₀).spec.timeOf p.val
      spaceOf := fun p => (ptmBoxOfFlatIdxRaw M₀).spec.spaceOf p.val
      runs := fun p => (ptmBoxOfFlatIdxRaw M₀).spec.runs p.val }
  let M_outerTerm : TM2Spec (sumQueryEnc piJInEnc N) intBitEnc (fun p => sigmaBoxAccInt (mkBox p)) :=
    TM2Spec.comp mMkBox M_box
  rcases (ptmBoxOfFlatIdxRaw M₀).poly with ⟨Cmk, dmk, hMkB⟩
  set D_os := max 1 (max dmk d_sb)
  set A_os := 20 * (Cmk * 60 ^ dmk + A_sb + 200)
  set D_ot := max D_os d_tb
  set A_ot := 20 * (A_tb + A_os + 10)
  have hOuterTerm : ∀ p : SumQuery PiJInput N,
      (M_outerTerm.timeOf p : ℝ) ≤ (A_ot : ℝ) * (size p.val.1 : ℝ) ^ D_ot *
        (2 : ℝ) ^ (c_t * (size p.val.1 : ℝ) / Real.sqrt (Real.log (size p.val.1 : ℝ))) ∧
      M_outerTerm.spaceOf p ≤ A_os * (size p.val.1) ^ D_os := by
    intro p
    have hs1024 := hSize1024 p.val.1
    have hs1 : 1 ≤ size p.val.1 := by omega
    have hM'_eq : (mkBox p).M' = size p.val.1 := rfl
    have hQIn : (sumQueryEnc piJInEnc N p).length + 1 ≤ 60 * size p.val.1 := by
      have h1 := hIn p.val.1; rw [pow_one] at h1
      have h2 : (natEnc p.val.2).length ≤ 3 * size p.val.1 + 1 := by
        have hlt : p.val.2 < (size p.val.1) ^ 3 := lt_of_lt_of_le p.property (by simpa using hN_le p.val.1)
        have hlt2 : p.val.2 < 2 ^ (3 * size p.val.1) := by
          have hMlt : size p.val.1 < 2 ^ size p.val.1 := Nat.lt_two_pow_self
          calc p.val.2 < (size p.val.1) ^ 3 := hlt
            _ ≤ (2 ^ size p.val.1) ^ 3 := Nat.pow_le_pow_left (le_of_lt hMlt) 3
            _ = 2 ^ (3 * size p.val.1) := by rw [← pow_mul]; ring_nf
        by_cases h0 : p.val.2 = 0
        · rw [h0, natEnc_length_zero]; omega
        · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt2
          have hlen := natEnc_length_le_log2_add_one p.val.2; omega
      simp only [sumQueryEnc, pairBitEnc_length]; omega
    have hMkPow : ((sumQueryEnc piJInEnc N p).length + 1) ^ dmk ≤ 60 ^ dmk * (size p.val.1) ^ D_os := by
      calc _ ≤ (60 * size p.val.1) ^ dmk := Nat.pow_le_pow_left hQIn dmk
        _ = 60 ^ dmk * (size p.val.1) ^ dmk := mul_pow 60 _ dmk
        _ ≤ 60 ^ dmk * (size p.val.1) ^ D_os := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hMk_t : mMkBox.timeOf p ≤ Cmk * 60 ^ dmk * (size p.val.1) ^ D_os := by
      simpa only [mul_assoc] using le_trans (hMkB p.val).1 (Nat.mul_le_mul_left Cmk hMkPow)
    have hMk_s : mMkBox.spaceOf p ≤ Cmk * 60 ^ dmk * (size p.val.1) ^ D_os := by
      simpa only [mul_assoc] using le_trans (hMkB p.val).2 (Nat.mul_le_mul_left Cmk hMkPow)
    have hBox_p := hBox (mkBox p)
    rw [hM'_eq] at hBox_p
    have hBox_s : M_box.spaceOf (mkBox p) ≤ A_sb * (size p.val.1) ^ D_os :=
      le_trans hBox_p.2 (Nat.mul_le_mul_left A_sb (Nat.pow_le_pow_right hs1 (by omega)))
    have hBox_o : (intBitEnc (sigmaBoxAccInt (mkBox p))).length ≤ A_sb * (size p.val.1) ^ D_os :=
      le_trans (tm2Spec_output_length_le_spaceOf M_box (mkBox p)) hBox_s
    have hMid_l : (eSigmaBoxInst (mkBox p)).length ≤ 140 * (size p.val.1) ^ D_os := by
      have h1 := (eSigmaBoxInst_len_bounds hM16 (mkBox p)).2; rw [hM'_eq] at h1
      exact le_trans h1 (Nat.mul_le_mul_left 140 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have hIn_Ds : (sumQueryEnc piJInEnc N p).length ≤ 60 * (size p.val.1) ^ D_os :=
      le_trans (by omega : (sumQueryEnc piJInEnc N p).length ≤ 60 * size p.val.1)
        (Nat.mul_le_mul_left 60 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have h1Dos : 1 ≤ (size p.val.1) ^ D_os := one_le_pow₀ hs1
    have hAos_exp : A_os * (size p.val.1) ^ D_os = 20 * (Cmk * 60 ^ dmk * (size p.val.1) ^ D_os) +
        20 * (A_sb * (size p.val.1) ^ D_os) + 4000 * (size p.val.1) ^ D_os := by dsimp only [A_os]; ring
    have hSp : M_outerTerm.spaceOf p ≤ A_os * (size p.val.1) ^ D_os := by
      have h := tm2Spec_comp_spaceOf_le mMkBox M_box p; dsimp only [M_outerTerm]; omega
    have hTmNat : M_outerTerm.timeOf p ≤ 2 * M_box.timeOf (mkBox p) + A_os * (size p.val.1) ^ D_os := by
      dsimp only [M_outerTerm]; rw [tm2Spec_comp_timeOf]; omega
    have hTmR : (M_outerTerm.timeOf p : ℝ) ≤ (A_ot : ℝ) * (size p.val.1 : ℝ) ^ D_ot *
        (2 : ℝ) ^ (c_t * (size p.val.1 : ℝ) / Real.sqrt (Real.log (size p.val.1 : ℝ))) := by
      have hExpGe1 := one_le_two_rpow_subexp hc (hSize2 p.val.1)
      have hSr1 : (1 : ℝ) ≤ (size p.val.1 : ℝ) := by exact_mod_cast hs1
      have h1 : (M_outerTerm.timeOf p : ℝ) ≤ 2 * (M_box.timeOf (mkBox p) : ℝ) + (A_os : ℝ) * (size p.val.1 : ℝ) ^ D_os := by
        exact_mod_cast hTmNat
      have hB1 : (M_box.timeOf (mkBox p) : ℝ) ≤ (A_tb : ℝ) * (size p.val.1 : ℝ) ^ D_ot *
          (2 : ℝ) ^ (c_t * (size p.val.1 : ℝ) / Real.sqrt (Real.log (size p.val.1 : ℝ))) := by
        have hp := pow_le_pow_right₀ hSr1 (le_max_right D_os d_tb)
        exact le_trans hBox_p.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity))
      have hB2 : (A_os : ℝ) * (size p.val.1 : ℝ) ^ D_os ≤ (A_os : ℝ) * (size p.val.1 : ℝ) ^ D_ot *
          (2 : ℝ) ^ (c_t * (size p.val.1 : ℝ) / Real.sqrt (Real.log (size p.val.1 : ℝ))) := by
        have hp := pow_le_pow_right₀ hSr1 (le_max_left D_os d_tb)
        have hle := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (A_os : ℝ))
        have hnn : (0 : ℝ) ≤ (A_os : ℝ) * (size p.val.1 : ℝ) ^ D_ot := by positivity
        nlinarith only [hle, hExpGe1, hnn]
      have hAot_ge : 2 * (A_tb : ℝ) + (A_os : ℝ) ≤ (A_ot : ℝ) := by dsimp only [A_ot]; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (size p.val.1 : ℝ) ^ D_ot * (2 : ℝ) ^ (c_t * (size p.val.1 : ℝ) / Real.sqrt (Real.log (size p.val.1 : ℝ))) := by
        positivity
      nlinarith only [h1, hB1, hB2, hAot_ge, hfac_nn]
    exact ⟨hTmR, hSp⟩
  -- Apply `subexp_sumLoop_tm2` for the outer loop!
  obtain ⟨M_sig, A_t', d_t', A_s', d_s', _, _, hSig⟩ :=
    subexp_sumLoop_tm2 size hSize2 hIn N hN_pos hN_le (ptmBoxTotalCount M₀).spec hMN
      (fun p => sigmaBoxAccInt (mkBox p)) M_outerTerm hc
      (by dsimp only [A_ot]; omega) (by dsimp only [A_os]; omega) hOuterTerm
  -- Absorb `size q = piJ_M' M₀ q ≤ 2 * q.M_T + (M₀ + 1)` into `q.M_T`.
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb A_t' d_t' c_t hc 2 (M₀ + 1)
  refine ⟨M₀, hM₀, M_sig, C_t, A_s' * (M₀ + 4) ^ d_s', d_s', hCt_pos, fun q => ?_⟩
  have hMT2 : 2 ≤ q.M_T := by unfold PiJInput.M_T; omega
  have hM'le : size q ≤ 2 * q.M_T + (M₀ + 1) := by
    unfold size piJ_M' PiJInput.M_T; omega
  have hM'mul : size q ≤ (M₀ + 4) * q.M_T := by nlinarith only [hM'le, hMT2]
  have hSig_q := hSig q
  refine ⟨le_trans hSig_q.1 (hAbs q.M_T (size q) hMT2 (hSize2 q) hM'le), ?_⟩
  calc M_sig.spaceOf q ≤ A_s' * (size q) ^ d_s' := hSig_q.2
    _ ≤ A_s' * ((M₀ + 4) * q.M_T) ^ d_s' := Nat.mul_le_mul_left A_s' (Nat.pow_le_pow_left hM'mul d_s')
    _ = A_s' * (M₀ + 4) ^ d_s' * q.M_T ^ d_s' := by rw [mul_pow, mul_assoc]

end PrimeDirichletTM2.TM2.SubexpLeastPrime
