import PrimeDirichletTM2.QuadratureMath.F30Core
import PrimeDirichletTM2.NumberTheory.CRTRootCounting
import PrimeDirichletTM2.PrimalityTesting.SchoolbookAKS
import PrimeDirichletTM2.AffineCounting.EncodingAdaptersTM2
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith
import PrimeDirichletTM2.SubexpLeastPrime.SubexpHelpers

/-!
# Algorithm 3 Core Subroutines (`Alg3CoreTM2`)

Builds the clean `PiJEvalOracleTM2` interface, exact unreduced signed-rational arithmetic
(`RawRat := ℤ × ℕ`), the exact 8-term `F_{30}(T; N, k)` rational evaluator `tmEvalF30`, and
the small-`N` (`N < 16`) unconditional sequential scan `tmSmallNScan` for Paper Algorithm 3.

1. `PiJInput`, `piJInEnc`, `Pi_j_rat_of_input`, and `PiJEvalOracleTM2`.
2. `RawRat` arithmetic (`ptmRawRatAdd`, `ptmRawRatSub`, `ptmRawRatDivConst`, `ptmRawRatLe`,
   `ptmCombine8F30`, all `attribute [irreducible]`).
3. `F30Query`, `f30RawFn`, exact bit-length bound `f30RawFn_len_le`, and `tmEvalF30` with
   `tmEvalF30_cost`.
4. `ptmAksIsPrimeUncond` and `tmSmallNScan` (for `2 ≤ N < 16`, `1 ≤ k < N`, `Coprime k N`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.PrimalityTesting PrimeDirichletTM2.TM2.AffineCounting

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: `PiJInput` and `PiJEvalOracleTM2` Interface -/

/-- Valid query input `(j, T, N, k)` for `Π_j(T; N, k)` with `j ∣ 30`, `1 ≤ N`, `k < N`. -/
structure PiJInput where
  j : ℕ
  T : ℕ
  N : ℕ
  k : ℕ
  hj : j ∣ 30
  hN : 1 ≤ N
  hk : k < N

/-- Bit-size parameter `M_T = max(|N|, |T|) + 2 ≥ 2`. -/
def PiJInput.M_T (q : PiJInput) : ℕ := max (natEnc q.N).length (natEnc q.T).length + 2

/-- Binary encoding of `PiJInput` as `((j, T), (N, k))`. -/
def piJInEnc (q : PiJInput) : List Bool :=
  pairBitEnc nat2Enc nat2Enc ((q.j, q.T), (q.N, q.k))

/-- Target exact rational value `Π_j(T; N, k)` for `q : PiJInput`. -/
noncomputable def Pi_j_rat_of_input (q : PiJInput) : ℚ :=
  Pi_j_rat q.j q.T q.N q.k

/-- Clean `FinTM2` interface packaging an exact evaluator for `Π_j(T; N, k)` (`j ∣ 30`)
in bit time `A_t * M_T^d_t * 2^(c_t * M_T / √(log M_T))` and working space `A_s * M_T^d_s`. -/
structure PiJEvalOracleTM2 where
  M_Pi : TM2Spec piJInEnc ratEnc Pi_j_rat_of_input
  io : Model.TM2IODiscipline M_Pi.tm
  c_t : ℝ
  hc_pos : 0 < c_t
  A_t : ℕ
  d_t : ℕ
  A_s : ℕ
  d_s : ℕ
  hAt : 1 ≤ A_t
  hAs : 1 ≤ A_s
  bound : ∀ q : PiJInput,
    (M_Pi.timeOf q : ℝ) ≤ (A_t : ℝ) * (q.M_T : ℝ) ^ d_t *
      (2 : ℝ) ^ (c_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) ∧
    M_Pi.spaceOf q ≤ A_s * q.M_T ^ d_s

/-! ## Section 2: `PTM2` Wrappers for Signed Integer & Exact Unreduced Rational Arithmetic -/

/-- Unreduced signed rational `(num, den) : ℤ × ℕ` representing `num / den : ℚ`. -/
abbrev RawRat := ℤ × ℕ

abbrev rawRatEnc : RawRat → List Bool := pairBitEnc intBitEnc natEnc

def rawRatVal (r : RawRat) : ℚ := (r.1 : ℚ) / (r.2 : ℚ)

def rawRatAdd (a b : RawRat) : RawRat :=
  (a.1 * (b.2 : ℤ) + b.1 * (a.2 : ℤ), a.2 * b.2)

def rawRatSub (a b : RawRat) : RawRat :=
  (a.1 * (b.2 : ℤ) - b.1 * (a.2 : ℤ), a.2 * b.2)

def rawRatDivConst (c : ℕ) (a : RawRat) : RawRat := (a.1, c * a.2)

def rawRatLeBool (a b : RawRat) : Bool :=
  !(decide (b.1 * (a.2 : ℤ) - a.1 * (b.2 : ℤ) < 0))

lemma rawRatAdd_pos {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (rawRatAdd a b).2 :=
  Nat.mul_pos ha hb

lemma rawRatSub_pos {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (rawRatSub a b).2 :=
  Nat.mul_pos ha hb

lemma rawRatDivConst_pos {c : ℕ} {a : RawRat} (hc : 0 < c) (ha : 0 < a.2) :
    0 < (rawRatDivConst c a).2 :=
  Nat.mul_pos hc ha

lemma rawRatAdd_val {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    rawRatVal (rawRatAdd a b) = rawRatVal a + rawRatVal b := by
  have ha' : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb' : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rawRatVal rawRatAdd; push_cast; field_simp [ha', hb']

lemma rawRatSub_val {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    rawRatVal (rawRatSub a b) = rawRatVal a - rawRatVal b := by
  have ha' : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb' : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rawRatVal rawRatSub; push_cast; field_simp [ha', hb']

lemma rawRatDivConst_val {c : ℕ} {a : RawRat} (hc : 0 < c) (ha : 0 < a.2) :
    rawRatVal (rawRatDivConst c a) = (1 / (c : ℚ)) * rawRatVal a := by
  have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha' : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rawRatVal rawRatDivConst; push_cast; field_simp [hc', ha']

lemma rawRatLeBool_iff {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    rawRatLeBool a b = true ↔ rawRatVal a ≤ rawRatVal b := by
  unfold rawRatLeBool rawRatVal
  have ha' : (0 : ℚ) < (a.2 : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.2 : ℚ) := by exact_mod_cast hb
  rw [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, sub_nonneg, div_le_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

private noncomputable def ptmNatToInt : PTM2 natEnc intBitEnc (fun n : ℕ => (n : ℤ)) where
  spec := ArithSubroutines.tmNatToInt
  poly := ⟨20, 1, fun n => by
    have hc := ArithSubroutines.tmNatToInt_cost n
    simp only [pow_one]; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmNatToInt

private noncomputable def ptmIntIsNeg : PTM2 intBitEnc boolBitEnc (fun z : ℤ => decide (z < 0)) where
  spec := ArithSubroutines.tmIntIsNeg
  poly := ⟨20, 1, fun z => by
    have hc := ArithSubroutines.tmIntIsNeg_cost z
    have hL : (intBitEnc z).length = (natEnc z.natAbs).length + 1 := by simp [intBitEnc]
    simp only [pow_one, hL]; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntIsNeg

private noncomputable def ptmIntAdd : PTM2 (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun p : ℤ × ℤ => p.1 + p.2) where
  spec := ArithSubroutines.tmIntAdd
  poly := ⟨300000, 1, fun p => by
    have hc := ArithSubroutines.tmIntAdd_cost p
    have hL : (pairBitEnc intBitEnc intBitEnc p).length =
        2 * ((natEnc p.1.natAbs).length + 1) + 2 + ((natEnc p.2.natAbs).length + 1) := by
      simp [pairBitEnc_length, intBitEnc]
    simp only [pow_one, hL]; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntAdd

private noncomputable def ptmIntSub : PTM2 (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun p : ℤ × ℤ => p.1 - p.2) where
  spec := ArithSubroutines.tmIntSub
  poly := ⟨600000, 1, fun p => by
    have hc := ArithSubroutines.tmIntSub_cost p
    have hL : (pairBitEnc intBitEnc intBitEnc p).length =
        2 * ((natEnc p.1.natAbs).length + 1) + 2 + ((natEnc p.2.natAbs).length + 1) := by
      simp [pairBitEnc_length, intBitEnc]
    simp only [pow_one, hL]; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntSub

private noncomputable def ptmIntMul : PTM2 (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun p : ℤ × ℤ => p.1 * p.2) where
  spec := ArithSubroutines.tmIntMul
  poly := ⟨5 * 10 ^ 7, 2, fun p => by
    have hc := ArithSubroutines.tmIntMul_cost p
    have hL : (pairBitEnc intBitEnc intBitEnc p).length =
        2 * ((natEnc p.1.natAbs).length + 1) + 2 + ((natEnc p.2.natAbs).length + 1) := by
      simp [pairBitEnc_length, intBitEnc]
    have h1 : (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1 ≤
        (pairBitEnc intBitEnc intBitEnc p).length + 1 := by omega
    have hsq : ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 ≤
        ((pairBitEnc intBitEnc intBitEnc p).length + 1) ^ 2 := Nat.pow_le_pow_left h1 2
    have hlin : (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1 ≤
        ((pairBitEnc intBitEnc intBitEnc p).length + 1) ^ 2 := by
      have hpos : 1 ≤ (pairBitEnc intBitEnc intBitEnc p).length + 1 := by omega
      calc _ ≤ (pairBitEnc intBitEnc intBitEnc p).length + 1 := h1
        _ ≤ ((pairBitEnc intBitEnc intBitEnc p).length + 1) ^ 2 := by
            rw [sq]; exact Nat.le_mul_of_pos_left _ hpos
    have h1sq : 1 ≤ ((pairBitEnc intBitEnc intBitEnc p).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntMul

noncomputable def ptmRawRatAdd :
    PTM2 (pairBitEnc rawRatEnc rawRatEnc) rawRatEnc (fun p => rawRatAdd p.1 p.2) :=
  let mA := PTM2.fst rawRatEnc rawRatEnc
  let mB := PTM2.snd rawRatEnc rawRatEnc
  let mAn := mA.comp (PTM2.fst intBitEnc natEnc)
  let mAd := mA.comp (PTM2.snd intBitEnc natEnc)
  let mBn := mB.comp (PTM2.fst intBitEnc natEnc)
  let mBd := mB.comp (PTM2.snd intBitEnc natEnc)
  let mNum := (((mAn.pair (mBd.comp ptmNatToInt)).comp ptmIntMul).pair
    ((mBn.pair (mAd.comp ptmNatToInt)).comp ptmIntMul)).comp ptmIntAdd
  let mDen := (mAd.pair mBd).comp PTM2.natMul
  (mNum.pair mDen).weaken (fun _ => rfl)
attribute [irreducible] ptmRawRatAdd

noncomputable def ptmRawRatSub :
    PTM2 (pairBitEnc rawRatEnc rawRatEnc) rawRatEnc (fun p => rawRatSub p.1 p.2) :=
  let mA := PTM2.fst rawRatEnc rawRatEnc
  let mB := PTM2.snd rawRatEnc rawRatEnc
  let mAn := mA.comp (PTM2.fst intBitEnc natEnc)
  let mAd := mA.comp (PTM2.snd intBitEnc natEnc)
  let mBn := mB.comp (PTM2.fst intBitEnc natEnc)
  let mBd := mB.comp (PTM2.snd intBitEnc natEnc)
  let mNum := (((mAn.pair (mBd.comp ptmNatToInt)).comp ptmIntMul).pair
    ((mBn.pair (mAd.comp ptmNatToInt)).comp ptmIntMul)).comp ptmIntSub
  let mDen := (mAd.pair mBd).comp PTM2.natMul
  (mNum.pair mDen).weaken (fun _ => rfl)
attribute [irreducible] ptmRawRatSub

noncomputable def ptmRawRatDivConst (c : ℕ) :
    PTM2 rawRatEnc rawRatEnc (rawRatDivConst c) :=
  let mN := PTM2.fst intBitEnc natEnc
  let mD := PTM2.snd intBitEnc natEnc
  let mCD := ((PTM2.const rawRatEnc natEnc c).pair mD).comp PTM2.natMul
  (mN.pair mCD).weaken (fun _ => rfl)
attribute [irreducible] ptmRawRatDivConst

noncomputable def ptmRawRatLe :
    PTM2 (pairBitEnc rawRatEnc rawRatEnc) boolBitEnc (fun p => rawRatLeBool p.1 p.2) :=
  let mA := PTM2.fst rawRatEnc rawRatEnc
  let mB := PTM2.snd rawRatEnc rawRatEnc
  let mAn := mA.comp (PTM2.fst intBitEnc natEnc)
  let mAd := mA.comp (PTM2.snd intBitEnc natEnc)
  let mBn := mB.comp (PTM2.fst intBitEnc natEnc)
  let mBd := mB.comp (PTM2.snd intBitEnc natEnc)
  let mDiff := (((mBn.pair (mAd.comp ptmNatToInt)).comp ptmIntMul).pair
    ((mAn.pair (mBd.comp ptmNatToInt)).comp ptmIntMul)).comp ptmIntSub
  ((mDiff.comp ptmIntIsNeg).comp PTM2.boolNot).weaken (fun _ => rfl)
attribute [irreducible] ptmRawRatLe

/-! ## Section 3: Exact 8-Term `F_{30}(T; N, k)` Evaluator (`tmEvalF30`) -/

abbrev RawRat4 := (RawRat × RawRat) × (RawRat × RawRat)
abbrev RawRat8 := RawRat4 × RawRat4
abbrev rawRat2Enc : RawRat × RawRat → List Bool := pairBitEnc rawRatEnc rawRatEnc
abbrev rawRat4Enc : RawRat4 → List Bool := pairBitEnc rawRat2Enc rawRat2Enc
abbrev rawRat8Enc : RawRat8 → List Bool := pairBitEnc rawRat4Enc rawRat4Enc

def f30Combine8 (p : RawRat8) : RawRat :=
  let t1 := p.1.1.1
  let t2 := rawRatDivConst 2 p.1.1.2
  let t3 := rawRatDivConst 3 p.1.2.1
  let t5 := rawRatDivConst 5 p.1.2.2
  let t6 := rawRatDivConst 6 p.2.1.1
  let t10 := rawRatDivConst 10 p.2.1.2
  let t15 := rawRatDivConst 15 p.2.2.1
  let t30 := rawRatDivConst 30 p.2.2.2
  rawRatSub (rawRatAdd (rawRatAdd t1 t6) (rawRatAdd t10 t15))
            (rawRatAdd (rawRatAdd t2 t3) (rawRatAdd t5 t30))

private noncomputable def ptmCombine8F30 : PTM2 rawRat8Enc rawRatEnc f30Combine8 :=
  let mL := PTM2.fst rawRat4Enc rawRat4Enc
  let mR := PTM2.snd rawRat4Enc rawRat4Enc
  let m12 := mL.comp (PTM2.fst rawRat2Enc rawRat2Enc)
  let m35 := mL.comp (PTM2.snd rawRat2Enc rawRat2Enc)
  let m610 := mR.comp (PTM2.fst rawRat2Enc rawRat2Enc)
  let m1530 := mR.comp (PTM2.snd rawRat2Enc rawRat2Enc)
  let t1 := m12.comp (PTM2.fst rawRatEnc rawRatEnc)
  let t2 := (m12.comp (PTM2.snd rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 2)
  let t3 := (m35.comp (PTM2.fst rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 3)
  let t5 := (m35.comp (PTM2.snd rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 5)
  let t6 := (m610.comp (PTM2.fst rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 6)
  let t10 := (m610.comp (PTM2.snd rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 10)
  let t15 := (m1530.comp (PTM2.fst rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 15)
  let t30 := (m1530.comp (PTM2.snd rawRatEnc rawRatEnc)).comp (ptmRawRatDivConst 30)
  let mPos := (((t1.pair t6).comp ptmRawRatAdd).pair ((t10.pair t15).comp ptmRawRatAdd)).comp ptmRawRatAdd
  let mNeg := (((t2.pair t3).comp ptmRawRatAdd).pair ((t5.pair t30).comp ptmRawRatAdd)).comp ptmRawRatAdd
  (mPos.pair mNeg).comp ptmRawRatSub |>.weaken (fun _ => rfl)
attribute [irreducible] ptmCombine8F30

/-- Exact unreduced rational representation of `F_{30}(T; N, k)` produced by `tmEvalF30`. -/
noncomputable def f30RawFn (T N k : ℕ) : RawRat :=
  let r := fun j : ℕ => ((Pi_j_rat j T N k).num, (Pi_j_rat j T N k).den)
  f30Combine8 (((r 1, r 2), (r 3, r 5)), ((r 6, r 10), (r 15, r 30)))

lemma f30RawFn_pos (T N k : ℕ) : 0 < (f30RawFn T N k).2 := by
  unfold f30RawFn f30Combine8
  refine rawRatSub_pos (rawRatAdd_pos (rawRatAdd_pos ?_ ?_) (rawRatAdd_pos ?_ ?_))
    (rawRatAdd_pos (rawRatAdd_pos ?_ ?_) (rawRatAdd_pos ?_ ?_))
  · exact (Pi_j_rat 1 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 6 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 10 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 15 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 2 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 3 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 5 T N k).pos
  · exact rawRatDivConst_pos (by decide) (Pi_j_rat 30 T N k).pos

lemma f30RawFn_val (T N k : ℕ) : rawRatVal (f30RawFn T N k) = F30_rat T N k := by
  unfold f30RawFn f30Combine8
  have hq : ∀ j, rawRatVal ((Pi_j_rat j T N k).num, (Pi_j_rat j T N k).den) = Pi_j_rat j T N k :=
    fun j => by unfold rawRatVal; exact Rat.num_div_den (Pi_j_rat j T N k)
  rw [rawRatSub_val
        (rawRatAdd_pos (rawRatAdd_pos (Pi_j_rat 1 T N k).pos (rawRatDivConst_pos (by decide) (Pi_j_rat 6 T N k).pos))
          (rawRatAdd_pos (rawRatDivConst_pos (by decide) (Pi_j_rat 10 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 15 T N k).pos)))
        (rawRatAdd_pos (rawRatAdd_pos (rawRatDivConst_pos (by decide) (Pi_j_rat 2 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 3 T N k).pos))
          (rawRatAdd_pos (rawRatDivConst_pos (by decide) (Pi_j_rat 5 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 30 T N k).pos))),
      rawRatAdd_val
        (rawRatAdd_pos (Pi_j_rat 1 T N k).pos (rawRatDivConst_pos (by decide) (Pi_j_rat 6 T N k).pos))
        (rawRatAdd_pos (rawRatDivConst_pos (by decide) (Pi_j_rat 10 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 15 T N k).pos)),
      rawRatAdd_val (Pi_j_rat 1 T N k).pos (rawRatDivConst_pos (by decide) (Pi_j_rat 6 T N k).pos),
      rawRatAdd_val (rawRatDivConst_pos (by decide) (Pi_j_rat 10 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 15 T N k).pos),
      rawRatAdd_val
        (rawRatAdd_pos (rawRatDivConst_pos (by decide) (Pi_j_rat 2 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 3 T N k).pos))
        (rawRatAdd_pos (rawRatDivConst_pos (by decide) (Pi_j_rat 5 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 30 T N k).pos)),
      rawRatAdd_val (rawRatDivConst_pos (by decide) (Pi_j_rat 2 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 3 T N k).pos),
      rawRatAdd_val (rawRatDivConst_pos (by decide) (Pi_j_rat 5 T N k).pos) (rawRatDivConst_pos (by decide) (Pi_j_rat 30 T N k).pos),
      rawRatDivConst_val (by decide) (Pi_j_rat 6 T N k).pos,
      rawRatDivConst_val (by decide) (Pi_j_rat 10 T N k).pos,
      rawRatDivConst_val (by decide) (Pi_j_rat 15 T N k).pos,
      rawRatDivConst_val (by decide) (Pi_j_rat 2 T N k).pos,
      rawRatDivConst_val (by decide) (Pi_j_rat 3 T N k).pos,
      rawRatDivConst_val (by decide) (Pi_j_rat 5 T N k).pos,
      rawRatDivConst_val (by decide) (Pi_j_rat 30 T N k).pos,
      hq 1, hq 2, hq 3, hq 5, hq 6, hq 10, hq 15, hq 30, F30_rat_explicit]
  push_cast; ring

lemma piJ_num_den_len {j T N k : ℕ} (hj : 1 ≤ j) :
    let M := max (natEnc N).length (natEnc T).length + 2
    (natEnc (Pi_j_rat j T N k).num.natAbs).length ≤ 3 * M + 1 ∧
    (natEnc (Pi_j_rat j T N k).den).length ≤ 2 * M + 1 := by
  intro M
  set q := Pi_j_rat j T N k
  have hT_lt : T < 2 ^ M := lt_of_lt_of_le (lt_two_pow_natEnc_length T)
    (Nat.pow_le_pow_right (by decide) (by dsimp only [M]; omega))
  obtain ⟨z, hz⟩ := L_M_mul_Pi_j_rat_isInt hj hT_lt
  have hLM_pos : 0 < L_M M := L_M_pos M
  have hLM_le : L_M M ≤ 2 ^ (2 * M) := L_M_le_two_pow_two_mul M
  have hden_dvd : q.den ∣ L_M M := by
    have hmul : (L_M M : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h1 : (L_M M : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = (z : ℚ) := by rwa [Rat.num_div_den]
      field_simp [hqd] at h1; linarith
    have hZ : (L_M M : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hmul
    have hnat : L_M M * q.num.natAbs = z.natAbs * q.den := by
      have := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul] using this
    have hdvd_prod : q.den ∣ L_M M * q.num.natAbs := ⟨z.natAbs, by rw [hnat, mul_comm]⟩
    exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_right hdvd_prod
  have hden_le : q.den ≤ 2 ^ (2 * M) := le_trans (Nat.le_of_dvd hLM_pos hden_dvd) hLM_le
  have hq_nn : 0 ≤ q := Finset.sum_nonneg (fun _ _ => vonMangoldtDivLogRat_nonneg _)
  have hq_le : q ≤ (T : ℚ) := by
    calc q ≤ ∑ _n ∈ (Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N]), (1 : ℚ) :=
          Finset.sum_le_sum (fun _ _ => vonMangoldtDivLogRat_le_one _)
      _ = (((Finset.Icc 2 T).filter (fun n => n ^ j ≤ T ∧ n ^ j ≡ k [MOD N])).card : ℚ) := by simp
      _ ≤ (T : ℚ) := by
          exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp [Nat.card_Icc])
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hnum_le_q : (q.num : ℚ) ≤ (T : ℚ) * (q.den : ℚ) := by
    have hqd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
    have h1 : (q.num : ℚ) / (q.den : ℚ) ≤ (T : ℚ) := by rwa [Rat.num_div_den]
    exact (div_le_iff₀ hqd).mp h1
  have hnum_le_nat : q.num.natAbs ≤ T * q.den := by
    have hZ : q.num ≤ (T : ℤ) * (q.den : ℤ) := by exact_mod_cast hnum_le_q
    omega
  have hnum_lt : q.num.natAbs < 2 ^ (3 * M) := by
    calc q.num.natAbs ≤ T * q.den := hnum_le_nat
      _ < 2 ^ M * 2 ^ (2 * M) := by
          have : T * q.den ≤ T * 2 ^ (2 * M) := Nat.mul_le_mul_left T hden_le
          have h2 : T * 2 ^ (2 * M) < 2 ^ M * 2 ^ (2 * M) :=
            Nat.mul_lt_mul_of_pos_right hT_lt (pow_pos (by decide) _)
          omega
      _ = 2 ^ (3 * M) := by rw [← pow_add]; congr 1; omega
  have hlen_lt : ∀ x e, x < 2 ^ e → (natEnc x).length ≤ e := fun x e hx => by
    by_cases h0 : x = 0
    · rw [h0, natEnc_length_zero]; omega
    · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hx
      have h1 := natEnc_length_le_log2_add_one x; omega
  have hden_lt : q.den < 2 ^ (2 * M + 1) := lt_of_le_of_lt hden_le (Nat.pow_lt_pow_right (by decide) (by omega))
  exact ⟨le_trans (hlen_lt _ _ hnum_lt) (by omega), hlen_lt _ _ hden_lt⟩

lemma rawRat_len_le {T N k : ℕ} :
    let M := max (natEnc N).length (natEnc T).length + 2
    (rawRatEnc (f30RawFn T N k)).length ≤ 200 * M + 120 := by
  intro M
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hL : ∀ j, 1 ≤ j →
      (natEnc (Pi_j_rat j T N k).num.natAbs).length ≤ 3 * M + 1 ∧
      (natEnc (Pi_j_rat j T N k).den).length ≤ 2 * M + 1 := fun j hj => piJ_num_den_len hj
  have hAddB : ∀ (a b : RawRat) (Na Da Nb Db : ℕ),
      (natEnc a.1.natAbs).length ≤ Na → (natEnc a.2).length ≤ Da →
      (natEnc b.1.natAbs).length ≤ Nb → (natEnc b.2).length ≤ Db →
      (natEnc (rawRatAdd a b).1.natAbs).length ≤ max (Na + Db) (Nb + Da) + 1 ∧
      (natEnc (rawRatAdd a b).2).length ≤ Da + Db := fun a b Na Da Nb Db h1 h2 h3 h4 => by
    unfold rawRatAdd; dsimp only
    refine ⟨?_, le_trans (natEnc_length_mul_le a.2 b.2) (by omega)⟩
    have ha := ArithSubroutines.natEnc_length_intAdd_le (a.1 * (b.2 : ℤ)) (b.1 * (a.2 : ℤ))
    have hm1 : (natEnc (a.1 * (b.2 : ℤ)).natAbs).length ≤ Na + Db := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact le_trans (natEnc_length_mul_le _ _) (by omega)
    have hm2 : (natEnc (b.1 * (a.2 : ℤ)).natAbs).length ≤ Nb + Da := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact le_trans (natEnc_length_mul_le _ _) (by omega)
    omega
  have hSubB : ∀ (a b : RawRat) (Na Da Nb Db : ℕ),
      (natEnc a.1.natAbs).length ≤ Na → (natEnc a.2).length ≤ Da →
      (natEnc b.1.natAbs).length ≤ Nb → (natEnc b.2).length ≤ Db →
      (natEnc (rawRatSub a b).1.natAbs).length ≤ max (Na + Db) (Nb + Da) + 1 ∧
      (natEnc (rawRatSub a b).2).length ≤ Da + Db := fun a b Na Da Nb Db h1 h2 h3 h4 => by
    unfold rawRatSub; dsimp only
    refine ⟨?_, le_trans (natEnc_length_mul_le a.2 b.2) (by omega)⟩
    have ha := ArithSubroutines.natEnc_length_intAdd_le (a.1 * (b.2 : ℤ)) (-(b.1 * (a.2 : ℤ)))
    rw [← sub_eq_add_neg, Int.natAbs_neg] at ha
    have hm1 : (natEnc (a.1 * (b.2 : ℤ)).natAbs).length ≤ Na + Db := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact le_trans (natEnc_length_mul_le _ _) (by omega)
    have hm2 : (natEnc (b.1 * (a.2 : ℤ)).natAbs).length ≤ Nb + Da := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact le_trans (natEnc_length_mul_le _ _) (by omega)
    omega
  have hDivB : ∀ c ≤ 30, ∀ a : RawRat,
      (natEnc a.1.natAbs).length ≤ 3 * M + 1 → (natEnc a.2).length ≤ 2 * M + 1 →
      (natEnc (rawRatDivConst c a).1.natAbs).length ≤ 3 * M + 1 ∧
      (natEnc (rawRatDivConst c a).2).length ≤ 2 * M + 6 := fun c hc a h1 h2 => by
    unfold rawRatDivConst; dsimp only
    refine ⟨h1, ?_⟩
    have hm := natEnc_length_mul_le c a.2
    have hc5 : (natEnc c).length ≤ 5 := by
      by_cases h0 : c = 0
      · rw [h0, natEnc_length_zero]; omega
      · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr (show c < 2 ^ 5 by omega)
        have := natEnc_length_le_log2_add_one c; omega
    omega
  set r : ℕ → RawRat := fun j => ((Pi_j_rat j T N k).num, (Pi_j_rat j T N k).den)
  have h1 := hL 1 (by decide); have h2 := hL 2 (by decide); have h3 := hL 3 (by decide); have h5 := hL 5 (by decide)
  have h6 := hL 6 (by decide); have h10 := hL 10 (by decide); have h15 := hL 15 (by decide); have h30 := hL 30 (by decide)
  have d2 := hDivB 2 (by decide) (r 2) h2.1 h2.2
  have d3 := hDivB 3 (by decide) (r 3) h3.1 h3.2
  have d5 := hDivB 5 (by decide) (r 5) h5.1 h5.2
  have d6 := hDivB 6 (by decide) (r 6) h6.1 h6.2
  have d10 := hDivB 10 (by decide) (r 10) h10.1 h10.2
  have d15 := hDivB 15 (by decide) (r 15) h15.1 h15.2
  have d30 := hDivB 30 (by decide) (r 30) h30.1 h30.2
  have p1 := hAddB (r 1) (rawRatDivConst 6 (r 6)) (3 * M + 1) (2 * M + 6) (3 * M + 1) (2 * M + 6) h1.1 (le_trans h1.2 (by omega)) d6.1 d6.2
  have p2 := hAddB (rawRatDivConst 10 (r 10)) (rawRatDivConst 15 (r 15)) (3 * M + 1) (2 * M + 6) (3 * M + 1) (2 * M + 6) d10.1 d10.2 d15.1 d15.2
  have p3 := hAddB (rawRatAdd (r 1) (rawRatDivConst 6 (r 6))) (rawRatAdd (rawRatDivConst 10 (r 10)) (rawRatDivConst 15 (r 15)))
    (5 * M + 8) (4 * M + 12) (5 * M + 8) (4 * M + 12)
    (le_trans p1.1 (by omega)) (le_trans p1.2 (by omega)) (le_trans p2.1 (by omega)) (le_trans p2.2 (by omega))
  have n1 := hAddB (rawRatDivConst 2 (r 2)) (rawRatDivConst 3 (r 3)) (3 * M + 1) (2 * M + 6) (3 * M + 1) (2 * M + 6) d2.1 d2.2 d3.1 d3.2
  have n2 := hAddB (rawRatDivConst 5 (r 5)) (rawRatDivConst 30 (r 30)) (3 * M + 1) (2 * M + 6) (3 * M + 1) (2 * M + 6) d5.1 d5.2 d30.1 d30.2
  have n3 := hAddB (rawRatAdd (rawRatDivConst 2 (r 2)) (rawRatDivConst 3 (r 3))) (rawRatAdd (rawRatDivConst 5 (r 5)) (rawRatDivConst 30 (r 30)))
    (5 * M + 8) (4 * M + 12) (5 * M + 8) (4 * M + 12)
    (le_trans n1.1 (by omega)) (le_trans n1.2 (by omega)) (le_trans n2.1 (by omega)) (le_trans n2.2 (by omega))
  have fin := hSubB
    (rawRatAdd (rawRatAdd (r 1) (rawRatDivConst 6 (r 6))) (rawRatAdd (rawRatDivConst 10 (r 10)) (rawRatDivConst 15 (r 15))))
    (rawRatAdd (rawRatAdd (rawRatDivConst 2 (r 2)) (rawRatDivConst 3 (r 3))) (rawRatAdd (rawRatDivConst 5 (r 5)) (rawRatDivConst 30 (r 30))))
    (9 * M + 21) (8 * M + 24) (9 * M + 21) (8 * M + 24)
    (le_trans p3.1 (by omega)) (le_trans p3.2 (by omega)) (le_trans n3.1 (by omega)) (le_trans n3.2 (by omega))
  change (rawRatEnc (rawRatSub
    (rawRatAdd (rawRatAdd (r 1) (rawRatDivConst 6 (r 6))) (rawRatAdd (rawRatDivConst 10 (r 10)) (rawRatDivConst 15 (r 15))))
    (rawRatAdd (rawRatAdd (rawRatDivConst 2 (r 2)) (rawRatDivConst 3 (r 3))) (rawRatAdd (rawRatDivConst 5 (r 5)) (rawRatDivConst 30 (r 30)))))).length ≤ 200 * M + 120
  rw [rawRatEnc, pairBitEnc_length]
  change 2 * ((natEnc _).length + 1) + 2 + (natEnc _).length ≤ 200 * M + 120
  omega

/-- Valid query `(T, N, k)` for `F_{30}(T; N, k)` with `1 ≤ N`, `k < N`. -/
structure F30Query where
  T : ℕ
  N : ℕ
  k : ℕ
  hN : 1 ≤ N
  hk : k < N

def F30Query.M_T (q : F30Query) : ℕ := max (natEnc q.N).length (natEnc q.T).length + 2

def f30QueryEnc (q : F30Query) : List Bool := pairBitEnc natEnc nat2Enc (q.T, (q.N, q.k))

private def f30ToPiJ (j : ℕ) (hj : j ∣ 30) (q : F30Query) : PiJInput :=
  ⟨j, q.T, q.N, q.k, hj, q.hN, q.hk⟩

private noncomputable def ptmAttachJ (j : ℕ) :
    PTM2 (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc) (fun p => ((j, p.1), p.2)) :=
  ((PTM2.const (pairBitEnc natEnc nat2Enc) natEnc j).pair (PTM2.fst natEnc nat2Enc)).pair
    (PTM2.snd natEnc nat2Enc)
attribute [irreducible] ptmAttachJ

/-- Alphabet-polymorphic `TM2Spec.comp` time/space helper. -/
lemma comp_ts_any {α β γ αΓ βΓ γΓ : Type} [Fintype αΓ] [Fintype βΓ] [Fintype γΓ]
    [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ s₁ t₂ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf (f a) ≤ t₂ ∧ M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have ht := tm2Spec_comp_timeOf M₁ M₂ a
  have hs := tm2Spec_comp_spaceOf_le M₁ M₂ a
  exact ⟨by omega, by omega⟩

private noncomputable def tmCallPiJ (O : PiJEvalOracleTM2) (j : ℕ) (hj : j ∣ 30) :
    TM2Spec f30QueryEnc rawRatEnc (fun q => ((Pi_j_rat j q.T q.N q.k).num, (Pi_j_rat j q.T q.N q.k).den)) :=
  let mPrep : TM2Spec f30QueryEnc piJInEnc (f30ToPiJ j hj) :=
    tmReencOut (tmComap (ptmAttachJ j).spec (fun q : F30Query => (q.T, (q.N, q.k))) (fun _ => rfl))
      (f30ToPiJ j hj) (fun _ => rfl)
  TM2Spec.comp (TM2Spec.comp mPrep O.M_Pi) tmDecodeRatEnc
attribute [irreducible] tmCallPiJ

private lemma tmCallPiJ_cost (O : PiJEvalOracleTM2) (j : ℕ) (hj : j ∣ 30) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ q : F30Query,
      ((tmCallPiJ O j hj).timeOf q : ℝ) ≤
        (C : ℝ) * (q.M_T : ℝ) ^ d * (2 : ℝ) ^ (O.c_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) ∧
      (tmCallPiJ O j hj).spaceOf q ≤ C * q.M_T ^ d := by
  obtain ⟨Cp, dp, hP⟩ := (ptmAttachJ j).poly
  let D := max (max dp O.d_t) (max O.d_s 2) + 1
  let B0 := 100 * (j + 10)
  let C := 10 ^ 6 * (Cp + O.A_t + O.A_s + 100) * B0 ^ D
  refine ⟨C, D, Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.one_le_pow _ _ (by dsimp only [B0]; omega)), fun q => ?_⟩
  have hMT2 : 2 ≤ q.M_T := by unfold F30Query.M_T; omega
  have hMT1 : 1 ≤ q.M_T := by omega
  have hNL : (natEnc q.N).length ≤ q.M_T := by unfold F30Query.M_T; omega
  have hTL : (natEnc q.T).length ≤ q.M_T := by unfold F30Query.M_T; omega
  have hkL : (natEnc q.k).length ≤ q.M_T := le_trans (natEnc_length_mono (le_of_lt q.hk)) hNL
  have hj1 : 1 ≤ j := Nat.pos_of_dvd_of_pos hj (by decide)
  have hj30 : j ≤ 30 := Nat.le_of_dvd (by decide) hj
  have hjL : (natEnc j).length ≤ 5 := by
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (show j < 2 ^ 5 by omega)
    have := natEnc_length_le_log2_add_one j; omega
  have hInL : (f30QueryEnc q).length ≤ 10 * q.M_T := by
    unfold f30QueryEnc; simp only [nat2Enc, pairBitEnc_length]; omega
  have hPiL : (piJInEnc (f30ToPiJ j hj q)).length ≤ 30 * q.M_T := by
    unfold piJInEnc f30ToPiJ; simp only [nat2Enc, pairBitEnc_length]; omega
  have hnd := piJ_num_den_len (T := q.T) (N := q.N) (k := q.k) hj1
  have hRatL : (ratEnc (Pi_j_rat j q.T q.N q.k)).length ≤ 10 * q.M_T := by
    unfold ratEnc; simp only [List.length_append, List.length_map, intBitEnc, List.length_cons]
    change (natEnc (Pi_j_rat j q.T q.N q.k).num.natAbs).length + 1 + 1 + (natEnc (Pi_j_rat j q.T q.N q.k).den).length ≤ _
    change (natEnc (Pi_j_rat j q.T q.N q.k).num.natAbs).length ≤ 3 * q.M_T + 1 ∧
      (natEnc (Pi_j_rat j q.T q.N q.k).den).length ≤ 2 * q.M_T + 1 at hnd
    omega
  have hRawL : (rawRatEnc ((Pi_j_rat j q.T q.N q.k).num, (Pi_j_rat j q.T q.N q.k).den)).length ≤ 20 * q.M_T := by
    simp only [rawRatEnc, pairBitEnc_length, intBitEnc, List.length_cons]
    change 2 * ((natEnc (Pi_j_rat j q.T q.N q.k).num.natAbs).length + 1) + 2 + (natEnc (Pi_j_rat j q.T q.N q.k).den).length ≤ _
    change (natEnc (Pi_j_rat j q.T q.N q.k).num.natAbs).length ≤ 3 * q.M_T + 1 ∧
      (natEnc (Pi_j_rat j q.T q.N q.k).den).length ≤ 2 * q.M_T + 1 at hnd
    omega
  have hOb := O.bound (f30ToPiJ j hj q)
  have hMT_eq : (f30ToPiJ j hj q).M_T = q.M_T := rfl
  rw [hMT_eq] at hOb
  have hPrep : (ptmAttachJ j).spec.timeOf (q.T, (q.N, q.k)) ≤ Cp * B0 ^ D * q.M_T ^ D ∧
      (ptmAttachJ j).spec.spaceOf (q.T, (q.N, q.k)) ≤ Cp * B0 ^ D * q.M_T ^ D := by
    have hc := hP (q.T, (q.N, q.k))
    have hlen : (pairBitEnc natEnc nat2Enc (q.T, (q.N, q.k))).length + 1 ≤ B0 * q.M_T := by
      change (f30QueryEnc q).length + 1 ≤ _
      have hB100 : 100 ≤ B0 := by dsimp only [B0]; omega
      have hmul : 100 * q.M_T ≤ B0 * q.M_T := Nat.mul_le_mul_right _ hB100
      omega
    have hpow : ((pairBitEnc natEnc nat2Enc (q.T, (q.N, q.k))).length + 1) ^ dp ≤ B0 ^ D * q.M_T ^ D := by
      calc _ ≤ (B0 * q.M_T) ^ dp := Nat.pow_le_pow_left hlen dp
        _ ≤ (B0 * q.M_T) ^ D := Nat.pow_le_pow_right (Nat.mul_pos (by dsimp only [B0]; omega) hMT1) (by dsimp only [D]; omega)
        _ = B0 ^ D * q.M_T ^ D := mul_pow B0 q.M_T D
    exact ⟨le_trans hc.1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cp hpow),
           le_trans hc.2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cp hpow)⟩
  have hDec := tmDecodeRatEnc_cost (Pi_j_rat j q.T q.N q.k)
  set P := B0 ^ D * q.M_T ^ D
  have hB01 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hM_le_P : q.M_T ≤ P := by
    have h1 : 1 ≤ B0 ^ D := Nat.one_le_pow _ _ hB01
    have h2 : q.M_T ≤ q.M_T ^ D := by simpa [pow_one] using Nat.pow_le_pow_right hMT1 (show 1 ≤ D by dsimp only [D]; omega)
    exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  have h1P : 1 ≤ P := le_trans hMT1 hM_le_P
  have hMds : q.M_T ^ O.d_s ≤ P :=
    le_trans (Nat.pow_le_pow_right hMT1 (by dsimp only [D]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB01))
  have hMdt : q.M_T ^ O.d_t ≤ P :=
    le_trans (Nat.pow_le_pow_right hMT1 (by dsimp only [D]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB01))
  set T_pi := O.M_Pi.timeOf (f30ToPiJ j hj q)
  have hOS : O.M_Pi.spaceOf (f30ToPiJ j hj q) ≤ O.A_s * P := le_trans hOb.2 (Nat.mul_le_mul_left O.A_s hMds)
  unfold tmCallPiJ; dsimp only
  let mPrep : TM2Spec f30QueryEnc piJInEnc (f30ToPiJ j hj) :=
    tmReencOut (tmComap (ptmAttachJ j).spec (fun q : F30Query => (q.T, (q.N, q.k))) (fun _ => rfl))
      (f30ToPiJ j hj) (fun _ => rfl)
  have hmPrepTS : mPrep.timeOf q ≤ Cp * P ∧ mPrep.spaceOf q ≤ Cp * P := by
    dsimp only [mPrep, tmReencOut, tmComap]
    exact ⟨by dsimp only [P]; rw [← Nat.mul_assoc]; exact hPrep.1,
           by dsimp only [P]; rw [← Nat.mul_assoc]; exact hPrep.2⟩
  have hStep1 := comp_ts_any mPrep O.M_Pi q hmPrepTS (t₂ := T_pi) (s₂ := O.A_s * P) ⟨le_rfl, hOS⟩
  have hStep2 := comp_ts_any (TM2Spec.comp mPrep O.M_Pi) tmDecodeRatEnc q hStep1 hDec
  have hRatL' : (ratEnc (Pi_j_rat_of_input (f30ToPiJ j hj q))).length ≤ 10 * q.M_T := hRatL
  have hRawL' : (pairBitEnc intBitEnc natEnc ((Pi_j_rat_of_input (f30ToPiJ j hj q)).num,
      (Pi_j_rat_of_input (f30ToPiJ j hj q)).den)).length ≤ 20 * q.M_T := hRawL
  have hTimeNat : (TM2Spec.comp (TM2Spec.comp mPrep O.M_Pi) tmDecodeRatEnc).timeOf q ≤
      16 * T_pi + 16 * (Cp * P) + 1000 * P := by
    have h1 := hStep2.1; omega
  have hSpaceNat : (TM2Spec.comp (TM2Spec.comp mPrep O.M_Pi) tmDecodeRatEnc).spaceOf q ≤
      Cp * P + O.A_s * P + 1000 * P := by
    have h2 := hStep2.2; omega
  have hCP : C * q.M_T ^ D = 10 ^ 6 * (Cp * P) + 10 ^ 6 * (O.A_t * P) + 10 ^ 6 * (O.A_s * P) + 10 ^ 8 * P := by
    dsimp only [C, P]; ring
  constructor
  · set E : ℝ := (2 : ℝ) ^ (O.c_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ)))
    have hlog_pos : 0 < Real.log (q.M_T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q.M_T))
    have hE1 : (1 : ℝ) ≤ E := by
      dsimp only [E]; rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := O.hc_pos; positivity)
    have hTpi_r : (T_pi : ℝ) ≤ (O.A_t : ℝ) * (P : ℝ) * E := by
      have h1 : (q.M_T : ℝ) ^ O.d_t ≤ (P : ℝ) := by exact_mod_cast hMdt
      have hAt_nn : (0 : ℝ) ≤ (O.A_t : ℝ) := Nat.cast_nonneg _
      have hE_nn : 0 ≤ E := by linarith
      exact le_trans hOb.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hAt_nn) hE_nn)
    have hCast : ((16 * T_pi + 16 * (Cp * P) + 1000 * P : ℕ) : ℝ) ≤ ((C * q.M_T ^ D : ℕ) : ℝ) * E := by
      rw [hCP]; push_cast
      have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
      have hCp_nn : (0 : ℝ) ≤ (Cp : ℝ) * (P : ℝ) := by positivity
      have hAt_nn : (0 : ℝ) ≤ (O.A_t : ℝ) * (P : ℝ) := by positivity
      have hAs_nn : (0 : ℝ) ≤ (O.A_s : ℝ) * (P : ℝ) := by positivity
      have hE_nn : (0 : ℝ) ≤ E := by linarith
      have h1 : (Cp : ℝ) * (P : ℝ) ≤ (Cp : ℝ) * (P : ℝ) * E := le_mul_of_one_le_right hCp_nn hE1
      have h2 : (P : ℝ) ≤ (P : ℝ) * E := le_mul_of_one_le_right hP_nn hE1
      have h3 : 0 ≤ (O.A_s : ℝ) * (P : ℝ) * E := mul_nonneg hAs_nn hE_nn
      linarith
    have hNatR : ((TM2Spec.comp (TM2Spec.comp mPrep O.M_Pi) tmDecodeRatEnc).timeOf q : ℝ) ≤
        ((16 * T_pi + 16 * (Cp * P) + 1000 * P : ℕ) : ℝ) := by exact_mod_cast hTimeNat
    calc _ ≤ ((C * q.M_T ^ D : ℕ) : ℝ) * E := le_trans hNatR hCast
      _ = (C : ℝ) * (q.M_T : ℝ) ^ D * E := by push_cast; ring
  · exact le_trans hSpaceNat (by rw [hCP]; omega)

/-- Exact `FinTM2` evaluator for `F_{30}(T; N, k)` as an unreduced rational `f30RawFn T N k`. -/
noncomputable def tmEvalF30 (O : PiJEvalOracleTM2) :
    TM2Spec f30QueryEnc rawRatEnc (fun q => f30RawFn q.T q.N q.k) :=
  let m12 := TM2Spec.pair (tmCallPiJ O 1 (by decide)) (tmCallPiJ O 2 (by decide))
  let m35 := TM2Spec.pair (tmCallPiJ O 3 (by decide)) (tmCallPiJ O 5 (by decide))
  let m610 := TM2Spec.pair (tmCallPiJ O 6 (by decide)) (tmCallPiJ O 10 (by decide))
  let m1530 := TM2Spec.pair (tmCallPiJ O 15 (by decide)) (tmCallPiJ O 30 (by decide))
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m12 m35) (TM2Spec.pair m610 m1530)) ptmCombine8F30.spec
attribute [irreducible] tmEvalF30

theorem tmEvalF30_cost (O : PiJEvalOracleTM2) :
    ∃ (C_F d_F : ℕ), 1 ≤ C_F ∧ ∀ q : F30Query,
      ((tmEvalF30 O).timeOf q : ℝ) ≤
        (C_F : ℝ) * (q.M_T : ℝ) ^ d_F * (2 : ℝ) ^ (O.c_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) ∧
      (tmEvalF30 O).spaceOf q ≤ C_F * q.M_T ^ d_F := by
  obtain ⟨C1, d1, _, h1⟩ := tmCallPiJ_cost O 1 (by decide)
  obtain ⟨C2, d2, _, h2⟩ := tmCallPiJ_cost O 2 (by decide)
  obtain ⟨C3, d3, _, h3⟩ := tmCallPiJ_cost O 3 (by decide)
  obtain ⟨C5, d5, _, h5⟩ := tmCallPiJ_cost O 5 (by decide)
  obtain ⟨C6, d6, _, h6⟩ := tmCallPiJ_cost O 6 (by decide)
  obtain ⟨C10, d10, _, h10⟩ := tmCallPiJ_cost O 10 (by decide)
  obtain ⟨C15, d15, _, h15⟩ := tmCallPiJ_cost O 15 (by decide)
  obtain ⟨C30, d30, _, h30⟩ := tmCallPiJ_cost O 30 (by decide)
  obtain ⟨Cc, dc, hComb⟩ := ptmCombine8F30.poly
  let dmax := max (max (max d1 d2) (max d3 d5)) (max (max d6 d10) (max d15 d30))
  let D := max dmax dc + 2
  let Cmax := C1 + C2 + C3 + C5 + C6 + C10 + C15 + C30 + 1
  let C_F := 10 ^ 6 * (Cmax + Cc * 1000 ^ D + 1000)
  refine ⟨C_F, D, Nat.mul_pos (by decide) (by omega), fun q => ?_⟩
  have hMT2 : 2 ≤ q.M_T := by unfold F30Query.M_T; omega
  have hMT1 : 1 ≤ q.M_T := by omega
  have hNL : (natEnc q.N).length ≤ q.M_T := by unfold F30Query.M_T; omega
  have hTL : (natEnc q.T).length ≤ q.M_T := by unfold F30Query.M_T; omega
  have hkL : (natEnc q.k).length ≤ q.M_T := le_trans (natEnc_length_mono (le_of_lt q.hk)) hNL
  have hInL : (f30QueryEnc q).length ≤ 10 * q.M_T := by
    unfold f30QueryEnc; simp only [nat2Enc, pairBitEnc_length]; omega
  set E : ℝ := (2 : ℝ) ^ (O.c_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ)))
  have hlog_pos : 0 < Real.log (q.M_T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q.M_T))
  have hE1 : (1 : ℝ) ≤ E := by
    dsimp only [E]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := O.hc_pos; positivity)
  set S := Cmax * q.M_T ^ D
  have hM_le_S : q.M_T ≤ S := by
    have h1 : 1 ≤ Cmax := by dsimp only [Cmax]; omega
    have h2 : q.M_T ≤ q.M_T ^ D := by simpa [pow_one] using Nat.pow_le_pow_right hMT1 (show 1 ≤ D by dsimp only [D]; omega)
    dsimp only [S]; nlinarith
  have h1S : 1 ≤ S := le_trans hMT1 hM_le_S
  have hScaleCall : ∀ (j : ℕ) (hj : j ∣ 30) (Cj dj : ℕ), Cj ≤ Cmax → dj ≤ D →
      ((tmCallPiJ O j hj).timeOf q : ℝ) ≤ (Cj : ℝ) * (q.M_T : ℝ) ^ dj * E →
      (tmCallPiJ O j hj).spaceOf q ≤ Cj * q.M_T ^ dj →
      ((tmCallPiJ O j hj).timeOf q : ℝ) ≤ (S : ℝ) * E ∧ (tmCallPiJ O j hj).spaceOf q ≤ S := fun j hj Cj dj hCj hdj ht hs => by
    have hpow : q.M_T ^ dj ≤ q.M_T ^ D := Nat.pow_le_pow_right hMT1 hdj
    have hnat : Cj * q.M_T ^ dj ≤ S := Nat.mul_le_mul hCj hpow
    have hreal : (Cj : ℝ) * (q.M_T : ℝ) ^ dj ≤ (S : ℝ) := by exact_mod_cast hnat
    exact ⟨le_trans ht (mul_le_mul_of_nonneg_right hreal (by linarith)), le_trans hs hnat⟩
  have c1 := hScaleCall 1 (by decide) C1 d1 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h1 q).1 (h1 q).2
  have c2 := hScaleCall 2 (by decide) C2 d2 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h2 q).1 (h2 q).2
  have c3 := hScaleCall 3 (by decide) C3 d3 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h3 q).1 (h3 q).2
  have c5 := hScaleCall 5 (by decide) C5 d5 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h5 q).1 (h5 q).2
  have c6 := hScaleCall 6 (by decide) C6 d6 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h6 q).1 (h6 q).2
  have c10 := hScaleCall 10 (by decide) C10 d10 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h10 q).1 (h10 q).2
  have c15 := hScaleCall 15 (by decide) C15 d15 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h15 q).1 (h15 q).2
  have c30 := hScaleCall 30 (by decide) C30 d30 (by dsimp only [Cmax]; omega) (by dsimp only [D, dmax]; omega) (h30 q).1 (h30 q).2
  have hRL : ∀ j, 1 ≤ j →
      (rawRatEnc ((Pi_j_rat j q.T q.N q.k).num, (Pi_j_rat j q.T q.N q.k).den)).length ≤ 20 * q.M_T := fun j hj => by
    have hnd := piJ_num_den_len (T := q.T) (N := q.N) (k := q.k) hj
    simp only [rawRatEnc, pairBitEnc_length, intBitEnc, List.length_cons]
    change 2 * ((natEnc (Pi_j_rat j q.T q.N q.k).num.natAbs).length + 1) + 2 + (natEnc (Pi_j_rat j q.T q.N q.k).den).length ≤ _
    change (natEnc (Pi_j_rat j q.T q.N q.k).num.natAbs).length ≤ 3 * q.M_T + 1 ∧
      (natEnc (Pi_j_rat j q.T q.N q.k).den).length ≤ 2 * q.M_T + 1 at hnd
    omega
  have r1 := hRL 1 (by decide); have r2 := hRL 2 (by decide); have r3 := hRL 3 (by decide); have r5 := hRL 5 (by decide)
  have r6 := hRL 6 (by decide); have r10 := hRL 10 (by decide); have r15 := hRL 15 (by decide); have r30 := hRL 30 (by decide)
  let r := fun j : ℕ => ((Pi_j_rat j q.T q.N q.k).num, (Pi_j_rat j q.T q.N q.k).den)
  let tup : RawRat8 := (((r 1, r 2), (r 3, r 5)), ((r 6, r 10), (r 15, r 30)))
  have hTupL : (rawRat8Enc tup).length + 1 ≤ 1000 * q.M_T := by
    have hL2 : ∀ a b : RawRat, (rawRat2Enc (a, b)).length = 2 * (rawRatEnc a).length + 2 + (rawRatEnc b).length :=
      fun a b => pairBitEnc_length _ _ (a, b)
    have hL4 : ∀ a b : RawRat × RawRat, (rawRat4Enc (a, b)).length = 2 * (rawRat2Enc a).length + 2 + (rawRat2Enc b).length :=
      fun a b => pairBitEnc_length _ _ (a, b)
    have hL8 : ∀ a b : (RawRat × RawRat) × (RawRat × RawRat),
        (rawRat8Enc (a, b)).length = 2 * (rawRat4Enc a).length + 2 + (rawRat4Enc b).length :=
      fun a b => pairBitEnc_length _ _ (a, b)
    dsimp only [tup]
    rw [hL8, hL4, hL4, hL2, hL2, hL2, hL2]
    dsimp only [r]
    omega
  have hCombC := hComb tup
  have hCombPow : ((rawRat8Enc tup).length + 1) ^ dc ≤ 1000 ^ D * q.M_T ^ D := by
    calc _ ≤ (1000 * q.M_T) ^ dc := Nat.pow_le_pow_left hTupL dc
      _ ≤ (1000 * q.M_T) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      _ = 1000 ^ D * q.M_T ^ D := mul_pow 1000 q.M_T D
  have hCombTS : ptmCombine8F30.spec.timeOf tup ≤ Cc * 1000 ^ D * q.M_T ^ D ∧
      ptmCombine8F30.spec.spaceOf tup ≤ Cc * 1000 ^ D * q.M_T ^ D :=
    ⟨le_trans hCombC.1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cc hCombPow),
     le_trans hCombC.2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cc hCombPow)⟩
  have hOutL : (rawRatEnc (f30RawFn q.T q.N q.k)).length ≤ 300 * q.M_T := by
    have h := rawRat_len_le (T := q.T) (N := q.N) (k := q.k)
    change (rawRatEnc (f30RawFn q.T q.N q.k)).length ≤ 200 * q.M_T + 120 at h; omega
  let Tmax := max (max (max ((tmCallPiJ O 1 (by decide)).timeOf q) ((tmCallPiJ O 2 (by decide)).timeOf q))
                       (max ((tmCallPiJ O 3 (by decide)).timeOf q) ((tmCallPiJ O 5 (by decide)).timeOf q)))
                  (max (max ((tmCallPiJ O 6 (by decide)).timeOf q) ((tmCallPiJ O 10 (by decide)).timeOf q))
                       (max ((tmCallPiJ O 15 (by decide)).timeOf q) ((tmCallPiJ O 30 (by decide)).timeOf q)))
  have hTmax_r : (Tmax : ℝ) ≤ (S : ℝ) * E := by
    dsimp only [Tmax]
    have hmax_le : ∀ a b : ℕ, (a : ℝ) ≤ (S : ℝ) * E → (b : ℝ) ≤ (S : ℝ) * E → ((max a b : ℕ) : ℝ) ≤ (S : ℝ) * E :=
      fun a b ha hb => by rw [Nat.cast_max]; exact max_le ha hb
    exact hmax_le _ _ (hmax_le _ _ (hmax_le _ _ c1.1 c2.1) (hmax_le _ _ c3.1 c5.1))
      (hmax_le _ _ (hmax_le _ _ c6.1 c10.1) (hmax_le _ _ c15.1 c30.1))
  set K := Cc * 1000 ^ D * q.M_T ^ D
  have hFinTS : (tmEvalF30 O).timeOf q ≤ 1000 * Tmax + 10 * K + 100000 * q.M_T ∧
      (tmEvalF30 O).spaceOf q ≤ 10 * S + K + 10000 * q.M_T := by
    unfold tmEvalF30; dsimp only
    have p12 := ArithSubroutines.pair_ts (tmCallPiJ O 1 (by decide)) (tmCallPiJ O 2 (by decide)) q
      (t₁ := Tmax) (s₁ := S) (t₂ := Tmax) (s₂ := S)
      ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), c1.2⟩
      ⟨le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), c2.2⟩
    have p35 := ArithSubroutines.pair_ts (tmCallPiJ O 3 (by decide)) (tmCallPiJ O 5 (by decide)) q
      (t₁ := Tmax) (s₁ := S) (t₂ := Tmax) (s₂ := S)
      ⟨le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)), c3.2⟩
      ⟨le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)), c5.2⟩
    have p610 := ArithSubroutines.pair_ts (tmCallPiJ O 6 (by decide)) (tmCallPiJ O 10 (by decide)) q
      (t₁ := Tmax) (s₁ := S) (t₂ := Tmax) (s₂ := S)
      ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)), c6.2⟩
      ⟨le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)), c10.2⟩
    have p1530 := ArithSubroutines.pair_ts (tmCallPiJ O 15 (by decide)) (tmCallPiJ O 30 (by decide)) q
      (t₁ := Tmax) (s₁ := S) (t₂ := Tmax) (s₂ := S)
      ⟨le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), c15.2⟩
      ⟨le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), c30.2⟩
    have pL := ArithSubroutines.pair_ts _ _ q p12 p35
    have pR := ArithSubroutines.pair_ts _ _ q p610 p1530
    have pAll := ArithSubroutines.pair_ts _ _ q pL pR
    have hFin := ArithSubroutines.comp_ts _ ptmCombine8F30.spec q pAll hCombTS
    have hOutEq : (rawRatEnc (f30Combine8 tup)).length = (rawRatEnc (f30RawFn q.T q.N q.k)).length := rfl
    have hL2 : ∀ a b : RawRat, (pairBitEnc rawRatEnc rawRatEnc (a, b)).length = 2 * (rawRatEnc a).length + 2 + (rawRatEnc b).length :=
      fun a b => pairBitEnc_length _ _ (a, b)
    have hL4 : ∀ a b : RawRat × RawRat,
        (pairBitEnc (pairBitEnc rawRatEnc rawRatEnc) (pairBitEnc rawRatEnc rawRatEnc) (a, b)).length =
          2 * (pairBitEnc rawRatEnc rawRatEnc a).length + 2 + (pairBitEnc rawRatEnc rawRatEnc b).length :=
      fun a b => pairBitEnc_length _ _ (a, b)
    have hL8 : ∀ a b : (RawRat × RawRat) × (RawRat × RawRat),
        (rawRat8Enc (a, b)).length = 2 * (rawRat4Enc a).length + 2 + (rawRat4Enc b).length :=
      fun a b => pairBitEnc_length _ _ (a, b)
    simp only [hL8, hL4, hL2] at hFin
    change _ ≤ _ ∧ _ ≤ _ at hFin
    rw [hOutEq] at hFin
    exact ⟨hFin.1.trans (by omega), hFin.2.trans (by omega)⟩
  have hCF_eq : C_F * q.M_T ^ D = 10 ^ 6 * S + 10 ^ 6 * K + 10 ^ 9 * q.M_T ^ D := by
    dsimp only [C_F, S, K]; ring
  have hMD_ge : q.M_T ≤ q.M_T ^ D := by simpa [pow_one] using Nat.pow_le_pow_right hMT1 (show 1 ≤ D by dsimp only [D]; omega)
  constructor
  · have hNatR : ((tmEvalF30 O).timeOf q : ℝ) ≤
        ((1000 * Tmax + 10 * K + 100000 * q.M_T : ℕ) : ℝ) := by exact_mod_cast hFinTS.1
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    have hM_nn : (0 : ℝ) ≤ (q.M_T : ℝ) := Nat.cast_nonneg _
    have hMD_r : (q.M_T : ℝ) ≤ (q.M_T : ℝ) ^ D := by exact_mod_cast hMD_ge
    have hCF_r : (C_F : ℝ) * (q.M_T : ℝ) ^ D = 10 ^ 6 * (S : ℝ) + 10 ^ 6 * (K : ℝ) + 10 ^ 9 * (q.M_T : ℝ) ^ D := by
      exact_mod_cast hCF_eq
    have hK_E : (K : ℝ) ≤ (K : ℝ) * E := le_mul_of_one_le_right hK_nn hE1
    have hM_E : (q.M_T : ℝ) ≤ (q.M_T : ℝ) ^ D * E := le_trans hMD_r (le_mul_of_one_le_right (by positivity) hE1)
    have hS_E : 0 ≤ (S : ℝ) * E := mul_nonneg hS_nn (le_trans zero_le_one hE1)
    calc ((tmEvalF30 O).timeOf q : ℝ)
        ≤ ((1000 * Tmax + 10 * K + 100000 * q.M_T : ℕ) : ℝ) := hNatR
      _ = 1000 * (Tmax : ℝ) + 10 * (K : ℝ) + 100000 * (q.M_T : ℝ) := by push_cast; ring
      _ ≤ (10 ^ 6 * (S : ℝ) + 10 ^ 6 * (K : ℝ) + 10 ^ 9 * (q.M_T : ℝ) ^ D) * E := by
            rw [add_mul, add_mul]; linarith only [hTmax_r, hK_E, hM_E, hS_E, hK_nn, hS_nn, hM_nn]
      _ = (C_F : ℝ) * (q.M_T : ℝ) ^ D * E := by rw [hCF_r]
  · exact le_trans hFinTS.2 (by rw [hCF_eq]; omega)

/-! ## Section 4: `ptmAksIsPrimeUncond` and Direct Small-`N` (`N < 16`) Scan Machine -/

noncomputable def ptmAksIsPrimeUncond : PTM2 natEnc boolBitEnc (fun n => decide n.Prime) where
  spec := tmAksIsPrimeUncond
  poly := tmAksIsPrimeUncond_poly_time_space
attribute [irreducible] ptmAksIsPrimeUncond

/-- Next-step function for the direct sequential scan `m ← m + N` when `N < 16`. -/
def smallScanStepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide p.1.Prime then .inr p.1 else .inl (p.1 + p.2, p.2)

private noncomputable def ptmSmallScanStep :
    PTM2 nat2Enc (sumBitEnc nat2Enc natEnc) smallScanStepFn :=
  let mM := PTM2.fst natEnc natEnc
  let mN := PTM2.snd natEnc natEnc
  let mPrime := mM.comp ptmAksIsPrimeUncond
  let mNext := ((PTM2.natAdd).pair mN).comp (PTM2.inl nat2Enc natEnc)
  (mPrime.cond (mM.comp (PTM2.inr nat2Enc natEnc)) mNext).weaken (fun _ => rfl)
attribute [irreducible] ptmSmallScanStep

/-- Valid small-`N` input (`2 ≤ N < 16`, `1 ≤ k < N`, `Coprime k N`) encoded as `nat2Enc (k, N)`. -/
structure SmallAPInput where
  N : ℕ
  k : ℕ
  hN : 2 ≤ N
  hN16 : N < 16
  hk1 : 1 ≤ k
  hkN : k < N
  hcop : Nat.Coprime k N

def smallAPEnc (x : SmallAPInput) : List Bool := nat2Enc (x.k, x.N)

private structure SmallScanSt where
  x : SmallAPInput
  m : ℕ
  hmod : m ≡ x.k [MOD x.N]
  hle : m ≤ leastPrimeAP x.N x.k x.hN x.hcop
  hno : ∀ q, q < m → q ≡ x.k [MOD x.N] → ¬ q.Prime

private def smallScanStEnc (s : SmallScanSt) : List Bool := nat2Enc (s.m, s.x.N)

private noncomputable def smallScanStStep (s : SmallScanSt) : SmallScanSt ⊕ ℕ :=
  if hpr : s.m.Prime then .inr s.m
  else .inl
    { x := s.x
      m := s.m + s.x.N
      hmod := (Nat.ModEq.add_right s.x.N s.hmod).trans (by simp [Nat.ModEq])
      hle := by
        set pstar := leastPrimeAP s.x.N s.x.k s.x.hN s.x.hcop
        have hp_spec : pstar.Prime ∧ pstar ≡ s.x.k [MOD s.x.N] :=
          Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
        have hlt : s.m < pstar := lt_of_le_of_ne s.hle (fun heq => hpr (heq ▸ hp_spec.1))
        have hdvd : s.x.N ∣ pstar - s.m := (Nat.modEq_iff_dvd' s.hle).mp (hp_spec.2.trans s.hmod.symm).symm
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · rw [mul_zero] at hq; omega
          · exact hpos
        have : s.x.N ≤ s.x.N * q := Nat.le_mul_of_pos_right s.x.N hq1
        omega
      hno := fun q hq hqmod hqpr => by
        have hge : s.m ≤ q := by by_contra hltq; exact s.hno q (by omega) hqmod hqpr
        have hne : q ≠ s.m := fun heq => hpr (heq ▸ hqpr)
        have hdvd : s.x.N ∣ q - s.m := (Nat.modEq_iff_dvd' hge).mp (hqmod.trans s.hmod.symm).symm
        rcases hdvd with ⟨r, hr⟩
        have hr1 : 1 ≤ r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · rw [mul_zero] at hr; omega
          · exact hpos
        have : s.x.N ≤ s.x.N * r := Nat.le_mul_of_pos_right s.x.N hr1
        omega }

private noncomputable def tmSmallScanStStep :
    TM2Spec smallScanStEnc (sumBitEnc smallScanStEnc natEnc) smallScanStStep :=
  tmReencOut (tmComap ptmSmallScanStep.spec (fun s : SmallScanSt => (s.m, s.x.N)) (fun _ => rfl))
    smallScanStStep (fun s => by
      dsimp only [smallScanStepFn, smallScanStStep]
      by_cases hpr : s.m.Prime
      · simp [hpr, sumBitEnc]
      · simp [hpr, sumBitEnc, smallScanStEnc])
attribute [irreducible] tmSmallScanStStep

/-- Direct unconditional sequential scan on `FinTM2` for `2 ≤ N < 16`, returning `leastPrimeAP N k`
in `O(1)` time and `O(1)` space under `Model.UnconditionalLinnik5`. -/
noncomputable def tmSmallNScan (hL : Model.UnconditionalLinnik5) :
    TM2Spec smallAPEnc natEnc (fun x => leastPrimeAP x.N x.k x.hN x.hcop) :=
  let C₀ := Classical.choose hL
  let Kstep := C₀ * 16 ^ 5 + 20
  let ptmPoly := ptmSmallScanStep.poly
  let Cs := Classical.choose ptmPoly
  let ds := Classical.choose (Classical.choose_spec ptmPoly)
  let Lmax := 10 * (natEnc (C₀ * 16 ^ 5 + 32)).length + 30
  let tStep := 4 * (Cs * Lmax ^ ds) + 100 * Lmax + 100
  let sStep := Cs * Lmax ^ ds + 20 * Lmax + 20
  let mLoop : TM2Spec smallScanStEnc natEnc (fun s => leastPrimeAP s.x.N s.x.k s.x.hN s.x.hcop) :=
    tmLoopBounded (fun s => leastPrimeAP s.x.N s.x.k s.x.hN s.x.hcop)
      tmSmallScanStStep
      (fun _ => Kstep * tStep)
      (fun _ => sStep)
      (fun s0 => by
        have hC₀ := Classical.choose_spec hL
        have hStep := Classical.choose_spec (Classical.choose_spec ptmPoly)
        refine loopTrace_of_measure_le
          (fun s : SmallScanSt => s.x = s0.x)
          (fun s => leastPrimeAP s.x.N s.x.k s.x.hN s.x.hcop - s.m)
          (fun s => leastPrimeAP s.x.N s.x.k s.x.hN s.x.hcop)
          Kstep tStep sStep
          (fun s hsx => by
            set pstar := leastPrimeAP s.x.N s.x.k s.x.hN s.x.hcop
            have hp_le : pstar ≤ C₀ * s.x.N ^ 5 := hC₀.2 s.x.N s.x.k s.x.hN s.x.hk1 s.x.hkN s.x.hcop
            have hp_leK : pstar ≤ C₀ * 16 ^ 5 :=
              le_trans hp_le (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (le_of_lt s.x.hN16) 5))
            have hL_s : (nat2Enc (s.m, s.x.N)).length + 1 ≤ Lmax := by
              rw [BTNEngine.nat2Enc_len]
              have h1 := natEnc_length_mono (le_trans s.hle (le_trans hp_leK (show C₀ * 16 ^ 5 ≤ C₀ * 16 ^ 5 + 32 by omega)))
              have h2 := natEnc_length_mono (show s.x.N ≤ C₀ * 16 ^ 5 + 32 by have := s.x.hN16; omega)
              dsimp only [Lmax]; omega
            have hL_next : (nat2Enc (s.m + s.x.N, s.x.N)).length ≤ Lmax := by
              rw [BTNEngine.nat2Enc_len]
              have h1 := natEnc_length_mono (show s.m + s.x.N ≤ C₀ * 16 ^ 5 + 32 by have := s.hle; have := s.x.hN16; omega)
              have h2 := natEnc_length_mono (show s.x.N ≤ C₀ * 16 ^ 5 + 32 by have := s.x.hN16; omega)
              dsimp only [Lmax]; omega
            have hL_out : (natEnc s.m).length ≤ Lmax := by
              have h1 := natEnc_length_mono (le_trans s.hle (le_trans hp_leK (show C₀ * 16 ^ 5 ≤ C₀ * 16 ^ 5 + 32 by omega)))
              dsimp only [Lmax]; omega
            have hcs := hStep (s.m, s.x.N)
            have hpow : ((nat2Enc (s.m, s.x.N)).length + 1) ^ ds ≤ Lmax ^ ds := Nat.pow_le_pow_left hL_s ds
            have hT : tmSmallScanStStep.timeOf s ≤ Cs * Lmax ^ ds := by
              unfold tmSmallScanStStep; rw [tmReencOut_timeOf, tmComap_timeOf]
              exact le_trans hcs.1 (Nat.mul_le_mul_left Cs hpow)
            have hS : tmSmallScanStStep.spaceOf s ≤ Cs * Lmax ^ ds := by
              unfold tmSmallScanStStep; rw [tmReencOut_spaceOf, tmComap_spaceOf]
              exact le_trans hcs.2 (Nat.mul_le_mul_left Cs hpow)
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [smallScanStStep, tStep]; split_ifs <;> simp only [smallScanStEnc] <;> omega
            · dsimp only [smallScanStStep, sStep]; split_ifs <;> simp only [smallScanStEnc] <;> omega
            · dsimp only [smallScanStStep]
              by_cases hpr : s.m.Prime
              · simp only [hpr, dite_true]
                have hge : pstar ≤ s.m := Nat.find_min' (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop) ⟨hpr, s.hmod⟩
                have := s.hle; omega
              · simp only [hpr, dite_false]
                have hp_spec : pstar.Prime ∧ pstar ≡ s.x.k [MOD s.x.N] :=
                  Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
                have hlt : s.m < pstar := lt_of_le_of_ne s.hle (fun heq => hpr (heq ▸ hp_spec.1))
                have hNpos : 0 < s.x.N := by have := s.x.hN; omega
                exact ⟨hsx, rfl, by omega⟩)
          s0 rfl
          (by
            have hp_le := hC₀.2 s0.x.N s0.x.k s0.x.hN s0.x.hk1 s0.x.hkN s0.x.hcop
            have hp_leK : leastPrimeAP s0.x.N s0.x.k s0.x.hN s0.x.hcop ≤ C₀ * 16 ^ 5 :=
              le_trans hp_le (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (le_of_lt s0.x.hN16) 5))
            dsimp only [Kstep]; omega))
  tmComap mLoop (fun x : SmallAPInput =>
    { x := x
      m := x.k
      hmod := Nat.ModEq.refl x.k
      hle := by
        have hspec := Nat.find_spec (exists_prime_modEq x.N x.k x.hN x.hcop)
        have hmod : leastPrimeAP x.N x.k x.hN x.hcop % x.N = x.k % x.N := hspec.2
        rw [Nat.mod_eq_of_lt x.hkN] at hmod
        have := Nat.mod_le (leastPrimeAP x.N x.k x.hN x.hcop) x.N; omega
      hno := fun q hq hqmod _ => by
        have hmod : q % x.N = x.k % x.N := hqmod
        rw [Nat.mod_eq_of_lt x.hkN, Nat.mod_eq_of_lt (lt_trans hq x.hkN)] at hmod; omega })
    (fun _ => rfl)
attribute [irreducible] tmSmallNScan

theorem tmSmallNScan_const_cost (hL : Model.UnconditionalLinnik5) :
    ∃ K : ℕ, ∀ x : SmallAPInput,
      (tmSmallNScan hL).timeOf x ≤ K ∧ (tmSmallNScan hL).spaceOf x ≤ K := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let Kstep := C₀ * 16 ^ 5 + 20
  let ptmPoly := ptmSmallScanStep.poly
  let Cs := Classical.choose ptmPoly
  let ds := Classical.choose (Classical.choose_spec ptmPoly)
  let Lmax := 10 * (natEnc (C₀ * 16 ^ 5 + 32)).length + 30
  let tStep := 4 * (Cs * Lmax ^ ds) + 100 * Lmax + 100
  let sStep := Cs * Lmax ^ ds + 20 * Lmax + 20
  refine ⟨Kstep * tStep + sStep + 10 * Lmax + 100, fun x => ?_⟩
  have hp_le : leastPrimeAP x.N x.k x.hN x.hcop ≤ C₀ * 16 ^ 5 :=
    le_trans (hC₀.2 x.N x.k x.hN x.hk1 x.hkN x.hcop)
      (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (le_of_lt x.hN16) 5))
  have hInL : (nat2Enc (x.k, x.N)).length ≤ Lmax := by
    rw [BTNEngine.nat2Enc_len]
    have h1 := natEnc_length_mono (show x.k ≤ C₀ * 16 ^ 5 + 32 by have := x.hkN; have := x.hN16; omega)
    have h2 := natEnc_length_mono (show x.N ≤ C₀ * 16 ^ 5 + 32 by have := x.hN16; omega)
    dsimp only [Lmax]; omega
  have hOutL : (natEnc (leastPrimeAP x.N x.k x.hN x.hcop)).length ≤ Lmax := by
    have h1 := natEnc_length_mono (Nat.le_add_right_of_le hp_le : leastPrimeAP x.N x.k x.hN x.hcop ≤ C₀ * 16 ^ 5 + 32)
    dsimp only [Lmax]; omega
  unfold tmSmallNScan
  dsimp only [tmComap, tmLoopBounded, TM2Spec.weaken, smallScanStEnc, Kstep, tStep, sStep, Lmax, Cs, ds, ptmPoly, C₀] at *
  exact ⟨by omega, by omega⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
