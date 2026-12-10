import PrimeDirichletTM2.BTNEngine.CircuitEncoding
import PrimeDirichletTM2.PrimalityTesting.SchoolbookAKS

/-!
# Gate Evaluation Primitives (`tmModTwoPow`, `tmBitsToNatList`, `tmAllEqualBool`, `linearModEq`, `mulModEq`, `dftModEq`)

Part 1 of the universal `FinTM2` gate evaluator (`BTNEngine`):
- `PTM2.natMul`, `PTM2.natPowMod` (from `SchoolbookAKS`),
- `tmModTwoPow` (`(n, P) ↦ n % 2 ^ P`, unconditionally polynomial even for huge binary `P`),
- `tmBitsToNatList`, `tmBoolListDrop`, `tmBoolListTake`, `tmAllEqualBool`,
- `tmEvalRawLinearModEq` (tag 6), `tmEvalRawMulModEq` (tag 7), and `tmEvalRawDftModEq` (tag 8).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.PrimalityTesting PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

/-! ## Section 1: Arithmetic, `mod 2^P`, Binary Word, and List `PTM2` Primitives -/

lemma polyTM2_schoolbookMul : PolyTM2 tmSchoolbookMulSpec := by
  refine ⟨1000000, 2, fun p => ?_⟩
  set L := (nat2Enc p).length + 1
  have h1 : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ L := by
    simp only [L, nat2Enc, pairBitEnc_length]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hsq : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left h1 2
  have ht := tmSchoolbookMulSpec_timeOf_le p; have hs := tmSchoolbookMulSpec_spaceOf_le p
  exact ⟨by nlinarith only [ht, hsq, hLsq, hL1], by nlinarith only [hs, h1, hLsq, hL1]⟩

lemma polyTM2_natPowMod : PolyTM2 (tmNatPowMod schoolbookMulTM2) := by
  refine ⟨10 ^ 16 + 10 ^ 12 * (maxPushCount schoolbookMulTM2.tm + 1), 3, fun p => ?_⟩
  set L := (nat3Enc p).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _; have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have ha : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1 ≤ L := by
    simp only [L, nat3Enc, nat2Enc, pairBitEnc_length]; omega
  have hm := schoolbookMulTM2_mulTimeBound_le (2 * (natEnc p.2.2).length)
  have h2m : (2 * (natEnc p.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith only [ha, hL1]
  have hmb : mulTimeBound schoolbookMulTM2 (2 * (natEnc p.2.2).length) ≤ 12 * 10 ^ 6 * L ^ 2 := by
    nlinarith only [hm, h2m]
  have he1 : (natEnc p.2.1).length + 1 ≤ L := by omega
  have hk2 : ((natEnc p.2.2).length + (natEnc p.2.1).length + 1) ^ 2 ≤ L ^ 2 := by nlinarith only [ha]
  have hp1 : ((natEnc p.2.1).length + 1) * mulTimeBound schoolbookMulTM2 (2 * (natEnc p.2.2).length) ≤
      12 * 10 ^ 6 * L ^ 3 := by
    calc _ ≤ L * (12 * 10 ^ 6 * L ^ 2) := Nat.mul_le_mul he1 hmb
      _ = 12 * 10 ^ 6 * L ^ 3 := by ring
  have hp2 : ((natEnc p.2.1).length + 1) * ((natEnc p.2.2).length + (natEnc p.2.1).length + 1) ^ 2 ≤ L ^ 3 := by
    calc _ ≤ L * L ^ 2 := Nat.mul_le_mul he1 hk2
      _ = L ^ 3 := by ring
  have hsq : ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left ha 2
  have ht := tmNatPowMod_timeOf_le schoolbookMulTM2 p
  have hs := tmNatPowMod_spaceOf_le schoolbookMulTM2 p
  have hmp0 : 0 ≤ maxPushCount schoolbookMulTM2.tm := Nat.zero_le _
  have hmb3 : mulTimeBound schoolbookMulTM2 (2 * (natEnc p.2.2).length) * maxPushCount schoolbookMulTM2.tm ≤
      12 * 10 ^ 6 * maxPushCount schoolbookMulTM2.tm * L ^ 3 := by
    calc _ ≤ (12 * 10 ^ 6 * L ^ 2) * maxPushCount schoolbookMulTM2.tm := Nat.mul_le_mul_right _ hmb
      _ ≤ (12 * 10 ^ 6 * L ^ 3) * maxPushCount schoolbookMulTM2.tm := Nat.mul_le_mul_right _ (by nlinarith only [hL3])
      _ = 12 * 10 ^ 6 * maxPushCount schoolbookMulTM2.tm * L ^ 3 := by ring
  have hC1 : 10 ^ 16 ≤ 10 ^ 16 + 10 ^ 12 * (maxPushCount schoolbookMulTM2.tm + 1) := by omega
  have hL3pos : 0 ≤ L ^ 3 := Nat.zero_le _
  exact ⟨le_trans (by nlinarith only [ht, hp1, hp2, he1, hsq, hL1, hL2, hL3]) (Nat.mul_le_mul_right _ hC1),
    by nlinarith only [hs, hmb3, ha, hL1, hL2, hL3, hmp0, hL3pos]⟩

noncomputable def PTM2.natMul : PTM2 nat2Enc natEnc (fun p => p.1 * p.2) := ⟨tmSchoolbookMulSpec, polyTM2_schoolbookMul⟩
noncomputable def PTM2.natPowMod : PTM2 nat3Enc natEnc (fun p => natPowMod p.1 p.2.1 p.2.2) :=
  ⟨tmNatPowMod schoolbookMulTM2, polyTM2_natPowMod⟩

private lemma natEnc_length_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 1 ≤ (natEnc n).length := by
  have h1 : (natEnc 1).length ≤ (natEnc n).length := natEnc_length_mono (Nat.pos_of_ne_zero hn)
  have h2 : (natEnc 1).length = 1 := rfl
  omega

private lemma natEnc_length_div2_lt {n : ℕ} (hn : n ≠ 0) :
    (natEnc (n / 2)).length < (natEnc n).length := by
  have h1 := natLog2_eq_natEnc_length_sub_one n
  have h2 := natLog2_eq_natEnc_length_sub_one (n / 2)
  have hpos := natEnc_length_pos_of_ne_zero hn
  by_cases hlt : n < 2
  · have : n = 1 := by omega
    subst this; decide
  · have hdpos : n / 2 ≠ 0 := by omega
    have hpos2 := natEnc_length_pos_of_ne_zero hdpos
    have hlog : Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
      have hdiv := Nat.log_div_base 2 n
      have hge1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
      omega
    omega

private def mod2PowLoopFn (n k pw acc : ℕ) : ℕ :=
  if _h : n = 0 ∨ k = 0 then acc
  else mod2PowLoopFn (n / 2) (k - 1) (2 * pw) (if n % 2 = 1 then acc + pw else acc)
termination_by n
decreasing_by
  have : n ≠ 0 := fun h0 => _h (Or.inl h0)
  exact Nat.div_lt_self (Nat.pos_of_ne_zero this) (by decide)

private lemma mod2PowLoopFn_eq (n k pw acc : ℕ) :
    mod2PowLoopFn n k pw acc = acc + pw * (n % 2 ^ k) := by
  induction n using Nat.strong_induction_on generalizing k pw acc with
  | h n ih =>
    rw [mod2PowLoopFn]
    by_cases h0 : n = 0 ∨ k = 0
    · rw [dite_eq_left h0]; rcases h0 with rfl | rfl <;> simp [pow_zero, Nat.mod_one]
    · rw [dite_eq_right h0]
      have hn : n ≠ 0 := fun h => h0 (Or.inl h)
      have hk : k ≠ 0 := fun h => h0 (Or.inr h)
      rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      have hmod : n % 2 ^ k = n % 2 + 2 * ((n / 2) % 2 ^ (k - 1)) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, pow_succ']
        have hdm := Nat.mod_mul_right_div_self n 2 (2 ^ (k - 1))
        have hd := Nat.div_add_mod (n % (2 * 2 ^ (k - 1))) 2
        have hm2 : (n % (2 * 2 ^ (k - 1))) % 2 = n % 2 := Nat.mod_mul_right_mod n 2 (2 ^ (k - 1))
        omega
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h, zero_ne_one, ↓reduceIte] <;>
        rw [hmod, h] <;> ring

private abbrev mod2St := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev mod2StEnc : mod2St → List Bool := pairBitEnc nat2Enc nat2Enc

private noncomputable def ptmMod2Step :
    PTM2 mod2StEnc (sumBitEnc mod2StEnc natEnc)
      (fun s => if (decide (s.1.1 = 0) || decide (s.1.2 = 0)) then .inr s.2.2
        else .inl ((s.1.1 / 2, s.1.2 - 1), (2 * s.2.1, if decide (s.1.1 % 2 = 1) then s.2.2 + s.2.1 else s.2.2))) :=
  let m1 := PTM2.fst nat2Enc nat2Enc; let m2 := PTM2.snd nat2Enc nat2Enc
  let mN := m1.comp (PTM2.fst natEnc natEnc); let mK := m1.comp (PTM2.snd natEnc natEnc)
  let mPw := m2.comp (PTM2.fst natEnc natEnc); let mAcc := m2.comp (PTM2.snd natEnc natEnc)
  let mDone := ((mN.comp PTM2.isZero).pair (mK.comp PTM2.isZero)).comp PTM2.boolOr
  let mAcc' := (mN.comp PTM2.natMod2).cond ((mAcc.pair mPw).comp PTM2.natAdd) mAcc
  (mDone.cond (mAcc.comp (PTM2.inr mod2StEnc natEnc))
    ((((mN.comp PTM2.natShiftR1).pair (mK.comp (PTM2.subConst 1))).pair
      ((mPw.comp PTM2.natShiftL1).pair mAcc')).comp (PTM2.inl mod2StEnc natEnc))).weaken (fun _ => rfl)

private noncomputable def tmMod2Step := ptmMod2Step.spec
private lemma polyTM2_mod2Step : PolyTM2 tmMod2Step := ptmMod2Step.poly
attribute [irreducible] tmMod2Step

private noncomputable def ptmModTwoPow : PTM2 nat2Enc natEnc (fun p => p.1 % 2 ^ p.2) := by
  let lp := PTM2.loop (fun s : mod2St => mod2PowLoopFn s.1.1 s.1.2 s.2.1 s.2.2)
    ⟨tmMod2Step, polyTM2_mod2Step⟩
    (fun s0 q =>
      mod2PowLoopFn q.1.1 q.1.2 q.2.1 q.2.2 = mod2PowLoopFn s0.1.1 s0.1.2 s0.2.1 s0.2.2 ∧
      (natEnc q.1.1).length ≤ (natEnc s0.1.1).length ∧ q.1.2 ≤ s0.1.2 ∧
      (natEnc q.2.1).length ≤ (natEnc s0.2.1).length + ((natEnc s0.1.1).length - (natEnc q.1.1).length) ∧
      (natEnc q.2.2).length ≤ (natEnc s0.2.2).length + (natEnc s0.2.1).length +
        ((natEnc s0.1.1).length - (natEnc q.1.1).length))
    (fun _ q => (natEnc q.1.1).length) (fun _ => ⟨rfl, le_rfl, le_rfl, by omega, by omega⟩)
    (fun s0 q ⟨hinv, hn, hk, hpw, hacc⟩ => by
      by_cases h0 : q.1.1 = 0 ∨ q.1.2 = 0
      · have hd : (decide (q.1.1 = 0) || decide (q.1.2 = 0)) = true := by
          rcases h0 with h | h <;> simp [h]
        simp only [hd, ↓reduceIte]
        rw [← hinv, mod2PowLoopFn, dite_eq_left h0]
      · have hn0 : q.1.1 ≠ 0 := fun h => h0 (Or.inl h)
        have hk0 : q.1.2 ≠ 0 := fun h => h0 (Or.inr h)
        have hd : (decide (q.1.1 = 0) || decide (q.1.2 = 0)) = false := by simp [hn0, hk0]
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hlt := natEnc_length_div2_lt hn0
        have hpw' := natEnc_length_two_mul_le q.2.1
        have hadd := natEnc_length_add_le q.2.2 q.2.1
        refine ⟨⟨?_, by omega, by omega, by omega, ?_⟩, hlt⟩
        · have hif : (if decide (q.1.1 % 2 = 1) = true then q.2.2 + q.2.1 else q.2.2) =
              (if q.1.1 % 2 = 1 then q.2.2 + q.2.1 else q.2.2) := by
            by_cases h : q.1.1 % 2 = 1 <;> simp [h]
          rw [hif, ← hinv]; conv_rhs => rw [mod2PowLoopFn, dite_eq_right h0]
        · by_cases h : q.1.1 % 2 = 1 <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega)
    ⟨1, 1, fun s0 => by simp only [mod2StEnc, nat2Enc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨10, 1, fun s0 q ⟨_, hn, hk, hpw, hacc⟩ => by
      have hk' := natEnc_length_mono hk
      simp only [mod2StEnc, nat2Enc, pairBitEnc_length, pow_one]; omega⟩
  exact (((PTM2.id nat2Enc).pair (PTM2.const nat2Enc nat2Enc (1, 0))).comp lp).weaken
    (fun p => by simp [mod2PowLoopFn_eq])

noncomputable def tmModTwoPow : TM2Spec nat2Enc natEnc (fun p => p.1 % 2 ^ p.2) := ptmModTwoPow.spec
theorem polyTM2_modTwoPow : PolyTM2 tmModTwoPow := ptmModTwoPow.poly
attribute [irreducible] tmModTwoPow

private def bitsAccFn : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => bitsAccFn bs (2 * acc + b.toNat)

private lemma bitsAccFn_eq (bs : List Bool) (acc : ℕ) :
    bitsAccFn bs.reverse acc = bitsToNatList bs + 2 ^ bs.length * acc := by
  induction bs generalizing acc with
  | nil => simp [bitsAccFn, bitsToNatList]
  | cons b bs ih =>
    have hstep : ∀ (l : List Bool) (c : Bool) (a : ℕ),
        bitsAccFn (l ++ [c]) a = 2 * bitsAccFn l a + c.toNat := by
      intro l; induction l with
      | nil => intro c a; rfl
      | cons x xs ihx => intro c a; simp only [List.cons_append, bitsAccFn, ihx]
    simp only [List.reverse_cons, hstep, ih, bitsToNatList, List.length_cons, pow_succ]
    ring

private lemma boolListBitEnc_len (l : List Bool) : (boolListBitEnc l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [boolListBitEnc, listBitEnc_cons_len, List.length_cons] at ih ⊢
    change 2 * 1 + 2 + _ = _; omega

private noncomputable def ptmBitsToNatList : PTM2 boolListBitEnc natEnc bitsToNatList := by
  let pe := pairBitEnc boolListBitEnc natEnc
  let mL := PTM2.fst boolListBitEnc natEnc; let mA := PTM2.snd boolListBitEnc natEnc
  let mStep := (mL.comp (PTM2.listIsNil boolBitEnc)).cond (mA.comp (PTM2.inr pe natEnc))
    (((mL.comp (PTM2.listTail boolBitEnc false)).pair
      (((mA.comp PTM2.natShiftL1).pair ((mL.comp (PTM2.listHeadD boolBitEnc false)).comp PTM2.boolToNat)).comp
        PTM2.natAdd)).comp (PTM2.inl pe natEnc))
  let lp := PTM2.loop (fun p : List Bool × ℕ => bitsAccFn p.1 p.2) mStep
    (fun p0 q => bitsAccFn q.1 q.2 = bitsAccFn p0.1 p0.2 ∧ q.1.length ≤ p0.1.length ∧
      (natEnc q.2).length ≤ (natEnc p0.2).length + 2 * (p0.1.length - q.1.length))
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl, by omega⟩)
    (fun p0 q ⟨hinv, hlen, hacc⟩ => by
      cases hq : q.1 with
      | nil => simp; simpa [hq, bitsAccFn] using hinv
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [hq, List.length_cons] at hlen hacc
        have h1 := natEnc_length_two_mul_le q.2
        have h2 := natEnc_length_add_le (2 * q.2) b.toNat
        have h3 : (natEnc b.toNat).length ≤ 1 := by cases b <;> decide
        refine ⟨⟨by simpa [hq, bitsAccFn] using hinv, by omega, by omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      simp only [pairBitEnc_length, boolListBitEnc_len, one_mul, pow_one]; omega⟩
    ⟨6, 1, fun p0 q ⟨_, hlen, hacc⟩ => by
      simp only [pairBitEnc_length, boolListBitEnc_len, pow_one]; omega⟩
  exact (((PTM2.listRev boolBitEnc false).pair (PTM2.const boolListBitEnc natEnc 0)).comp lp).weaken
    (fun bs => by simp [bitsAccFn_eq])

noncomputable def tmBitsToNatList : TM2Spec boolListBitEnc natEnc bitsToNatList := ptmBitsToNatList.spec
theorem polyTM2_bitsToNatList : PolyTM2 tmBitsToNatList := ptmBitsToNatList.poly
attribute [irreducible] tmBitsToNatList

private noncomputable def ptmBoolListDrop :
    PTM2 (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => p.1.drop p.2) := by
  let pe := pairBitEnc boolListBitEnc natEnc
  let mL := PTM2.fst boolListBitEnc natEnc; let mK := PTM2.snd boolListBitEnc natEnc
  let mDone := ((mL.comp (PTM2.listIsNil boolBitEnc)).pair (mK.comp PTM2.isZero)).comp PTM2.boolOr
  let mStep := mDone.cond (mL.comp (PTM2.inr pe boolListBitEnc))
    (((mL.comp (PTM2.listTail boolBitEnc false)).pair (mK.comp (PTM2.subConst 1))).comp (PTM2.inl pe boolListBitEnc))
  exact PTM2.loop (fun p : List Bool × ℕ => p.1.drop p.2) mStep
    (fun p0 q => q.1.drop q.2 = p0.1.drop p0.2 ∧ (boolListBitEnc q.1).length ≤ (boolListBitEnc p0.1).length ∧
      q.2 ≤ p0.2)
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hle, hk⟩ => by
      cases hq1 : q.1 with
      | nil => simp; simpa [hq1] using hinv
      | cons b bs =>
        cases hq2 : q.2 with
        | zero => simp; simpa [hq1, hq2] using hinv
        | succ k =>
          simp only [List.isEmpty_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.tail_cons, Nat.add_sub_cancel]
          simp only [boolListBitEnc, hq1, listBitEnc_cons_len] at hle
          exact ⟨⟨by simpa [hq1, hq2] using hinv, by simp only [boolListBitEnc]; omega, by omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      simp only [pairBitEnc_length, boolListBitEnc_len, one_mul, pow_one]; omega⟩
    ⟨3, 1, fun p0 q ⟨_, hle, hk⟩ => by
      have := natEnc_length_mono hk
      simp only [pairBitEnc_length, pow_one]; omega⟩

noncomputable def tmBoolListDrop : TM2Spec (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => p.1.drop p.2) :=
  ptmBoolListDrop.spec
theorem polyTM2_boolListDrop : PolyTM2 tmBoolListDrop := ptmBoolListDrop.poly
attribute [irreducible] tmBoolListDrop

private noncomputable def ptmBoolListTake :
    PTM2 (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => p.1.take p.2) := by
  let pe := pairBitEnc (pairBitEnc boolListBitEnc natEnc) boolListBitEnc
  let m1 := PTM2.fst (pairBitEnc boolListBitEnc natEnc) boolListBitEnc
  let mL := m1.comp (PTM2.fst boolListBitEnc natEnc); let mK := m1.comp (PTM2.snd boolListBitEnc natEnc)
  let mAcc := PTM2.snd (pairBitEnc boolListBitEnc natEnc) boolListBitEnc
  let mDone := ((mL.comp (PTM2.listIsNil boolBitEnc)).pair (mK.comp PTM2.isZero)).comp PTM2.boolOr
  let mStep := mDone.cond (mAcc.comp (PTM2.inr pe boolListBitEnc))
    ((((mL.comp (PTM2.listTail boolBitEnc false)).pair (mK.comp (PTM2.subConst 1))).pair
      (((mL.comp (PTM2.listHeadD boolBitEnc false)).pair mAcc).comp (PTM2.listCons boolBitEnc))).comp
      (PTM2.inl pe boolListBitEnc))
  let lp := PTM2.loop (fun s : (List Bool × ℕ) × List Bool => (s.1.1.take s.1.2).reverse ++ s.2) mStep
    (fun s0 q => (q.1.1.take q.1.2).reverse ++ q.2 = (s0.1.1.take s0.1.2).reverse ++ s0.2 ∧
      q.1.2 ≤ s0.1.2 ∧
      (boolListBitEnc q.1.1).length + (boolListBitEnc q.2).length ≤
        (boolListBitEnc s0.1.1).length + (boolListBitEnc s0.2).length)
    (fun _ q => q.1.1.length) (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun s0 q ⟨hinv, hk, hlen⟩ => by
      cases hq1 : q.1.1 with
      | nil => simp; simpa [hq1] using hinv
      | cons b bs =>
        cases hq2 : q.1.2 with
        | zero => simp; simpa [hq1, hq2] using hinv
        | succ k =>
          simp only [List.isEmpty_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, Nat.add_sub_cancel]
          simp only [boolListBitEnc, hq1, listBitEnc_cons_len] at hlen
          refine ⟨⟨by simpa [hq1, hq2, List.take_succ_cons, List.reverse_cons, List.append_assoc] using hinv,
            by omega, by simp only [boolListBitEnc, listBitEnc_cons_len]; omega⟩, by simp⟩)
    ⟨1, 1, fun s0 => by
      simp only [pairBitEnc_length, boolListBitEnc_len, one_mul, pow_one]; omega⟩
    ⟨5, 1, fun s0 q ⟨_, hk, hlen⟩ => by
      have := natEnc_length_mono hk
      simp only [pairBitEnc_length, pow_one]; omega⟩
  exact ((((PTM2.id (pairBitEnc boolListBitEnc natEnc)).pair (PTM2.listNil _ boolBitEnc)).comp lp).comp
    (PTM2.listRev boolBitEnc false)).weaken (fun p => by simp)

noncomputable def tmBoolListTake : TM2Spec (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => p.1.take p.2) :=
  ptmBoolListTake.spec
theorem polyTM2_boolListTake : PolyTM2 tmBoolListTake := ptmBoolListTake.poly
attribute [irreducible] tmBoolListTake

private def allEqWithFn (b0 : Bool) : List Bool → Bool
  | [] => true
  | b :: bs => (b == b0) && allEqWithFn b0 bs

private lemma allEqWithFn_iff (b0 : Bool) (bs : List Bool) :
    allEqWithFn b0 bs = true ↔ ∀ b ∈ bs, b = b0 := by
  induction bs with
  | nil => simp [allEqWithFn]
  | cons b bs ih => simp [allEqWithFn, ih]

private lemma allEqBool_eq (bs : List Bool) :
    (if bs.isEmpty then true else allEqWithFn (bs.headD false) bs.tail) =
      decide (∀ a ∈ bs, ∀ b ∈ bs, a = b) := by
  cases bs with
  | nil => simp
  | cons b0 rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    cases h : allEqWithFn b0 rest
    · symm; rw [decide_eq_false_iff_not]; intro hall
      have : allEqWithFn b0 rest = true := (allEqWithFn_iff b0 rest).mpr
        fun b hb => hall b (List.mem_cons_of_mem _ hb) b0 (List.mem_cons_self ..)
      rw [this] at h; cases h
    · symm; rw [decide_eq_true_iff]
      have hrest := (allEqWithFn_iff b0 rest).mp h
      intro a ha b hb
      have ha' : a = b0 := by rcases List.mem_cons.mp ha with rfl | h' <;> [rfl; exact hrest a h']
      have hb' : b = b0 := by rcases List.mem_cons.mp hb with rfl | h' <;> [rfl; exact hrest b h']
      rw [ha', hb']

private noncomputable def ptmAllEqualBool :
    PTM2 boolListBitEnc boolBitEnc (fun bs => decide (∀ a ∈ bs, ∀ b ∈ bs, a = b)) := by
  let pe := pairBitEnc boolBitEnc boolListBitEnc
  let mB0 := PTM2.fst boolBitEnc boolListBitEnc; let mL := PTM2.snd boolBitEnc boolListBitEnc
  let mStep := (mL.comp (PTM2.listIsNil boolBitEnc)).cond
    ((PTM2.const pe boolBitEnc true).comp (PTM2.inr pe boolBitEnc))
    ((((mL.comp (PTM2.listHeadD boolBitEnc false)).pair mB0).comp PTM2.boolEq).cond
      ((mB0.pair (mL.comp (PTM2.listTail boolBitEnc false))).comp (PTM2.inl pe boolBitEnc))
      ((PTM2.const pe boolBitEnc false).comp (PTM2.inr pe boolBitEnc)))
  let lp := PTM2.loop (fun p : Bool × List Bool => allEqWithFn p.1 p.2) mStep
    (fun p0 q => allEqWithFn q.1 q.2 = allEqWithFn p0.1 p0.2 ∧
      (boolListBitEnc q.2).length ≤ (boolListBitEnc p0.2).length)
    (fun _ q => q.2.length) (fun _ => ⟨rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hle⟩ => by
      cases hq : q.2 with
      | nil => simp; simpa [hq, allEqWithFn] using hinv
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
        simp only [boolListBitEnc, hq, listBitEnc_cons_len] at hle
        by_cases hbb : b = q.1
        · subst hbb
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨⟨by simpa [hq, allEqWithFn] using hinv, by simp only [boolListBitEnc]; omega⟩, by simp⟩
        · have hne : (b == q.1) = false := beq_eq_false_iff_ne.mpr hbb
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [← hinv, hq, allEqWithFn, hne]; rfl)
    ⟨1, 1, fun p0 => by
      simp only [pairBitEnc_length, boolListBitEnc_len, one_mul, pow_one]; omega⟩
    ⟨3, 1, fun p0 q ⟨_, hle⟩ => by
      simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, pow_one]; omega⟩
  exact ((PTM2.listIsNil boolBitEnc).cond (PTM2.const boolListBitEnc boolBitEnc true)
    (((PTM2.listHeadD boolBitEnc false).pair (PTM2.listTail boolBitEnc false)).comp lp)).weaken allEqBool_eq

noncomputable def tmAllEqualBool :
    TM2Spec boolListBitEnc boolBitEnc (fun bs => decide (∀ a ∈ bs, ∀ b ∈ bs, a = b)) := ptmAllEqualBool.spec
theorem polyTM2_allEqualBool : PolyTM2 tmAllEqualBool := ptmAllEqualBool.poly
attribute [irreducible] tmAllEqualBool

/-! ## Section 2: `linearModEq` (Tag 6) & `mulModEq` (Tag 7) Evaluators -/

def evalRawLinearModEq (params : List ℕ) (y : List Bool) : ℕ :=
  let p := params.headD 0
  let rhs := params.tail.headD 0
  let coeffs := params.tail.tail
  if y.length = coeffs.length ∧ linearDot coeffs y % p = rhs % p then 1 else 0

private noncomputable def ptmLinearDot :
    PTM2 (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun p => linearDot p.1 p.2) := by
  let pe := pairBitEnc (pairBitEnc natListBitEnc boolListBitEnc) natEnc
  let m1 := PTM2.fst (pairBitEnc natListBitEnc boolListBitEnc) natEnc
  let mCs := m1.comp (PTM2.fst natListBitEnc boolListBitEnc)
  let mBs := m1.comp (PTM2.snd natListBitEnc boolListBitEnc)
  let mAcc := PTM2.snd (pairBitEnc natListBitEnc boolListBitEnc) natEnc
  let mDone := ((mCs.comp (PTM2.listIsNil natEnc)).pair (mBs.comp (PTM2.listIsNil boolBitEnc))).comp PTM2.boolOr
  let mAcc' := (mBs.comp (PTM2.listHeadD boolBitEnc false)).cond
    ((mAcc.pair (mCs.comp (PTM2.listHeadD natEnc 0))).comp PTM2.natAdd) mAcc
  let mStep := mDone.cond (mAcc.comp (PTM2.inr pe natEnc))
    ((((mCs.comp (PTM2.listTail natEnc 0)).pair (mBs.comp (PTM2.listTail boolBitEnc false))).pair mAcc').comp
      (PTM2.inl pe natEnc))
  let lp := PTM2.loop (fun s : (List ℕ × List Bool) × ℕ => linearDot s.1.1 s.1.2 + s.2) mStep
    (fun s0 q => linearDot q.1.1 q.1.2 + q.2 = linearDot s0.1.1 s0.1.2 + s0.2 ∧
      (boolListBitEnc q.1.2).length ≤ (boolListBitEnc s0.1.2).length ∧
      (natListBitEnc q.1.1).length + (natEnc q.2).length ≤
        (natListBitEnc s0.1.1).length + (natEnc s0.2).length)
    (fun _ q => q.1.1.length) (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun s0 q ⟨hinv, hbl, hlen⟩ => by
      cases hq1 : q.1.1 with
      | nil => simp; simpa [hq1, linearDot] using hinv
      | cons c cs =>
        cases hq2 : q.1.2 with
        | nil => simp; simpa [hq1, hq2, linearDot] using hinv
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          simp only [natListBitEnc, boolListBitEnc, hq1, hq2, listBitEnc_cons_len] at hbl hlen
          have hadd := natEnc_length_add_le q.2 c
          refine ⟨⟨?_, by simp only [boolListBitEnc]; omega, by
            simp only [natListBitEnc]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩, by simp⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hinv, hq1, hq2, linearDot]; simp
          · simp only [↓reduceIte]; rw [← hinv, hq1, hq2, linearDot]; simp; omega)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul natEnc s0.1.1
      simp only [natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨5, 1, fun s0 q ⟨_, hbl, hlen⟩ => by simp only [pairBitEnc_length, pow_one]; omega⟩
  exact (((PTM2.id (pairBitEnc natListBitEnc boolListBitEnc)).pair (PTM2.const _ natEnc 0)).comp lp).weaken
    (fun p => by simp)

private noncomputable def tmLinearDot := ptmLinearDot.spec
private lemma polyTM2_linearDot : PolyTM2 tmLinearDot := ptmLinearDot.poly
attribute [irreducible] tmLinearDot

private noncomputable def ptmEvalRawLinearModEq :
    PTM2 (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawLinearModEq x.1 x.2) :=
  let mPar := PTM2.fst natListBitEnc boolListBitEnc; let mY := PTM2.snd natListBitEnc boolListBitEnc
  let mP := mPar.comp (PTM2.listHeadD natEnc 0)
  let mT1 := mPar.comp (PTM2.listTail natEnc 0)
  let mRhs := mT1.comp (PTM2.listHeadD natEnc 0)
  let mCs := mT1.comp (PTM2.listTail natEnc 0)
  let mLenEq := ((mY.comp (PTM2.listLength boolBitEnc false)).pair (mCs.comp (PTM2.listLength natEnc 0))).comp PTM2.natEq
  let mDotMod := (((mCs.pair mY).comp ⟨tmLinearDot, polyTM2_linearDot⟩).pair mP).comp PTM2.natMod
  let mRhsMod := (mRhs.pair mP).comp PTM2.natMod
  let mModEq := (mDotMod.pair mRhsMod).comp PTM2.natEq
  (((mLenEq.pair mModEq).comp PTM2.boolAnd).cond (PTM2.const _ natEnc 1) (PTM2.const _ natEnc 0)).weaken
    (fun x => by
      dsimp only [evalRawLinearModEq]
      by_cases h1 : x.2.length = x.1.tail.tail.length
      · by_cases h2 : linearDot x.1.tail.tail x.2 % x.1.headD 0 = x.1.tail.headD 0 % x.1.headD 0 <;>
          simp [h1]
      · simp)

noncomputable def tmEvalRawLinearModEq :
    TM2Spec (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawLinearModEq x.1 x.2) :=
  ptmEvalRawLinearModEq.spec
theorem polyTM2_evalRawLinearModEq : PolyTM2 tmEvalRawLinearModEq := ptmEvalRawLinearModEq.poly
attribute [irreducible] tmEvalRawLinearModEq

def evalRawMulModEq (params : List ℕ) (y : List Bool) : ℕ :=
  let p := params.headD 0
  let b := params.tail.headD 0
  if y.length = 3 * b then
    let aVal := bitsToNatList (y.take b)
    let bVal := bitsToNatList ((y.drop b).take b)
    let cVal := bitsToNatList (y.drop (2 * b))
    if aVal < p ∧ bVal < p ∧ cVal < p ∧ (aVal * bVal) % p = cVal then 1 else 0
  else 0

private noncomputable def ptmEvalRawMulModEq :
    PTM2 (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawMulModEq x.1 x.2) :=
  let mPar := PTM2.fst natListBitEnc boolListBitEnc; let mY := PTM2.snd natListBitEnc boolListBitEnc
  let mP := mPar.comp (PTM2.listHeadD natEnc 0)
  let mB := (mPar.comp (PTM2.listTail natEnc 0)).comp (PTM2.listHeadD natEnc 0)
  let mTake : PTM2 _ _ _ := ⟨tmBoolListTake, polyTM2_boolListTake⟩
  let mDrop : PTM2 _ _ _ := ⟨tmBoolListDrop, polyTM2_boolListDrop⟩
  let mBits : PTM2 _ _ _ := ⟨tmBitsToNatList, polyTM2_bitsToNatList⟩
  let mLenOk := ((mY.comp (PTM2.listLength boolBitEnc false)).pair
    (((PTM2.const _ natEnc 3).pair mB).comp PTM2.natMul)).comp PTM2.natEq
  let mA := ((mY.pair mB).comp mTake).comp mBits
  let mBv := ((((mY.pair mB).comp mDrop).pair mB).comp mTake).comp mBits
  let mC := ((mY.pair (mB.comp PTM2.natShiftL1)).comp mDrop).comp mBits
  let mC1 := ((mA.pair mP).comp PTM2.natLt).pair ((mBv.pair mP).comp PTM2.natLt) |>.comp PTM2.boolAnd
  let mC2 := ((mC.pair mP).comp PTM2.natLt).pair
    (((((mA.pair mBv).comp PTM2.natMul).pair mP).comp PTM2.natMod).pair mC |>.comp PTM2.natEq) |>.comp PTM2.boolAnd
  let mAll := (mLenOk.pair ((mC1.pair mC2).comp PTM2.boolAnd)).comp PTM2.boolAnd
  (mAll.cond (PTM2.const _ natEnc 1) (PTM2.const _ natEnc 0)).weaken (fun x => by
    dsimp only [evalRawMulModEq]
    set p := x.1.headD 0; set b := x.1.tail.headD 0
    by_cases hL : x.2.length = 3 * b
    · simp only [hL, decide_true, Bool.true_and, ↓reduceIte]
      by_cases h1 : bitsToNatList (x.2.take b) < p <;>
        by_cases h2 : bitsToNatList ((x.2.drop b).take b) < p <;>
        by_cases h3 : bitsToNatList (x.2.drop (2 * b)) < p <;>
        by_cases h4 : (bitsToNatList (x.2.take b) * bitsToNatList ((x.2.drop b).take b)) % p =
            bitsToNatList (x.2.drop (2 * b)) <;>
        simp [h1, h2, h3, h4]
    · simp [hL])

noncomputable def tmEvalRawMulModEq :
    TM2Spec (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawMulModEq x.1 x.2) :=
  ptmEvalRawMulModEq.spec
theorem polyTM2_evalRawMulModEq : PolyTM2 tmEvalRawMulModEq := ptmEvalRawMulModEq.poly
attribute [irreducible] tmEvalRawMulModEq

/-! ## Section 3: `dftModEq` Evaluator (Tag 8) -/

private abbrev dftInSt := ((ℕ × ℕ) × (ℕ × ℕ)) × ((List Bool × ℕ) × (ℕ × ℕ))
private abbrev dftInStEnc : dftInSt → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc (pairBitEnc boolListBitEnc natEnc) nat2Enc)

private def dftInnerFn (p ω wIn R : ℕ) (xsBits : List Bool) (k j acc : ℕ) : ℕ :=
  if _h : p = 0 ∨ R ≤ j ∨ xsBits.length < j then acc
  else
    let xj := bitsToNatList ((xsBits.drop (j * wIn)).take wIn)
    let pw := natPowMod ω (j * k) p
    dftInnerFn p ω wIn R xsBits k (j + 1) ((acc + xj * pw) % p)
termination_by xsBits.length + 1 - j
decreasing_by
  have : ¬ xsBits.length < j := fun hc => _h (Or.inr (Or.inr hc))
  omega

private lemma dftInnerFn_eq_mod (p ω wIn R : ℕ) (xsBits : List Bool) (k : ℕ)
    (hp : 0 < p) (hR : R ≤ xsBits.length) :
    ∀ j ≤ R, ∀ acc < p,
      dftInnerFn p ω wIn R xsBits k j acc =
        (acc + ∑ i ∈ Finset.range (R - j),
          bitsToNatList ((xsBits.drop ((j + i) * wIn)).take wIn) * ω ^ ((j + i) * k)) % p := by
  intro j hj
  induction hd : R - j generalizing j with
  | zero =>
    intro acc hacc
    have hje : R ≤ j := by omega
    rw [dftInnerFn, dite_eq_left (Or.inr (Or.inl hje))]
    simp [Nat.mod_eq_of_lt hacc]
  | succ d ih =>
    intro acc hacc
    have hlt : j < R := by omega
    have hnot : ¬ (p = 0 ∨ R ≤ j ∨ xsBits.length < j) := by omega
    rw [dftInnerFn, dite_eq_right hnot]
    have hpow : natPowMod ω (j * k) p = ω ^ (j * k) % p := by
      have hp0 : p ≠ 0 := by omega
      simp [natPowMod_eq_pow_mod, hp0]
    rw [ih (j + 1) (by omega) (by omega) _ (Nat.mod_lt _ hp), hpow]
    have hsum : ∑ i ∈ Finset.range (d + 1),
        bitsToNatList ((xsBits.drop ((j + i) * wIn)).take wIn) * ω ^ ((j + i) * k) =
        bitsToNatList ((xsBits.drop (j * wIn)).take wIn) * ω ^ (j * k) +
        ∑ i ∈ Finset.range d,
          bitsToNatList ((xsBits.drop ((j + 1 + i) * wIn)).take wIn) * ω ^ ((j + 1 + i) * k) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1; apply Finset.sum_congr rfl; intro i _
      have heq : j + (i + 1) = j + 1 + i := by omega
      rw [heq]
    set t0 := bitsToNatList ((xsBits.drop (j * wIn)).take wIn)
    set rest := ∑ i ∈ Finset.range d,
      bitsToNatList ((xsBits.drop ((j + 1 + i) * wIn)).take wIn) * ω ^ ((j + 1 + i) * k)
    rw [hsum]
    calc ((acc + t0 * (ω ^ (j * k) % p)) % p + rest) % p
        = (acc + t0 * (ω ^ (j * k) % p) + rest) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = ((acc + t0 * (ω ^ (j * k) % p)) % p + rest % p) % p := by rw [Nat.add_mod]
      _ = ((acc % p + (t0 * (ω ^ (j * k) % p)) % p) % p + rest % p) % p := by rw [Nat.add_mod acc]
      _ = ((acc % p + (t0 * ω ^ (j * k)) % p) % p + rest % p) % p := by
            rw [Nat.mul_mod t0 (ω ^ (j * k) % p), Nat.mod_mod, ← Nat.mul_mod]
      _ = ((acc + t0 * ω ^ (j * k)) % p + rest % p) % p := by rw [← Nat.add_mod acc]
      _ = (acc + (t0 * ω ^ (j * k) + rest)) % p := by rw [← Nat.add_mod, Nat.add_assoc]

private noncomputable def ptmDftInnerStep :
    PTM2 dftInStEnc (sumBitEnc dftInStEnc natEnc)
      (fun s =>
        let p := s.1.1.1; let ω := s.1.1.2; let wIn := s.1.2.1; let R := s.1.2.2
        let xsBits := s.2.1.1; let k := s.2.1.2; let j := s.2.2.1; let acc := s.2.2.2
        if decide (p = 0) || decide (R ≤ j) || decide (xsBits.length < j) then .inr acc
        else
          let xj := bitsToNatList ((xsBits.drop (j * wIn)).take wIn)
          let pw := natPowMod ω (j * k) p
          .inl (s.1, (s.2.1, (j + 1, (acc + xj * pw) % p)))) :=
  let pe1 := pairBitEnc nat2Enc nat2Enc; let pe21 := pairBitEnc boolListBitEnc natEnc
  let pe2 := pairBitEnc pe21 nat2Enc
  let m1 := PTM2.fst pe1 pe2; let m2 := PTM2.snd pe1 pe2
  let mP := (m1.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mW := (m1.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mWIn := (m1.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR := (m1.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let m21 := m2.comp (PTM2.fst pe21 nat2Enc); let m22 := m2.comp (PTM2.snd pe21 nat2Enc)
  let mXs := m21.comp (PTM2.fst boolListBitEnc natEnc); let mK := m21.comp (PTM2.snd boolListBitEnc natEnc)
  let mJ := m22.comp (PTM2.fst natEnc natEnc); let mAcc := m22.comp (PTM2.snd natEnc natEnc)
  let mDone := ((((mP.comp PTM2.isZero).pair ((mR.pair mJ).comp PTM2.natLe)).comp PTM2.boolOr).pair
    (((mXs.comp (PTM2.listLength boolBitEnc false)).pair mJ).comp PTM2.natLt)).comp PTM2.boolOr
  let mDrop : PTM2 _ _ _ := ⟨tmBoolListDrop, polyTM2_boolListDrop⟩
  let mTake : PTM2 _ _ _ := ⟨tmBoolListTake, polyTM2_boolListTake⟩
  let mBits : PTM2 _ _ _ := ⟨tmBitsToNatList, polyTM2_bitsToNatList⟩
  let mXj := ((((mXs.pair ((mJ.pair mWIn).comp PTM2.natMul)).comp mDrop).pair mWIn).comp mTake).comp mBits
  let mPw := (mW.pair (((mJ.pair mK).comp PTM2.natMul).pair mP)).comp PTM2.natPowMod
  let mAcc' := (((mAcc.pair ((mXj.pair mPw).comp PTM2.natMul)).comp PTM2.natAdd).pair mP).comp PTM2.natMod
  (mDone.cond (mAcc.comp (PTM2.inr dftInStEnc natEnc))
    ((m1.pair (m21.pair ((mJ.comp (PTM2.addConst 1)).pair mAcc'))).comp (PTM2.inl dftInStEnc natEnc))).weaken
    (fun _ => rfl)

private noncomputable def tmDftInnerStep := ptmDftInnerStep.spec
private lemma polyTM2_dftInnerStep : PolyTM2 tmDftInnerStep := ptmDftInnerStep.poly
attribute [irreducible] tmDftInnerStep

private noncomputable def ptmDftInner :
    PTM2 dftInStEnc natEnc (fun s => dftInnerFn s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2) :=
  PTM2.loop (fun s : dftInSt => dftInnerFn s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2)
    ⟨tmDftInnerStep, polyTM2_dftInnerStep⟩
    (fun s0 q => q.1 = s0.1 ∧ q.2.1 = s0.2.1 ∧
      dftInnerFn q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 =
        dftInnerFn s0.1.1.1 s0.1.1.2 s0.1.2.1 s0.1.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2 ∧
      q.2.2.1 ≤ max s0.2.2.1 (s0.2.1.1.length + 1) ∧
      (natEnc q.2.2.2).length ≤ max (natEnc s0.2.2.2).length (natEnc s0.1.1.1).length)
    (fun _ q => q.2.1.1.length + 1 - q.2.2.1)
    (fun _ => ⟨rfl, rfl, rfl, le_max_left _ _, le_max_left _ _⟩)
    (fun s0 q ⟨h1, h21, hinv, hj, hacc⟩ => by
      by_cases h0 : q.1.1.1 = 0 ∨ q.1.2.2 ≤ q.2.2.1 ∨ q.2.1.1.length < q.2.2.1
      · have hd : (decide (q.1.1.1 = 0) || decide (q.1.2.2 ≤ q.2.2.1) || decide (q.2.1.1.length < q.2.2.1)) = true := by
          rcases h0 with h | h | h <;> simp [h]
        simp only [hd, ↓reduceIte]; rw [← hinv, dftInnerFn, dite_eq_left h0]
      · have hp0 : q.1.1.1 ≠ 0 := fun h => h0 (Or.inl h)
        have hltR : ¬ q.1.2.2 ≤ q.2.2.1 := fun h => h0 (Or.inr (Or.inl h))
        have hltL : ¬ q.2.1.1.length < q.2.2.1 := fun h => h0 (Or.inr (Or.inr h))
        have hd : (decide (q.1.1.1 = 0) || decide (q.1.2.2 ≤ q.2.2.1) || decide (q.2.1.1.length < q.2.2.1)) = false := by
          simp [hp0, hltR, hltL]
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hmod := natEnc_length_mod_le_right
          (a := q.2.2.2 + bitsToNatList ((q.2.1.1.drop (q.2.2.1 * q.1.2.1)).take q.1.2.1) *
            natPowMod q.1.1.2 (q.2.2.1 * q.2.1.2) q.1.1.1) hp0
        have hq1p : q.1.1.1 = s0.1.1.1 := by rw [h1]
        have hqxs : q.2.1.1 = s0.2.1.1 := by rw [h21]
        refine ⟨⟨h1, h21, ?_, by rw [← hqxs]; exact le_trans (by omega) (le_max_right _ _),
          by rw [← hq1p]; exact le_trans hmod (le_max_right _ _)⟩, by omega⟩
        rw [← hinv]; conv_rhs => rw [dftInnerFn, dite_eq_right h0])
    ⟨1, 1, fun s0 => by
      simp only [dftInStEnc, pairBitEnc_length, boolListBitEnc_len, one_mul, pow_one]; omega⟩
    ⟨10, 1, fun s0 q ⟨h1, h21, _, hj, hacc⟩ => by
      have hjl : (natEnc q.2.2.1).length ≤ (natEnc s0.2.2.1).length + (boolListBitEnc s0.2.1.1).length + 1 := by
        have h1' := natEnc_length_mono hj
        by_cases hm : s0.2.2.1 ≤ s0.2.1.1.length + 1
        · rw [max_eq_right hm] at h1'
          have := natEnc_length_le_self (s0.2.1.1.length + 1); rw [boolListBitEnc_len]; omega
        · rw [max_eq_left (by omega)] at h1'; omega
      have hpL : (natEnc s0.1.1.1).length ≤ (pairBitEnc nat2Enc nat2Enc s0.1).length := by
        simp only [nat2Enc, pairBitEnc_length]; omega
      have haccL : (natEnc q.2.2.2).length ≤ (natEnc s0.2.2.2).length + (natEnc s0.1.1.1).length := by
        have := le_max_iff.mp (le_rfl : max (natEnc s0.2.2.2).length (natEnc s0.1.1.1).length ≤ _)
        by_cases hm : (natEnc s0.2.2.2).length ≤ (natEnc s0.1.1.1).length
        · rw [max_eq_right hm] at hacc; omega
        · rw [max_eq_left (by omega)] at hacc; omega
      simp only [dftInStEnc, pairBitEnc_length, h1, h21, pow_one]; omega⟩

private noncomputable def tmDftInner := ptmDftInner.spec
private lemma polyTM2_dftInner : PolyTM2 tmDftInner := ptmDftInner.poly
attribute [irreducible] tmDftInner

private abbrev dftOutSt := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List Bool × ℕ)
private abbrev dftOutStEnc : dftOutSt → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc nat2Enc nat2Enc) nat2Enc) (pairBitEnc boolListBitEnc natEnc)

private def dftOuterFn (p R wIn wOut ω scale : ℕ) (y : List Bool) (k : ℕ) : Bool :=
  if h : R ≤ k ∨ y.length < k then true
  else
    let xsBits := y.take (R * wIn)
    let ysBits := y.drop (R * wIn)
    let yk := bitsToNatList ((ysBits.drop (k * wOut)).take wOut)
    let sk := dftInnerFn p ω wIn R xsBits k 0 0
    if decide (yk < p) && decide (yk = (scale * sk) % p) then
      dftOuterFn p R wIn wOut ω scale y (k + 1)
    else false
termination_by y.length + 1 - k
decreasing_by
  have : ¬ y.length < k := fun hc => h (Or.inr hc)
  omega

private lemma dftOuterFn_iff (p R wIn wOut ω scale : ℕ) (y : List Bool)
    (hp : 0 < p) (hR : R ≤ y.length) (hRxs : R ≤ (y.take (R * wIn)).length ∨ wIn = 0) :
    ∀ k ≤ R,
      dftOuterFn p R wIn wOut ω scale y k = true ↔
        ∀ j : Fin R, k ≤ j.val →
          let xs := extractWords R wIn (y.take (R * wIn))
          let ys := extractWords R wOut (y.drop (R * wIn))
          let yj := ys.getD j.val 0
          yj < p ∧ yj = (scale * ∑ i : Fin R, xs.getD i.val 0 * ω ^ (i.val * j.val)) % p := by
  intro k hk
  induction hd : R - k generalizing k with
  | zero =>
    have hke : R ≤ k := by omega
    rw [dftOuterFn, dite_eq_left (Or.inl hke)]
    simp only [true_iff]; intro j hj; omega
  | succ d ih =>
    have hlt : k < R := by omega
    have hnot : ¬ (R ≤ k ∨ y.length < k) := by omega
    rw [dftOuterFn, dite_eq_right hnot]
    dsimp only
    have hsum_eq : (scale * dftInnerFn p ω wIn R (y.take (R * wIn)) k 0 0) % p =
        (scale * ∑ i : Fin R, (extractWords R wIn (y.take (R * wIn))).getD i.val 0 * ω ^ (i.val * k)) % p := by
      have hxs_get : ∀ i : Fin R, (extractWords R wIn (y.take (R * wIn))).getD i.val 0 =
          bitsToNatList (((y.take (R * wIn)).drop (i.val * wIn)).take wIn) := by
        intro i; simp [extractWords, List.getD_eq_getElem?_getD, i.isLt]
      rcases hRxs with hle | hw0
      · rw [dftInnerFn_eq_mod p ω wIn R _ k hp hle 0 (Nat.zero_le _) 0 hp]
        simp only [Nat.zero_add, Nat.sub_zero]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        congr 2; rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _; rw [hxs_get i]
      · subst hw0
        have hzero_rhs : ∑ i : Fin R, (extractWords R 0 (y.take (R * 0))).getD i.val 0 * ω ^ (i.val * k) = 0 := by
          apply Finset.sum_eq_zero; intro i _; rw [hxs_get i]; simp [bitsToNatList]
        have hzero_lhs : dftInnerFn p ω 0 R (y.take (R * 0)) k 0 0 = 0 := by
          have hlen0 : (y.take (R * 0)).length = 0 := by simp
          rw [dftInnerFn, dite_eq_right (by omega)]
          dsimp only
          have h0 : bitsToNatList (((y.take (R * 0)).drop (0 * 0)).take 0) = 0 := by simp [bitsToNatList]
          rw [h0]; simp only [zero_mul, Nat.add_zero, Nat.zero_mod]
          rw [dftInnerFn, dite_eq_left (Or.inr (Or.inr (by omega)))]
        rw [hzero_lhs, hzero_rhs]
    have hyk_eq : (extractWords R wOut (y.drop (R * wIn))).getD k 0 =
        bitsToNatList (((y.drop (R * wIn)).drop (k * wOut)).take wOut) := by
      simp [extractWords, List.getD_eq_getElem?_getD, hlt]
    rw [hsum_eq, ← hyk_eq]
    by_cases hcond : (extractWords R wOut (y.drop (R * wIn))).getD k 0 < p ∧
        (extractWords R wOut (y.drop (R * wIn))).getD k 0 =
          (scale * ∑ i : Fin R, (extractWords R wIn (y.take (R * wIn))).getD i.val 0 * ω ^ (i.val * k)) % p
    · have hcb : (decide ((extractWords R wOut (y.drop (R * wIn))).getD k 0 < p) &&
          decide ((extractWords R wOut (y.drop (R * wIn))).getD k 0 =
            (scale * ∑ i : Fin R, (extractWords R wIn (y.take (R * wIn))).getD i.val 0 * ω ^ (i.val * k)) % p)) = true := by
        rw [decide_eq_true hcond.1, decide_eq_true hcond.2]; rfl
      rw [hcb, ite_eq_left rfl, ih (k + 1) (by omega) (by omega)]
      constructor
      · intro hrest j hkj
        by_cases hjk : j.val = k
        · rw [hjk]; exact hcond
        · exact hrest j (by omega)
      · intro hall j hkj; exact hall j (by omega)
    · have hcb : (decide ((extractWords R wOut (y.drop (R * wIn))).getD k 0 < p) &&
          decide ((extractWords R wOut (y.drop (R * wIn))).getD k 0 =
            (scale * ∑ i : Fin R, (extractWords R wIn (y.take (R * wIn))).getD i.val 0 * ω ^ (i.val * k)) % p)) = false := by
        by_cases h1 : (extractWords R wOut (y.drop (R * wIn))).getD k 0 < p
        · have h2 : ¬ _ := fun h => hcond ⟨h1, h⟩; simp only [h1, h2, decide_true, decide_false, Bool.and_false]
        · simp only [h1, decide_false, Bool.false_and]
      rw [hcb, ite_eq_right (by decide)]
      simp only [Bool.false_eq_true, false_iff]; intro hall; exact hcond (hall ⟨k, hlt⟩ le_rfl)

private noncomputable def ptmDftOuterStep :
    PTM2 dftOutStEnc (sumBitEnc dftOutStEnc boolBitEnc)
      (fun s =>
        let p := s.1.1.1.1; let R := s.1.1.1.2; let wIn := s.1.1.2.1; let wOut := s.1.1.2.2
        let ω := s.1.2.1; let scale := s.1.2.2; let y := s.2.1; let k := s.2.2
        if decide (R ≤ k) || decide (y.length < k) then .inr true
        else
          let xsBits := y.take (R * wIn)
          let ysBits := y.drop (R * wIn)
          let yk := bitsToNatList ((ysBits.drop (k * wOut)).take wOut)
          let sk := dftInnerFn p ω wIn R xsBits k 0 0
          if decide (yk < p) && decide (yk = (scale * sk) % p) then
            .inl (s.1, (y, k + 1))
          else .inr false) :=
  let pe11 := pairBitEnc nat2Enc nat2Enc; let pe1 := pairBitEnc pe11 nat2Enc
  let pe2 := pairBitEnc boolListBitEnc natEnc
  let m1 := PTM2.fst pe1 pe2; let m2 := PTM2.snd pe1 pe2
  let m11 := m1.comp (PTM2.fst pe11 nat2Enc); let m12 := m1.comp (PTM2.snd pe11 nat2Enc)
  let mP := (m11.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR := (m11.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mWIn := (m11.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mWOut := (m11.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mW := m12.comp (PTM2.fst natEnc natEnc); let mScale := m12.comp (PTM2.snd natEnc natEnc)
  let mY := m2.comp (PTM2.fst boolListBitEnc natEnc); let mK := m2.comp (PTM2.snd boolListBitEnc natEnc)
  let mDone := (((mR.pair mK).comp PTM2.natLe).pair
    (((mY.comp (PTM2.listLength boolBitEnc false)).pair mK).comp PTM2.natLt)).comp PTM2.boolOr
  let mTake : PTM2 _ _ _ := ⟨tmBoolListTake, polyTM2_boolListTake⟩
  let mDrop : PTM2 _ _ _ := ⟨tmBoolListDrop, polyTM2_boolListDrop⟩
  let mBits : PTM2 _ _ _ := ⟨tmBitsToNatList, polyTM2_bitsToNatList⟩
  let mRWIn := (mR.pair mWIn).comp PTM2.natMul
  let mXs := (mY.pair mRWIn).comp mTake
  let mYs := (mY.pair mRWIn).comp mDrop
  let mYk := ((((mYs.pair ((mK.pair mWOut).comp PTM2.natMul)).comp mDrop).pair mWOut).comp mTake).comp mBits
  let mSk := (((mP.pair mW).pair (mWIn.pair mR)).pair ((mXs.pair mK).pair (PTM2.const _ nat2Enc (0, 0)))).comp
    ⟨tmDftInner, polyTM2_dftInner⟩
  let mOk := (((mYk.pair mP).comp PTM2.natLt).pair
    ((mYk.pair ((((mScale.pair mSk).comp PTM2.natMul).pair mP).comp PTM2.natMod)).comp PTM2.natEq)).comp PTM2.boolAnd
  (mDone.cond ((PTM2.const dftOutStEnc boolBitEnc true).comp (PTM2.inr dftOutStEnc boolBitEnc))
    (mOk.cond ((m1.pair (mY.pair (mK.comp (PTM2.addConst 1)))).comp (PTM2.inl dftOutStEnc boolBitEnc))
      ((PTM2.const dftOutStEnc boolBitEnc false).comp (PTM2.inr dftOutStEnc boolBitEnc)))).weaken (fun _ => rfl)

private noncomputable def tmDftOuterStep := ptmDftOuterStep.spec
private lemma polyTM2_dftOuterStep : PolyTM2 tmDftOuterStep := ptmDftOuterStep.poly
attribute [irreducible] tmDftOuterStep

private noncomputable def ptmDftOuter :
    PTM2 dftOutStEnc boolBitEnc
      (fun s => dftOuterFn s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1 s.2.2) :=
  PTM2.loop (fun s : dftOutSt => dftOuterFn s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1 s.2.2)
    ⟨tmDftOuterStep, polyTM2_dftOuterStep⟩
    (fun s0 q => q.1 = s0.1 ∧ q.2.1 = s0.2.1 ∧
      dftOuterFn q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 =
        dftOuterFn s0.1.1.1.1 s0.1.1.1.2 s0.1.1.2.1 s0.1.1.2.2 s0.1.2.1 s0.1.2.2 s0.2.1 s0.2.2 ∧
      q.2.2 ≤ max s0.2.2 (s0.2.1.length + 1))
    (fun _ q => q.2.1.length + 1 - q.2.2)
    (fun _ => ⟨rfl, rfl, rfl, le_max_left _ _⟩)
    (fun s0 q ⟨h1, h21, hinv, hk⟩ => by
      by_cases h0 : q.1.1.1.2 ≤ q.2.2 ∨ q.2.1.length < q.2.2
      · have hd : (decide (q.1.1.1.2 ≤ q.2.2) || decide (q.2.1.length < q.2.2)) = true := by
          rcases h0 with h | h <;> simp [h]
        simp only [hd, ↓reduceIte]; rw [← hinv, dftOuterFn, dite_eq_left h0]
      · have hltR : ¬ q.1.1.1.2 ≤ q.2.2 := fun h => h0 (Or.inl h)
        have hltL : ¬ q.2.1.length < q.2.2 := fun h => h0 (Or.inr h)
        have hd : (decide (q.1.1.1.2 ≤ q.2.2) || decide (q.2.1.length < q.2.2)) = false := by simp [hltR, hltL]
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        set c := decide (bitsToNatList (((q.2.1.drop (q.1.1.1.2 * q.1.1.2.1)).drop (q.2.2 * q.1.1.2.2)).take q.1.1.2.2) < q.1.1.1.1) &&
          decide (bitsToNatList (((q.2.1.drop (q.1.1.1.2 * q.1.1.2.1)).drop (q.2.2 * q.1.1.2.2)).take q.1.1.2.2) =
            (q.1.2.2 * dftInnerFn q.1.1.1.1 q.1.2.1 q.1.1.2.1 q.1.1.1.2 (q.2.1.take (q.1.1.1.2 * q.1.1.2.1)) q.2.2 0 0) % q.1.1.1.1)
        cases hc : c with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hinv]; conv_rhs => rw [dftOuterFn, dite_eq_right h0]
          dsimp only; change false = if c = true then _ else false; rw [hc]; rfl
        | true =>
          simp only [↓reduceIte]
          have hqy : q.2.1 = s0.2.1 := h21
          refine ⟨⟨h1, h21, ?_, by rw [← hqy]; exact le_trans (by omega) (le_max_right _ _)⟩, by omega⟩
          rw [← hinv]; conv_rhs => rw [dftOuterFn, dite_eq_right h0]
          dsimp only; change _ = if c = true then _ else false; rw [hc]; rfl)
    ⟨1, 1, fun s0 => by
      simp only [dftOutStEnc, pairBitEnc_length, boolListBitEnc_len, one_mul, pow_one]; omega⟩
    ⟨8, 1, fun s0 q ⟨h1, h21, _, hk⟩ => by
      have hkl : (natEnc q.2.2).length ≤ (natEnc s0.2.2).length + (boolListBitEnc s0.2.1).length + 1 := by
        have h1' := natEnc_length_mono hk
        by_cases hm : s0.2.2 ≤ s0.2.1.length + 1
        · rw [max_eq_right hm] at h1'
          have := natEnc_length_le_self (s0.2.1.length + 1); rw [boolListBitEnc_len]; omega
        · rw [max_eq_left (by omega)] at h1'; omega
      simp only [dftOutStEnc, pairBitEnc_length, h1, h21, pow_one]; omega⟩

private noncomputable def tmDftOuter := ptmDftOuter.spec
private lemma polyTM2_dftOuter : PolyTM2 tmDftOuter := ptmDftOuter.poly
attribute [irreducible] tmDftOuter

def evalRawDftModEq (params : List ℕ) (y : List Bool) : ℕ :=
  let p := params.getD 0 0; let R := params.getD 1 0
  let wIn := params.getD 2 0; let wOut := params.getD 3 0
  let ω := params.getD 4 0; let scale := params.getD 5 0
  if y.length = R * wIn + R * wOut then
    if R = 0 then 1
    else if p = 0 then 0
    else if wIn = 0 ∧ wOut = 0 then 1
    else if dftOuterFn p R wIn wOut ω scale y 0 then 1 else 0
  else 0

theorem evalRawDftModEq_eq (p R wIn wOut ω scale : ℕ) (y : List Bool) :
    evalRawDftModEq [p, R, wIn, wOut, ω, scale] y =
      if dftModHolds p R wIn wOut ω scale y then 1 else 0 := by
  unfold evalRawDftModEq dftModHolds
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  by_cases hL : y.length = R * wIn + R * wOut
  · simp only [hL, true_and, ↓reduceIte]
    by_cases hR0 : R = 0
    · subst hR0; simp
    · simp only [hR0, ↓reduceIte]
      by_cases hp0 : p = 0
      · subst hp0; simp only [↓reduceIte]; symm
        rw [ite_eq_right]; intro hall
        have := (hall ⟨0, Nat.pos_of_ne_zero hR0⟩).1; omega
      · simp only [hp0, ↓reduceIte]
        by_cases hw0 : wIn = 0 ∧ wOut = 0
        · rcases hw0 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; symm
          rw [ite_eq_left]; intro k
          have hy0 : (extractWords R 0 (y.drop (R * 0))).getD k.val 0 = 0 := by
            simp [extractWords, List.getD_eq_getElem?_getD, k.isLt, bitsToNatList]
          have hxs0 : ∑ j : Fin R, (extractWords R 0 (y.take (R * 0))).getD j.val 0 * ω ^ (j.val * k.val) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            simp [extractWords, List.getD_eq_getElem?_getD, j.isLt, bitsToNatList]
          rw [hy0, hxs0]; exact ⟨Nat.pos_of_ne_zero hp0, by simp⟩
        · simp only [hw0, ↓reduceIte]
          have hRle : R ≤ y.length := by
            have : 1 ≤ wIn + wOut := by omega
            calc R = R * 1 := (Nat.mul_one R).symm
              _ ≤ R * (wIn + wOut) := Nat.mul_le_mul_left R this
              _ = y.length := by rw [Nat.mul_add, hL]
          have hRxs : R ≤ (y.take (R * wIn)).length ∨ wIn = 0 := by
            by_cases hw : wIn = 0
            · exact Or.inr hw
            · left; rw [List.length_take, Nat.min_eq_left (by omega)]
              calc R = R * 1 := (Nat.mul_one R).symm
                _ ≤ R * wIn := Nat.mul_le_mul_left R (by omega)
          have hiff := dftOuterFn_iff p R wIn wOut ω scale y (Nat.pos_of_ne_zero hp0) hRle hRxs 0 (Nat.zero_le R)
          by_cases h : dftOuterFn p R wIn wOut ω scale y 0 = true
          · rw [h, ite_eq_left rfl]; symm; rw [ite_eq_left]
            intro k; exact (hiff.mp h) k (Nat.zero_le _)
          · have hf : dftOuterFn p R wIn wOut ω scale y 0 = false := Bool.eq_false_iff.mpr h
            rw [hf, ite_eq_right (by decide)]; symm; rw [ite_eq_right]
            intro hall; exact h (hiff.mpr fun k _ => hall k)
  · simp [hL]

private noncomputable def ptmEvalRawDftModEq :
    PTM2 (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawDftModEq x.1 x.2) :=
  let mPar := PTM2.fst natListBitEnc boolListBitEnc; let mY := PTM2.snd natListBitEnc boolListBitEnc
  let mP := mPar.comp (PTM2.listHeadD natEnc 0)
  let t1 := mPar.comp (PTM2.listTail natEnc 0); let mR := t1.comp (PTM2.listHeadD natEnc 0)
  let t2 := t1.comp (PTM2.listTail natEnc 0); let mWIn := t2.comp (PTM2.listHeadD natEnc 0)
  let t3 := t2.comp (PTM2.listTail natEnc 0); let mWOut := t3.comp (PTM2.listHeadD natEnc 0)
  let t4 := t3.comp (PTM2.listTail natEnc 0); let mW := t4.comp (PTM2.listHeadD natEnc 0)
  let t5 := t4.comp (PTM2.listTail natEnc 0); let mScale := t5.comp (PTM2.listHeadD natEnc 0)
  let mLenOk := ((mY.comp (PTM2.listLength boolBitEnc false)).pair
    ((((mR.pair mWIn).comp PTM2.natMul).pair ((mR.pair mWOut).comp PTM2.natMul)).comp PTM2.natAdd)).comp PTM2.natEq
  let mW0 := ((mWIn.comp PTM2.isZero).pair (mWOut.comp PTM2.isZero)).comp PTM2.boolAnd
  let mOut := ((((mP.pair mR).pair (mWIn.pair mWOut)).pair (mW.pair mScale)).pair
    (mY.pair (PTM2.const _ natEnc 0))).comp ⟨tmDftOuter, polyTM2_dftOuter⟩
  let mBody := (mR.comp PTM2.isZero).cond (PTM2.const _ natEnc 1)
    ((mP.comp PTM2.isZero).cond (PTM2.const _ natEnc 0)
      (mW0.cond (PTM2.const _ natEnc 1) (mOut.cond (PTM2.const _ natEnc 1) (PTM2.const _ natEnc 0))))
  (mLenOk.cond mBody (PTM2.const _ natEnc 0)).weaken (fun x => by
    have hg : ∀ (l : List ℕ) (n : ℕ), l.getD n 0 = (l.drop n).headD 0 := by
      intro l n; induction n generalizing l with
      | zero => cases l <;> rfl
      | succ n ih => cases l <;> [rfl; exact ih _]
    have h0 : x.1.getD 0 0 = x.1.headD 0 := hg _ 0
    have h1 : x.1.getD 1 0 = x.1.tail.headD 0 := by rw [hg]; cases x.1 <;> rfl
    have h2 : x.1.getD 2 0 = x.1.tail.tail.headD 0 := by rw [hg]; cases x.1 with | nil => rfl | cons _ l => cases l <;> rfl
    have h3 : x.1.getD 3 0 = x.1.tail.tail.tail.headD 0 := by rw [hg]; cases x.1 with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l => cases l <;> rfl
    have h4 : x.1.getD 4 0 = x.1.tail.tail.tail.tail.headD 0 := by rw [hg]; cases x.1 with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l => cases l <;> rfl
    have h5 : x.1.getD 5 0 = x.1.tail.tail.tail.tail.tail.headD 0 := by rw [hg]; cases x.1 with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l => cases l <;> rfl
    dsimp only [evalRawDftModEq]; rw [h0, h1, h2, h3, h4, h5]
    set p := x.1.headD 0; set R := x.1.tail.headD 0
    set wIn := x.1.tail.tail.headD 0; set wOut := x.1.tail.tail.tail.headD 0
    by_cases hL : x.2.length = R * wIn + R * wOut
    · simp only [hL, decide_true, ↓reduceIte]
      by_cases hR : R = 0
      · simp [hR]
      · simp only [hR, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hP : p = 0
        · simp [hP]
        · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hW1 : wIn = 0 <;> by_cases hW2 : wOut = 0 <;> simp [hW1, hW2]
    · simp [hL])

noncomputable def tmEvalRawDftModEq :
    TM2Spec (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawDftModEq x.1 x.2) :=
  ptmEvalRawDftModEq.spec
theorem polyTM2_evalRawDftModEq : PolyTM2 tmEvalRawDftModEq := ptmEvalRawDftModEq.poly
attribute [irreducible] tmEvalRawDftModEq

end PrimeDirichletTM2.TM2.BTNEngine
