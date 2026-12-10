import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftSpec
import PrimeDirichletTM2.SubexpLeastPrime.CountedIterTM2

/-!
# FFT Multiplication `PTM2` Primitives & Forward NTT Stages (`GadgetBuildersFftPrimsTM2`)

Irreducible `PTM2` primitives and forward Cooley–Tukey NTT builder (`rawFftForward`):
1. `ptmClog2`, `ptmNatMin`, `ptmTwoPowByLen`, `ptmNatDrop`, `ptmNatTake`, `ptmNatDropTake`,
   `fftCap`, `ptmFftCap`, `ptmRangeCapped`.
2. `fft_params_le_cap`: every FFT loop count and bus length for `W ≥ 16` is `≤ fftCap xs p`.
3. `ptmDftL1Loop`, `ptmTwiddleL2Loop`, `ptmDftContigLoop`, `ptmFftForward`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Capped Arithmetic, Range, and List Slice `PTM2` Primitives -/

lemma clog2_eq_log2 (n : ℕ) : Nat.clog 2 n = if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1 := by
  by_cases hn : n ≤ 1
  · rw [ite_eq_left hn]; interval_cases n <;> decide
  · rw [ite_eq_right hn]
    have hge : 2 ^ Nat.log 2 (n - 1) < n := by
      have := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega); omega
    have hle : n ≤ 2 ^ (Nat.log 2 (n - 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1); omega
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    · by_contra hlt
      have hpow : n ≤ 2 ^ Nat.log 2 (n - 1) :=
        le_trans (Nat.le_pow_clog (by decide : 1 < 2) n) (Nat.pow_le_pow_right (by decide) (by omega))
      omega

noncomputable def ptmClog2 : PTM2 natEnc natEnc (Nat.clog 2) :=
  ((((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 1)).comp PTM2.natLe).cond
    (PTM2.const natEnc natEnc 0)
    (((PTM2.subConst 1).comp PTM2.natLog2).comp (PTM2.addConst 1))).weaken
    (fun n => by rw [clog2_eq_log2]; by_cases h : n ≤ 1 <;> simp [h])
attribute [irreducible] ptmClog2

noncomputable def ptmNatMin : PTM2 nat2Enc natEnc (fun p => min p.1 p.2) :=
  (PTM2.natLe.cond (PTM2.fst natEnc natEnc) (PTM2.snd natEnc natEnc)).weaken
    (fun p => by by_cases h : p.1 ≤ p.2 <;> [simp [h]; (simp [h]; omega)])
attribute [irreducible] ptmNatMin

/-- Exact `2 ^ k` when `k ≤ Nat.log 2 (ref.length + 1) + 4` (returns `1` if `k` exceeds the cap). -/
def twoPowByLen (k : ℕ) (ref : List ℕ) : ℕ :=
  if k ≤ Nat.log 2 (ref.length + 1) + 4 then 2 ^ k else 1

private def twoPowLoopAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => twoPowLoopAux k (2 * acc)

private lemma twoPowLoopAux_eq (k acc : ℕ) : twoPowLoopAux k acc = acc * 2 ^ k := by
  induction k generalizing acc with
  | zero => simp [twoPowLoopAux]
  | succ k ih => simp only [twoPowLoopAux, ih, pow_succ']; ring

private abbrev tpSt := (ℕ × ℕ) × List ℕ
private abbrev tpStEnc : tpSt → List Bool := pairBitEnc nat2Enc natListBitEnc

private noncomputable def ptmTwoPowByLenLoop :
    PTM2 tpStEnc natEnc
      (fun p => if p.1.1 ≤ Nat.log 2 (p.2.length + 1) + 4 then p.1.2 * 2 ^ p.1.1 else p.1.2) := by
  let mKA := PTM2.fst nat2Enc natListBitEnc
  let mRef := PTM2.snd nat2Enc natListBitEnc
  let mK := mKA.comp (PTM2.fst natEnc natEnc)
  let mAcc := mKA.comp (PTM2.snd natEnc natEnc)
  let mLim := (((mRef.comp (PTM2.listLength natEnc 0)).comp (PTM2.addConst 1)).comp PTM2.natLog2).comp (PTM2.addConst 4)
  let mDone := ((mK.comp PTM2.isZero).pair ((mLim.pair mK).comp PTM2.natLt)).comp PTM2.boolOr
  let mNext := (((mK.comp (PTM2.subConst 1)).pair (mAcc.comp PTM2.natShiftL1)).pair mRef).comp
    (PTM2.inl tpStEnc natEnc)
  let mStep := mDone.cond (mAcc.comp (PTM2.inr tpStEnc natEnc)) mNext
  exact PTM2.loop
    (fun p : tpSt => if p.1.1 ≤ Nat.log 2 (p.2.length + 1) + 4 then p.1.2 * 2 ^ p.1.1 else p.1.2)
    mStep
    (fun p0 q => q.2 = p0.2 ∧
      (if q.1.1 ≤ Nat.log 2 (q.2.length + 1) + 4 then q.1.2 * 2 ^ q.1.1 else q.1.2) =
        (if p0.1.1 ≤ Nat.log 2 (p0.2.length + 1) + 4 then p0.1.2 * 2 ^ p0.1.1 else p0.1.2) ∧
      q.1.1 ≤ p0.1.1 ∧
      ((q.1.1 ≤ Nat.log 2 (p0.2.length + 1) + 4 ∧
        (natEnc q.1.2).length + q.1.1 ≤ (natEnc p0.1.2).length + (Nat.log 2 (p0.2.length + 1) + 4)) ∨
        q = p0))
    (fun _ q => if q.1.1 ≤ Nat.log 2 (q.2.length + 1) + 4 then q.1.1 else 0)
    (fun _ => ⟨rfl, rfl, le_rfl, Or.inr rfl⟩)
    (fun p0 q ⟨href, hinv, hkle, hcap⟩ => by
      by_cases h0 : q.1.1 = 0 ∨ Nat.log 2 (q.2.length + 1) + 4 < q.1.1
      · have hdone : (decide (q.1.1 = 0) || decide (Nat.log 2 (q.2.length + 1) + 4 < q.1.1)) = true := by
          rcases h0 with h | h <;> simp [h]
        simp only [hdone, ↓reduceIte]
        rcases h0 with h | h
        · rw [h] at hinv; simpa using hinv
        · have hnot : ¬ (q.1.1 ≤ Nat.log 2 (q.2.length + 1) + 4) := by omega
          rw [ite_eq_right hnot] at hinv; exact hinv
      · have hpos : 1 ≤ q.1.1 := by omega
        have hle : q.1.1 ≤ Nat.log 2 (q.2.length + 1) + 4 := by omega
        have hdone : (decide (q.1.1 = 0) || decide (Nat.log 2 (q.2.length + 1) + 4 < q.1.1)) = false := by
          simp [show q.1.1 ≠ 0 by omega, show ¬ (Nat.log 2 (q.2.length + 1) + 4 < q.1.1) by omega]
        simp only [hdone, Bool.false_eq_true, ↓reduceIte]
        have hle' : q.1.1 - 1 ≤ Nat.log 2 (q.2.length + 1) + 4 := by omega
        have hmul : 2 * q.1.2 * 2 ^ (q.1.1 - 1) = q.1.2 * 2 ^ q.1.1 := by
          calc 2 * q.1.2 * 2 ^ (q.1.1 - 1) = q.1.2 * (2 ^ (q.1.1 - 1) * 2) := by ring
            _ = q.1.2 * 2 ^ (q.1.1 - 1 + 1) := by rw [← pow_succ]
            _ = q.1.2 * 2 ^ q.1.1 := by rw [Nat.sub_add_cancel hpos]
        have h2a : (natEnc (2 * q.1.2)).length ≤ (natEnc q.1.2).length + 1 := by
          have h := natEnc_length_add_le q.1.2 q.1.2
          have : 2 * q.1.2 = q.1.2 + q.1.2 := by ring
          rw [this]; omega
        have hcap' : (natEnc (2 * q.1.2)).length + (q.1.1 - 1) ≤
            (natEnc p0.1.2).length + (Nat.log 2 (p0.2.length + 1) + 4) := by
          rcases hcap with ⟨_, ha⟩ | rfl
          · omega
          · omega
        refine ⟨⟨href, ?_, by omega, Or.inl ⟨by rw [← href]; omega, hcap'⟩⟩, ?_⟩
        · rw [ite_eq_left hle', hmul]; rwa [ite_eq_left hle] at hinv
        · rw [ite_eq_left hle', ite_eq_left hle]; omega)
    ⟨10, 1, fun p0 => by
      have hlen := listBitEnc_length_ge_two_mul natEnc p0.2
      have hlog : Nat.log 2 (p0.2.length + 1) ≤ p0.2.length + 1 := Nat.log_le_self 2 _
      simp only [tpStEnc, natListBitEnc, pairBitEnc_length, pow_one]
      split_ifs <;> omega⟩
    ⟨16, 1, fun p0 q ⟨href, _, hkle, hcap⟩ => by
      have hlen := listBitEnc_length_ge_two_mul natEnc p0.2
      have hlog : Nat.log 2 (p0.2.length + 1) ≤ p0.2.length + 1 := Nat.log_le_self 2 _
      have hk_len : (natEnc q.1.1).length ≤ (natEnc p0.1.1).length := natEnc_length_mono hkle
      have ha_len : (natEnc q.1.2).length ≤ (natEnc p0.1.2).length + (natListBitEnc p0.2).length + 6 := by
        rcases hcap with ⟨_, ha⟩ | rfl
        · simp only [natListBitEnc]; omega
        · omega
      simp only [tpStEnc, nat2Enc, natListBitEnc, pairBitEnc_length, pow_one, href] at *; omega⟩
attribute [irreducible] ptmTwoPowByLenLoop

noncomputable def ptmTwoPowByLen :
    PTM2 (pairBitEnc natEnc natListBitEnc) natEnc (fun p => twoPowByLen p.1 p.2) :=
  ((((PTM2.fst natEnc natListBitEnc).pair (PTM2.const (pairBitEnc natEnc natListBitEnc) natEnc 1)).pair
    (PTM2.snd natEnc natListBitEnc)).comp ptmTwoPowByLenLoop).weaken
    (fun p => by unfold twoPowByLen; split_ifs <;> simp)
attribute [irreducible] ptmTwoPowByLen

/-! ### `ptmNatDrop`, `ptmNatTake`, `ptmNatDropTake` -/

private abbrev dropSt := List ℕ × ℕ
private abbrev dropStEnc : dropSt → List Bool := pairBitEnc natListBitEnc natEnc

noncomputable def ptmNatDrop : PTM2 dropStEnc natListBitEnc (fun p => p.1.drop p.2) := by
  let mXs := PTM2.fst natListBitEnc natEnc
  let mK := PTM2.snd natListBitEnc natEnc
  let mDone := ((mXs.comp (PTM2.listIsNil natEnc)).pair (mK.comp PTM2.isZero)).comp PTM2.boolOr
  let mStep := mDone.cond (mXs.comp (PTM2.inr dropStEnc natListBitEnc))
    (((mXs.comp (PTM2.listTail natEnc 0)).pair (mK.comp (PTM2.subConst 1))).comp (PTM2.inl dropStEnc natListBitEnc))
  exact PTM2.loop (fun p : dropSt => p.1.drop p.2) mStep
    (fun p0 q => q.1.drop q.2 = p0.1.drop p0.2 ∧
      (natListBitEnc q.1).length ≤ (natListBitEnc p0.1).length ∧
      (natEnc q.2).length ≤ (natEnc p0.2).length)
    (fun _ q => q.1.length)
    (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hxs, hk⟩ => by
      cases hq1 : q.1 with
      | nil => simp; simpa [hq1] using hinv
      | cons x xs =>
        cases hq2 : q.2 with
        | zero => simp; simpa [hq1, hq2] using hinv
        | succ k =>
          simp only [List.isEmpty_cons, Nat.succ_ne_zero, decide_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, Nat.add_sub_cancel]
          rw [hq1, natListBitEnc, listBitEnc_cons_len] at hxs
          have hk' := natEnc_length_mono (show k ≤ k + 1 by omega)
          refine ⟨⟨by simpa [hq1, hq2] using hinv,
            by simp only [natListBitEnc]; omega, by rw [hq2] at hk; omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1
      simp only [dropStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨2, 1, fun p0 q ⟨_, hxs, hk⟩ => by simp only [dropStEnc, pairBitEnc_length, pow_one]; omega⟩
attribute [irreducible] ptmNatDrop

private def natTakeAux : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, acc => acc.reverse
  | _, 0, acc => acc.reverse
  | x :: xs, k + 1, acc => natTakeAux xs k (x :: acc)

private lemma natTakeAux_eq (xs : List ℕ) (k : ℕ) (acc : List ℕ) :
    natTakeAux xs k acc = acc.reverse ++ xs.take k := by
  induction xs generalizing k acc with
  | nil => cases k <;> simp [natTakeAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [natTakeAux]
    | succ k => simp [natTakeAux, ih, List.reverse_cons, List.append_assoc]

private abbrev takeSt := (List ℕ × ℕ) × List ℕ
private abbrev takeStEnc : takeSt → List Bool := pairBitEnc dropStEnc natListBitEnc

private noncomputable def ptmNatTakeAux :
    PTM2 takeStEnc natListBitEnc (fun p => natTakeAux p.1.1 p.1.2 p.2) := by
  let mL := PTM2.fst dropStEnc natListBitEnc
  let mAcc := PTM2.snd dropStEnc natListBitEnc
  let mXs := mL.comp (PTM2.fst natListBitEnc natEnc)
  let mK := mL.comp (PTM2.snd natListBitEnc natEnc)
  let mDone := ((mXs.comp (PTM2.listIsNil natEnc)).pair (mK.comp PTM2.isZero)).comp PTM2.boolOr
  let mStep := mDone.cond
    ((mAcc.comp (PTM2.listRev natEnc 0)).comp (PTM2.inr takeStEnc natListBitEnc))
    ((((mXs.comp (PTM2.listTail natEnc 0)).pair (mK.comp (PTM2.subConst 1))).pair
      (((mXs.comp (PTM2.listHeadD natEnc 0)).pair mAcc).comp (PTM2.listCons natEnc))).comp
      (PTM2.inl takeStEnc natListBitEnc))
  exact PTM2.loop (fun p : takeSt => natTakeAux p.1.1 p.1.2 p.2) mStep
    (fun p0 q => natTakeAux q.1.1 q.1.2 q.2 = natTakeAux p0.1.1 p0.1.2 p0.2 ∧
      (natListBitEnc q.1.1).length + (natListBitEnc q.2).length ≤
        (natListBitEnc p0.1.1).length + (natListBitEnc p0.2).length ∧
      (natEnc q.1.2).length ≤ (natEnc p0.1.2).length)
    (fun _ q => q.1.1.length)
    (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hlen, hk⟩ => by
      cases hq1 : q.1.1 with
      | nil => simp; simpa [hq1, natTakeAux] using hinv
      | cons x xs =>
        cases hq2 : q.1.2 with
        | zero => simp; simpa [hq1, hq2, natTakeAux] using hinv
        | succ k =>
          simp only [List.isEmpty_cons, Nat.succ_ne_zero, decide_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, Nat.add_sub_cancel]
          rw [hq1] at hlen; simp only [natListBitEnc] at hlen; rw [listBitEnc_cons_len] at hlen
          have hk' := natEnc_length_mono (show k ≤ k + 1 by omega)
          refine ⟨⟨by simpa [hq1, hq2, natTakeAux] using hinv, ?_, by rw [hq2] at hk; omega⟩, by simp⟩
          simp only [natListBitEnc, listBitEnc_cons_len]; omega)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul natEnc p0.1.1
      simp only [takeStEnc, dropStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨6, 1, fun p0 q ⟨_, hlen, hk⟩ => by
      simp only [takeStEnc, dropStEnc, pairBitEnc_length, pow_one]; omega⟩
attribute [irreducible] ptmNatTakeAux

noncomputable def ptmNatTake : PTM2 dropStEnc natListBitEnc (fun p => p.1.take p.2) :=
  (((PTM2.id dropStEnc).pair (PTM2.listNil dropStEnc natEnc)).comp ptmNatTakeAux).weaken
    (fun p => by simp [natTakeAux_eq])
attribute [irreducible] ptmNatTake

noncomputable def ptmNatDropTake :
    PTM2 (pairBitEnc natListBitEnc nat2Enc) natListBitEnc (fun p => (p.1.drop p.2.1).take p.2.2) :=
  ((((PTM2.fst natListBitEnc nat2Enc).pair ((PTM2.snd natListBitEnc nat2Enc).comp (PTM2.fst natEnc natEnc))).comp
    ptmNatDrop).pair ((PTM2.snd natListBitEnc nat2Enc).comp (PTM2.snd natEnc natEnc))).comp ptmNatTake
attribute [irreducible] ptmNatDropTake

/-! ### Universal FFT Cap `fftCap` and `ptmRangeCapped` -/

/-- Uniform polynomial cap `16 * xs.length * ((natEnc p).length + 1)` bounding every FFT dimension. -/
def fftCap (xs : List ℕ) (p : ℕ) : ℕ :=
  16 * xs.length * ((natEnc p).length + 1)

noncomputable def ptmFftCap :
    PTM2 (pairBitEnc natListBitEnc natEnc) natEnc (fun p => fftCap p.1 p.2) :=
  ((((PTM2.const (pairBitEnc natListBitEnc natEnc) natEnc 16).pair
      ((PTM2.fst natListBitEnc natEnc).comp (PTM2.listLength natEnc 0))).comp PTM2.natMul).pair
    (((PTM2.snd natListBitEnc natEnc).comp PTM2.natBitLen).comp (PTM2.addConst 1))).comp PTM2.natMul
attribute [irreducible] ptmFftCap

lemma fftCap_le_sq (xs : List ℕ) (p : ℕ) :
    fftCap xs p ≤ 8 * ((pairBitEnc natListBitEnc natEnc (xs, p)).length + 1) ^ 2 := by
  set L := (pairBitEnc natListBitEnc natEnc (xs, p)).length + 1
  have h1 : 2 * xs.length ≤ L := by
    have := listBitEnc_length_ge_two_mul natEnc xs
    simp only [L, natListBitEnc, pairBitEnc_length]; omega
  have h2 : (natEnc p).length + 1 ≤ L := by
    simp only [L, pairBitEnc_length]; omega
  unfold fftCap
  have : 16 * xs.length * ((natEnc p).length + 1) = 8 * (2 * xs.length) * ((natEnc p).length + 1) := by ring
  rw [this]; nlinarith

/-- Every FFT loop count and bus length for `16 ≤ xs.length` and `F : FFTPrimeData xs.length` is
bounded by `fftCap xs F.p`, and `Nat.clog 2 (2 * K₀) ≤ Nat.log 2 (xs.length + 1) + 4`. -/
lemma fft_params_le_cap {xs : List ℕ} (hW : 16 ≤ xs.length) (F : FFTPrimeData xs.length) :
    let W := xs.length; let P := FFTParams W; let C := fftCap xs F.p
    P.b ≤ C ∧ P.K₀ ≤ C ∧ P.D ≤ C ∧ P.R₁ ≤ C ∧ P.R₂ ≤ C ∧ 2 * P.K₀ ≤ C ∧
    P.D * P.b ≤ C ∧ 2 * P.K₀ * P.b ≤ C ∧ F.w ≤ C ∧
    P.R₁ * F.w ≤ C ∧ P.R₂ * F.w ≤ C ∧ (2 * P.K₀ + 1) * F.w ≤ C ∧
    Nat.clog 2 (2 * P.K₀) ≤ Nat.log 2 (W + 1) + 4 := by
  dsimp only
  let W := xs.length; let P := FFTParams W; let C := fftCap xs F.p
  have hb4 : 4 ≤ P.b := FFTParams.b_ge_four hW
  have hbW : P.b ≤ W := FFTParams.b_le_M hW
  have hKb : P.K₀ * P.b ≤ 2 * W := FFTParams.K₀_mul_b_le_two_M hW
  have hDK : P.D < 4 * P.K₀ := FFTParams.D_lt_four_mul_K₀ hW
  have hR12 : P.R₁ * P.R₂ = P.D := FFTParams.R₁_mul_R₂ W
  have hR1p : 0 < P.R₁ := FFTParams.R₁_pos W
  have hR2p : 0 < P.R₂ := FFTParams.R₂_pos W
  have hK_le : 2 * P.K₀ ≤ W := by
    have : 4 * P.K₀ ≤ 2 * W := by nlinarith
    omega
  have hD_le : P.D ≤ 2 * W := by omega
  have hR1_le : P.R₁ ≤ P.D := by rw [← hR12]; exact Nat.le_mul_of_pos_right _ hR2p
  have hR2_le : P.R₂ ≤ P.D := by rw [← hR12]; exact Nat.le_mul_of_pos_left _ hR1p
  have hDb : P.D * P.b ≤ 8 * W := by
    calc P.D * P.b ≤ (4 * P.K₀) * P.b := Nat.mul_le_mul_right _ (le_of_lt hDK)
      _ = 4 * (P.K₀ * P.b) := by ring
      _ ≤ 4 * (2 * W) := Nat.mul_le_mul_left 4 hKb
      _ = 8 * W := by ring
  have h2Kb : 2 * P.K₀ * P.b ≤ 4 * W := by
    calc 2 * P.K₀ * P.b = 2 * (P.K₀ * P.b) := by ring
      _ ≤ 2 * (2 * W) := Nat.mul_le_mul_left 2 hKb
      _ = 4 * W := by ring
  have hw_le : F.w ≤ (natEnc F.p).length := by
    unfold FFTPrimeData.w
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt (lt_two_pow_natEnc_length F.p))
  have hC1 : 16 * W ≤ C := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hC2 : (natEnc F.p).length + 1 ≤ C := Nat.le_mul_of_pos_left _ (by omega)
  have hDw : P.D * F.w ≤ C := by
    calc P.D * F.w ≤ (2 * W) * ((natEnc F.p).length + 1) := Nat.mul_le_mul hD_le (by omega)
      _ ≤ 16 * W * ((natEnc F.p).length + 1) := by nlinarith
  have hcarw : (2 * P.K₀ + 1) * F.w ≤ C := by
    calc (2 * P.K₀ + 1) * F.w ≤ (2 * W) * ((natEnc F.p).length + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 16 * W * ((natEnc F.p).length + 1) := by nlinarith
  have hclog : Nat.clog 2 (2 * P.K₀) ≤ Nat.log 2 (W + 1) + 4 := by
    have hlt : 2 * P.K₀ ≤ 2 ^ (Nat.log 2 (W + 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W + 1); omega
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt
    omega
  refine ⟨le_trans hbW (by omega), by change P.K₀ ≤ C; omega, by change P.D ≤ C; omega,
    by change P.R₁ ≤ C; omega, by change P.R₂ ≤ C; omega, by change 2 * P.K₀ ≤ C; omega,
    by change P.D * P.b ≤ C; omega, by change 2 * P.K₀ * P.b ≤ C; omega,
    by change F.w ≤ C; omega,
    le_trans (Nat.mul_le_mul_right F.w hR1_le) hDw,
    le_trans (Nat.mul_le_mul_right F.w hR2_le) hDw,
    hcarw, hclog⟩

/-- `rangeFrom start len` when `len ≤ fftCap xs p`, else `[]`. -/
def rangeFromCap (start len : ℕ) (xs : List ℕ) (p : ℕ) : List ℕ :=
  if len ≤ fftCap xs p then rangeFrom start len else []

private lemma countedIter_rangeFrom_rev (start : ℕ) (xs : List ℕ) (p : ℕ) :
    ∀ k, countedIter (fun i (ctx : ℕ × (List ℕ × ℕ)) (acc : List ℕ) => (ctx.1 + i) :: acc)
        (start, (xs, p)) [] k = (rangeFrom start k).reverse
  | 0 => rfl
  | k + 1 => by
    rw [countedIter, countedIter_rangeFrom_rev start xs p k]
    simp [rangeFrom, List.range_succ]

noncomputable def ptmRangeCapped :
    PTM2 (pairBitEnc nat2Enc (pairBitEnc natListBitEnc natEnc)) natListBitEnc
      (fun p => rangeFromCap p.1.1 p.1.2 p.2.1 p.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let ctxE := pairBitEnc natEnc refE
  let stepE := pairBitEnc natEnc (pairBitEnc ctxE natListBitEnc)
  let mI := PTM2.fst natEnc (pairBitEnc ctxE natListBitEnc)
  let mCS := PTM2.snd natEnc (pairBitEnc ctxE natListBitEnc)
  let mStart := (mCS.comp (PTM2.fst ctxE natListBitEnc)).comp (PTM2.fst natEnc refE)
  let mAcc := mCS.comp (PTM2.snd ctxE natListBitEnc)
  let mStep : PTM2 stepE natListBitEnc (fun q => (q.2.1.1 + q.1) :: q.2.2) :=
    (((mStart.pair mI).comp PTM2.natAdd).pair mAcc).comp (PTM2.listCons natEnc)
  let mCap : PTM2 ctxE natEnc (fun ctx => fftCap ctx.2.1 ctx.2.2) :=
    (PTM2.snd natEnc refE).comp ptmFftCap
  let mIter := ptmCountedIter ctxE natListBitEnc
    (fun i (ctx : ℕ × (List ℕ × ℕ)) (acc : List ℕ) => (ctx.1 + i) :: acc)
    (fun ctx => fftCap ctx.2.1 ctx.2.2) mStep mCap
    ⟨9, 2, fun ctx => by
      set L := (ctxE ctx).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap ctx.2.1 ctx.2.2 ≤ 8 * ((refE ctx.2).length + 1) ^ 2 := fftCap_le_sq ctx.2.1 ctx.2.2
      have hsub : (refE ctx.2).length + 1 ≤ L := by simp only [L, ctxE, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE ctx.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
    ⟨32, 1, fun ctx s0 i0 k hk => by
      set L := (ctxE ctx).length + (natListBitEnc s0).length + 1
      have h1 : (natEnc ctx.1).length + (refE ctx.2).length + 1 ≤ L := by
        simp only [L, ctxE, refE, pairBitEnc_length]; omega
      have hfc : fftCap ctx.2.1 ctx.2.2 ≤ 8 * ((refE ctx.2).length + 1) ^ 2 := fftCap_le_sq ctx.2.1 ctx.2.2
      have hsq : 8 * ((refE ctx.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)
      have hlt : ctx.1 + (i0 + k) ≤ ctx.1 + 8 * (L * L) := by rw [← sq]; omega
      have ha1 := natEnc_length_mono hlt
      have ha2 := natEnc_length_add_le ctx.1 (8 * (L * L))
      have hm1 := natEnc_length_mul_le 8 (L * L)
      have hm2 := natEnc_length_mul_le L L
      have hl := natEnc_length_le_self L
      have h8 := natEnc_length_le_self 8
      simp only [natListBitEnc, listBitEnc_cons_len, pow_one]
      omega⟩
  let inE := pairBitEnc nat2Enc refE
  let mLen := (PTM2.fst nat2Enc refE).comp (PTM2.snd natEnc natEnc)
  let mSt := (PTM2.fst nat2Enc refE).comp (PTM2.fst natEnc natEnc)
  let mRef := PTM2.snd nat2Enc refE
  exact (((mLen.pair ((mSt.pair mRef).pair (PTM2.listNil inE natEnc))).comp mIter).comp
    (PTM2.listRev natEnc 0)).weaken (fun p => by
      dsimp only [rangeFromCap]
      split_ifs with h
      · rw [countedIter_rangeFrom_rev, List.reverse_reverse]
      · rfl)
attribute [irreducible] ptmRangeCapped

end PrimeDirichletTM2.TM2.SubexpLeastPrime


