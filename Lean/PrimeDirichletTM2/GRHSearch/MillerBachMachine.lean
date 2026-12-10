import PrimeDirichletTM2.GRHSearch.MillerBachCore

/-!
# Paper Algorithm 2 (`MillerBachMachine`): Outer Segmented Loop & `tmMillerBach`

Completes Paper Algorithm 2 on `Turing.FinTM2` using `PrimeDirichletTM2.GRHSearch.MillerBachCore`:
1. `tmOuterStep` and `tmOuterLoop` iterating segments `[L', R']` of length `S = alg2S n` up to
   `H = alg2H n` with `tmSegmentSieveLinear` and `tmSegCheckLoop`.
2. `tmMillerBach mulSpec : TM2Spec natEnc boolBitEnc millerBachAcceptsFn` (`attribute [irreducible]`).
3. Three complexity theorems:
   - `tmMillerBach_nat_cost`: exact `ℕ` bound for all `n : ℕ`;
   - `tmMillerBach_uniform_nat_cost`: uniform monotone `ℕ` bound for all `n` with `bitLen n ≤ Bmax`;
   - `tmMillerBach_real_cost`: explicit Chebyshev real bound
     `O((B^3 / Real.log B) * (mulSpecTimeMax mulSpec (B + 2) + B))` time and
     `O(mulSpecSpaceMax mulSpec (B + 2) + B)` space (`B = Model.bitLen n ≥ 2`).
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.GRHSearch

/-! ## Section 1: Outer Segment Step (`tmOuterStep`) and Loop (`tmOuterLoop`) -/

private noncomputable def osStop :
    TM2Spec nat8Enc boolBitEnc (fun x => decide (x.1.1.2 < x.1.1.1) || decide (x.1.2.1 = 0)) :=
  (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mbP8_2 mbP8_1) tmNatLt)
    (TM2Spec.const nat8Enc boolBitEnc true) (TM2Spec.comp mbP8_3 mbIsZero)).weaken
    (fun x => by cases decide (x.1.1.2 < x.1.1.1) <;> rfl)
    (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mbP8_2 mbP8_1) tmNatLt)
      (TM2Spec.const nat8Enc boolBitEnc true) (TM2Spec.comp mbP8_3 mbIsZero)).timeOf
    (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mbP8_2 mbP8_1) tmNatLt)
      (TM2Spec.const nat8Enc boolBitEnc true) (TM2Spec.comp mbP8_3 mbIsZero)).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def osR' : TM2Spec nat8Enc natEnc (fun x => min x.1.1.2 (x.1.1.1 + x.1.2.1 - 1)) :=
  let mLS := TM2Spec.comp (TM2Spec.pair mbP8_1 mbP8_3) tmNatAdd
  let mLSm1 := TM2Spec.comp (TM2Spec.pair mLS (TM2Spec.const nat8Enc natEnc 1)) tmNatSub
  TM2Spec.comp (TM2Spec.pair mbP8_2 mLSm1) mbMin

private noncomputable def osSegMask :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mbP8_1 osR') (TM2Spec.pair mbP8_3 mbP8_4)) tmSegmentSieveLinear

private noncomputable def osSegLen :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair osR' mbP8_1) tmNatSub) (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd

private noncomputable def osI0 :=
  TM2Spec.comp (TM2Spec.pair osSegMask (TM2Spec.pair (TM2Spec.const nat8Enc natEnc 0) osSegLen)) tmNextUnmarkedAux

private noncomputable def osSegCheckIn :=
  TM2Spec.pair (TM2Spec.pair (TM2Spec.pair osI0 osSegLen) (TM2Spec.pair mbP8_1 osSegMask)) (TM2Spec.snd nat4Enc nat4Enc)

private noncomputable def osTrue : TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) (fun _ => .inr true) :=
  TM2Spec.comp (TM2Spec.const nat8Enc boolBitEnc true) (tmInr nat8Enc boolBitEnc)

private noncomputable def osFalse : TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) (fun _ => .inr false) :=
  TM2Spec.comp (TM2Spec.const nat8Enc boolBitEnc false) (tmInr nat8Enc boolBitEnc)

private noncomputable def osNext :
    TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) (fun x => .inl (((x.1.1.1 + x.1.2.1, x.1.1.2), x.1.2), x.2)) :=
  let mLNext := TM2Spec.comp (TM2Spec.pair mbP8_1 mbP8_3) tmNatAdd
  let mLeft2 := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) (TM2Spec.snd nat2Enc nat2Enc)
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mLNext mbP8_2) mLeft2) (TM2Spec.snd nat4Enc nat4Enc))
    (tmInl nat8Enc boolBitEnc)

private noncomputable def tmOuterStep
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) outerStepFn :=
  let mCheck := TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)
  let mRaw := TM2Spec.cond osStop osTrue (TM2Spec.cond mCheck osNext osFalse)
  mRaw.weaken (fun x => by unfold outerStepFn; rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private def outerFastCond (x : Nat8) : Prop :=
  3 < x.2.1.1 ∧ 2 ≤ x.1.1.1 ∧ x.1.1.1 ≤ alg2H x.2.1.1 + alg2S x.2.1.1 ∧
  x.1.1.2 = alg2H x.2.1.1 ∧ x.1.2.1 = alg2S x.2.1.1 ∧
  x.1.2.2 = baseSieveMaskLinear x.1.2.1 ∧
  x.2.1.2 = barrettRecip x.2.1.1 ∧ x.2.2.1 = twoAdicExponent x.2.1.1 ∧ x.2.2.2 = oddPartPred x.2.1.1

private lemma outerFastCond_enc_len {x : Nat8} (hf : outerFastCond x) :
    let B := Model.bitLen x.2.1.1
    (natEnc x.1.1.1).length ≤ 3 * B ∧ (natEnc x.1.1.2).length ≤ 3 * B ∧
    (natEnc x.1.2.1).length ≤ 3 * B ∧ (natEnc x.1.2.2).length ≤ 3 * B ∧
    (natEnc x.2.1.1).length ≤ 3 * B ∧ (natEnc x.2.1.2).length ≤ 3 * B ∧
    (natEnc x.2.2.1).length ≤ 3 * B ∧ (natEnc x.2.2.2).length ≤ 3 * B ∧
    (nat8Enc x).length ≤ 165 * B := by
  intro B
  rcases hf with ⟨hn, hL2, hLle, hH, hS, hbm, hμ, hν, hu⟩
  rcases mb_precomp_lens hn with ⟨hB3, hLB, hμL, hνL, huL⟩
  have hSb := alg2S_bounds x.2.1.1
  have hHle : alg2H x.2.1.1 ≤ x.2.1.1 - 1 := Nat.min_le_left _ _
  have hHL : (natEnc (alg2H x.2.1.1)).length ≤ B := le_trans (natEnc_length_mono (by omega : alg2H x.2.1.1 ≤ x.2.1.1)) (by omega)
  have hSL : (natEnc (alg2S x.2.1.1)).length ≤ 2 * B := le_trans (natEnc_length_le_self _) hSb.2
  have hL1L : (natEnc x.1.1.1).length ≤ 2 * B + 1 :=
    le_trans (natEnc_length_mono hLle) (le_trans (natEnc_length_add_le _ _) (by omega))
  have hbmL : (natEnc (baseSieveMaskLinear (alg2S x.2.1.1))).length ≤ 2 * B + 1 :=
    le_trans (baseSieveMaskLinear_correct hSb.1).1 (by omega)
  have h8l : (nat8Enc x).length ≤ 165 * B := by
    rw [mb_nat8_len, mb_nat4_len, mb_nat4_len, hbm, hH, hS, hμ, hν, hu]; omega
  exact ⟨by omega, by rw [hH]; omega, by rw [hS]; omega, by rw [hbm, hS]; omega,
    by omega, by rw [hμ]; omega, by rw [hν]; omega, by rw [hu]; omega, h8l⟩

private lemma osStop_cost {x : Nat8} (hf : outerFastCond x) :
    let B := Model.bitLen x.2.1.1
    osStop.timeOf x ≤ 3 * 10 ^ 5 * B ∧ osStop.spaceOf x ≤ 5 * 10 ^ 4 * B := by
  intro B
  have hB3 : 3 ≤ B := (mb_precomp_lens hf.1).1
  rcases outerFastCond_enc_len hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hxL⟩
  rcases mbP8_cost x h1 h2 h3 h4 h5 h6 h7 h8 (by omega) with ⟨p1, p2, p3, _, _, _, _, _⟩
  have hLt := mb_comp_ts (TM2Spec.pair mbP8_2 mbP8_1) tmNatLt x (mb_pair_ts mbP8_2 mbP8_1 x p2 p1)
    ⟨tmNatLt_timeOf_le _, tmNatLt_spaceOf_le _⟩
  have hZ := mb_comp_ts mbP8_3 mbIsZero x p3 (mbIsZero_cost x.1.2.1)
  simp only [mb_nat2_len, boolBitEnc, List.length_singleton] at hLt hZ
  have hB2 : (if decide (x.1.1.2 < x.1.1.1) then (TM2Spec.const nat8Enc boolBitEnc true).timeOf x else (TM2Spec.comp mbP8_3 mbIsZero).timeOf x) ≤ 20000 * B ∧
      (if decide (x.1.1.2 < x.1.1.1) then (TM2Spec.const nat8Enc boolBitEnc true).spaceOf x else (TM2Spec.comp mbP8_3 mbIsZero).spaceOf x) ≤ 4000 * B := by
    constructor <;> split_ifs
    · simp only [tm2Spec_const_timeOf]; dsimp only [B]; omega
    · exact le_trans hZ.1 (by dsimp only [B]; omega)
    · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; dsimp only [B]; omega
    · exact le_trans hZ.2 (by dsimp only [B]; omega)
  have hc := mb_cond_ts _ _ _ x hLt hB2
  simp only [boolBitEnc, List.length_singleton] at hc
  dsimp only [osStop, TM2Spec.weaken, B] at *
  exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩

private lemma tmOuterStep_done_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {x : Nat8} (hf : outerFastCond x) (hgt : x.1.1.2 < x.1.1.1) :
    let B := Model.bitLen x.2.1.1
    (tmOuterStep mulSpec).timeOf x ≤ 10 ^ 6 * B ∧
    (tmOuterStep mulSpec).spaceOf x ≤ 2 * 10 ^ 5 * B := by
  intro B
  have hB3 : 3 ≤ B := (mb_precomp_lens hf.1).1
  have hxL : (nat8Enc x).length ≤ 165 * B := (outerFastCond_enc_len hf).2.2.2.2.2.2.2.2
  have hTrue := mb_comp_ts (TM2Spec.const nat8Enc boolBitEnc true) (tmInr nat8Enc boolBitEnc) x
    ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, sumBitEnc, boolBitEnc, List.length_cons, List.length_nil] at hTrue
  have hCond := mb_cond_ts osStop osTrue (TM2Spec.cond (TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)) osNext osFalse) x
    (osStop_cost hf) (tB := 5000 * B) (sB := 2000 * B)
    ⟨by simp only [hgt, decide_true, Bool.true_or, ↓reduceIte]; exact le_trans hTrue.1 (by dsimp only [B]; omega),
     by simp only [hgt, decide_true, Bool.true_or, ↓reduceIte]; exact le_trans hTrue.2 (by dsimp only [B]; omega)⟩
  dsimp only [tmOuterStep, TM2Spec.weaken]
  simp only [hgt, decide_true, Bool.true_or, ↓reduceIte, sumBitEnc, boolBitEnc, List.length_cons, List.length_nil] at hCond
  dsimp only [B] at *
  exact ⟨le_trans hCond.1 (by omega), le_trans hCond.2 (by omega)⟩

private lemma segUnmarkedRem_eq_primeCard {H L' R' S : ℕ} (hS : S = max 2 (Nat.sqrt H))
    (hL2 : 2 ≤ L') (hLR : L' ≤ R') (hRH : R' ≤ H) :
    let sm := segSieveLinear L' R' S (baseSieveMaskLinear S)
    let sl := R' - L' + 1
    ((Finset.Ico (nextUnmarkedAux sm 0 sl) sl).filter (fun j => sm.testBit j = false)).card =
      ((Finset.Icc L' R').filter Nat.Prime).card := by
  intro sm sl
  have hcor := (segSieveLinear_correct hS hL2 hLR hRH).2
  apply Finset.card_bij (fun j _ => L' + j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, (hcor j (by omega)).mp hj.2⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨q - L', ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hbit : sm.testBit (q - L') = false :=
      (hcor (q - L') (by omega)).mpr (by have hqp := hq.2; rwa [Nat.add_sub_of_le hq.1.1])
    have hge : nextUnmarkedAux sm 0 sl ≤ q - L' := by
      by_contra hlt
      have hmt := nextUnmarkedAux_marked_lt sm 0 sl (q - L') (Nat.zero_le _) (by omega)
      rw [hbit] at hmt; cases hmt
    exact ⟨⟨hge, by omega⟩, hbit⟩

private lemma tmOuterStep_active_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {x : Nat8} (hf : outerFastCond x) (hle : x.1.1.1 ≤ x.1.1.2) :
    let B := Model.bitLen x.2.1.1
    let R' := min x.1.1.2 (x.1.1.1 + x.1.2.1 - 1)
    let pSeg := ((Finset.Icc x.1.1.1 R').filter Nat.Prime).card
    (tmOuterStep mulSpec).timeOf x ≤
      pSeg * (3 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 16 * B ^ 2) +
        4 * 10 ^ 21 * ((primeCount x.1.2.1 + 1) * (x.1.2.1 + 1) + B) ∧
    (tmOuterStep mulSpec).spaceOf x ≤
      300 * mulSpecSpaceMax mulSpec (B + 2) + 3 * 10 ^ 9 * B := by
  intro B R' pSeg
  have hf0 := hf
  rcases hf with ⟨hn, hL2, hLle, hH, hS, hbm, hμ, hν, hu⟩
  rcases mb_precomp_lens hn with ⟨hB3, hLB, hμL, hνL, huL⟩
  have hSb := alg2S_bounds x.2.1.1
  have hS2 : 2 ≤ x.1.2.1 := hS ▸ hSb.1
  have hSB : x.1.2.1 ≤ 2 * B := hS ▸ hSb.2
  have hLR : x.1.1.1 ≤ R' := le_min hle (by omega)
  have hRH : R' ≤ x.1.1.2 := Nat.min_le_left _ _
  have hSegLeS : R' - x.1.1.1 + 1 ≤ x.1.2.1 := by dsimp only [R']; omega
  have hHle_n : x.1.1.2 ≤ x.2.1.1 - 1 := hH ▸ Nat.min_le_left _ _
  have hHsq : x.1.1.2 ≤ (x.1.2.1 + 1) ^ 2 := by
    rw [hH, hS, sq]; unfold alg2S
    exact le_trans (le_of_lt (Nat.lt_succ_sqrt _)) (Nat.mul_le_mul (by omega) (by omega))
  set sm := segSieveLinear x.1.1.1 R' x.1.2.1 x.1.2.2
  set sl := R' - x.1.1.1 + 1
  set i0 := nextUnmarkedAux sm 0 sl
  have hseg_cor := segSieveLinear_correct (H := x.1.1.2) (L' := x.1.1.1) (R' := R') (S := x.1.2.1)
    (by rw [hH, hS]; rfl) hL2 hLR hRH
  rw [← hbm] at hseg_cor
  have hbm_cor := baseSieveMaskLinear_correct hS2
  have hcnt : segUnmarkedCnt x.1.2.2 x.1.2.1 = primeCount x.1.2.1 := by
    rw [hbm]; unfold segUnmarkedCnt primeCount; congr 1; apply Finset.filter_congr
    intro q hq; simp only [Finset.mem_Icc] at hq; rw [hbm_cor.2 q hq.2]; simp [hq.1]
  have hSS_raw := tmSegmentSieveLinear_cost hS2 (le_trans hle hHsq) (le_trans hRH hHsq)
    (by omega) (by rw [hbm]; exact hbm_cor.1) (le_trans hseg_cor.1 (by omega))
  rw [hcnt] at hSS_raw
  rcases outerFastCond_enc_len hf0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hxL⟩
  rcases mbP8_cost x h1 h2 h3 h4 h5 h6 h7 h8 (by omega) with ⟨p1, p2, p3, p4, _, _, _, _⟩
  have hR'L : (natEnc R').length ≤ 3 * B := le_trans (natEnc_length_mono hRH) h2
  have hslL : (natEnc sl).length ≤ 3 * B := le_trans (natEnc_length_le_self _) (by dsimp only [B]; omega)
  have hsmL : (natEnc sm).length ≤ 3 * B := le_trans hseg_cor.1 (by dsimp only [B]; omega)
  have hi0L : (natEnc i0).length ≤ 3 * B := le_trans (natEnc_length_le_self _) (le_trans (nextUnmarkedAux_le _ _ _) (by dsimp only [B]; omega))
  have hR'_ts : osR'.timeOf x ≤ 10 ^ 6 * B ∧ osR'.spaceOf x ≤ 10 ^ 5 * B := by
    have hadd := mb_comp_ts (TM2Spec.pair mbP8_1 mbP8_3) tmNatAdd x (mb_pair_ts mbP8_1 mbP8_3 x p1 p3)
      ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    have haddL : (natEnc (x.1.1.1 + x.1.2.1)).length ≤ 4 * B := le_trans (natEnc_length_add_le _ _) (by dsimp only [B]; omega)
    have hsub := mb_comp_ts _ tmNatSub x (mb_pair_ts _ (TM2Spec.const nat8Enc natEnc 1) x hadd ⟨le_rfl, le_rfl⟩)
      ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    have hsubL : (natEnc (x.1.1.1 + x.1.2.1 - 1)).length ≤ 4 * B := le_trans (natEnc_length_sub_le _ _) haddL
    have hmn := mb_comp_ts _ mbMin x (mb_pair_ts mbP8_2 _ x p2 hsub) (mbMin_cost _)
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, mb_nat2_len, natEnc_length_one] at hadd hsub hmn
    exact ⟨le_trans hmn.1 (by dsimp only [R', B] at hR'L ⊢; omega), le_trans hmn.2 (by dsimp only [R', B] at hR'L ⊢; omega)⟩
  set P := (primeCount x.1.2.1 + 1) * (x.1.2.1 + 1) + B
  have hBP : B ≤ P := Nat.le_add_left _ _
  have hSM_ts : osSegMask.timeOf x ≤ 7 * 10 ^ 18 * P ∧ osSegMask.spaceOf x ≤ 10 ^ 9 * B := by
    have hp := mb_pair_ts (TM2Spec.pair mbP8_1 osR') (TM2Spec.pair mbP8_3 mbP8_4) x
      (mb_pair_ts mbP8_1 osR' x p1 hR'_ts) (mb_pair_ts mbP8_3 mbP8_4 x p3 p4)
    have hc := mb_comp_ts _ tmSegmentSieveLinear x hp hSS_raw
    simp only [pairBitEnc_length] at hp hc
    have hPmul : 3 * 10 ^ 18 * (primeCount x.1.2.1 + 1) * (x.1.2.1 + 1) ≤ 3 * 10 ^ 18 * P := by
      dsimp only [P]; rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    exact ⟨le_trans hc.1 (by dsimp only [R', sm, B] at hR'L hsmL h1 h2 h3 h4 h5 h6 h7 h8 hB3 hBP hPmul ⊢; linarith only [hR'L, hsmL, h1, h2, h3, h4, h5, h6, h7, h8, hB3, hBP, hPmul]),
           le_trans hc.2 (by dsimp only [R', sm, B] at hR'L hsmL h1 h2 h3 h4 h5 h6 h7 h8 hB3 hSB ⊢; linarith only [hR'L, hsmL, h1, h2, h3, h4, h5, h6, h7, h8, hB3, hSB])⟩
  have hSL_ts : osSegLen.timeOf x ≤ 2 * 10 ^ 7 * B ∧ osSegLen.spaceOf x ≤ 10 ^ 6 * B := by
    have hsub := mb_comp_ts (TM2Spec.pair osR' mbP8_1) tmNatSub x (mb_pair_ts osR' mbP8_1 x hR'_ts p1)
      ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    have hsubL : (natEnc (R' - x.1.1.1)).length ≤ 3 * B := le_trans (natEnc_length_sub_le _ _) hR'L
    have hadd := mb_comp_ts _ tmNatAdd x (mb_pair_ts _ (TM2Spec.const nat8Enc natEnc 1) x hsub ⟨le_rfl, le_rfl⟩)
      ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, mb_nat2_len, natEnc_length_one] at hsub hadd
    exact ⟨le_trans hadd.1 (by dsimp only [R', sl, B] at hsubL hslL hR'L h1 hxL hB3 ⊢; linarith only [hsubL, hslL, hR'L, h1, hxL, hB3]),
           le_trans hadd.2 (by dsimp only [R', sl, B] at hsubL hslL hR'L h1 hxL hB3 ⊢; linarith only [hsubL, hslL, hR'L, h1, hxL, hB3])⟩
  have hI0_ts : osI0.timeOf x ≤ 31 * 10 ^ 18 * P ∧ osI0.spaceOf x ≤ 12 * 10 ^ 8 * B := by
    have hnu0 := tmNextUnmarkedAux_cost (sm, (0, sl))
    have hnu : tmNextUnmarkedAux.timeOf (sm, (0, sl)) ≤ 6 * 10 ^ 4 * B ∧ tmNextUnmarkedAux.spaceOf (sm, (0, sl)) ≤ 4000 * B :=
      ⟨le_trans hnu0.1 (by dsimp only [B]; omega), le_trans hnu0.2 (by dsimp only [B]; simp only [natEnc_length_zero]; omega)⟩
    have hp := mb_pair_ts osSegMask (TM2Spec.pair (TM2Spec.const nat8Enc natEnc 0) osSegLen) x hSM_ts
      (mb_pair_ts _ osSegLen x ⟨le_rfl, le_rfl⟩ hSL_ts)
    have hc := mb_comp_ts _ tmNextUnmarkedAux x hp hnu
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pairBitEnc_length, natEnc_length_zero] at hp hc
    exact ⟨le_trans hc.1 (by dsimp only [R', sm, sl, i0, B] at hsmL hslL hi0L h1 h2 h3 h4 h5 h6 h7 h8 hB3 hBP ⊢; linarith only [hsmL, hslL, hi0L, h1, h2, h3, h4, h5, h6, h7, h8, hB3, hBP]),
           le_trans hc.2 (by dsimp only [R', sm, sl, i0, B] at hsmL hslL hi0L h1 h2 h3 h4 h5 h6 h7 h8 hB3 ⊢; linarith only [hsmL, hslL, hi0L, h1, h2, h3, h4, h5, h6, h7, h8, hB3])⟩
  set scIn : Nat8 := (((i0, sl), (x.1.1.1, sm)), x.2)
  have hsc_f : segCheckFastCond scIn := by
    refine ⟨⟨hn, by dsimp only [scIn, sl]; omega, hμ, hν, hu, by dsimp only [scIn, sl, B] at hSegLeS hSB ⊢; omega, hseg_cor.1,
      by simpa [scIn, i0] using nextUnmarkedAux_le sm 0 sl⟩, fun hlt =>
      nextUnmarkedAux_unmarked_of_lt sm 0 sl (by dsimp only [scIn, i0] at hlt; omega)⟩
  have hscInL : (nat8Enc scIn).length ≤ 110 * B := (segCheckValid_enc_len hsc_f.1).2.2.2.2.2.2.2.2
  have hrem_eq : segUnmarkedRem scIn = pSeg := by
    dsimp only [segUnmarkedRem, scIn, pSeg, i0, sl, sm]
    rw [hbm]
    exact segUnmarkedRem_eq_primeCard (by rw [hH, hS]; rfl) hL2 hLR hRH
  have hSC := tmSegCheckLoop_fast_cost mulSpec hsc_f
  dsimp only at hSC; rw [hrem_eq] at hSC
  have hIn_ts : osSegCheckIn.timeOf x ≤ 330 * 10 ^ 18 * P ∧ osSegCheckIn.spaceOf x ≤ 26 * 10 ^ 8 * B := by
    have ha := mb_pair_ts osI0 osSegLen x hI0_ts hSL_ts
    have hb := mb_pair_ts mbP8_1 osSegMask x p1 hSM_ts
    have hab := mb_pair_ts _ _ x ha hb
    have hall := mb_pair_ts _ (TM2Spec.snd nat4Enc nat4Enc) x hab ⟨le_rfl, le_rfl⟩
    simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, pairBitEnc_length] at ha hb hab hall
    exact ⟨le_trans hall.1 (by dsimp only [R', sm, sl, i0, B] at hsmL hslL hi0L h1 h2 h3 h4 h5 h6 h7 h8 hB3 hBP ⊢; linarith only [hsmL, hslL, hi0L, h1, h2, h3, h4, h5, h6, h7, h8, hB3, hBP]),
           le_trans hall.2 (by dsimp only [R', sm, sl, i0, B] at hsmL hslL hi0L h1 h2 h3 h4 h5 h6 h7 h8 hB3 ⊢; linarith only [hsmL, hslL, hi0L, h1, h2, h3, h4, h5, h6, h7, h8, hB3])⟩
  have hCheck := mb_comp_ts osSegCheckIn (tmSegCheckLoop mulSpec) x hIn_ts hSC
  simp only [boolBitEnc, List.length_singleton] at hCheck
  have hCheck' : (TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)).timeOf x ≤
      pSeg * (6 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 6 * 10 ^ 15 * B ^ 2) + 700 * 10 ^ 18 * P ∧
      (TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)).spaceOf x ≤
      200 * mulSpecSpaceMax mulSpec (B + 2) + 27 * 10 ^ 8 * B := by
    have h1' : 2 * (pSeg * (3 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 15 * B ^ 2)) =
        pSeg * (6 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 6 * 10 ^ 15 * B ^ 2) := by ring
    have hc1 := hCheck.1; have hc2 := hCheck.2
    dsimp only [scIn, R', sm, sl, i0, B] at hscInL hc1 hc2 h1' hB3 hBP hxL ⊢
    exact ⟨by linarith only [hc1, h1', hxL, hscInL, hB3, hBP], by linarith only [hc2, hxL, hscInL, hB3]⟩
  have hLnextL : (natEnc (x.1.1.1 + x.1.2.1)).length ≤ 4 * B := le_trans (natEnc_length_add_le _ _) (by dsimp only [B]; omega)
  have hLnext := mb_comp_ts (TM2Spec.pair mbP8_1 mbP8_3) tmNatAdd x (mb_pair_ts mbP8_1 mbP8_3 x p1 p3)
    ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
  simp only [mb_nat2_len] at hLnext
  have hLeft2 := mb_comp_ts (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) (TM2Spec.snd nat2Enc nat2Enc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, mb_nat8_len, mb_nat4_len, mb_nat2_len] at hLeft2
  have hNext := mb_comp_ts _ (tmInl nat8Enc boolBitEnc) x
    (mb_pair_ts _ (TM2Spec.snd nat4Enc nat4Enc) x
      (mb_pair_ts _ _ x (mb_pair_ts _ mbP8_2 x hLnext p2) hLeft2) ⟨le_rfl, le_rfl⟩)
    ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, sumBitEnc, List.length_cons, mb_nat8_len, mb_nat4_len, mb_nat2_len] at hNext
  have hFalse := mb_comp_ts (TM2Spec.const nat8Enc boolBitEnc false) (tmInr nat8Enc boolBitEnc) x
    ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, sumBitEnc, boolBitEnc, List.length_cons, List.length_nil] at hFalse
  have hInnerB : (if segCheckAux i0 sl x.1.1.1 sm x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then osNext.timeOf x else osFalse.timeOf x) ≤ 5 * 10 ^ 6 * B ∧
      (if segCheckAux i0 sl x.1.1.1 sm x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then osNext.spaceOf x else osFalse.spaceOf x) ≤ 10 ^ 6 * B := by
    constructor <;> split_ifs
    · exact le_trans hNext.1 (by dsimp only [B]; omega)
    · exact le_trans hFalse.1 (by dsimp only [B]; omega)
    · exact le_trans hNext.2 (by dsimp only [B]; omega)
    · exact le_trans hFalse.2 (by dsimp only [B]; omega)
  have hInner := mb_cond_ts (TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)) osNext osFalse x hCheck' hInnerB
  have hOutL : (sumBitEnc nat8Enc boolBitEnc (if segCheckAux i0 sl x.1.1.1 sm x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then
      .inl (((x.1.1.1 + x.1.2.1, x.1.1.2), x.1.2), x.2) else .inr false)).length ≤ 180 * B := by
    split_ifs <;> simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil, mb_nat8_len, mb_nat4_len] <;> (dsimp only [B]; omega)
  have hNotStop : (decide (x.1.1.2 < x.1.1.1) || decide (x.1.2.1 = 0)) = false := by
    simp [show ¬ (x.1.1.2 < x.1.1.1) by omega, show x.1.2.1 ≠ 0 by omega]
  have hInnerT : (TM2Spec.cond (TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)) osNext osFalse).timeOf x ≤
      pSeg * (12 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 12 * 10 ^ 15 * B ^ 2) + 1500 * 10 ^ 18 * P := by
    have h2' : 2 * (pSeg * (6 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 6 * 10 ^ 15 * B ^ 2)) =
        pSeg * (12 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 12 * 10 ^ 15 * B ^ 2) := by ring
    have hi1 := hInner.1; dsimp only [R', sm, sl, i0, B] at hi1 hOutL hxL hB3 hBP h2' ⊢
    linarith only [hi1, h2', hOutL, hxL, hB3, hBP]
  have hOuter := mb_cond_ts osStop osTrue (TM2Spec.cond (TM2Spec.comp osSegCheckIn (tmSegCheckLoop mulSpec)) osNext osFalse) x
    (osStop_cost hf0)
    (tB := pSeg * (12 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 12 * 10 ^ 15 * B ^ 2) + 1500 * 10 ^ 18 * P)
    (sB := 200 * mulSpecSpaceMax mulSpec (B + 2) + 28 * 10 ^ 8 * B)
    ⟨by simp only [hNotStop, Bool.false_eq_true, ↓reduceIte]; exact hInnerT,
     by simp only [hNotStop, Bool.false_eq_true, ↓reduceIte]
        have hi2 := hInner.2; dsimp only [R', sm, sl, i0, B] at hi2 hOutL hxL hB3 ⊢; omega⟩
  dsimp only [tmOuterStep, TM2Spec.weaken]
  simp only [hNotStop, Bool.false_eq_true, ↓reduceIte] at hOuter
  have h3' : 2 * (pSeg * (12 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 12 * 10 ^ 15 * B ^ 2)) ≤
      pSeg * (3 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 16 * B ^ 2) := by
    have ha' : 2 * (pSeg * (12 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 12 * 10 ^ 15 * B ^ 2)) =
        pSeg * (24 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 24 * 10 ^ 15 * B ^ 2) := by ring
    rw [ha']
    exact Nat.mul_le_mul_left pSeg (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  have ho1 := hOuter.1; have ho2 := hOuter.2
  dsimp only [R', sm, sl, i0, B] at ho1 ho2 hOutL hxL hB3 hBP h3' ⊢
  exact ⟨by linarith only [ho1, h3', hOutL, hxL, hB3, hBP],
         by have hnn := Nat.zero_le (mulSpecSpaceMax mulSpec (B + 2)); linarith only [ho2, hOutL, hxL, hB3, hnn]⟩

attribute [irreducible] tmOuterStep

private lemma outer_prime_split {L' H S : ℕ} (hS : 1 ≤ S) (_hle : L' ≤ H) :
    let R' := min H (L' + S - 1)
    ((Finset.Icc L' R').filter Nat.Prime).card + ((Finset.Icc (L' + S) H).filter Nat.Prime).card =
      ((Finset.Icc L' H).filter Nat.Prime).card := by
  intro R'
  have hdisj : Disjoint ((Finset.Icc L' R').filter Nat.Prime) ((Finset.Icc (L' + S) H).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, R'] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, R']
  constructor
  · rintro (⟨⟨_, _⟩, hP⟩ | ⟨⟨_, _⟩, hP⟩) <;> exact ⟨⟨by omega, by omega⟩, hP⟩
  · rintro ⟨⟨_, _⟩, hP⟩
    by_cases hq : q ≤ min H (L' + S - 1)
    · exact Or.inl ⟨⟨by omega, hq⟩, hP⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hP⟩

private lemma outer_seg_count_dec {L' H S : ℕ} (hS : 1 ≤ S) (hle : L' ≤ H) :
    (H + 1 - (L' + S) + S - 1) / S + 1 ≤ (H + 1 - L' + S - 1) / S := by
  by_cases hc : L' + S ≤ H + 1
  · have heq : H + 1 - L' + S - 1 = (H + 1 - (L' + S) + S - 1) + S := by omega
    rw [heq, Nat.add_div_right _ (by omega : 0 < S)]
  · have hz : (H + 1 - (L' + S) + S - 1) / S = 0 := by
      have : H + 1 - (L' + S) = 0 := by omega
      rw [this, zero_add]; exact Nat.div_eq_of_lt (by omega)
    rw [hz, zero_add]; exact Nat.div_pos (by omega) (by omega)

private noncomputable def tmOuterLoop
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat8Enc boolBitEnc (fun x => outerLoopFn x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let stepT : Nat8 → ℕ := fun z =>
    2 * (tmOuterStep mulSpec).timeOf z + 4 * (nat8Enc z).length +
      4 * Sum.elim (fun z' => (nat8Enc z').length) (fun b => (boolBitEnc b).length) (outerStepFn z) + 12
  let stepS : Nat8 → ℕ := fun z =>
    max ((tmOuterStep mulSpec).spaceOf z)
      (max (nat8Enc z).length (Sum.elim (fun z' => (nat8Enc z').length) (fun b => (boolBitEnc b).length) (outerStepFn z)))
  let Tfn : Nat8 → ℕ := fun a =>
    if outerFastCond a then
      let B := Model.bitLen a.2.1.1
      ((Finset.Icc a.1.1.1 a.1.1.2).filter Nat.Prime).card *
          (7 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 7 * 10 ^ 16 * B ^ 2) +
        ((a.1.1.2 + 1 - a.1.1.1 + a.1.2.1 - 1) / a.1.2.1 + 1) *
          (9 * 10 ^ 21 * ((primeCount a.1.2.1 + 1) * (a.1.2.1 + 1) + B))
    else
      (a.1.1.2 + 1 - a.1.1.1 + 1) *
        ((Finset.Icc a.1.1.1 (max a.1.1.1 (a.1.1.2 + a.1.2.1))).sup fun L => stepT (((L, a.1.1.2), a.1.2), a.2))
  let Sfn : Nat8 → ℕ := fun a =>
    if outerFastCond a then
      let B := Model.bitLen a.2.1.1
      400 * mulSpecSpaceMax mulSpec (B + 2) + 4 * 10 ^ 9 * B
    else
      (Finset.Icc a.1.1.1 (max a.1.1.1 (a.1.1.2 + a.1.2.1))).sup fun L => stepS (((L, a.1.1.2), a.1.2), a.2)
  tmLoopBounded (fun x => outerLoopFn x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    (tmOuterStep mulSpec) Tfn Sfn (fun a => by
      by_cases hf : outerFastCond a
      · simp only [Tfn, Sfn, hf, ↓reduceIte]
        set B := Model.bitLen a.2.1.1
        set perP := 7 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 7 * 10 ^ 16 * B ^ 2
        set perSeg := 9 * 10 ^ 21 * ((primeCount a.1.2.1 + 1) * (a.1.2.1 + 1) + B)
        set spB := 400 * mulSpecSpaceMax mulSpec (B + 2) + 4 * 10 ^ 9 * B
        have hB3 : 3 ≤ B := (mb_precomp_lens hf.1).1
        have hS2 : 2 ≤ a.1.2.1 := hf.2.2.2.2.1 ▸ (alg2S_bounds a.2.1.1).1
        have hmain : ∀ (tStep sStep : Nat8 → ℕ),
            (∀ z, tStep z = stepT z) → (∀ z, sStep z = stepS z) →
            ∀ d (y : Nat8), y.1.1.2 + 1 - y.1.1.1 = d →
            y.1.1.2 = a.1.1.2 → y.1.2 = a.1.2 → y.2 = a.2 → outerFastCond y →
            ∃ t s, t ≤ ((Finset.Icc y.1.1.1 y.1.1.2).filter Nat.Prime).card * perP +
                ((y.1.1.2 + 1 - y.1.1.1 + y.1.2.1 - 1) / y.1.2.1 + 1) * perSeg ∧
              s ≤ spB ∧
              LoopTrace outerStepFn tStep sStep
                y (outerLoopFn y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2) t s := by
          intro tStep sStep htEq hsEq d
          induction d using Nat.strong_induction_on with
          | h d ih =>
            intro y hd hyH hy12 hy2 hyf
            have hyB : Model.bitLen y.2.1.1 = B := by rw [hy2]
            have hyS : y.1.2.1 = a.1.2.1 := congrArg Prod.fst hy12
            have hyL : (nat8Enc y).length ≤ 165 * B := hyB ▸ (outerFastCond_enc_len hyf).2.2.2.2.2.2.2.2
            by_cases hgt : y.1.1.2 < y.1.1.1
            · have hs : outerStepFn y = .inr true := by unfold outerStepFn; simp [hgt]
              have hfin : outerLoopFn y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 = true := by
                rw [outerLoopFn]; simp [hgt]
              have hdc := tmOuterStep_done_cost mulSpec hyf hgt
              dsimp only at hdc; rw [hyB] at hdc
              refine ⟨_, _, ?_, ?_, by rw [hfin]; exact LoopTrace.done hs⟩
              · rw [htEq y]; dsimp only [stepT]; rw [hs]; simp only [Sum.elim_inr, boolBitEnc, List.length_singleton]
                have h1 : perSeg ≤ ((y.1.1.2 + 1 - y.1.1.1 + y.1.2.1 - 1) / y.1.2.1 + 1) * perSeg :=
                  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                have hBseg : 2 * (10 ^ 6 * B) + 4 * (165 * B) + 4 * 1 + 12 ≤ perSeg := by dsimp only [perSeg]; omega
                omega
              · rw [hsEq y]; dsimp only [stepS]; rw [hs]; simp only [Sum.elim_inr, boolBitEnc, List.length_singleton, spB]; omega
            · have hle : y.1.1.1 ≤ y.1.1.2 := by omega
              have hS1 : 1 ≤ y.1.2.1 := by omega
              have hac := tmOuterStep_active_cost mulSpec hyf hle
              dsimp only at hac; rw [hyB, hyS] at hac
              set R' := min y.1.1.2 (y.1.1.1 + y.1.2.1 - 1)
              set pSeg := ((Finset.Icc y.1.1.1 R').filter Nat.Prime).card
              have hNotStop : (decide (y.1.1.2 < y.1.1.1) || decide (y.1.2.1 = 0)) = false := by
                simp [hgt, show y.1.2.1 ≠ 0 by omega]
              have hPsplit := outer_prime_split hS1 hle
              have hSegDec := outer_seg_count_dec hS1 hle
              cases hstep : outerStepFn y with
              | inr b =>
                have hfin : outerLoopFn y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 = b := by
                  unfold outerStepFn at hstep; simp only [hNotStop, Bool.false_eq_true, ↓reduceIte] at hstep
                  split_ifs at hstep with hsc; cases hstep
                  rw [outerLoopFn]; simp [show ¬ (y.1.1.2 < y.1.1.1 ∨ y.1.2.1 = 0) by omega, hsc]
                refine ⟨_, _, ?_, ?_, by rw [hfin]; exact LoopTrace.done hstep⟩
                · rw [htEq y]; dsimp only [stepT]; rw [hstep]; simp only [Sum.elim_inr, boolBitEnc, List.length_singleton]
                  have hple : pSeg ≤ ((Finset.Icc y.1.1.1 y.1.1.2).filter Nat.Prime).card := by dsimp only [pSeg, R'] at *; omega
                  have hm1 : 2 * (pSeg * (3 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 16 * B ^ 2)) ≤ pSeg * perP := by
                    have h' : 2 * (pSeg * (3 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 16 * B ^ 2)) =
                        pSeg * (6 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 6 * 10 ^ 16 * B ^ 2) := by ring
                    rw [h']; exact Nat.mul_le_mul_left pSeg (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
                  have hm2 : pSeg * perP ≤ ((Finset.Icc y.1.1.1 y.1.1.2).filter Nat.Prime).card * perP :=
                    Nat.mul_le_mul_right perP hple
                  have h1seg : perSeg ≤ ((y.1.1.2 + 1 - y.1.1.1 + y.1.2.1 - 1) / y.1.2.1 + 1) * perSeg :=
                    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                  have h2seg : 2 * (4 * 10 ^ 21 * ((primeCount a.1.2.1 + 1) * (a.1.2.1 + 1) + B)) + 4 * (165 * B) + 4 * 1 + 12 ≤ perSeg := by
                    dsimp only [perSeg]; omega
                  have ha1 := hac.1; rw [← hyS] at ha1; dsimp only [pSeg, R'] at ha1 hm1 hm2 ⊢
                  have h2seg' : 2 * (4 * 10 ^ 21 * ((primeCount y.1.2.1 + 1) * (y.1.2.1 + 1) + B)) + 4 * (165 * B) + 4 * 1 + 12 ≤ perSeg := by
                    rw [hyS]; exact h2seg
                  linarith only [ha1, hyL, hm1, hm2, h1seg, h2seg']
                · rw [hsEq y]; dsimp only [stepS]; rw [hstep]; simp only [Sum.elim_inr, boolBitEnc, List.length_singleton, spB]; omega
              | inl y' =>
                have hy'eq : y' = (((y.1.1.1 + y.1.2.1, y.1.1.2), y.1.2), y.2) := by
                  unfold outerStepFn at hstep; simp only [hNotStop, Bool.false_eq_true, ↓reduceIte] at hstep
                  split_ifs at hstep; cases hstep; rfl
                have hfin_eq : outerLoopFn y'.1.1.1 y'.1.1.2 y'.1.2.1 y'.1.2.2 y'.2.1.1 y'.2.1.2 y'.2.2.1 y'.2.2.2 =
                    outerLoopFn y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 := by
                  unfold outerStepFn at hstep; simp only [hNotStop, Bool.false_eq_true, ↓reduceIte] at hstep
                  split_ifs at hstep with hsc; cases hstep
                  conv_rhs => rw [outerLoopFn]; simp [show ¬ (y.1.1.2 < y.1.1.1 ∨ y.1.2.1 = 0) by omega, hsc]
                have hy'f : outerFastCond y' := by
                  rw [hy'eq]
                  refine ⟨hyf.1, by dsimp only; have := hyf.2.1; omega, ?_, hyf.2.2.2.1, hyf.2.2.2.2.1, hyf.2.2.2.2.2.1,
                    hyf.2.2.2.2.2.2.1, hyf.2.2.2.2.2.2.2.1, hyf.2.2.2.2.2.2.2.2⟩
                  dsimp only; rw [← hyf.2.2.2.1, ← hyf.2.2.2.2.1]; omega
                have hy'L : (nat8Enc y').length ≤ 165 * B := by
                  have h' := (outerFastCond_enc_len hy'f).2.2.2.2.2.2.2.2
                  rw [hy'eq] at h' ⊢; dsimp only at h' ⊢; rwa [hyB] at h'
                rcases ih (y'.1.1.2 + 1 - y'.1.1.1) (by rw [hy'eq]; dsimp only; omega) y' rfl
                  (by rw [hy'eq]; exact hyH) (by rw [hy'eq]; exact hy12) (by rw [hy'eq]; exact hy2) hy'f with
                  ⟨t', s', ht', hs', htr'⟩
                rw [hfin_eq] at htr'
                refine ⟨_, _, ?_, max_le ?_ hs', LoopTrace.more hstep htr'⟩
                · rw [htEq y]; dsimp only [stepT]; rw [hstep]; simp only [Sum.elim_inl]
                  have hm1 : 2 * (pSeg * (3 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 16 * B ^ 2)) ≤ pSeg * perP := by
                    have h' : 2 * (pSeg * (3 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 16 * B ^ 2)) =
                        pSeg * (6 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 6 * 10 ^ 16 * B ^ 2) := by ring
                    rw [h']; exact Nat.mul_le_mul_left pSeg (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
                  have h2seg : 2 * (4 * 10 ^ 21 * ((primeCount a.1.2.1 + 1) * (a.1.2.1 + 1) + B)) + 4 * (165 * B) + 4 * (165 * B) + 12 ≤ perSeg := by
                    dsimp only [perSeg]; omega
                  have hlin1 : pSeg * perP + ((Finset.Icc (y.1.1.1 + y.1.2.1) y.1.1.2).filter Nat.Prime).card * perP =
                      ((Finset.Icc y.1.1.1 y.1.1.2).filter Nat.Prime).card * perP := by
                    rw [← Nat.add_mul]; dsimp only [pSeg, R']; rw [hPsplit]
                  have hsmul : ((y.1.1.2 + 1 - (y.1.1.1 + y.1.2.1) + y.1.2.1 - 1) / y.1.2.1 + 1 + 1) * perSeg ≤
                      ((y.1.1.2 + 1 - y.1.1.1 + y.1.2.1 - 1) / y.1.2.1 + 1) * perSeg :=
                    Nat.mul_le_mul_right perSeg (by omega)
                  have hlin2 : perSeg + ((y.1.1.2 + 1 - (y.1.1.1 + y.1.2.1) + y.1.2.1 - 1) / y.1.2.1 + 1) * perSeg =
                      ((y.1.1.2 + 1 - (y.1.1.1 + y.1.2.1) + y.1.2.1 - 1) / y.1.2.1 + 1 + 1) * perSeg := by ring
                  rw [hy'eq] at ht'; dsimp only at ht'
                  have ha1 := hac.1; rw [← hyS] at ha1; dsimp only [pSeg, R'] at ha1 hm1 hlin1 ⊢
                  have h2seg' : 2 * (4 * 10 ^ 21 * ((primeCount y.1.2.1 + 1) * (y.1.2.1 + 1) + B)) + 4 * (165 * B) + 4 * (165 * B) + 12 ≤ perSeg := by
                    rw [hyS]; exact h2seg
                  linarith only [ha1, hyL, hy'L, ht', hm1, h2seg', hlin1, hlin2, hsmul]
                · rw [hsEq y]; dsimp only [stepS]; rw [hstep]; simp only [Sum.elim_inl, spB]; omega
        apply hmain
        · intro z; dsimp only [stepT]; cases outerStepFn z <;> rfl
        · intro z; dsimp only [stepS]; cases outerStepFn z <;> rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact hf
      · simp only [Tfn, Sfn, hf, ↓reduceIte]
        set Sset := Finset.Icc a.1.1.1 (max a.1.1.1 (a.1.1.2 + a.1.2.1))
        refine loopTrace_of_measure
          (I := fun y => y.1.1.2 = a.1.1.2 ∧ y.1.2 = a.1.2 ∧ y.2 = a.2 ∧ y.1.1.1 ∈ Sset)
          (Φ := fun y => y.1.1.2 + 1 - y.1.1.1)
          (fun y => outerLoopFn y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2)
          (Sset.sup fun L => stepT (((L, a.1.1.2), a.1.2), a.2))
          (Sset.sup fun L => stepS (((L, a.1.1.2), a.1.2), a.2)) ?_ a
          ⟨rfl, rfl, rfl, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
        intro y ⟨hyH, hy12, hy2, hymem⟩
        have hy_eq : y = (((y.1.1.1, a.1.1.2), a.1.2), a.2) := by
          rcases y with ⟨⟨⟨L, H⟩, c⟩, d⟩; dsimp only at hyH hy12 hy2; subst H c d; rfl
        have hTle : stepT y ≤ Sset.sup (fun L => stepT (((L, a.1.1.2), a.1.2), a.2)) := by
          rw [hy_eq]; exact Finset.le_sup (f := fun L => stepT (((L, a.1.1.2), a.1.2), a.2)) hymem
        have hSle : stepS y ≤ Sset.sup (fun L => stepS (((L, a.1.1.2), a.1.2), a.2)) := by
          rw [hy_eq]; exact Finset.le_sup (f := fun L => stepS (((L, a.1.1.2), a.1.2), a.2)) hymem
        refine ⟨by cases hs : outerStepFn y <;> (dsimp only [stepT] at hTle; rw [hs] at hTle; exact hTle),
                by cases hs : outerStepFn y <;> (dsimp only [stepS] at hSle; rw [hs] at hSle; exact hSle), ?_⟩
        unfold outerStepFn
        by_cases hstop : y.1.1.2 < y.1.1.1 ∨ y.1.2.1 = 0
        · have hc : (decide (y.1.1.2 < y.1.1.1) || decide (y.1.2.1 = 0)) = true := by
            rcases hstop with h | h <;> simp [h]
          simp only [hc, ↓reduceIte]; rw [outerLoopFn]; simp [hstop]
        · have hc : (decide (y.1.1.2 < y.1.1.1) || decide (y.1.2.1 = 0)) = false := by
            simp [show ¬ (y.1.1.2 < y.1.1.1) by omega, show y.1.2.1 ≠ 0 by omega]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hsc
          · have hmem1 := Finset.mem_Icc.mp hymem
            dsimp only
            refine ⟨⟨hyH, hy12, hy2, Finset.mem_Icc.mpr ⟨by omega, by rw [← hyH, ← congrArg Prod.fst hy12]; omega⟩⟩, ?_, by omega⟩
            conv_rhs => rw [outerLoopFn]; simp [hstop, hsc]
          · rw [outerLoopFn]; simp [hstop, hsc])

private lemma tmOuterLoop_fast_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {x : Nat8} (hf : outerFastCond x) (hL2 : x.1.1.1 = 2) :
    let B := Model.bitLen x.2.1.1
    let H := x.1.1.2
    let S := x.1.2.1
    (tmOuterLoop mulSpec).timeOf x ≤
      primeCount H * (7 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 7 * 10 ^ 16 * B ^ 2) +
        (H / S + 2) * (9 * 10 ^ 21 * ((primeCount S + 1) * (S + 1) + B)) + 1000 * B ∧
    (tmOuterLoop mulSpec).spaceOf x ≤
      400 * mulSpecSpaceMax mulSpec (B + 2) + 5 * 10 ^ 9 * B := by
  intro B H S
  have hB3 : 3 ≤ B := (mb_precomp_lens hf.1).1
  have hS2 : 2 ≤ S := by dsimp only [S]; rw [hf.2.2.2.2.1]; exact (alg2S_bounds x.2.1.1).1
  have hxL : (nat8Enc x).length ≤ 165 * B := (outerFastCond_enc_len hf).2.2.2.2.2.2.2.2
  dsimp only [tmOuterLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  simp only [hf, ↓reduceIte, boolBitEnc, List.length_singleton, hL2]
  have hdiv_le : (H + 1 - 2 + S - 1) / S + 1 ≤ H / S + 2 := by
    have h1 : H + 1 - 2 + S - 1 ≤ H + S := by omega
    have h2 := Nat.div_le_div_right (c := S) h1
    rw [Nat.add_div_right H (by omega : 0 < S)] at h2; omega
  have hmul := Nat.mul_le_mul_right (9 * 10 ^ 21 * ((primeCount S + 1) * (S + 1) + B)) hdiv_le
  have hnnS : 0 ≤ mulSpecSpaceMax mulSpec (B + 2) := Nat.zero_le _
  exact ⟨by dsimp only [primeCount, B, H, S] at hxL hmul hB3 ⊢; linarith only [hxL, hmul, hB3],
         by dsimp only [B, H, S] at hxL hB3 hnnS ⊢
            have hm : max (400 * mulSpecSpaceMax mulSpec (Model.bitLen x.2.1.1 + 2) + 4 * 10 ^ 9 * Model.bitLen x.2.1.1)
                (max (nat8Enc x).length 1) ≤ 400 * mulSpecSpaceMax mulSpec (Model.bitLen x.2.1.1 + 2) + 4 * 10 ^ 9 * Model.bitLen x.2.1.1 :=
              max_le le_rfl (max_le (by linarith only [hxL, hB3, hnnS]) (by linarith only [hB3, hnnS]))
            linarith only [hm, hxL, hB3, hnnS]⟩

attribute [irreducible] tmOuterLoop

/-! ## Section 2: Full Algorithm 2 Machine `tmMillerBach` & Complexity Theorems -/

private noncomputable def mbPrep :
    TM2Spec natEnc nat4Enc (fun n => ((n, barrettRecip n), (twoAdicExponent n, oddPartPred n))) :=
  TM2Spec.pair (TM2Spec.pair (TM2Spec.id natEnc) tmBarrettRecip) tmTwoAdicSplit

private noncomputable def mbSpp2
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc boolBitEnc (fun p => sppFn 2 p.1.1 p.1.2 p.2.1 p.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 2) mbP4_1)
      (TM2Spec.pair mbP4_2 (TM2Spec.snd nat2Enc nat2Enc)))
    (tmStrongProbablePrime mulSpec)

private noncomputable def mbRunOuter
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc boolBitEnc
      (fun p => outerLoopFn 2 (alg2H p.1.1) (alg2S p.1.1) (baseSieveMaskLinear (alg2S p.1.1))
        p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mH := TM2Spec.comp mbP4_1 tmHorizonH
  let mS := TM2Spec.comp mbP4_1 tmHorizonS
  let mBM := TM2Spec.comp mS tmBaseSieveLinear
  let mInit := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 2) mH) (TM2Spec.pair mS mBM))
    (TM2Spec.id nat4Enc)
  TM2Spec.comp mInit (tmOuterLoop mulSpec)

/-- **Compiled Paper Algorithm 2 (`tmMillerBach mulSpec`)**:
deterministically decides `millerBachAcceptsFn n` on `Turing.FinTM2` using `mulSpec` for
Barrett modular exponentiation and linear-scan segmented sieving for prime generation up to `alg2H n`. -/
noncomputable def tmMillerBach
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc boolBitEnc millerBachAcceptsFn :=
  let mLe3 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe
  let mBody := TM2Spec.comp mbPrep (TM2Spec.cond (mbSpp2 mulSpec) (mbRunOuter mulSpec) (TM2Spec.const nat4Enc boolBitEnc false))
  let mRaw := TM2Spec.cond mLe3 (TM2Spec.const natEnc boolBitEnc false) mBody
  mRaw.weaken (fun _ => rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Exact natural-number time and space complexity of `tmMillerBach mulSpec` for EVERY `n : ℕ`. -/
theorem tmMillerBach_nat_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (n : ℕ) :
    let B := Model.bitLen n
    let H := alg2H n
    let S := alg2S n
    (tmMillerBach mulSpec).timeOf n ≤
      2 * 10 ^ 18 * (primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) +
        10 ^ 24 * (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) ∧
    (tmMillerBach mulSpec).spaceOf n ≤
      10 ^ 3 * mulSpecSpaceMax mulSpec (B + 2) + 10 ^ 10 * B := by
  intro B H S
  have hB1 : 1 ≤ B := bitLen_pos n
  have hBsq : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hnL : (natEnc n).length ≤ B := natEnc_length_le_log2_add_one n
  have h3l : (natEnc 3).length = 2 := by decide
  have h2l : (natEnc 2).length = 2 := by decide
  have hLe3 : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe).timeOf n ≤ 1000 * B ∧
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe).spaceOf n ≤ 300 * B := by
    have hp := mb_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hc := mb_comp_ts _ tmNatLe n hp ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
      mb_nat2_len, h3l, boolBitEnc, List.length_singleton] at hp hc
    exact ⟨le_trans hc.1 (by dsimp only [B]; omega), le_trans hc.2 (by dsimp only [B]; omega)⟩
  by_cases hn3 : n ≤ 3
  · have hc := mb_cond_ts _ (TM2Spec.const natEnc boolBitEnc false)
      (TM2Spec.comp mbPrep (TM2Spec.cond (mbSpp2 mulSpec) (mbRunOuter mulSpec) (TM2Spec.const nat4Enc boolBitEnc false))) n hLe3
      (tB := 50 * B) (sB := 50 * B)
      ⟨by simp only [hn3, decide_true, ↓reduceIte, tm2Spec_const_timeOf]; dsimp only [B]; omega,
       by simp only [hn3, decide_true, ↓reduceIte, tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; dsimp only [B]; omega⟩
    dsimp only [tmMillerBach, TM2Spec.weaken]
    simp only [hn3, decide_true, ↓reduceIte, boolBitEnc, List.length_singleton] at hc
    have h2ge : B ≤ (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hnn1 : 0 ≤ (primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) := Nat.zero_le _
    exact ⟨by have hc1 := hc.1; dsimp only [B] at hc1 h2ge hnn1 ⊢; linarith only [hc1, hnL, hB1, h2ge, hnn1],
           by have hc2 := hc.2; dsimp only [B] at hc2 ⊢; omega⟩
  · have hn : 3 < n := by omega
    rcases mb_precomp_lens hn with ⟨hB3, hLB, hμL, hνL, huL⟩
    have hSb := alg2S_bounds n
    have hS2 : 2 ≤ S := hSb.1
    have hSB : S ≤ 2 * B := hSb.2
    have hH2 : 2 ≤ H := le_min (by omega) (by unfold H_tilde_explicit; nlinarith only [hB3])
    have hHL : (natEnc H).length ≤ B := le_trans (natEnc_length_mono (le_trans (Nat.min_le_left _ _) (Nat.sub_le n 1))) (by omega)
    have hSL : (natEnc S).length ≤ 2 * B := le_trans (natEnc_length_le_self _) hSB
    have hbmL : (natEnc (baseSieveMaskLinear S)).length ≤ 2 * B + 1 :=
      le_trans (baseSieveMaskLinear_correct hS2).1 (by omega)
    set p4 := ((n, barrettRecip n), (twoAdicExponent n, oddPartPred n))
    have hp4L : (nat4Enc p4).length ≤ 25 * B := by rw [mb_nat4_len]; dsimp only [p4, B]; omega
    have hPrep : mbPrep.timeOf n ≤ 3 * 10 ^ 11 * B ^ 2 ∧ mbPrep.spaceOf n ≤ 2 * 10 ^ 6 * B := by
      have hRec : tmBarrettRecip.timeOf n ≤ 4 * 10 ^ 10 * B ^ 2 ∧ tmBarrettRecip.spaceOf n ≤ 4 * 10 ^ 5 * B := by
        have ht := tmBarrettRecip_timeOf_le n; have hs := tmBarrettRecip_spaceOf_le n; rw [hLB] at ht hs
        have hsq2 : (B + 1) ^ 2 ≤ 2 * B ^ 2 := by nlinarith only [hB3]
        have hm := Nat.mul_le_mul_left (2 * 10 ^ 10) hsq2
        exact ⟨le_trans ht (by dsimp only [B] at hm ⊢; omega), le_trans hs (by dsimp only [B]; omega)⟩
      have hTwo : tmTwoAdicSplit.timeOf n ≤ 10 ^ 6 * B ^ 2 ∧ tmTwoAdicSplit.spaceOf n ≤ 6000 * B := by
        have ht := tmTwoAdicSplit_timeOf_le n; have hs := tmTwoAdicSplit_spaceOf_le n; rw [hLB] at ht hs
        have hsq2 : (B + 1) ^ 2 ≤ 2 * B ^ 2 := by nlinarith only [hB3]
        have hm := Nat.mul_le_mul_left 500000 hsq2
        exact ⟨le_trans ht (by dsimp only [B] at hm ⊢; omega), le_trans hs (by dsimp only [B]; omega)⟩
      have hp1 := mb_pair_ts (TM2Spec.id natEnc) tmBarrettRecip n ⟨le_rfl, le_rfl⟩ hRec
      have hp2 := mb_pair_ts _ tmTwoAdicSplit n hp1 hTwo
      simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, pairBitEnc_length] at hp1 hp2
      exact ⟨le_trans hp2.1 (by dsimp only [p4, B] at hLB hμL hνL huL hB3 hBsq ⊢; linarith only [hLB, hμL, hνL, huL, hB3, hBsq]),
             le_trans hp2.2 (by dsimp only [p4, B] at hLB hμL hνL huL hB3 ⊢; linarith only [hLB, hμL, hνL, huL, hB3])⟩
    rcases mbP4_cost p4 (B := 2 * B) (by dsimp only [p4]; omega) (by dsimp only [p4]; omega)
      (by dsimp only [p4]; omega) (by dsimp only [p4]; omega) (by omega) with ⟨q1, q2, _, _⟩
    have hSpp2 : (mbSpp2 mulSpec).timeOf p4 ≤
        3 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 2 * 10 ^ 13 * B ^ 2 ∧
        (mbSpp2 mulSpec).spaceOf p4 ≤
        30 * mulSpecSpaceMax mulSpec (B + 2) + 4 * 10 ^ 6 * B := by
      have hIn := mb_pair_ts (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 2) mbP4_1)
        (TM2Spec.pair mbP4_2 (TM2Spec.snd nat2Enc nat2Enc)) p4
        (mb_pair_ts _ mbP4_1 p4 ⟨le_rfl, le_rfl⟩ q1) (mb_pair_ts mbP4_2 _ p4 q2 ⟨le_rfl, le_rfl⟩)
      simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
        pairBitEnc_length, h2l] at hIn
      have hSpp0 := tmStrongProbablePrime_valid_cost mulSpec (a := 2) (n := n) (by omega) (by omega)
      dsimp only at hSpp0; rw [hLB] at hSpp0
      have hSpp : (tmStrongProbablePrime mulSpec).timeOf ((2, n), (barrettRecip n, (twoAdicExponent n, oddPartPred n))) ≤
          12 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) + 8 * 10 ^ 12 * B ^ 2 ∧
          (tmStrongProbablePrime mulSpec).spaceOf ((2, n), (barrettRecip n, (twoAdicExponent n, oddPartPred n))) ≤
          20 * mulSpecSpaceMax mulSpec (B + 2) + 3 * 10 ^ 6 * B := by
        have h1 : 6 * 10 ^ 6 * (B + 1) ≤ 12 * 10 ^ 6 * B := by omega
        have hm1 := Nat.mul_le_mul_right (mulSpecTimeMax mulSpec (B + 2)) h1
        have hsq2 : (B + 1) ^ 2 ≤ 2 * B ^ 2 := by nlinarith only [hB3]
        have h2 : 4 * 10 ^ 12 * (B + 1) ^ 2 ≤ 8 * 10 ^ 12 * B ^ 2 := by
          have := Nat.mul_le_mul_left (4 * 10 ^ 12) hsq2; omega
        exact ⟨by linarith only [hSpp0.1, hm1, h2], by have hs := hSpp0.2; dsimp only [B] at hs ⊢; omega⟩
      have hc := mb_comp_ts _ (tmStrongProbablePrime mulSpec) p4 hIn hSpp
      simp only [boolBitEnc, List.length_singleton, pairBitEnc_length, h2l] at hc
      have hnnS : 0 ≤ mulSpecSpaceMax mulSpec (B + 2) := Nat.zero_le _
      have hmul2 : 2 * (12 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) + 8 * 10 ^ 12 * B ^ 2) =
          24 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) + 16 * 10 ^ 12 * B ^ 2 := by ring
      have hge1 : 24 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) ≤ 3 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) := by
        have : 24 * 10 ^ 6 * B ≤ 3 * 10 ^ 7 * B := by omega
        exact Nat.mul_le_mul_right _ this
      exact ⟨le_trans hc.1 (by dsimp only [p4, B] at hmul2 hge1 hB3 hBsq hLB hμL hνL huL ⊢; linarith only [hmul2, hge1, hB3, hBsq, hLB, hμL, hνL, huL]),
             le_trans hc.2 (by dsimp only [p4, B] at hB3 hLB hμL hνL huL hnnS ⊢; linarith only [hB3, hLB, hμL, hνL, huL, hnnS])⟩
    set x0 : Nat8 := (((2, H), (S, baseSieveMaskLinear S)), p4)
    have hx0f : outerFastCond x0 := ⟨hn, le_rfl, by dsimp only [x0, p4]; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hx0L : (nat8Enc x0).length ≤ 165 * B := (outerFastCond_enc_len hx0f).2.2.2.2.2.2.2.2
    have hInitOuter :
        (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 2) (TM2Spec.comp mbP4_1 tmHorizonH))
          (TM2Spec.pair (TM2Spec.comp mbP4_1 tmHorizonS) (TM2Spec.comp (TM2Spec.comp mbP4_1 tmHorizonS) tmBaseSieveLinear)))
          (TM2Spec.id nat4Enc)).timeOf p4 ≤
        10 ^ 15 * ((primeCount S + 1) * (S + 1) + B) ∧
        (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 2) (TM2Spec.comp mbP4_1 tmHorizonH))
          (TM2Spec.pair (TM2Spec.comp mbP4_1 tmHorizonS) (TM2Spec.comp (TM2Spec.comp mbP4_1 tmHorizonS) tmBaseSieveLinear)))
          (TM2Spec.id nat4Enc)).spaceOf p4 ≤ 10 ^ 9 * B := by
      have hmH := mb_comp_ts mbP4_1 tmHorizonH p4 q1 (tmHorizonH_cost n)
      have hmS := mb_comp_ts mbP4_1 tmHorizonS p4 q1 (tmHorizonS_cost n)
      have hbs0 := tmBaseSieveLinear_cost S
      have hpi_le : primeCount (Nat.sqrt S) ≤ primeCount S :=
        Finset.card_le_card fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          exact ⟨⟨hq.1.1, le_trans hq.1.2 (Nat.sqrt_le_self S)⟩, hq.2⟩
      have hbs : tmBaseSieveLinear.timeOf S ≤ 10 ^ 13 * ((primeCount S + 1) * (S + 1) + B) ∧
          tmBaseSieveLinear.spaceOf S ≤ 10 ^ 8 * B := by
        have hm : 10 ^ 13 * (primeCount (Nat.sqrt S) + 1) * (S + 1) ≤ 10 ^ 13 * ((primeCount S + 1) * (S + 1)) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpi_le 1))
        have hm2 : 10 ^ 13 * ((primeCount S + 1) * (S + 1)) ≤ 10 ^ 13 * ((primeCount S + 1) * (S + 1) + B) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        exact ⟨le_trans hbs0.1 (le_trans hm hm2),
               le_trans hbs0.2 (by dsimp only [B] at hSB hB3 ⊢; linarith only [hSB, hB3])⟩
      have hmBM := mb_comp_ts (TM2Spec.comp mbP4_1 tmHorizonS) tmBaseSieveLinear p4 hmS hbs
      have hp1 := mb_pair_ts (TM2Spec.const nat4Enc natEnc 2) (TM2Spec.comp mbP4_1 tmHorizonH) p4 ⟨le_rfl, le_rfl⟩ hmH
      have hp2 := mb_pair_ts (TM2Spec.comp mbP4_1 tmHorizonS) _ p4 hmS hmBM
      have hp12 := mb_pair_ts _ _ p4 hp1 hp2
      have hpall := mb_pair_ts _ (TM2Spec.id nat4Enc) p4 hp12 ⟨le_rfl, le_rfl⟩
      simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, tm2Spec_id_timeOf, tm2Spec_id_spaceOf,
        pairBitEnc_length, h2l] at hmH hmS hmBM hp1 hp2 hp12 hpall
      have hB_le : B ≤ (primeCount S + 1) * (S + 1) + B := Nat.le_add_left _ _
      exact ⟨le_trans hpall.1 (by dsimp only [p4, H, S, B, alg2H, alg2S, H_tilde_explicit] at hLB hμL hνL huL hHL hSL hbmL hB3 hB_le ⊢; linarith only [hLB, hμL, hνL, huL, hHL, hSL, hbmL, hB3, hB_le]),
             le_trans hpall.2 (by dsimp only [p4, H, S, B, alg2H, alg2S, H_tilde_explicit] at hLB hμL hνL huL hHL hSL hbmL hB3 ⊢; linarith only [hLB, hμL, hνL, huL, hHL, hSL, hbmL, hB3])⟩
    have hOL : (tmOuterLoop mulSpec).timeOf x0 ≤
        primeCount H * (7 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 7 * 10 ^ 16 * B ^ 2) +
          (H / S + 2) * (9 * 10 ^ 21 * ((primeCount S + 1) * (S + 1) + B)) + 1000 * B ∧
        (tmOuterLoop mulSpec).spaceOf x0 ≤
        400 * mulSpecSpaceMax mulSpec (B + 2) + 5 * 10 ^ 9 * B :=
      tmOuterLoop_fast_cost mulSpec hx0f rfl
    have hRunO := mb_comp_ts _ (tmOuterLoop mulSpec) p4 hInitOuter hOL
    simp only [boolBitEnc, List.length_singleton] at hRunO
    have hRunO' : (mbRunOuter mulSpec).timeOf p4 ≤
        primeCount H * (15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2) +
          2 * 10 ^ 22 * (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) ∧
        (mbRunOuter mulSpec).spaceOf p4 ≤
        400 * mulSpecSpaceMax mulSpec (B + 2) + 7 * 10 ^ 9 * B := by
      have h1 : 2 * (primeCount H * (7 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 7 * 10 ^ 16 * B ^ 2)) ≤
          primeCount H * (15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2) := by
        have h' : 2 * (primeCount H * (7 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 7 * 10 ^ 16 * B ^ 2)) =
            primeCount H * (14 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 14 * 10 ^ 16 * B ^ 2) := by ring
        rw [h']; exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
      have h2 : 2 * ((H / S + 2) * (9 * 10 ^ 21 * ((primeCount S + 1) * (S + 1) + B))) =
          18 * 10 ^ 21 * (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) := by ring
      have h3 : (primeCount S + 1) * (S + 1) + B ≤ (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h4 : B ≤ (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) := le_trans (Nat.le_add_left _ _) h3
      have hr1 := hRunO.1; have hr2 := hRunO.2
      dsimp only [mbRunOuter, x0, p4, H, S, B, alg2H, alg2S, H_tilde_explicit] at hr1 hr2 hx0L hp4L h1 h2 h3 h4 ⊢
      exact ⟨by linarith only [hr1, hx0L, hp4L, h1, h2, h3, h4, hB3], by omega⟩
    have h4 : B ≤ (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hCondB : (if sppFn 2 n (barrettRecip n) (twoAdicExponent n) (oddPartPred n) then
          (mbRunOuter mulSpec).timeOf p4 else (TM2Spec.const nat4Enc boolBitEnc false).timeOf p4) ≤
        primeCount H * (15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2) +
          2 * 10 ^ 22 * (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) ∧
        (if sppFn 2 n (barrettRecip n) (twoAdicExponent n) (oddPartPred n) then
          (mbRunOuter mulSpec).spaceOf p4 else (TM2Spec.const nat4Enc boolBitEnc false).spaceOf p4) ≤
        400 * mulSpecSpaceMax mulSpec (B + 2) + 7 * 10 ^ 9 * B := by
      have hnn' : 0 ≤ primeCount H * (15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2) := Nat.zero_le _
      constructor <;> split_ifs
      · exact hRunO'.1
      · simp only [tm2Spec_const_timeOf]; linarith only [hp4L, h4, hB3, hnn']
      · exact hRunO'.2
      · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; dsimp only [B] at hp4L ⊢; omega
    have hCond := mb_cond_ts (mbSpp2 mulSpec) (mbRunOuter mulSpec) (TM2Spec.const nat4Enc boolBitEnc false) p4 hSpp2 hCondB
    simp only [boolBitEnc, List.length_singleton] at hCond
    have hBody := mb_comp_ts mbPrep _ n hPrep hCond
    simp only [boolBitEnc, List.length_singleton] at hBody
    have hNotLe3 : ¬ (n ≤ 3) := by omega
    have hTop := mb_cond_ts (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe)
      (TM2Spec.const natEnc boolBitEnc false)
      (TM2Spec.comp mbPrep (TM2Spec.cond (mbSpp2 mulSpec) (mbRunOuter mulSpec) (TM2Spec.const nat4Enc boolBitEnc false))) n hLe3
      (tB := (TM2Spec.comp mbPrep (TM2Spec.cond (mbSpp2 mulSpec) (mbRunOuter mulSpec) (TM2Spec.const nat4Enc boolBitEnc false))).timeOf n)
      (sB := (TM2Spec.comp mbPrep (TM2Spec.cond (mbSpp2 mulSpec) (mbRunOuter mulSpec) (TM2Spec.const nat4Enc boolBitEnc false))).spaceOf n)
      ⟨by simp [hNotLe3], by simp [hNotLe3]⟩
    dsimp only [tmMillerBach, TM2Spec.weaken]
    simp only [hNotLe3, decide_false, Bool.false_eq_true, ↓reduceIte, boolBitEnc, List.length_singleton] at hTop
    have hX1 : B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2 ≤
        (primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hX2 : primeCount H * (15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2) ≤
        15 * 10 ^ 16 * ((primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2)) := by
      have ha : 15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2 ≤
          15 * 10 ^ 16 * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) := by
        have h0 : 0 ≤ B * mulSpecTimeMax mulSpec (B + 2) := Nat.zero_le _
        have h1 : 15 * 10 ^ 10 * (B * mulSpecTimeMax mulSpec (B + 2)) ≤ 15 * 10 ^ 16 * (B * mulSpecTimeMax mulSpec (B + 2)) :=
          Nat.mul_le_mul_right _ (by norm_num)
        have h2 : 15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) = 15 * 10 ^ 10 * (B * mulSpecTimeMax mulSpec (B + 2)) := by ring
        have h3 : 15 * 10 ^ 16 * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) =
            15 * 10 ^ 16 * (B * mulSpecTimeMax mulSpec (B + 2)) + 15 * 10 ^ 16 * B ^ 2 := by ring
        linarith only [h1, h2, h3]
      calc primeCount H * (15 * 10 ^ 10 * B * mulSpecTimeMax mulSpec (B + 2) + 15 * 10 ^ 16 * B ^ 2)
          ≤ (primeCount H + 1) * (15 * 10 ^ 16 * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2)) :=
            Nat.mul_le_mul (Nat.le_succ _) ha
        _ = 15 * 10 ^ 16 * ((primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2)) := by ring
    have hSppBound : 3 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 2 * 10 ^ 13 * B ^ 2 ≤
        2 * 10 ^ 13 * ((primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2)) := by
      have ha : 3 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 2 * 10 ^ 13 * B ^ 2 ≤
          2 * 10 ^ 13 * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) := by
        have h1 : 3 * 10 ^ 7 * (B * mulSpecTimeMax mulSpec (B + 2)) ≤ 2 * 10 ^ 13 * (B * mulSpecTimeMax mulSpec (B + 2)) :=
          Nat.mul_le_mul_right _ (by norm_num)
        have h2 : 3 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) = 3 * 10 ^ 7 * (B * mulSpecTimeMax mulSpec (B + 2)) := by ring
        have h3 : 2 * 10 ^ 13 * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) =
            2 * 10 ^ 13 * (B * mulSpecTimeMax mulSpec (B + 2)) + 2 * 10 ^ 13 * B ^ 2 := by ring
        linarith only [h1, h2, h3]
      exact le_trans ha (Nat.mul_le_mul_left _ hX1)
    have hB2_le : B ^ 2 ≤ (primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) :=
      le_trans (Nat.le_add_left _ _) hX1
    have ht1 := hTop.1; have hb1 := hBody.1; have hc1 := hCond.1
    have ht2 := hTop.2; have hb2 := hBody.2; have hc2 := hCond.2
    have hmul_assoc1 : 2 * 10 ^ 18 * (primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2) =
        2 * 10 ^ 18 * ((primeCount H + 1) * (B * mulSpecTimeMax mulSpec (B + 2) + B ^ 2)) := by ring
    have hmul_assoc2 : 10 ^ 24 * (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) =
        10 ^ 24 * ((H / S + 2) * ((primeCount S + 1) * (S + 1) + B)) := by ring
    have hmul_assoc3 : 2 * 10 ^ 22 * (H / S + 2) * ((primeCount S + 1) * (S + 1) + B) =
        2 * 10 ^ 22 * ((H / S + 2) * ((primeCount S + 1) * (S + 1) + B)) := by ring
    dsimp only [p4, B] at ht1 hb1 hc1 ht2 hb2 hc2 hp4L hnL hX2 hSppBound hB2_le h4 hmul_assoc1 hmul_assoc2 hmul_assoc3 ⊢
    exact ⟨by linarith only [ht1, hb1, hc1, hX2, hSppBound, hB2_le, h4, hp4L, hnL, hB3, hmul_assoc1, hmul_assoc2, hmul_assoc3],
           by have hnnS : 0 ≤ mulSpecSpaceMax mulSpec (Model.bitLen n + 2) := Nat.zero_le _
              linarith only [ht2, hb2, hc2, hp4L, hnL, hB3, hnnS]⟩

attribute [irreducible] tmMillerBach

private lemma primeCount_mono {a b : ℕ} (h : a ≤ b) : primeCount a ≤ primeCount b :=
  Finset.card_le_card fun q hq => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, le_trans hq.1.2 h⟩, hq.2⟩

private lemma alg2H_div_alg2S_le (n : ℕ) : alg2H n / alg2S n ≤ 6 * Model.bitLen n := by
  set H := alg2H n; set S := alg2S n
  have hSb := alg2S_bounds n
  by_cases h4 : H < 4
  · have h1 : H / S ≤ H := Nat.div_le_self H S
    have hB1 : 1 ≤ Model.bitLen n := bitLen_pos n
    omega
  · have hSeq : S = Nat.sqrt H := max_eq_right (Nat.le_sqrt.mpr (by omega))
    have hS2 : 2 ≤ S := hSb.1
    have hlt : H < (S + 1) * (S + 1) := by rw [hSeq]; exact Nat.lt_succ_sqrt H
    have h3 : (S + 1) * (S + 1) ≤ 3 * S * S := by nlinarith only [hS2]
    have hdiv : H / S ≤ 3 * S := Nat.div_le_of_le_mul (by linarith only [hlt, h3])
    have := hSb.2; omega

/-- Uniform monotone `ℕ` cost bound for `tmMillerBach mulSpec` over all `n` with `bitLen n ≤ Bmax`
(`1 ≤ Bmax`), ready for Algorithm 1's sequential scan loop. -/
theorem tmMillerBach_uniform_nat_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {n Bmax : ℕ} (hB : Model.bitLen n ≤ Bmax) (hB1 : 1 ≤ Bmax) :
    (tmMillerBach mulSpec).timeOf n ≤
      2 * 10 ^ 18 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) +
        3 * 10 ^ 25 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) ∧
    (tmMillerBach mulSpec).spaceOf n ≤
      10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 10 ^ 10 * Bmax := by
  have hc := tmMillerBach_nat_cost mulSpec n; dsimp only at hc
  have hHle : alg2H n ≤ 2 * Bmax ^ 2 :=
    le_trans (Nat.min_le_right _ _) (by unfold H_tilde_explicit; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hB 2))
  have hSle : alg2S n ≤ 2 * Bmax := le_trans (alg2S_bounds n).2 (by omega)
  have hpcH : primeCount (alg2H n) + 1 ≤ primeCount (2 * Bmax ^ 2) + 1 := Nat.add_le_add_right (primeCount_mono hHle) 1
  have hpcS : primeCount (alg2S n) + 1 ≤ primeCount (2 * Bmax) + 1 := Nat.add_le_add_right (primeCount_mono hSle) 1
  have hmulT : mulSpecTimeMax mulSpec (Model.bitLen n + 2) ≤ mulSpecTimeMax mulSpec (Bmax + 2) :=
    mulSpecTimeMax_mono mulSpec (by omega)
  have hmulS : mulSpecSpaceMax mulSpec (Model.bitLen n + 2) ≤ mulSpecSpaceMax mulSpec (Bmax + 2) :=
    mulSpecSpaceMax_mono mulSpec (by omega)
  have hterm1 : (primeCount (alg2H n) + 1) * (Model.bitLen n * mulSpecTimeMax mulSpec (Model.bitLen n + 2) + (Model.bitLen n) ^ 2) ≤
      (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) :=
    Nat.mul_le_mul hpcH (Nat.add_le_add (Nat.mul_le_mul hB hmulT) (Nat.pow_le_pow_left hB 2))
  have hdiv : alg2H n / alg2S n + 2 ≤ 8 * Bmax := by have := alg2H_div_alg2S_le n; omega
  have hS1 : alg2S n + 1 ≤ 2 * (Bmax + 1) := by omega
  have hinner2 : (primeCount (alg2S n) + 1) * (alg2S n + 1) + Model.bitLen n ≤
      2 * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) := by
    have h1 : (primeCount (alg2S n) + 1) * (alg2S n + 1) ≤ 2 * ((primeCount (2 * Bmax) + 1) * (Bmax + 1)) := by
      have := Nat.mul_le_mul hpcS hS1; linarith only [this]
    omega
  have hterm2 : (alg2H n / alg2S n + 2) * ((primeCount (alg2S n) + 1) * (alg2S n + 1) + Model.bitLen n) ≤
      16 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) := by
    have h := Nat.mul_le_mul hdiv hinner2
    have hr : 8 * Bmax * (2 * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)) =
        16 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) := by ring
    linarith only [h, hr]
  constructor
  · have h1 := Nat.mul_le_mul_left (2 * 10 ^ 18) hterm1
    have h2 := Nat.mul_le_mul_left (10 ^ 24) hterm2
    have h3 : 10 ^ 24 * (16 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)) ≤
        3 * 10 ^ 25 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) := by
      have hr1 : 10 ^ 24 * (16 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)) =
          16 * 10 ^ 24 * (Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)) := by ring
      have hr2 : 3 * 10 ^ 25 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
          30 * 10 ^ 24 * (Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)) := by ring
      rw [hr1, hr2]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hr0 : 2 * 10 ^ 18 * ((primeCount (alg2H n) + 1) * (Model.bitLen n * mulSpecTimeMax mulSpec (Model.bitLen n + 2) + (Model.bitLen n) ^ 2)) =
        2 * 10 ^ 18 * (primeCount (alg2H n) + 1) * (Model.bitLen n * mulSpecTimeMax mulSpec (Model.bitLen n + 2) + (Model.bitLen n) ^ 2) := by ring
    have hr0' : 2 * 10 ^ 18 * ((primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2)) =
        2 * 10 ^ 18 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) := by ring
    have hr0'' : 10 ^ 24 * ((alg2H n / alg2S n + 2) * ((primeCount (alg2S n) + 1) * (alg2S n + 1) + Model.bitLen n)) =
        10 ^ 24 * (alg2H n / alg2S n + 2) * ((primeCount (alg2S n) + 1) * (alg2S n + 1) + Model.bitLen n) := by ring
    linarith only [hc.1, h1, h2, h3, hr0, hr0', hr0'']
  · exact le_trans hc.2 (by omega)

/-- **Paper Algorithm 2 Single-Candidate Cost Theorem** (over `ℝ` via Chebyshev):
for every `n` with `2 ≤ B := Model.bitLen n`, `tmMillerBach mulSpec` runs in bit time
`≤ 10 ^ 28 * (B^3 / Real.log B) * (mulSpecTimeMax mulSpec (B + 2) + B)` and space
`≤ 10 ^ 3 * mulSpecSpaceMax mulSpec (B + 2) + 10 ^ 10 * B`. -/
theorem tmMillerBach_real_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {n : ℕ} (hB2 : 2 ≤ Model.bitLen n) :
    let B := Model.bitLen n
    ((tmMillerBach mulSpec).timeOf n : ℝ) ≤
      10 ^ 28 * ((B : ℝ) ^ 3 / Real.log (B : ℝ)) *
        ((mulSpecTimeMax mulSpec (B + 2) : ℝ) + (B : ℝ)) ∧
    (tmMillerBach mulSpec).spaceOf n ≤
      10 ^ 3 * mulSpecSpaceMax mulSpec (B + 2) + 10 ^ 10 * B := by
  intro B
  have hu := tmMillerBach_uniform_nat_cost mulSpec (Bmax := B) le_rfl (by omega)
  refine ⟨?_, hu.2⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlog_le_B : Real.log (B : ℝ) ≤ (B : ℝ) := by have := Real.log_le_sub_one_of_pos hBpos; linarith
  have h1_le_Blog : (1 : ℝ) ≤ (B : ℝ) / Real.log (B : ℝ) := by rw [le_div_iff₀ hlogB]; linarith
  have h1_le_B2log : (1 : ℝ) ≤ (B : ℝ) ^ 2 / Real.log (B : ℝ) := by
    rw [le_div_iff₀ hlogB]; nlinarith only [hlog_le_B, hBge2]
  have hpiH : (primeCount (2 * B ^ 2) : ℝ) ≤ 12 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by
    have h := primeCount_horizon_bound (C_π := 6) (C_H := 2) (H := 2 * B ^ 2) (M := B)
      (by norm_num) (by norm_num) hB2 (by push_cast; exact le_rfl) primeCount_chebyshev_bound
    have hmax : max (1 : ℝ) (6 * 2) = 12 := by norm_num
    rwa [hmax] at h
  have hpiS : (primeCount (2 * B) : ℝ) ≤ 24 * ((B : ℝ) / Real.log (B : ℝ)) := by
    have h := primeCount_sieve_bound (C_π := 6) (A := 2) (S := 2 * B) (M := B)
      (by norm_num) (by norm_num) hB2 (by omega) (by push_cast; exact le_rfl) primeCount_chebyshev_bound
    have hmax : max (2 : ℝ) (2 * 6 * 2) = 24 := by norm_num
    rwa [hmax] at h
  have hcast : ((tmMillerBach mulSpec).timeOf n : ℝ) ≤
      2 * 10 ^ 18 * ((primeCount (2 * B ^ 2) : ℝ) + 1) * ((B : ℝ) * (mulSpecTimeMax mulSpec (B + 2) : ℝ) + (B : ℝ) ^ 2) +
      3 * 10 ^ 25 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ)) := by
    exact_mod_cast hu.1
  set M := (mulSpecTimeMax mulSpec (B + 2) : ℝ)
  have hMnn : 0 ≤ M := Nat.cast_nonneg _
  have hMB_ge1 : (1 : ℝ) ≤ M + (B : ℝ) := by linarith
  have ht1 : 2 * 10 ^ 18 * ((primeCount (2 * B ^ 2) : ℝ) + 1) * ((B : ℝ) * M + (B : ℝ) ^ 2) ≤
      26 * 10 ^ 18 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ))) := by
    have hfac : (B : ℝ) * M + (B : ℝ) ^ 2 = (B : ℝ) * (M + (B : ℝ)) := by ring
    rw [hfac]
    have hp1 : (primeCount (2 * B ^ 2) : ℝ) + 1 ≤ 13 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by linarith
    calc 2 * 10 ^ 18 * ((primeCount (2 * B ^ 2) : ℝ) + 1) * ((B : ℝ) * (M + (B : ℝ)))
        ≤ 2 * 10 ^ 18 * (13 * ((B : ℝ) ^ 2 / Real.log (B : ℝ))) * ((B : ℝ) * (M + (B : ℝ))) := by
          gcongr
      _ = 26 * 10 ^ 18 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ))) := by ring
  have ht2 : 3 * 10 ^ 25 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ)) ≤
      2 * 10 ^ 27 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ))) := by
    have hpS1 : (primeCount (2 * B) : ℝ) + 1 ≤ 25 * ((B : ℝ) / Real.log (B : ℝ)) := by linarith
    have hB1 : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by linarith
    have hBle : (B : ℝ) ≤ (B : ℝ) ^ 2 / Real.log (B : ℝ) := by
      rw [le_div_iff₀ hlogB]; nlinarith only [hlog_le_B, hBpos]
    have hbr : ((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ) ≤ 51 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by
      have hm := mul_le_mul hpS1 hB1 (by positivity) (by positivity)
      have hr : 25 * ((B : ℝ) / Real.log (B : ℝ)) * (2 * (B : ℝ)) = 50 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by ring
      linarith
    have h1 : 3 * 10 ^ 25 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ)) ≤
        153 * 10 ^ 25 * ((B : ℝ) ^ 3 / Real.log (B : ℝ)) := by
      calc 3 * 10 ^ 25 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ))
          ≤ 3 * 10 ^ 25 * (B : ℝ) * (51 * ((B : ℝ) ^ 2 / Real.log (B : ℝ))) := by gcongr
        _ = 153 * 10 ^ 25 * ((B : ℝ) ^ 3 / Real.log (B : ℝ)) := by ring
    have h2 : (B : ℝ) ^ 3 / Real.log (B : ℝ) ≤ ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hMB_ge1
    have hnn2 : 0 ≤ ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ)) := by positivity
    linarith only [h1, h2, hnn2]
  have hnn : 0 ≤ ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ)) := by positivity
  have hr : 10 ^ 28 * ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ)) =
      10 ^ 28 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (M + (B : ℝ))) := by ring
  linarith only [hcast, ht1, ht2, hnn, hr]

end PrimeDirichletTM2.TM2.GRHSearch
