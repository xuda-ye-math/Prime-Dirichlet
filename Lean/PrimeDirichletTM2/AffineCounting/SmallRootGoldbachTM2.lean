import PrimeDirichletTM2.AffineCounting.SmallRootCoreTM2
import PrimeDirichletTM2.AffineCounting.GoldbachMobiusStepTM2

/-!
# Positive-Candidate Deduplication & Goldbach Small-Root Peeling (`SmallRootGoldbachTM2`)

Implements:
1. `sumDedupPos` and `sumDedupPos_nil`: generic deduplicated summation over positive candidates
   `c ∈ cs` (shared with affine small-root peeling in `SmallRootPeelTM2`).
2. **Goldbach `S_0` peeling** for Corollary 6:
   - `goldbachSmallRootSet`, `PiGoldbach_S0_rat`, `smallRootPeelGoldbach`
   - `smallRootPeelGoldbach_cast_rat`: exact rational identity against `(L_M M)^2 * PiGoldbach_S0_rat`
   - `tmSmallRootPeelGoldbach` (`[irreducible]`) + `tmSmallRootPeelGoldbach_poly`
-/

open scoped Classical
open Finset BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Generic Positive-Candidate Deduplicated Summation -/

/-- Sum `f c` over positive entries `c ∈ cs` without duplicates, skipping entries in `seen`. -/
def sumDedupPos (f : ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | c :: cs, seen =>
    if decide (c ≠ 0) && !(listMemNat c seen) then
      f c + sumDedupPos f cs (c :: seen)
    else sumDedupPos f cs seen

private lemma sumDedupPos_eq_finset_sum (f : ℕ → ℕ) (cs seen : List ℕ) :
    sumDedupPos f cs seen =
      ∑ n ∈ cs.toFinset.filter (fun n => n ≠ 0 ∧ n ∉ seen), f n := by
  induction cs generalizing seen with
  | nil => simp [sumDedupPos]
  | cons c cs ih =>
    dsimp only [sumDedupPos]
    by_cases h : c ≠ 0 ∧ c ∉ seen
    · have hmem : listMemNat c seen = false := by
        cases hm : listMemNat c seen
        · rfl
        · exact absurd ((listMemNat_eq_true_iff c seen).mp hm) h.2
      have hcond : (decide (c ≠ 0) && !(listMemNat c seen)) = true := by
        simp [h.1, hmem]
      simp only [hcond, ↓reduceIte]
      rw [ih (c :: seen)]
      have hset : (c :: cs).toFinset.filter (fun n => n ≠ 0 ∧ n ∉ seen) =
          insert c (cs.toFinset.filter (fun n => n ≠ 0 ∧ n ∉ c :: seen)) := by
        ext n
        simp only [mem_filter, mem_insert, List.mem_toFinset, List.mem_cons, not_or]
        constructor
        · rintro ⟨rfl | hcs, hn0, hnseen⟩
          · exact Or.inl rfl
          · by_cases hnc : n = c
            · exact Or.inl hnc
            · exact Or.inr ⟨hcs, hn0, hnc, hnseen⟩
        · rintro (rfl | ⟨hcs, hn0, _, hnseen⟩)
          · exact ⟨Or.inl rfl, h.1, h.2⟩
          · exact ⟨Or.inr hcs, hn0, hnseen⟩
      have hnotmem : c ∉ cs.toFinset.filter (fun n => n ≠ 0 ∧ n ∉ c :: seen) := by
        simp only [mem_filter, List.mem_cons, true_or, not_true_eq_false, and_false, not_false_eq_true]
      rw [hset, Finset.sum_insert hnotmem]
    · have hcond : (decide (c ≠ 0) && !(listMemNat c seen)) = false := by
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hcs : c ∈ seen := by by_contra hn; exact h ⟨hc0, hn⟩
          have hmem : listMemNat c seen = true := (listMemNat_eq_true_iff c seen).mpr hcs
          simp [hmem]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [ih seen]
      congr 1
      ext n
      simp only [mem_filter, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨hcs, hn0, hnseen⟩
        exact ⟨Or.inr hcs, hn0, hnseen⟩
      · rintro ⟨rfl | hcs, hn0, hnseen⟩
        · exact absurd ⟨hn0, hnseen⟩ h
        · exact ⟨hcs, hn0, hnseen⟩

lemma sumDedupPos_nil (f : ℕ → ℕ) (cs : List ℕ) :
    sumDedupPos f cs [] = ∑ n ∈ cs.toFinset.filter (fun n => n ≠ 0), f n := by
  simpa using sumDedupPos_eq_finset_sum f cs []

/-! ## Section 2: Goldbach Small-Root Peeling (`S_0` for Corollary 6) -/

/-- Exact set of small-root indices `n₁ ∈ [2, N₀]` for Goldbach where `y₁ ∈ {2, 3}` or `y₂ ∈ {2, 3}`. -/
def goldbachSmallRootSet (N N₀ j₁ j₂ : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N₀).filter (fun n₁ =>
    n₁ = 2 ^ j₁ ∨ n₁ = 3 ^ j₁ ∨ N - n₁ = 2 ^ j₂ ∨ N - n₁ = 3 ^ j₂)

/-- Exact rational small-root contribution `S_0` to `PiGoldbach_rat N N₀ j₁ j₂`. -/
noncomputable def PiGoldbach_S0_rat (N N₀ j₁ j₂ : ℕ) : ℚ :=
  ∑ n₁ ∈ goldbachSmallRootSet N N₀ j₁ j₂,
    if (∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)) ∧
       (∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ)) then
      vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
      vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂)
    else 0

/-- Candidate list of length 4 for Goldbach small-root peeling (`0` marks an out-of-range candidate). -/
def goldbachCandList (N N₀ j₁ j₂ : ℕ) : List ℕ :=
  let c₁ := min (2 ^ j₁) (N + 1)
  let c₂ := min (3 ^ j₁) (N + 1)
  let d₁ := min (2 ^ j₂) (N + 1)
  let d₂ := min (3 ^ j₂) (N + 1)
  [ if decide (2 ≤ c₁) && decide (c₁ ≤ N₀) then c₁ else 0,
    if decide (2 ≤ c₂) && decide (c₂ ≤ N₀) then c₂ else 0,
    if decide (d₁ ≤ N) && decide (2 ≤ N - d₁) && decide (N - d₁ ≤ N₀) then N - d₁ else 0,
    if decide (d₂ ≤ N) && decide (2 ≤ N - d₂) && decide (N - d₂ ≤ N₀) then N - d₂ else 0 ]

/-- Exact `L^2`-scaled integer numerator of the Goldbach small-root peeling sum `S_0`. -/
def smallRootPeelGoldbach (L N N₀ j₁ j₂ : ℕ) : ℕ :=
  sumDedupPos
    (fun n₁ => smallRootCoordFactor L j₁ (n₁ : ℤ) * smallRootCoordFactor L j₂ ((N - n₁ : ℕ) : ℤ))
    (goldbachCandList N N₀ j₁ j₂) []

private lemma goldbachCandList_toFinset {N N₀ j₁ j₂ : ℕ} (hN₀ : N₀ ≤ N) :
    (goldbachCandList N N₀ j₁ j₂).toFinset.filter (fun n => n ≠ 0) =
      goldbachSmallRootSet N N₀ j₁ j₂ := by
  ext n
  simp only [goldbachCandList, goldbachSmallRootSet, mem_filter, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, mem_Icc]
  constructor
  · rintro ⟨hmem, hn0⟩
    rcases hmem with rfl | rfl | rfl | rfl
    · split_ifs at hn0 ⊢ with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
      · exact absurd rfl hn0
    · split_ifs at hn0 ⊢ with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
      · exact absurd rfl hn0
    · split_ifs at hn0 ⊢ with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact absurd rfl hn0
    · split_ifs at hn0 ⊢ with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr (by omega)))⟩
      · exact absurd rfl hn0
  · rintro ⟨⟨hn2, hnN0⟩, h1 | h2 | h3 | h4⟩
    · refine ⟨Or.inl ?_, by omega⟩
      have hc : min (2 ^ j₁) (N + 1) = n := by omega
      have hcond : (decide (2 ≤ min (2 ^ j₁) (N + 1)) && decide (min (2 ^ j₁) (N + 1) ≤ N₀)) = true := by
        rw [hc]; simp [hn2, hnN0]
      rw [hcond, hc]; rfl
    · refine ⟨Or.inr (Or.inl ?_), by omega⟩
      have hc : min (3 ^ j₁) (N + 1) = n := by omega
      have hcond : (decide (2 ≤ min (3 ^ j₁) (N + 1)) && decide (min (3 ^ j₁) (N + 1) ≤ N₀)) = true := by
        rw [hc]; simp [hn2, hnN0]
      rw [hcond, hc]; rfl
    · refine ⟨Or.inr (Or.inr (Or.inl ?_)), by omega⟩
      have hd : min (2 ^ j₂) (N + 1) = N - n := by omega
      have hsub : N - min (2 ^ j₂) (N + 1) = n := by omega
      have hdle : min (2 ^ j₂) (N + 1) ≤ N := by omega
      have hcond : (decide (min (2 ^ j₂) (N + 1) ≤ N) &&
          decide (2 ≤ N - min (2 ^ j₂) (N + 1)) &&
          decide (N - min (2 ^ j₂) (N + 1) ≤ N₀)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hsub]; exact ⟨⟨hdle, hn2⟩, hnN0⟩
      rw [hcond, hsub]; rfl
    · refine ⟨Or.inr (Or.inr (Or.inr ?_)), by omega⟩
      have hd : min (3 ^ j₂) (N + 1) = N - n := by omega
      have hsub : N - min (3 ^ j₂) (N + 1) = n := by omega
      have hdle : min (3 ^ j₂) (N + 1) ≤ N := by omega
      have hcond : (decide (min (3 ^ j₂) (N + 1) ≤ N) &&
          decide (2 ≤ N - min (3 ^ j₂) (N + 1)) &&
          decide (N - min (3 ^ j₂) (N + 1) ≤ N₀)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hsub]; exact ⟨⟨hdle, hn2⟩, hnN0⟩
      rw [hcond, hsub]; rfl

/-- **Exact rational identity for Goldbach small-root peeling (`S_0`)**:
`(smallRootPeelGoldbach (L_M M) N N₀ j₁ j₂ : ℚ) = (L_M M : ℚ) ^ 2 * PiGoldbach_S0_rat N N₀ j₁ j₂`. -/
theorem smallRootPeelGoldbach_cast_rat {M N N₀ j₁ j₂ : ℕ}
    (hN : N ≤ 2 ^ M) (hN₀ : N₀ ≤ N) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    (smallRootPeelGoldbach (L_M M) N N₀ j₁ j₂ : ℚ) =
      ((L_M M : ℚ) ^ 2) * PiGoldbach_S0_rat N N₀ j₁ j₂ := by
  unfold smallRootPeelGoldbach PiGoldbach_S0_rat
  rw [sumDedupPos_nil, goldbachCandList_toFinset hN₀, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
  have hn1_le : n₁ ≤ 2 ^ M := le_trans (le_trans (mem_Icc.mp (mem_filter.mp hn₁).1).2 hN₀) hN
  have hn2_le : N - n₁ ≤ 2 ^ M := le_trans (Nat.sub_le N n₁) hN
  have h1 := smallRootCoordFactor_cast_rat (M := M) hj₁ (z := (n₁ : ℤ)) (by exact_mod_cast hn1_le)
  have h2 := smallRootCoordFactor_cast_rat (M := M) hj₂ (z := ((N - n₁ : ℕ) : ℤ)) (by exact_mod_cast hn2_le)
  rw [Nat.cast_mul, h1, h2]
  by_cases hc1 : ∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)
  · by_cases hc2 : ∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ)
    · simp only [hc1, hc2, and_self, ↓reduceIte]; ring
    · simp only [hc1, hc2, and_false, ↓reduceIte, mul_zero]
  · simp only [hc1, false_and, ↓reduceIte, zero_mul, mul_zero]

private abbrev GbPeelInEnc := pairBitEnc natEnc (pairBitEnc nat2Enc nat2Enc)

private noncomputable def ptmGbTerm :
    PTM2 (pairBitEnc GbPeelInEnc natEnc) natEnc
      (fun q =>
        let L := q.1.1; let N := q.1.2.1.1; let j₁ := q.1.2.2.1; let j₂ := q.1.2.2.2; let n₁ := q.2
        smallRootCoordFactor L j₁ (n₁ : ℤ) * smallRootCoordFactor L j₂ ((N - n₁ : ℕ) : ℤ)) :=
  let mQ1 := PTM2.fst GbPeelInEnc natEnc
  let mL := mQ1.comp (PTM2.fst natEnc (pairBitEnc nat2Enc nat2Enc))
  let mRest := mQ1.comp (PTM2.snd natEnc (pairBitEnc nat2Enc nat2Enc))
  let mN := (mRest.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mJ1 := (mRest.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mJ2 := (mRest.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mN1 := PTM2.snd GbPeelInEnc natEnc
  let mF1 := ((mL.pair mJ1).pair (mN1.comp ptmNatToInt)).comp ptmSmallRootCoordFactor
  let mF2 := ((mL.pair mJ2).pair (((mN.pair mN1).comp PTM2.natSub).comp ptmNatToInt)).comp ptmSmallRootCoordFactor
  (mF1.pair mF2).comp PTM2.natMul

private noncomputable def tmGbTerm :
    TM2Spec (pairBitEnc GbPeelInEnc natEnc) natEnc
      (fun q =>
        let L := q.1.1; let N := q.1.2.1.1; let j₁ := q.1.2.2.1; let j₂ := q.1.2.2.2; let n₁ := q.2
        smallRootCoordFactor L j₁ (n₁ : ℤ) * smallRootCoordFactor L j₂ ((N - n₁ : ℕ) : ℤ)) :=
  ptmGbTerm.spec
private lemma polyTM2_gbTerm : PolyTM2 tmGbTerm := ptmGbTerm.poly
attribute [irreducible] tmGbTerm

private def gbV1 (x : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  let c := min (2 ^ x.2.2.1) (x.2.1.1 + 1)
  if decide (2 ≤ c) && decide (c ≤ x.2.1.2) then c else 0

private def gbV2 (x : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  let c := min (3 ^ x.2.2.1) (x.2.1.1 + 1)
  if decide (2 ≤ c) && decide (c ≤ x.2.1.2) then c else 0

private def gbV3 (x : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  let d := min (2 ^ x.2.2.2) (x.2.1.1 + 1)
  if decide (d ≤ x.2.1.1) && decide (2 ≤ x.2.1.1 - d) && decide (x.2.1.1 - d ≤ x.2.1.2) then x.2.1.1 - d else 0

private def gbV4 (x : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  let d := min (3 ^ x.2.2.2) (x.2.1.1 + 1)
  if decide (d ≤ x.2.1.1) && decide (2 ≤ x.2.1.1 - d) && decide (x.2.1.1 - d ≤ x.2.1.2) then x.2.1.1 - d else 0

private def gbAccStep (q : (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) : ℕ × List ℕ :=
  let x := q.1; let v := q.2.1; let s := q.2.2.1; let seen := q.2.2.2
  if decide (v ≠ 0) && !listMemNat v seen then
    (s + smallRootCoordFactor x.1 x.2.2.1 (v : ℤ) *
      smallRootCoordFactor x.1 x.2.2.2 ((x.2.1.1 - v : ℕ) : ℤ), v :: seen)
  else (s, seen)

private abbrev GbAccEnc := pairBitEnc natEnc BTNEngine.natListBitEnc
private abbrev GbStepInEnc := pairBitEnc GbPeelInEnc (pairBitEnc natEnc GbAccEnc)

private noncomputable def ptmGbAccStep : PTM2 GbStepInEnc GbAccEnc gbAccStep :=
  let mX := PTM2.fst GbPeelInEnc (pairBitEnc natEnc GbAccEnc)
  let mR := PTM2.snd GbPeelInEnc (pairBitEnc natEnc GbAccEnc)
  let mV := mR.comp (PTM2.fst natEnc GbAccEnc)
  let mAcc := mR.comp (PTM2.snd natEnc GbAccEnc)
  let mSum := mAcc.comp (PTM2.fst natEnc BTNEngine.natListBitEnc)
  let mSeen := mAcc.comp (PTM2.snd natEnc BTNEngine.natListBitEnc)
  let mNz := (mV.comp PTM2.isZero).comp PTM2.boolNot
  let mFresh := ((mV.pair mSeen).comp ptmListMemNat).comp PTM2.boolNot
  let mTake := (mNz.pair mFresh).comp PTM2.boolAnd
  let mTerm : PTM2 (pairBitEnc GbPeelInEnc natEnc) natEnc _ := ⟨tmGbTerm, polyTM2_gbTerm⟩
  let mNewSum := (mSum.pair ((mX.pair mV).comp mTerm)).comp PTM2.natAdd
  let mNewSeen := (mV.pair mSeen).comp (PTM2.listCons natEnc)
  (mTake.cond (mNewSum.pair mNewSeen) mAcc).weaken (fun q => by
    unfold gbAccStep
    have hnz : (!decide (q.2.1 = 0)) = decide (q.2.1 ≠ 0) := by by_cases h : q.2.1 = 0 <;> simp [h]
    simp only [hnz])

private noncomputable def tmGbAccStep : TM2Spec GbStepInEnc GbAccEnc gbAccStep := ptmGbAccStep.spec
private lemma polyTM2_gbAccStep : PolyTM2 tmGbAccStep := ptmGbAccStep.poly
attribute [irreducible] tmGbAccStep

private noncomputable def ptmGbV (b : ℕ) (isFirst : Bool) :
    PTM2 GbPeelInEnc natEnc (if isFirst then (if b = 2 then gbV1 else gbV2) else (if b = 2 then gbV3 else gbV4)) := by
  let mRest := PTM2.snd natEnc (pairBitEnc nat2Enc nat2Enc)
  let mN := (mRest.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mN0 := (mRest.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mJ1 := (mRest.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mJ2 := (mRest.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  cases isFirst
  · cases h : decide (b = 2)
    · have hb : ¬ b = 2 := of_decide_eq_false h
      simp only [hb, ↓reduceIte]
      let mD := ((PTM2.const GbPeelInEnc natEnc 3).pair (mJ2.pair mN)).comp ptmNatPowCapped
      let mS := (mN.pair mD).comp PTM2.natSub
      let mC := ((((mD.pair mN).comp PTM2.natLe).pair
        (((PTM2.const GbPeelInEnc natEnc 2).pair mS).comp PTM2.natLe) |>.comp PTM2.boolAnd).pair
        ((mS.pair mN0).comp PTM2.natLe)).comp PTM2.boolAnd
      exact (mC.cond mS (PTM2.const GbPeelInEnc natEnc 0)).weaken (fun _ => rfl)
    · have hb : b = 2 := of_decide_eq_true h
      simp only [hb, ↓reduceIte]
      let mD := ((PTM2.const GbPeelInEnc natEnc 2).pair (mJ2.pair mN)).comp ptmNatPowCapped
      let mS := (mN.pair mD).comp PTM2.natSub
      let mC := ((((mD.pair mN).comp PTM2.natLe).pair
        (((PTM2.const GbPeelInEnc natEnc 2).pair mS).comp PTM2.natLe) |>.comp PTM2.boolAnd).pair
        ((mS.pair mN0).comp PTM2.natLe)).comp PTM2.boolAnd
      exact (mC.cond mS (PTM2.const GbPeelInEnc natEnc 0)).weaken (fun _ => rfl)
  · cases h : decide (b = 2)
    · have hb : ¬ b = 2 := of_decide_eq_false h
      simp only [hb, ↓reduceIte]
      let mC := ((PTM2.const GbPeelInEnc natEnc 3).pair (mJ1.pair mN)).comp ptmNatPowCapped
      let mT := (((PTM2.const GbPeelInEnc natEnc 2).pair mC).comp PTM2.natLe |>.pair
        ((mC.pair mN0).comp PTM2.natLe)).comp PTM2.boolAnd
      exact (mT.cond mC (PTM2.const GbPeelInEnc natEnc 0)).weaken (fun _ => rfl)
    · have hb : b = 2 := of_decide_eq_true h
      simp only [hb, ↓reduceIte]
      let mC := ((PTM2.const GbPeelInEnc natEnc 2).pair (mJ1.pair mN)).comp ptmNatPowCapped
      let mT := (((PTM2.const GbPeelInEnc natEnc 2).pair mC).comp PTM2.natLe |>.pair
        ((mC.pair mN0).comp PTM2.natLe)).comp PTM2.boolAnd
      exact (mT.cond mC (PTM2.const GbPeelInEnc natEnc 0)).weaken (fun _ => rfl)

private noncomputable def ptmGbPeelCore :
    PTM2 GbPeelInEnc natEnc (fun x => smallRootPeelGoldbach x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let mStep : PTM2 GbStepInEnc GbAccEnc gbAccStep := ⟨tmGbAccStep, polyTM2_gbAccStep⟩
  let mV1 : PTM2 GbPeelInEnc natEnc gbV1 := ptmGbV 2 true
  let mV2 : PTM2 GbPeelInEnc natEnc gbV2 := ptmGbV 3 true
  let mV3 : PTM2 GbPeelInEnc natEnc gbV3 := ptmGbV 2 false
  let mV4 : PTM2 GbPeelInEnc natEnc gbV4 := ptmGbV 3 false
  let mA0 : PTM2 GbPeelInEnc GbAccEnc (fun _ => (0, [])) :=
    (PTM2.const GbPeelInEnc natEnc 0).pair (PTM2.listNil GbPeelInEnc natEnc)
  let mA1 := ((PTM2.id GbPeelInEnc).pair (mV1.pair mA0)).comp mStep
  let mA2 := ((PTM2.id GbPeelInEnc).pair (mV2.pair mA1)).comp mStep
  let mA3 := ((PTM2.id GbPeelInEnc).pair (mV3.pair mA2)).comp mStep
  let mA4 := ((PTM2.id GbPeelInEnc).pair (mV4.pair mA3)).comp mStep
  (mA4.comp (PTM2.fst natEnc BTNEngine.natListBitEnc)).weaken (fun x => by
    set f : ℕ → ℕ := fun n₁ => smallRootCoordFactor x.1 x.2.2.1 (n₁ : ℤ) *
      smallRootCoordFactor x.1 x.2.2.2 ((x.2.1.1 - n₁ : ℕ) : ℤ)
    have hstep : ∀ (v : ℕ) (cs : List ℕ) (acc : ℕ × List ℕ),
        (gbAccStep (x, (v, acc))).1 + sumDedupPos f cs (gbAccStep (x, (v, acc))).2 =
          acc.1 + sumDedupPos f (v :: cs) acc.2 := by
      intro v cs acc
      dsimp only [gbAccStep, sumDedupPos]
      cases (decide (v ≠ 0) && !listMemNat v acc.2) <;> simp [f, Nat.add_assoc]
    have hnil : ∀ (p : ℕ × List ℕ), p.1 = p.1 + sumDedupPos f [] p.2 := fun _ => (Nat.add_zero _).symm
    change (gbAccStep (x, (gbV4 x, gbAccStep (x, (gbV3 x, gbAccStep (x, (gbV2 x,
      gbAccStep (x, (gbV1 x, (0, [])))))))))).1 =
      sumDedupPos f [gbV1 x, gbV2 x, gbV3 x, gbV4 x] []
    rw [hnil, hstep (gbV4 x) [], hstep (gbV3 x) [gbV4 x],
      hstep (gbV2 x) [gbV3 x, gbV4 x], hstep (gbV1 x) [gbV2 x, gbV3 x, gbV4 x], Nat.zero_add])

private noncomputable def tmGbPeelCore :
    TM2Spec GbPeelInEnc natEnc (fun x => smallRootPeelGoldbach x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  ptmGbPeelCore.spec
private lemma polyTM2_gbPeelCore : PolyTM2 tmGbPeelCore := ptmGbPeelCore.poly
attribute [irreducible] tmGbPeelCore

private noncomputable def tmGbGetM :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) natEnc (fun q => (natEnc q.1.1).length) :=
  (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).comp PTM2.natBitLen).spec
private lemma polyTM2_gbGetM : PolyTM2 tmGbGetM :=
  (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).comp PTM2.natBitLen).poly
attribute [irreducible] tmGbGetM

private noncomputable def tmGbPeelRaw :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) natEnc
      (fun q => smallRootPeelGoldbach (lcmRange (natEnc q.1.1).length) q.1.1 q.1.2 q.2.1 q.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp tmGbGetM tmLcmRange) (TM2Spec.id (pairBitEnc nat2Enc nat2Enc)))
    tmGbPeelCore

/-- **Deterministic `FinTM2` Goldbach small-root peeling (`S_0`)**:
on `encodeGoldbachEvalInput p`, computes the exact `(L_M x.M)^2`-scaled integer numerator
`smallRootPeelGoldbach (L_M x.M) x.N x.N₀ j₁ j₂` in `poly(x.M)` bit time and working space. -/
noncomputable def tmSmallRootPeelGoldbach :
    TM2Spec encodeGoldbachEvalInput natEnc
      (fun p => smallRootPeelGoldbach (L_M p.val.1.M) p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2) :=
  tmGbPeelRaw.pullback (fun p => ((p.val.1.N, p.val.1.N₀), p.val.2))
    (fun _ => rfl)
    (fun p => by
      have hM : (natEnc p.val.1.N).length = p.val.1.M :=
        natEnc_length_eq_bitLen (by have := p.val.1.hN; omega)
      simp only [hM]; rfl)

theorem tmSmallRootPeelGoldbach_poly :
    ∃ C d : ℕ, ∀ p : GoldbachEvalInput,
      tmSmallRootPeelGoldbach.timeOf p ≤ C * p.val.1.M ^ d ∧
      tmSmallRootPeelGoldbach.spaceOf p ≤ C * p.val.1.M ^ d := by
  rcases polyTM2_gbGetM with ⟨Cm, dm, hCm⟩
  rcases polyTM2_gbPeelCore with ⟨Cc, dc, hCc⟩
  set D := max (max dm dc) 4
  set K := 20 * (Cm + 1) * 100 ^ D + 20 * (Cc + 1) * 100 ^ D + 10 ^ 21
  refine ⟨K, D, fun p => ?_⟩
  set x := p.val.1
  set M := x.M
  set q := ((x.N, x.N₀), p.val.2)
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hD4 : 4 ≤ D := le_max_right _ _
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D)
  have hM4 : M ^ 4 ≤ M ^ D := Nat.pow_le_pow_right hM1 hD4
  have hNlen : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
  have hInL : (pairBitEnc nat2Enc nat2Enc q).length ≤ 10 * M + 16 := encodeGoldbachEvalInput_length_le p
  have hInL' : (pairBitEnc nat2Enc nat2Enc q).length + 1 ≤ 20 * M := by omega
  have hLL : (natEnc (lcmRange M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hMidL : (GbPeelInEnc (lcmRange M, q)).length ≤ 15 * M + 20 := by
    change (pairBitEnc natEnc (pairBitEnc nat2Enc nat2Enc) (lcmRange M, q)).length ≤ _
    rw [pairBitEnc_length]; dsimp only; omega
  have hMidL' : (GbPeelInEnc (lcmRange M, q)).length + 1 ≤ 30 * M := by omega
  have hOutS : (natEnc (smallRootPeelGoldbach (lcmRange M) x.N x.N₀ p.val.2.1 p.val.2.2)).length ≤
      tmGbPeelCore.spaceOf (lcmRange M, q) := tm2Spec_output_length_le_spaceOf tmGbPeelCore (lcmRange M, q)
  have hPowIn : ((pairBitEnc nat2Enc nat2Enc q).length + 1) ^ dm ≤ 100 ^ D * M ^ D := by
    calc _ ≤ (20 * M) ^ dm := Nat.pow_le_pow_left hInL' dm
      _ ≤ (100 * M) ^ dm := Nat.pow_le_pow_left (by omega) dm
      _ ≤ (100 * M) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      _ = 100 ^ D * M ^ D := Nat.mul_pow 100 M D
  have hPowMid : ((GbPeelInEnc (lcmRange M, q)).length + 1) ^ dc ≤ 100 ^ D * M ^ D := by
    calc _ ≤ (30 * M) ^ dc := Nat.pow_le_pow_left hMidL' dc
      _ ≤ (100 * M) ^ dc := Nat.pow_le_pow_left (by omega) dc
      _ ≤ (100 * M) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      _ = 100 ^ D * M ^ D := Nat.mul_pow 100 M D
  have hGetM_t : tmGbGetM.timeOf q ≤ Cm * (100 ^ D * M ^ D) :=
    le_trans (hCm q).1 (Nat.mul_le_mul_left Cm hPowIn)
  have hGetM_s : tmGbGetM.spaceOf q ≤ Cm * (100 ^ D * M ^ D) :=
    le_trans (hCm q).2 (Nat.mul_le_mul_left Cm hPowIn)
  have hCore_t : tmGbPeelCore.timeOf (lcmRange M, q) ≤ Cc * (100 ^ D * M ^ D) :=
    le_trans (hCc (lcmRange M, q)).1 (Nat.mul_le_mul_left Cc hPowMid)
  have hCore_s : tmGbPeelCore.spaceOf (lcmRange M, q) ≤ Cc * (100 ^ D * M ^ D) :=
    le_trans (hCc (lcmRange M, q)).2 (Nat.mul_le_mul_left Cc hPowMid)
  have hLcm := tmLcmRange_cost M
  have hM1p4 : (M + 1) ^ 4 ≤ 16 * M ^ D := by
    calc (M + 1) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * M ^ 4 := by ring
      _ ≤ 16 * M ^ D := Nat.mul_le_mul_left 16 hM4
  have hLcm_t : tmLcmRange.timeOf M ≤ 4 * 10 ^ 19 * M ^ D := by
    have h1 : 1 ≤ M ^ D := one_le_pow₀ hM1
    nlinarith only [hLcm.1, hM1p4, h1]
  have hLcm_s : tmLcmRange.spaceOf M ≤ 2 * 10 ^ 8 * M ^ D := by
    have h1 : 1 ≤ M ^ D := one_le_pow₀ hM1
    nlinarith only [hLcm.2, hMD, h1]
  have hMLen : (natEnc M).length ≤ M := le_trans (natEnc_length_le_self M) le_rfl
  let mLcm := TM2Spec.comp tmGbGetM tmLcmRange
  let mPair := TM2Spec.pair mLcm (TM2Spec.id (pairBitEnc nat2Enc nat2Enc))
  have hq1 : (natEnc q.1.1).length = M := hNlen
  have hLcmComp_t : mLcm.timeOf q ≤ 2 * (Cm * (100 ^ D * M ^ D)) + 8 * 10 ^ 19 * M ^ D + 200 * M ^ D := by
    have ht := tm2Spec_comp_timeOf tmGbGetM tmLcmRange q
    rw [hq1] at ht; exact le_trans (le_of_eq ht) (by omega)
  have hLcmComp_s : mLcm.spaceOf q ≤ Cm * (100 ^ D * M ^ D) + 2 * 10 ^ 8 * M ^ D + 100 * M ^ D := by
    have hs := tm2Spec_comp_spaceOf_le tmGbGetM tmLcmRange q
    rw [hq1] at hs; exact le_trans hs (by omega)
  have hPair_t : mPair.timeOf q ≤ 4 * (Cm * (100 ^ D * M ^ D)) + 16 * 10 ^ 19 * M ^ D + 1000 * M ^ D := by
    have ht := tm2Spec_pair_timeOf mLcm (TM2Spec.id (pairBitEnc nat2Enc nat2Enc)) q
    rw [tm2Spec_id_timeOf, hq1] at ht
    exact le_trans (le_of_eq ht) (by omega)
  have hPair_s : mPair.spaceOf q ≤ Cm * (100 ^ D * M ^ D) + 2 * 10 ^ 8 * M ^ D + 500 * M ^ D := by
    have hs := tm2Spec_pair_spaceOf_le mLcm (TM2Spec.id (pairBitEnc nat2Enc nat2Enc)) q
    rw [tm2Spec_id_spaceOf, hq1] at hs
    exact le_trans hs (by omega)
  have hKeq : K * M ^ D = 20 * (Cm * (100 ^ D * M ^ D)) + 20 * (100 ^ D * M ^ D) +
      20 * (Cc * (100 ^ D * M ^ D)) + 20 * (100 ^ D * M ^ D) + 10 ^ 21 * M ^ D := by dsimp only [K]; ring
  have h100D : M ^ D ≤ 100 ^ D * M ^ D := Nat.le_mul_of_pos_left _ (one_le_pow₀ (by decide : 1 ≤ 100))
  have hMidL' : (pairBitEnc natEnc (pairBitEnc nat2Enc nat2Enc) (lcmRange M, q)).length ≤ 15 * M + 20 := hMidL
  have hOutS' : (natEnc (smallRootPeelGoldbach (lcmRange M) q.1.1 q.1.2 q.2.1 q.2.2)).length ≤
      tmGbPeelCore.spaceOf (lcmRange M, q) := hOutS
  change (TM2Spec.comp mPair tmGbPeelCore).timeOf q ≤ K * M ^ D ∧
    (TM2Spec.comp mPair tmGbPeelCore).spaceOf q ≤ K * M ^ D
  constructor
  · have ht := tm2Spec_comp_timeOf mPair tmGbPeelCore q
    dsimp only [_root_.id] at ht; rw [hq1] at ht
    exact le_trans (le_of_eq ht) (by omega)
  · have hs := tm2Spec_comp_spaceOf_le mPair tmGbPeelCore q
    dsimp only [_root_.id] at hs; rw [hq1] at hs
    exact le_trans hs (by omega)

attribute [irreducible] tmSmallRootPeelGoldbach

end PrimeDirichletTM2.TM2.AffineCounting
