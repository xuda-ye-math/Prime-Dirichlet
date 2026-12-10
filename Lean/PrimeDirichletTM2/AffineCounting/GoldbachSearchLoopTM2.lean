import PrimeDirichletTM2.AffineCounting.GoldbachMobiusTM2
import PrimeDirichletTM2.AffineCounting.Cor5FixedCountTM2

/-!
# Binary Search Loop on `[2, ⌊N / 2⌋]` for Corollary 6 (`GoldbachSearchLoopTM2`)

Builds the `O(M)`-iteration deterministic `FinTM2` binary search loop `tmGoldbachSearchLoop`
finding the least `p ∈ [2, ⌊N / 2⌋]` with `0 < goldbachPrefix x.N p` (whenever `0 < goldbachCount x.N`),
using `tmGoldbachPrefixCore` from `GoldbachMobiusTM2` and the reusable binary-search lemmas from
`Cor5FixedCountTM2`.
-/

open Turing Computability StateTransition BigOperators Finset
open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Binary Search State, Step Function, and Correctness -/

/-- Binary search state `(x, (lo, hi))` with `2 ≤ lo ≤ hi ≤ x.N / 2`. -/
abbrev GoldbachSearchState :=
  { s : EvenGe4 × (ℕ × ℕ) // 2 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 ∧ s.2.2 ≤ s.1.N / 2 }

def gbStateEnc (s : GoldbachSearchState) : List Bool :=
  nat3Enc (s.val.1.N, (s.val.2.1, s.val.2.2))

lemma gbStateEnc_length_le (s : GoldbachSearchState) :
    (gbStateEnc s).length ≤ 6 * s.val.1.M + 6 := by
  have hNL : (natEnc s.val.1.N).length = s.val.1.M :=
    natEnc_length_eq_bitLen (by have := s.val.1.hN; omega)
  have hlo : (natEnc s.val.2.1).length ≤ s.val.1.M :=
    hNL ▸ natEnc_length_mono (le_trans (le_trans s.property.2.1 s.property.2.2) (Nat.div_le_self _ _))
  have hhi : (natEnc s.val.2.2).length ≤ s.val.1.M :=
    hNL ▸ natEnc_length_mono (le_trans s.property.2.2 (Nat.div_le_self _ _))
  unfold gbStateEnc; rw [BTNEngine.nat3Enc_len]; dsimp only; omega

/-- Midpoint `GoldbachPrefixInput` `(x.N, (lo + hi) / 2)` (always valid for `GoldbachSearchState`). -/
def gbMidInput (s : GoldbachSearchState) : GoldbachPrefixInput :=
  ⟨s.val.1.N, (s.val.2.1 + s.val.2.2) / 2, s.val.1.hN, s.val.1.hEven,
    by have := s.property.1; have := s.property.2.1; omega,
    by have := s.property.2.1; have := s.property.2.2; omega⟩

def gbLeft (s : GoldbachSearchState) : GoldbachSearchState :=
  ⟨(s.val.1, (s.val.2.1, (s.val.2.1 + s.val.2.2) / 2)),
    ⟨s.property.1,
     by dsimp only; have := s.property.2.1; omega,
     by dsimp only; have := s.property.2.1; have := s.property.2.2; omega⟩⟩

def gbRight (s : GoldbachSearchState) (hlt : s.val.2.1 < s.val.2.2) : GoldbachSearchState :=
  ⟨(s.val.1, ((s.val.2.1 + s.val.2.2) / 2 + 1, s.val.2.2)),
    ⟨by dsimp only; have := s.property.1; have := s.property.2.1; omega,
     by dsimp only; omega,
     s.property.2.2⟩⟩

noncomputable def gbStepFn (s : GoldbachSearchState) : GoldbachSearchState ⊕ ℕ :=
  if hle : s.val.2.2 ≤ s.val.2.1 then
    Sum.inr s.val.2.1
  else
    if 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2) then
      Sum.inl (gbLeft s)
    else
      Sum.inl (gbRight s (by omega))

noncomputable def gbFinal (s : GoldbachSearchState) : ℕ :=
  if hle : s.val.2.2 ≤ s.val.2.1 then s.val.2.1
  else
    if 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2) then
      gbFinal (gbLeft s)
    else
      gbFinal (gbRight s (by omega))
termination_by binSearchMeas s.val.2.1 s.val.2.2
decreasing_by
  · dsimp only [gbLeft]; exact binSearchMeas_left_lt (by omega)
  · dsimp only [gbRight]; exact binSearchMeas_right_lt (by omega)

lemma gbFinal_bounds (s : GoldbachSearchState) :
    2 ≤ gbFinal s ∧ gbFinal s ≤ s.val.1.N / 2 := by
  induction hk : binSearchMeas s.val.2.1 s.val.2.2 using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    unfold gbFinal
    by_cases hle : s.val.2.2 ≤ s.val.2.1
    · simp only [hle, ↓reduceDIte]
      exact ⟨s.property.1, le_trans s.property.2.1 s.property.2.2⟩
    · simp only [hle, ↓reduceDIte]
      by_cases hpos : 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [hpos, ↓reduceIte]
        exact ih _ (by rw [← hk]; dsimp only [gbLeft]; exact binSearchMeas_left_lt (by omega)) (gbLeft s) rfl
      · simp only [hpos, ↓reduceIte]
        exact ih _ (by rw [← hk]; dsimp only [gbRight]; exact binSearchMeas_right_lt (by omega)) (gbRight s (by omega)) rfl

lemma gbFinal_spec (s : GoldbachSearchState)
    (hlo : goldbachPrefix s.val.1.N (s.val.2.1 - 1) = 0)
    (hhi : 0 < goldbachPrefix s.val.1.N s.val.2.2) :
    2 ≤ gbFinal s ∧ gbFinal s ≤ s.val.1.N / 2 ∧
    goldbachPrefix s.val.1.N (gbFinal s - 1) = 0 ∧
    0 < goldbachPrefix s.val.1.N (gbFinal s) := by
  induction hk : binSearchMeas s.val.2.1 s.val.2.2 using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    unfold gbFinal
    by_cases hle : s.val.2.2 ≤ s.val.2.1
    · simp only [hle, ↓reduceDIte]
      have heq : s.val.2.1 = s.val.2.2 := by have := s.property.2.1; omega
      exact ⟨s.property.1, le_trans s.property.2.1 s.property.2.2, hlo, heq ▸ hhi⟩
    · simp only [hle, ↓reduceDIte]
      by_cases hpos : 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [hpos, ↓reduceIte]
        exact ih _ (by rw [← hk]; dsimp only [gbLeft]; exact binSearchMeas_left_lt (by omega)) (gbLeft s) hlo hpos rfl
      · simp only [hpos, ↓reduceIte]
        have hlo' : goldbachPrefix (gbRight s (by omega)).val.1.N
            ((gbRight s (by omega)).val.2.1 - 1) = 0 := by
          dsimp only [gbRight]; rw [Nat.add_sub_cancel]; omega
        exact ih _ (by rw [← hk]; dsimp only [gbRight]; exact binSearchMeas_right_lt (by omega)) (gbRight s (by omega)) hlo' hhi rfl

/-! ## Section 2: Step Machine `tmGbStep` and Bounded Loop `tmGoldbachSearchLoop` -/

private noncomputable def ptmGbMidPair :
    PTM2 nat3Enc nat2Enc (fun p => (p.1, (p.2.1 + p.2.2) / 2)) :=
  let mN := PTM2.fst natEnc nat2Enc
  let mLo := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mHi := (PTM2.snd natEnc nat2Enc).comp (PTM2.snd natEnc natEnc)
  let mMid := (((mLo.pair mHi).comp PTM2.natAdd).pair (PTM2.const nat3Enc natEnc 2)).comp PTM2.natDiv
  mN.pair mMid

private noncomputable def tmGbMidPairRaw := ptmGbMidPair.spec
private lemma polyTM2_gbMidPairRaw : PolyTM2 tmGbMidPairRaw := ptmGbMidPair.poly
attribute [irreducible] tmGbMidPairRaw

private noncomputable def tmGbMidKey : TM2Spec gbStateEnc gmbKeyEnc gbMidInput :=
  tmGbMidPairRaw.pullback (fun s : GoldbachSearchState => (s.val.1.N, (s.val.2.1, s.val.2.2)))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmGbMidKey_poly :
    ∃ C d : ℕ, ∀ s : GoldbachSearchState,
      tmGbMidKey.timeOf s ≤ C * s.val.1.M ^ d ∧ tmGbMidKey.spaceOf s ≤ C * s.val.1.M ^ d := by
  rcases polyTM2_gbMidPairRaw with ⟨C, d, hC⟩
  set D := max d 1
  refine ⟨C * 10 ^ D, D, fun s => ?_⟩
  have hM3 : 3 ≤ s.val.1.M := evenGe4_M_ge_3 s.val.1
  have hL := gbStateEnc_length_le s
  have hp : ((gbStateEnc s).length + 1) ^ d ≤ 10 ^ D * s.val.1.M ^ D := by
    calc _ ≤ (10 * s.val.1.M) ^ d := Nat.pow_le_pow_left (by omega) d
      _ ≤ (10 * s.val.1.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 10 ^ D * s.val.1.M ^ D := Nat.mul_pow 10 _ D
  have hs := hC (s.val.1.N, (s.val.2.1, s.val.2.2))
  exact ⟨le_trans hs.1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp),
         le_trans hs.2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hp)⟩
attribute [irreducible] tmGbMidKey

private noncomputable def ptmGbUpdate :
    PTM2 (pairBitEnc nat3Enc natEnc) (sumBitEnc nat3Enc natEnc)
      (fun p =>
        let N := p.1.1; let lo := p.1.2.1; let hi := p.1.2.2; let cnt := p.2
        if hi ≤ lo then Sum.inr lo
        else if 0 < cnt then Sum.inl (N, (lo, (lo + hi) / 2))
        else Sum.inl (N, ((lo + hi) / 2 + 1, hi))) :=
  let mS := PTM2.fst nat3Enc natEnc
  let mCnt := PTM2.snd nat3Enc natEnc
  let mN := mS.comp (PTM2.fst natEnc nat2Enc)
  let mLo := (mS.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mHi := (mS.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mMid := (((mLo.pair mHi).comp PTM2.natAdd).pair (PTM2.const _ natEnc 2)).comp PTM2.natDiv
  let mDone := (mHi.pair mLo).comp PTM2.natLe
  let mPos := ((PTM2.const _ natEnc 0).pair mCnt).comp PTM2.natLt
  let mInr := mLo.comp (PTM2.inr nat3Enc natEnc)
  let mLeft := (mN.pair (mLo.pair mMid)).comp (PTM2.inl nat3Enc natEnc)
  let mRight := (mN.pair ((mMid.comp (PTM2.addConst 1)).pair mHi)).comp (PTM2.inl nat3Enc natEnc)
  let mBranch := PTM2.cond mPos mLeft mRight
  (PTM2.cond mDone mInr mBranch).weaken (fun p => by
    dsimp only
    by_cases h1 : p.1.2.2 ≤ p.1.2.1
    · simp [h1]
    · by_cases h2 : 0 < p.2 <;> simp [h1, h2])

private noncomputable def tmGbUpdateRaw := ptmGbUpdate.spec
private lemma polyTM2_gbUpdateRaw : PolyTM2 tmGbUpdateRaw := ptmGbUpdate.poly
attribute [irreducible] tmGbUpdateRaw

private noncomputable def tmGbUpdate :
    TM2Spec (pairBitEnc gbStateEnc natEnc) (sumBitEnc gbStateEnc natEnc)
      (fun p : GoldbachSearchState × ℕ =>
        if hle : p.1.val.2.2 ≤ p.1.val.2.1 then Sum.inr p.1.val.2.1
        else if 0 < p.2 then Sum.inl (gbLeft p.1)
        else Sum.inl (gbRight p.1 (by omega))) :=
  tmGbUpdateRaw.pullback (fun p : GoldbachSearchState × ℕ => ((p.1.val.1.N, (p.1.val.2.1, p.1.val.2.2)), p.2))
    (fun _ => rfl) (fun p => by
      dsimp only
      by_cases h1 : p.1.val.2.2 ≤ p.1.val.2.1
      · simp [h1, sumBitEnc]
      · by_cases h2 : 0 < p.2 <;> simp [h1, h2, sumBitEnc, gbStateEnc, gbLeft, gbRight])

private lemma tmGbUpdate_poly :
    ∃ C d : ℕ, ∀ p : GoldbachSearchState × ℕ,
      (natEnc p.2).length ≤ p.1.val.1.M + 1 →
      tmGbUpdate.timeOf p ≤ C * p.1.val.1.M ^ d ∧ tmGbUpdate.spaceOf p ≤ C * p.1.val.1.M ^ d := by
  rcases polyTM2_gbUpdateRaw with ⟨C, d, hC⟩
  set D := max d 1
  refine ⟨C * 30 ^ D, D, fun p hp => ?_⟩
  have hM3 : 3 ≤ p.1.val.1.M := evenGe4_M_ge_3 p.1.val.1
  have hS := gbStateEnc_length_le p.1
  have hIn : (pairBitEnc nat3Enc natEnc ((p.1.val.1.N, (p.1.val.2.1, p.1.val.2.2)), p.2)).length + 1 ≤
      30 * p.1.val.1.M := by
    rw [pairBitEnc_length]; dsimp only
    change 2 * (gbStateEnc p.1).length + 2 + (natEnc p.2).length + 1 ≤ _; omega
  have hpow : ((pairBitEnc nat3Enc natEnc ((p.1.val.1.N, (p.1.val.2.1, p.1.val.2.2)), p.2)).length + 1) ^ d ≤
      30 ^ D * p.1.val.1.M ^ D := by
    calc _ ≤ (30 * p.1.val.1.M) ^ d := Nat.pow_le_pow_left hIn d
      _ ≤ (30 * p.1.val.1.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 30 ^ D * p.1.val.1.M ^ D := Nat.mul_pow 30 _ D
  have h1 := hC ((p.1.val.1.N, (p.1.val.2.1, p.1.val.2.2)), p.2)
  exact ⟨le_trans h1.1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hpow),
         le_trans h1.2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hpow)⟩
attribute [irreducible] tmGbUpdate

private noncomputable def tmGbStep (ora : GoldbachEvalOracleTM2) :
    TM2Spec gbStateEnc (sumBitEnc gbStateEnc natEnc) gbStepFn :=
  let mMid := TM2Spec.comp tmGbMidKey (tmGoldbachPrefixCore ora)
  (TM2Spec.comp (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid) tmGbUpdate).pullback _root_.id
    (fun _ => rfl) (fun _ => rfl)

private lemma tmGbStep_bounds_exists (ora : GoldbachEvalOracleTM2) :
    ∃ At dt As ds : ℕ, ∀ s : GoldbachSearchState,
      ((tmGbStep ora).timeOf s : ℝ) ≤ (At : ℝ) * (s.val.1.M : ℝ) ^ dt *
        (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
      (tmGbStep ora).spaceOf s ≤ As * s.val.1.M ^ ds := by
  obtain ⟨Cm, dm, hCm⟩ := tmGbMidKey_poly
  obtain ⟨Cu, du, hCu⟩ := tmGbUpdate_poly
  obtain ⟨At, dt, As, ds, hCore⟩ := tmGoldbachPrefixCore_bounds ora
  set Dt := max (max (max dm du) dt) 1
  set Ds := max (max (max dm du) ds) 1
  set Kt := 8 * Cm + 8 * At + 2 * Cu + 1000
  set Ks := Cm + As + Cu + 500
  refine ⟨Kt, Dt, Ks, Ds, fun s => ?_⟩
  set M := s.val.1.M
  have hM3 : 3 ≤ M := evenGe4_M_ge_3 s.val.1
  have hM1 : 1 ≤ M := by omega
  have hStL : (gbStateEnc s).length ≤ 6 * M + 6 := gbStateEnc_length_le s
  have hMidL : (gmbKeyEnc (gbMidInput s)).length ≤ 3 * M + 4 := goldbachKey_length_le (gbMidInput s)
  have hCntL : (natEnc (goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length ≤ M + 1 :=
    natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N (gbMidInput s)) (le_of_lt (evenGe4_N_lt_two_pow s.val.1)))
  have hPairL : (pairBitEnc gbStateEnc natEnc (s, goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length ≤ 14 * M + 16 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (sumBitEnc gbStateEnc natEnc (gbStepFn s)).length ≤ 6 * M + 8 := by
    unfold gbStepFn
    by_cases h1 : s.val.2.2 ≤ s.val.2.1
    · simp only [h1, ↓reduceDIte, sumBitEnc, List.length_cons]
      have hNL : (natEnc s.val.1.N).length = M := natEnc_length_eq_bitLen (by have := s.val.1.hN; omega)
      have hlo : (natEnc s.val.2.1).length ≤ M :=
        hNL ▸ natEnc_length_mono (le_trans (le_trans s.property.2.1 s.property.2.2) (Nat.div_le_self _ _))
      omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [h2, ↓reduceIte, sumBitEnc, List.length_cons]
        have hL1 : (gbStateEnc (gbLeft s)).length ≤ 6 * M + 6 := gbStateEnc_length_le (gbLeft s)
        omega
      · simp only [h2, ↓reduceIte, sumBitEnc, List.length_cons]
        have hR1 : (gbStateEnc (gbRight s (by omega))).length ≤ 6 * M + 6 := gbStateEnc_length_le (gbRight s (by omega))
        omega
  set mMid := TM2Spec.comp tmGbMidKey (tmGoldbachPrefixCore ora)
  have hC := hCore (gbMidInput s)
  change ((tmGoldbachPrefixCore ora).timeOf (gbMidInput s) : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ dt *
      (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) ∧
    (tmGoldbachPrefixCore ora).spaceOf (gbMidInput s) ≤ As * M ^ ds at hC
  have hU := hCu (s, goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)) hCntL
  constructor
  · have hDt1 : 1 ≤ Dt := le_max_right _ _
    have hMDt : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDt1
    have hMt : tmGbMidKey.timeOf s ≤ Cm * M ^ Dt :=
      le_trans (hCm s).1 (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_right hM1 (by dsimp only [Dt]; omega)))
    have hUt : tmGbUpdate.timeOf _ ≤ Cu * M ^ Dt :=
      le_trans hU.1 (Nat.mul_le_mul_left Cu (Nat.pow_le_pow_right hM1 (by dsimp only [Dt]; omega)))
    have ht1 : (tmGbStep ora).timeOf s =
        2 * (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid).timeOf s +
        2 * tmGbUpdate.timeOf (s, goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)) +
        4 * (gbStateEnc s).length +
        4 * (pairBitEnc gbStateEnc natEnc (s, goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length +
        4 * (sumBitEnc gbStateEnc natEnc (gbStepFn s)).length + 18 := by
      change (TM2Spec.comp (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid) tmGbUpdate).timeOf s = _
      rw [tm2Spec_comp_timeOf]; rfl
    have ht2 : (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid).timeOf s =
        2 * (TM2Spec.id gbStateEnc).timeOf s + 2 * mMid.timeOf s +
        6 * (gbStateEnc s).length + 4 * (gbStateEnc s).length +
        4 * (natEnc (goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length + 22 := by
      rw [tm2Spec_pair_timeOf]; rfl
    have ht3 : mMid.timeOf s =
        2 * tmGbMidKey.timeOf s + 2 * (tmGoldbachPrefixCore ora).timeOf (gbMidInput s) +
        4 * (gbStateEnc s).length + 4 * (gmbKeyEnc (gbMidInput s)).length +
        4 * (natEnc (goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length + 18 := by
      dsimp only [mMid]; rw [tm2Spec_comp_timeOf]; rfl
    have hId_t : (TM2Spec.id gbStateEnc).timeOf s ≤ 4 * (gbStateEnc s).length + 8 := by
      rw [tm2Spec_id_timeOf]; omega
    have hNat : (tmGbStep ora).timeOf s ≤
        8 * (tmGoldbachPrefixCore ora).timeOf (gbMidInput s) +
        (8 * Cm + 2 * Cu + 900) * M ^ Dt := by
      have hr : (8 * Cm + 2 * Cu + 900) * M ^ Dt = 8 * (Cm * M ^ Dt) + 2 * (Cu * M ^ Dt) + 900 * M ^ Dt := by ring
      omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hCR : ((tmGoldbachPrefixCore ora).timeOf (gbMidInput s) : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by
      have hp : (M : ℝ) ^ dt ≤ (M : ℝ) ^ Dt := pow_le_pow_right₀ (by exact_mod_cast hM1) (by dsimp only [Dt]; omega)
      exact le_trans hC.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (le_trans zero_le_one hE1))
    have hNatR : ((tmGbStep ora).timeOf s : ℝ) ≤
        8 * ((tmGoldbachPrefixCore ora).timeOf (gbMidInput s) : ℝ) +
        ((8 * Cm + 2 * Cu + 900 : ℕ) : ℝ) * (M : ℝ) ^ Dt := by
      have hcast := Nat.cast_le (α := ℝ).mpr hNat
      push_cast at hcast ⊢; linarith only [hcast]
    have hPolR : ((8 * Cm + 2 * Cu + 900 : ℕ) : ℝ) * (M : ℝ) ^ Dt ≤
        ((8 * Cm + 2 * Cu + 900 : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hE1
    have hKtR : (Kt : ℝ) * (M : ℝ) ^ Dt * E =
        (8 * (At : ℝ) + ((8 * Cm + 2 * Cu + 900 : ℕ) : ℝ) + 100) * ((M : ℝ) ^ Dt * E) := by
      dsimp only [Kt]; push_cast; ring
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one hE1)
    linarith only [hNatR, hCR, hPolR, hKtR, hPos]
  · have hDs1 : 1 ≤ Ds := le_max_right _ _
    have hMDs : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hDs1
    have hMs : tmGbMidKey.spaceOf s ≤ Cm * M ^ Ds :=
      le_trans (hCm s).2 (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hUs : tmGbUpdate.spaceOf _ ≤ Cu * M ^ Ds :=
      le_trans hU.2 (Nat.mul_le_mul_left Cu (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hCs : (tmGoldbachPrefixCore ora).spaceOf (gbMidInput s) ≤ As * M ^ Ds :=
      le_trans hC.2 (Nat.mul_le_mul_left As (Nat.pow_le_pow_right hM1 (by dsimp only [Ds]; omega)))
    have hs1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid) tmGbUpdate s
    have hs2 := tm2Spec_pair_spaceOf_le (TM2Spec.id gbStateEnc) mMid s
    have hs3 := tm2Spec_comp_spaceOf_le tmGbMidKey (tmGoldbachPrefixCore ora) s
    have hId_s : (TM2Spec.id gbStateEnc).spaceOf s = 3 * (gbStateEnc s).length + 1 := tm2Spec_id_spaceOf _ _
    have hKs : Ks * M ^ Ds = Cm * M ^ Ds + As * M ^ Ds + Cu * M ^ Ds + 500 * M ^ Ds := by dsimp only [Ks]; ring
    change (TM2Spec.comp (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid) tmGbUpdate).spaceOf s ≤ _
    change _ ≤ (TM2Spec.pair (TM2Spec.id gbStateEnc) mMid).spaceOf s +
        tmGbUpdate.spaceOf (s, goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)) +
        2 * (gbStateEnc s).length +
        (pairBitEnc gbStateEnc natEnc (s, goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length +
        2 * (sumBitEnc gbStateEnc natEnc (gbStepFn s)).length + 1 at hs1
    change _ ≤ (TM2Spec.id gbStateEnc).spaceOf s + mMid.spaceOf s +
        3 * (gbStateEnc s).length + 3 * (gbStateEnc s).length +
        2 * (natEnc (goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length + 3 at hs2
    change mMid.spaceOf s ≤ tmGbMidKey.spaceOf s + (tmGoldbachPrefixCore ora).spaceOf (gbMidInput s) +
        2 * (gbStateEnc s).length + (gmbKeyEnc (gbMidInput s)).length +
        2 * (natEnc (goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2))).length + 1 at hs3
    omega

noncomputable def gbStepAt (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (tmGbStep_bounds_exists ora)
noncomputable def gbStepDt (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (Classical.choose_spec (tmGbStep_bounds_exists ora))
noncomputable def gbStepAs (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (tmGbStep_bounds_exists ora)))
noncomputable def gbStepDs (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (tmGbStep_bounds_exists ora))))

lemma tmGbStep_spec (ora : GoldbachEvalOracleTM2) (s : GoldbachSearchState) :
    ((tmGbStep ora).timeOf s : ℝ) ≤ (gbStepAt ora : ℝ) * (s.val.1.M : ℝ) ^ gbStepDt ora *
      (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
    (tmGbStep ora).spaceOf s ≤ gbStepAs ora * s.val.1.M ^ gbStepDs ora :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (tmGbStep_bounds_exists ora)))) s

attribute [irreducible] tmGbStep

noncomputable def gbLoopStepT (ora : GoldbachEvalOracleTM2) (s0 : GoldbachSearchState) : ℕ :=
  6 * expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) s0.val.1.M + 80 * s0.val.1.M + 80

noncomputable def gbLoopStepS (ora : GoldbachEvalOracleTM2) (s0 : GoldbachSearchState) : ℕ :=
  gbStepAs ora * s0.val.1.M ^ gbStepDs ora + 40 * s0.val.1.M + 40

/-- Bounded `O(M)`-iteration binary search loop on `[2, ⌊N / 2⌋]`. -/
noncomputable def tmGoldbachSearchLoop (ora : GoldbachEvalOracleTM2) :
    TM2Spec gbStateEnc natEnc gbFinal :=
  tmLoopBounded gbFinal (tmGbStep ora)
    (fun s0 => (s0.val.1.M + 1) * gbLoopStepT ora s0)
    (fun s0 => gbLoopStepS ora s0)
    (fun s0 => by
      set M := s0.val.1.M
      have hM3 : 3 ≤ M := evenGe4_M_ge_3 s0.val.1
      have hMeas0 : binSearchMeas s0.val.2.1 s0.val.2.2 ≤ M := by
        refine binSearchMeas_le_of_lt_two_pow ?_
        have h1 : s0.val.2.2 ≤ s0.val.1.N / 2 := s0.property.2.2
        have h2 : s0.val.1.N < 2 ^ M := evenGe4_N_lt_two_pow s0.val.1
        omega
      exact loopTrace_of_measure_le (step := gbStepFn)
        (I := fun s : GoldbachSearchState => s.val.1 = s0.val.1)
        (Φ := fun s : GoldbachSearchState => binSearchMeas s.val.2.1 s.val.2.2)
        gbFinal (M + 1) (gbLoopStepT ora s0) (gbLoopStepS ora s0)
        (fun s hx => by
          have hMs : s.val.1.M = M := by rw [hx]
          have hStL : (gbStateEnc s).length ≤ 6 * M + 6 := by rw [← hMs]; exact gbStateEnc_length_le s
          have hOutL : (match gbStepFn s with
              | .inl x' => (gbStateEnc x').length
              | .inr b => (natEnc b).length) ≤ 6 * M + 6 := by
            unfold gbStepFn
            by_cases h1 : s.val.2.2 ≤ s.val.2.1
            · simp only [h1, ↓reduceDIte]
              have hNL : (natEnc s.val.1.N).length = s.val.1.M := natEnc_length_eq_bitLen (by have := s.val.1.hN; omega)
              have hlo : (natEnc s.val.2.1).length ≤ M := by
                rw [← hMs, ← hNL]
                exact natEnc_length_mono (le_trans (le_trans s.property.2.1 s.property.2.2) (Nat.div_le_self _ _))
              omega
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)
              · simp only [h2, ↓reduceIte]
                have hL1 : (gbStateEnc (gbLeft s)).length ≤ 6 * M + 6 := by
                  have := gbStateEnc_length_le (gbLeft s); rw [show (gbLeft s).val.1.M = M from hMs] at this; exact this
                omega
              · simp only [h2, ↓reduceIte]
                have hR1 : (gbStateEnc (gbRight s (by omega))).length ≤ 6 * M + 6 := by
                  have := gbStateEnc_length_le (gbRight s (by omega)); rw [show (gbRight s (by omega)).val.1.M = M from hMs] at this; exact this
                omega
          have hStep := tmGbStep_spec ora s
          rw [hMs] at hStep
          have hStepT : (tmGbStep ora).timeOf s ≤ expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M := by
            have h1 : ((tmGbStep ora).timeOf s : ℝ) ≤ (expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M : ℝ) := by
              unfold expBudget
              have hc := Nat.le_ceil ((gbStepAt ora : ℝ) * (M : ℝ) ^ gbStepDt ora *
                (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
              push_cast; linarith only [hStep.1, hc]
            exact Nat.cast_le.mp h1
          have hTdef : gbLoopStepT ora s0 =
              6 * expBudget ora.c_t (gbStepAt ora) (gbStepDt ora) M + 80 * M + 80 := rfl
          have hSdef : gbLoopStepS ora s0 = gbStepAs ora * M ^ gbStepDs ora + 40 * M + 40 := rfl
          refine ⟨by cases hst : gbStepFn s <;> rw [hst] at hOutL <;> dsimp only at hOutL ⊢ <;> omega,
            by cases hst : gbStepFn s <;> rw [hst] at hOutL <;> dsimp only at hOutL ⊢ <;> omega, ?_⟩
          unfold gbStepFn
          by_cases hle : s.val.2.2 ≤ s.val.2.1
          · simp only [hle, ↓reduceDIte]; unfold gbFinal; simp only [hle, ↓reduceDIte]
          · simp only [hle, ↓reduceDIte]
            by_cases hpos : 0 < goldbachPrefix s.val.1.N ((s.val.2.1 + s.val.2.2) / 2)
            · simp only [hpos, ↓reduceIte]
              refine ⟨hx, ?_, by dsimp only [gbLeft]; exact binSearchMeas_left_lt (by omega)⟩
              conv_rhs => unfold gbFinal
              simp only [hle, ↓reduceDIte, hpos, ↓reduceIte]
            · simp only [hpos, ↓reduceIte]
              refine ⟨hx, ?_, by dsimp only [gbRight]; exact binSearchMeas_right_lt (by omega)⟩
              conv_rhs => unfold gbFinal
              simp only [hle, ↓reduceDIte, hpos, ↓reduceIte])
        s0 rfl (by omega))

lemma tmGoldbachSearchLoop_timeOf (ora : GoldbachEvalOracleTM2) (s0 : GoldbachSearchState) :
    (tmGoldbachSearchLoop ora).timeOf s0 =
      (s0.val.1.M + 1) * gbLoopStepT ora s0 +
      4 * (gbStateEnc s0).length + 4 * (natEnc (gbFinal s0)).length + 14 := by
  dsimp only [tmGoldbachSearchLoop]; rw [tmLoopBounded_timeOf]; ring

lemma tmGoldbachSearchLoop_spaceOf (ora : GoldbachEvalOracleTM2) (s0 : GoldbachSearchState) :
    (tmGoldbachSearchLoop ora).spaceOf s0 =
      max (gbLoopStepS ora s0) (max (gbStateEnc s0).length (natEnc (gbFinal s0)).length) +
      1 + (gbStateEnc s0).length + (natEnc (gbFinal s0)).length := by
  dsimp only [tmGoldbachSearchLoop]; rw [tmLoopBounded_spaceOf]

attribute [irreducible] tmGoldbachSearchLoop

end PrimeDirichletTM2.TM2.AffineCounting
