import PrimeDirichletTM2.QuadratureMath.F30AndMobius
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.AffineCounting.SubexpBoundsTM2

/-!
# Primitive Base/Exponent Extraction & Single-Coordinate Small-Root Factor (`SmallRootCoreTM2`)

Core deterministic `FinTM2` (`PTM2`) subroutines for Lemma 11 and Goldbach small-root peeling (`S_0`):

1. `primBaseExp (m : ℕ) : ℕ × ℕ` and `tmPrimBaseExp : TM2Spec natEnc nat2Enc primBaseExp`:
   Scans exponents `e = |m|, ..., 2` via `tmIntRoot` and `tmNatPowCapped` in `poly(|m| + 1)`
   time and space to extract the unique maximal-exponent representation `m = b ^ ν` (`2 ≤ b`,
   `1 ≤ ν`) for every `m ≥ 2`, proving `IsPrimePow m ↔ b.Prime` and `IsPrimePow m → primePowExp m = ν`.
2. `smallRootCoordFactor (L j : ℕ) (z : ℤ) : ℕ` and `tmSmallRootCoordFactor`:
   Checks `z ≥ 2` first, runs `tmPrimBaseExp`, tests `b.Prime` via `tmAksIsPrimeUncond`, checks
   `j ∣ ν`, and returns `L / (ν / j)` (else `0`) in `poly(|L| + |j| + |z| + 1)` time and space.
   Proves the exact rational identity `smallRootCoordFactor_cast_rat` against
   `(L_M M : ℚ) * vonMangoldtDivLogRat (rootOf z j)`.
3. `listMemNat` and `tmListMemNat`: `poly`-time/space `FinTM2` membership test on `List ℕ` for
   deduplicating small-root candidates.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Primitive Base and Maximal Exponent (`primBaseExp`, `tmPrimBaseExp`) -/

/-- Scan exponents `e` downward to `2`, returning `(intRoot m e, e)` at the largest `e ≥ 2`
with `b ≥ 2` and `b ^ e = m`, or `(m, 1)` if no such `e` exists. -/
def primBaseExpLoop (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m, 1)
  | 1 => (m, 1)
  | e + 2 =>
    let b := intRoot m (e + 2)
    if decide (2 ≤ b) && decide (min (b ^ (e + 2)) (m + 1) = m) then (b, e + 2)
    else primBaseExpLoop m (e + 1)

/-- Primitive base and maximal exponent `(b, ν)` of `m` (scanning from `(natEnc m).length` down to `1`). -/
def primBaseExp (m : ℕ) : ℕ × ℕ :=
  primBaseExpLoop m (natEnc m).length

private lemma primBaseExpLoop_spec (m e : ℕ) (hm : 2 ≤ m) :
    let res := primBaseExpLoop m e
    2 ≤ res.1 ∧ 1 ≤ res.2 ∧ res.1 ^ res.2 = m ∧
    (∀ b' ν', 2 ≤ b' → 1 ≤ ν' → ν' ≤ e → b' ^ ν' = m → ν' ≤ res.2) := by
  induction e with
  | zero =>
    dsimp only [primBaseExpLoop]
    refine ⟨hm, le_rfl, pow_one m, fun _ _ _ h1 h0 _ => by omega⟩
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [primBaseExpLoop]
      refine ⟨hm, le_rfl, pow_one m, fun _ _ _ h1 hle _ => by omega⟩
    | succ d =>
      dsimp only [primBaseExpLoop]
      set b := intRoot m (d + 2)
      by_cases hit : (decide (2 ≤ b) && decide (min (b ^ (d + 2)) (m + 1) = m)) = true
      · simp only [hit, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
        refine ⟨hit.1, by omega, by omega, fun _ _ _ _ hle _ => hle⟩
      · have hhitF : (decide (2 ≤ b) && decide (min (b ^ (d + 2)) (m + 1) = m)) = false :=
          Bool.eq_false_iff.mpr hit
        simp only [hhitF, Bool.false_eq_true, ↓reduceIte]
        rcases ih with ⟨h1, h2, h3, hmax⟩
        refine ⟨h1, h2, h3, fun b' ν' hb' hν1 hνle hpow => ?_⟩
        by_cases heq : ν' = d + 2
        · subst heq
          have hr : intRoot m (d + 2) = b' :=
            intRoot_unique (by omega) (le_of_eq hpow)
              (by rw [← hpow]; exact Nat.pow_lt_pow_left (by omega) (by omega))
          have htrue : (decide (2 ≤ b) && decide (min (b ^ (d + 2)) (m + 1) = m)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, b, hr, hpow]
            exact ⟨hb', by omega⟩
          exact absurd htrue hit
        · exact hmax b' ν' hb' hν1 (by omega) hpow

private lemma pow_eq_of_primePow_base {p b k ν : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hν : 1 ≤ ν)
    (hmax : k ≤ ν) (heq : p ^ k = b ^ ν) : b = p ∧ ν = k := by
  have hpdvd : p ∣ b ^ ν := by rw [← heq]; exact dvd_pow_self p (by omega)
  have hpb : p ∣ b := hp.dvd_of_dvd_pow hpdvd
  rcases hpb with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_pow (by omega : ν ≠ 0)] at heq
    have := Nat.pos_of_ne_zero (pow_ne_zero k hp.ne_zero)
    omega
  have hle_pow : p ^ ν ≤ p ^ k := by
    rw [heq, mul_pow]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero ν ht0))
  have hνk : ν ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow
  have hkeq : ν = k := by omega
  subst hkeq
  have hmul : p ^ ν * 1 = p ^ ν * t ^ ν := by
    rw [mul_one, ← mul_pow]; exact heq
  have htpow : t ^ ν = 1 :=
    (Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero ν hp.ne_zero)) hmul).symm
  have ht_eq : t = 1 := by
    by_contra hne
    have ht2 : 2 ≤ t := by omega
    have : 2 ≤ t ^ ν := le_trans ht2 (Nat.le_self_pow (by omega) t)
    omega
  subst ht_eq
  exact ⟨mul_one p, rfl⟩

/-- Complete mathematical specification of `primBaseExp m` for `m ≥ 2`. -/
theorem primBaseExp_spec {m : ℕ} (hm : 2 ≤ m) :
    let res := primBaseExp m
    2 ≤ res.1 ∧ 1 ≤ res.2 ∧ res.1 ^ res.2 = m ∧
    (∀ b' ν', 2 ≤ b' → 1 ≤ ν' → b' ^ ν' = m → ν' ≤ res.2) ∧
    (IsPrimePow m ↔ res.1.Prime) ∧
    (IsPrimePow m → primePowExp m = res.2) := by
  dsimp only [primBaseExp]
  rcases primBaseExpLoop_spec m (natEnc m).length hm with ⟨hb2, hν1, hpow, hmax0⟩
  set b := (primBaseExpLoop m (natEnc m).length).1
  set ν := (primBaseExpLoop m (natEnc m).length).2
  have hmax : ∀ b' ν', 2 ≤ b' → 1 ≤ ν' → b' ^ ν' = m → ν' ≤ ν := by
    intro b' ν' hb' hν' heq
    have hνle : ν' ≤ (natEnc m).length := by
      have hlt : 2 ^ ν' < 2 ^ (natEnc m).length := by
        calc 2 ^ ν' ≤ b' ^ ν' := Nat.pow_le_pow_left hb' ν'
          _ = m := heq
          _ < 2 ^ (natEnc m).length := lt_two_pow_natEnc_length m
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
    exact hmax0 b' ν' hb' hν' hνle heq
  have hipp : IsPrimePow m ↔ b.Prime := by
    constructor
    · intro hpp
      obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff m).mp hpp
      have hk_le : k ≤ ν := hmax p k hp.two_le hk hpk
      have hbp := pow_eq_of_primePow_base hp hk hν1 hk_le (hpk.trans hpow.symm)
      rw [hbp.1]; exact hp
    · intro hbp
      rw [← hpow]; exact hbp.isPrimePow.pow (by omega)
  have hexp : IsPrimePow m → primePowExp m = ν := by
    intro hpp
    have hbp : b.Prime := hipp.mp hpp
    rw [← hpow]
    exact primePowExp_prime_pow hbp hν1
  exact ⟨hb2, hν1, hpow, hmax, hipp, hexp⟩

private abbrev PrimState := { s : ℕ × ℕ // s.2 ≤ (natEnc s.1).length }
private def primStateEnc (s : PrimState) : List Bool := nat2Enc s.val

private def primStepRaw (s : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if decide (s.2 ≤ 1) then .inr (s.1, 1)
  else
    let b := intRoot s.1 s.2
    if decide (2 ≤ b) && decide (min (b ^ s.2) (s.1 + 1) = s.1) then .inr (b, s.2)
    else .inl (s.1, s.2 - 1)

private def primStepState (s : PrimState) : PrimState ⊕ (ℕ × ℕ) :=
  if decide (s.val.2 ≤ 1) then .inr (s.val.1, 1)
  else
    let b := intRoot s.val.1 s.val.2
    if decide (2 ≤ b) && decide (min (b ^ s.val.2) (s.val.1 + 1) = s.val.1) then .inr (b, s.val.2)
    else .inl ⟨(s.val.1, s.val.2 - 1), le_trans (Nat.sub_le _ _) s.property⟩

private lemma primStepState_enc (s : PrimState) :
    sumBitEnc primStateEnc nat2Enc (primStepState s) =
    sumBitEnc nat2Enc nat2Enc (primStepRaw s.val) := by
  unfold primStepState primStepRaw
  dsimp only
  split_ifs <;> rfl

private noncomputable def ptmPrimStepRaw : PTM2 nat2Enc (sumBitEnc nat2Enc nat2Enc) primStepRaw :=
  let mM := PTM2.fst natEnc natEnc
  let mE := PTM2.snd natEnc natEnc
  let mB := (mM.pair mE).comp ptmIntRoot
  let mPow := (mB.pair (mE.pair mM)).comp ptmNatPowCapped
  let mHit := (((PTM2.const nat2Enc natEnc 2).pair mB).comp PTM2.natLe).pair
    ((mPow.pair mM).comp PTM2.natEq) |>.comp PTM2.boolAnd
  let mLe1 := (mE.pair (PTM2.const nat2Enc natEnc 1)).comp PTM2.natLe
  let mRet1 := (mM.pair (PTM2.const nat2Enc natEnc 1)).comp (PTM2.inr nat2Enc nat2Enc)
  let mRetHit := (mB.pair mE).comp (PTM2.inr nat2Enc nat2Enc)
  let mCont := (mM.pair (mE.comp (PTM2.subConst 1))).comp (PTM2.inl nat2Enc nat2Enc)
  (mLe1.cond mRet1 (mHit.cond mRetHit mCont)).weaken (fun _ => rfl)

private noncomputable def tmPrimStepRaw : TM2Spec nat2Enc (sumBitEnc nat2Enc nat2Enc) primStepRaw :=
  ptmPrimStepRaw.spec
private lemma polyTM2_primStepRaw : PolyTM2 tmPrimStepRaw := ptmPrimStepRaw.poly
attribute [irreducible] tmPrimStepRaw

private noncomputable def ptmPrimStepState :
    PTM2 primStateEnc (sumBitEnc primStateEnc nat2Enc) primStepState :=
  ⟨{ tm := tmPrimStepRaw.tm
     inputAlphabet := tmPrimStepRaw.inputAlphabet
     outputAlphabet := tmPrimStepRaw.outputAlphabet
     timeOf := fun s => tmPrimStepRaw.timeOf s.val
     spaceOf := fun s => tmPrimStepRaw.spaceOf s.val
     runs := fun s => by rw [primStepState_enc s]; exact tmPrimStepRaw.runs s.val },
   by
     rcases polyTM2_primStepRaw with ⟨C, d, hC⟩
     exact ⟨C, d, fun s => hC s.val⟩⟩

private noncomputable def ptmPrimLoopState :
    PTM2 primStateEnc nat2Enc (fun s => primBaseExpLoop s.val.1 s.val.2) :=
  PTM2.loop (fun s : PrimState => primBaseExpLoop s.val.1 s.val.2) ptmPrimStepState
    (fun s0 q => primBaseExpLoop q.val.1 q.val.2 = primBaseExpLoop s0.val.1 s0.val.2 ∧
      q.val.1 = s0.val.1 ∧ q.val.2 ≤ s0.val.2)
    (fun _ q => q.val.2)
    (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun s0 q ⟨hinv, hq1, hq2⟩ => by
      dsimp only [primStepState]
      by_cases h1 : q.val.2 ≤ 1
      · simp only [h1, decide_true, ↓reduceIte]
        have hbase : primBaseExpLoop q.val.1 q.val.2 = (q.val.1, 1) := by
          rcases q with ⟨⟨m, e⟩, _⟩; dsimp only at h1 ⊢
          match e, h1 with
          | 0, _ => rfl
          | 1, _ => rfl
        rw [← hinv, hbase]
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨d, hd⟩ : ∃ d, q.val.2 = d + 2 := ⟨q.val.2 - 2, by omega⟩
        by_cases hit : (decide (2 ≤ intRoot q.val.1 q.val.2) &&
            decide (min (intRoot q.val.1 q.val.2 ^ q.val.2) (q.val.1 + 1) = q.val.1)) = true
        · simp only [hit, ↓reduceIte]
          have hstep : primBaseExpLoop q.val.1 q.val.2 = (intRoot q.val.1 q.val.2, q.val.2) := by
            rw [hd]; dsimp only [primBaseExpLoop]; rw [← hd]; simp only [hit, ↓reduceIte]
          rw [← hinv, hstep]
        · have hhitF : (decide (2 ≤ intRoot q.val.1 q.val.2) &&
              decide (min (intRoot q.val.1 q.val.2 ^ q.val.2) (q.val.1 + 1) = q.val.1)) = false :=
            Bool.eq_false_iff.mpr hit
          simp only [hhitF, Bool.false_eq_true, ↓reduceIte]
          have hstep : primBaseExpLoop q.val.1 (q.val.2 - 1) = primBaseExpLoop q.val.1 q.val.2 := by
            rw [hd]; dsimp only [primBaseExpLoop]
            have hsub : d + 2 - 1 = d + 1 := by omega
            rw [hsub, ← hd]; simp only [hhitF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨hstep.trans hinv, hq1, by omega⟩, by omega⟩)
    ⟨1, 1, fun s0 => by
      have hprop := s0.property
      simp only [primStateEnc, BTNEngine.nat2Enc_len, one_mul, pow_one]; omega⟩
    ⟨1, 1, fun s0 q ⟨_, hq1, hq2⟩ => by
      have h2 := natEnc_length_mono hq2
      simp only [primStateEnc, BTNEngine.nat2Enc_len, one_mul, pow_one]
      rw [hq1]; omega⟩

private noncomputable def tmPrimInitRaw : TM2Spec natEnc nat2Enc (fun m => (m, (natEnc m).length)) :=
  ((PTM2.id natEnc).pair PTM2.natBitLen).spec
private lemma polyTM2_primInitRaw : PolyTM2 tmPrimInitRaw :=
  ((PTM2.id natEnc).pair PTM2.natBitLen).poly
attribute [irreducible] tmPrimInitRaw

private noncomputable def ptmPrimInit : PTM2 natEnc primStateEnc (fun m => ⟨(m, (natEnc m).length), le_rfl⟩) :=
  ⟨{ tm := tmPrimInitRaw.tm
     inputAlphabet := tmPrimInitRaw.inputAlphabet
     outputAlphabet := tmPrimInitRaw.outputAlphabet
     timeOf := tmPrimInitRaw.timeOf
     spaceOf := tmPrimInitRaw.spaceOf
     runs := fun m => tmPrimInitRaw.runs m },
   polyTM2_primInitRaw⟩

/-- Deterministic `FinTM2` extractor `m ↦ primBaseExp m = (b, ν)` running in `poly(|m| + 1)`
bit time and working space. -/
noncomputable def tmPrimBaseExp : TM2Spec natEnc nat2Enc primBaseExp :=
  (ptmPrimInit.comp ptmPrimLoopState).spec

lemma polyTM2_primBaseExp : PolyTM2 tmPrimBaseExp :=
  (ptmPrimInit.comp ptmPrimLoopState).poly

attribute [irreducible] tmPrimBaseExp

noncomputable def ptmPrimBaseExp : PTM2 natEnc nat2Enc primBaseExp :=
  ⟨tmPrimBaseExp, polyTM2_primBaseExp⟩

/-! ## Section 2: Single-Coordinate `L_M`-Scaled Small-Root Factor (`smallRootCoordFactor`) -/

/-- Exact `L`-scaled von Mangoldt factor for coordinate `z : ℤ` and exponent `j : ℕ`:
checks `z ≥ 2` first, extracts `(b, ν) = primBaseExp z.natAbs`, tests `b.Prime` and `j ∣ ν`,
and returns `L / (ν / j)` if all hold (else `0`). -/
def smallRootCoordFactor (L j : ℕ) (z : ℤ) : ℕ :=
  if decide (z < 0) then 0
  else
    let m := z.natAbs
    if decide (2 ≤ m) then
      let res := primBaseExp m
      if decide res.1.Prime && decide (1 ≤ j) && decide (res.2 % j = 0) then
        L / (res.2 / j)
      else 0
    else 0

private lemma isPrimePow_of_pow_isPrimePow {y j : ℕ} (hy : 2 ≤ y) (hj : 1 ≤ j)
    (h : IsPrimePow (y ^ j)) : IsPrimePow y := by
  obtain ⟨p, ν, hp, hν, hEq⟩ := (isPrimePow_nat_iff (y ^ j)).mp h
  have hiff := (primePow_eq_pow_iff hp (by omega) hj hy).mp hEq
  rw [hiff.2]
  have hq : 1 ≤ ν / j := by
    rcases hiff.1 with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by rintro rfl; omega
    rw [hq, Nat.mul_div_cancel_left q (by omega)]; omega
  exact hp.isPrimePow.pow (by omega)

/-- Exact rational identity for `smallRootCoordFactor`: for every `1 ≤ j` and `z ≤ 2 ^ M`,
`smallRootCoordFactor (L_M M) j z` equals `(L_M M : ℚ) * vonMangoldtDivLogRat (rootOf z j)`
when `z = y ^ j` for some `y ≥ 2`, and `0` otherwise. -/
theorem smallRootCoordFactor_cast_rat {M j : ℕ} (hj : 1 ≤ j) {z : ℤ} (hz : z ≤ (2 ^ M : ℤ)) :
    (smallRootCoordFactor (L_M M) j z : ℚ) =
      if ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ j : ℕ) : ℤ) then
        (L_M M : ℚ) * vonMangoldtDivLogRat (rootOf z j)
      else 0 := by
  unfold smallRootCoordFactor
  by_cases hneg : z < 0
  · simp only [hneg, decide_true, ↓reduceIte, Nat.cast_zero]
    have hno : ¬ ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ j : ℕ) : ℤ) := by rintro ⟨y, _, hyz⟩; omega
    simp only [hno, ↓reduceIte]
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
    have hz_eq : z = (z.natAbs : ℤ) := by omega
    set m := z.natAbs
    by_cases hm2 : 2 ≤ m
    · simp only [hm2, decide_true, ↓reduceIte]
      have hspec := primBaseExp_spec hm2
      set b := (primBaseExp m).1
      set ν := (primBaseExp m).2
      have hb2 : 2 ≤ b := hspec.1
      have hν1 : 1 ≤ ν := hspec.2.1
      have hpow : b ^ ν = m := hspec.2.2.1
      have hipp : IsPrimePow m ↔ b.Prime := hspec.2.2.2.2.1
      have hexp : IsPrimePow m → primePowExp m = ν := hspec.2.2.2.2.2
      by_cases hex : ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ j : ℕ) : ℤ)
      · simp only [hex, ↓reduceIte]
        obtain ⟨y, hy2, hyz⟩ := hex
        rw [rootOf_eq hj hy2 hyz]
        have hmy : m = y ^ j := by exact_mod_cast (hz_eq.symm.trans hyz)
        unfold vonMangoldtDivLogRat
        by_cases hppy : IsPrimePow y
        · simp only [hppy, ↓reduceIte]
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff y).mp hppy
          have hppm : IsPrimePow m := by
            rw [hmy, ← hpk, ← pow_mul]
            exact hp.isPrimePow.pow (Nat.mul_ne_zero (by omega) (by omega))
          have hbp : b.Prime := hipp.mp hppm
          have hν_eq : ν = k * j := by
            rw [← hexp hppm, hmy, ← hpk, ← pow_mul]
            exact primePowExp_prime_pow hp (Nat.mul_pos hk hj)
          have hmod : ν % j = 0 := by rw [hν_eq]; exact Nat.mul_mod_left k j
          have hdiv : ν / j = k := by rw [hν_eq]; exact Nat.mul_div_cancel k (by omega)
          have hcond : (decide b.Prime && decide (1 ≤ j) && decide (ν % j = 0)) = true := by
            simp [hbp, hj, hmod]
          simp only [hcond, ↓reduceIte, hdiv]
          rw [← hpk, primePowExp_prime_pow hp hk]
          have hm_le : m ≤ 2 ^ M := by exact_mod_cast (hz_eq ▸ hz)
          have hy_le : y ≤ 2 ^ M :=
            le_trans (Nat.le_self_pow (by omega : j ≠ 0) y) (hmy ▸ hm_le)
          have hk_le : k ≤ M := by
            have := primePowExp_le_of_le_two_pow hppy hy_le
            rwa [← hpk, primePowExp_prime_pow hp hk] at this
          have hdvd : k ∣ L_M M := dvd_L_M hk hk_le
          have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmul : ((L_M M / k : ℕ) : ℚ) * (k : ℚ) = (L_M M : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          rw [mul_one_div, eq_div_iff hkne]; exact hmul
        · simp only [hppy, ↓reduceIte, mul_zero]
          have hnppm : ¬ IsPrimePow m := fun h => hppy (isPrimePow_of_pow_isPrimePow hy2 hj (hmy ▸ h))
          have hnbp : ¬ b.Prime := fun h => hnppm (hipp.mpr h)
          have hcond : (decide b.Prime && decide (1 ≤ j) && decide (ν % j = 0)) = false := by
            simp [hnbp]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      · simp only [hex, ↓reduceIte]
        have hnot : ¬ (b.Prime ∧ ν % j = 0) := by
          rintro ⟨hbp, hmod⟩
          have hdvd : j ∣ ν := Nat.dvd_of_mod_eq_zero hmod
          rcases hdvd with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            have : q ≠ 0 := by rintro rfl; omega
            omega
          let y := b ^ q
          have hy2 : 2 ≤ y := le_trans hbp.two_le (Nat.le_self_pow (by omega) b)
          have hyj : y ^ j = m := by
            dsimp only [y]; rw [← pow_mul, mul_comm q j, ← hq]; exact hpow
          exact hex ⟨y, hy2, hz_eq.trans (by exact_mod_cast hyj.symm)⟩
        have hcond : (decide b.Prime && decide (1 ≤ j) && decide (ν % j = 0)) = false := by
          by_cases hbp : b.Prime
          · have hmod : ¬ (ν % j = 0) := fun h => hnot ⟨hbp, h⟩
            simp [hbp, hmod]
          · simp [hbp]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
    · simp only [decide_eq_false hm2, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      have hno : ¬ ∃ y : ℕ, 2 ≤ y ∧ z = ((y ^ j : ℕ) : ℤ) := by
        rintro ⟨y, hy2, hyz⟩
        have hmy : m = y ^ j := by exact_mod_cast (hz_eq.symm.trans hyz)
        have : 2 ≤ y ^ j := le_trans hy2 (Nat.le_self_pow (by omega) y)
        omega
      simp only [hno, ↓reduceIte]

private noncomputable def ptmSmallRootCoordPos :
    PTM2 (pairBitEnc nat2Enc natEnc) natEnc
      (fun p =>
        let res := primBaseExp p.2
        if decide res.1.Prime && decide (1 ≤ p.1.2) && decide (res.2 % p.1.2 = 0) then
          p.1.1 / (res.2 / p.1.2)
        else 0) :=
  let pe := pairBitEnc nat2Enc natEnc
  let mL := (PTM2.fst nat2Enc natEnc).comp (PTM2.fst natEnc natEnc)
  let mJ := (PTM2.fst nat2Enc natEnc).comp (PTM2.snd natEnc natEnc)
  let mM := PTM2.snd nat2Enc natEnc
  let mRes := mM.comp ptmPrimBaseExp
  let mB := mRes.comp (PTM2.fst natEnc natEnc)
  let mNu := mRes.comp (PTM2.snd natEnc natEnc)
  let mC1 := mB.comp ptmAksIsPrime
  let mC2 := ((PTM2.const pe natEnc 1).pair mJ).comp PTM2.natLe
  let mC3 := (((mNu.pair mJ).comp PTM2.natMod).pair (PTM2.const pe natEnc 0)).comp PTM2.natEq
  let mCond := (((mC1.pair mC2).comp PTM2.boolAnd).pair mC3).comp PTM2.boolAnd
  let mVal := (mL.pair ((mNu.pair mJ).comp PTM2.natDiv)).comp PTM2.natDiv
  (mCond.cond mVal (PTM2.const pe natEnc 0)).weaken (fun _ => rfl)

private noncomputable def tmSmallRootCoordPos :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc
      (fun p =>
        let res := primBaseExp p.2
        if decide res.1.Prime && decide (1 ≤ p.1.2) && decide (res.2 % p.1.2 = 0) then
          p.1.1 / (res.2 / p.1.2)
        else 0) := ptmSmallRootCoordPos.spec
private lemma polyTM2_smallRootCoordPos : PolyTM2 tmSmallRootCoordPos := ptmSmallRootCoordPos.poly
attribute [irreducible] tmSmallRootCoordPos

private noncomputable def ptmSmallRootCoordFactorCore :
    PTM2 (pairBitEnc nat2Enc intBitEnc) natEnc (fun p => smallRootCoordFactor p.1.1 p.1.2 p.2) :=
  let pe := pairBitEnc nat2Enc intBitEnc
  let mLJ := PTM2.fst nat2Enc intBitEnc
  let mZ := PTM2.snd nat2Enc intBitEnc
  let mNeg := mZ.comp ptmIntIsNeg
  let mM := mZ.comp ptmIntNatAbs
  let mGe2 := ((PTM2.const pe natEnc 2).pair mM).comp PTM2.natLe
  let mPos : PTM2 (pairBitEnc nat2Enc natEnc) natEnc _ := ⟨tmSmallRootCoordPos, polyTM2_smallRootCoordPos⟩
  let mEval := (mLJ.pair mM).comp mPos
  (mNeg.cond (PTM2.const pe natEnc 0) (mGe2.cond mEval (PTM2.const pe natEnc 0))).weaken
    (fun _ => rfl)

/-- Deterministic `FinTM2` evaluator for `smallRootCoordFactor L j z` running in
`poly(|L| + |j| + |z| + 1)` bit time and working space. -/
noncomputable def tmSmallRootCoordFactor :
    TM2Spec (pairBitEnc nat2Enc intBitEnc) natEnc (fun p => smallRootCoordFactor p.1.1 p.1.2 p.2) :=
  ptmSmallRootCoordFactorCore.spec

lemma polyTM2_smallRootCoordFactor : PolyTM2 tmSmallRootCoordFactor :=
  ptmSmallRootCoordFactorCore.poly

attribute [irreducible] tmSmallRootCoordFactor

noncomputable def ptmSmallRootCoordFactor :
    PTM2 (pairBitEnc nat2Enc intBitEnc) natEnc (fun p => smallRootCoordFactor p.1.1 p.1.2 p.2) :=
  ⟨tmSmallRootCoordFactor, polyTM2_smallRootCoordFactor⟩

/-! ## Section 3: Polynomial-Time `List ℕ` Membership (`listMemNat`, `tmListMemNat`) -/

/-- Boolean membership test `x ∈ xs` on `List ℕ`. -/
def listMemNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if decide (a = x) then true else listMemNat x as

theorem listMemNat_eq_true_iff (x : ℕ) (xs : List ℕ) : listMemNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [listMemNat]
  | cons a as ih =>
    simp only [listMemNat, List.mem_cons]
    by_cases h : a = x
    · subst h; simp
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ih]
      exact ⟨Or.inr, fun h' => h'.resolve_left (Ne.symm h)⟩

private def memStepFn (p : ℕ × List ℕ) : (ℕ × List ℕ) ⊕ Bool :=
  if p.2.isEmpty then .inr false
  else if decide (p.2.headD 0 = p.1) then .inr true
  else .inl (p.1, p.2.tail)

private noncomputable def ptmMemStep :
    PTM2 (pairBitEnc natEnc BTNEngine.natListBitEnc)
      (sumBitEnc (pairBitEnc natEnc BTNEngine.natListBitEnc) boolBitEnc) memStepFn :=
  let pe := pairBitEnc natEnc BTNEngine.natListBitEnc
  let mX := PTM2.fst natEnc BTNEngine.natListBitEnc
  let mXs := PTM2.snd natEnc BTNEngine.natListBitEnc
  let mEmpty := mXs.comp (PTM2.listIsNil natEnc)
  let mHit := ((mXs.comp (PTM2.listHeadD natEnc 0)).pair mX).comp PTM2.natEq
  let mNext := (mX.pair (mXs.comp (PTM2.listTail natEnc 0))).comp (PTM2.inl pe boolBitEnc)
  (mEmpty.cond
    ((PTM2.const pe boolBitEnc false).comp (PTM2.inr pe boolBitEnc))
    (mHit.cond ((PTM2.const pe boolBitEnc true).comp (PTM2.inr pe boolBitEnc)) mNext)).weaken
    (fun _ => rfl)

private noncomputable def ptmListMemNatCore :
    PTM2 (pairBitEnc natEnc BTNEngine.natListBitEnc) boolBitEnc (fun p => listMemNat p.1 p.2) :=
  PTM2.loop (fun p : ℕ × List ℕ => listMemNat p.1 p.2) ptmMemStep
    (fun p0 q => listMemNat q.1 q.2 = listMemNat p0.1 p0.2 ∧ q.1 = p0.1 ∧
      (BTNEngine.natListBitEnc q.2).length ≤ (BTNEngine.natListBitEnc p0.2).length)
    (fun _ q => q.2.length)
    (fun _ => ⟨rfl, rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hq1, hq2⟩ => by
      rcases q with ⟨x, xs⟩
      dsimp only at hinv hq1 hq2 ⊢
      cases xs with
      | nil => dsimp only [memStepFn]; simp; exact hinv.symm
      | cons a as =>
        have hst : memStepFn (x, a :: as) = if decide (a = x) then .inr true else .inl (x, as) := rfl
        rw [hst]
        by_cases heq : a = x
        · have htr : decide (a = x) = true := decide_eq_true heq
          simp only [htr, ↓reduceIte]; rw [← hinv]; dsimp only [listMemNat]; simp [heq]
        · have hne : decide (a = x) = false := decide_eq_false heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hstep : listMemNat x as = listMemNat x (a :: as) := by
            dsimp only [listMemNat]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have htail : (BTNEngine.natListBitEnc as).length ≤ (BTNEngine.natListBitEnc (a :: as)).length := by
            dsimp only [BTNEngine.natListBitEnc]; rw [listBitEnc_cons_len]; omega
          exact ⟨⟨hstep.trans hinv, hq1, le_trans htail hq2⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have : 2 * p0.2.length ≤ (BTNEngine.natListBitEnc p0.2).length := listBitEnc_length_ge_two_mul natEnc p0.2
      simp only [pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨1, 1, fun p0 q ⟨_, hq1, hq2⟩ => by
      simp only [pairBitEnc_length, hq1, one_mul, pow_one]; omega⟩

/-- Deterministic `FinTM2` membership test `(x, xs) ↦ decide (x ∈ xs)` on `List ℕ`. -/
noncomputable def tmListMemNat :
    TM2Spec (pairBitEnc natEnc BTNEngine.natListBitEnc) boolBitEnc (fun p => listMemNat p.1 p.2) :=
  ptmListMemNatCore.spec

lemma polyTM2_listMemNat : PolyTM2 tmListMemNat := ptmListMemNatCore.poly

attribute [irreducible] tmListMemNat

noncomputable def ptmListMemNat :
    PTM2 (pairBitEnc natEnc BTNEngine.natListBitEnc) boolBitEnc (fun p => listMemNat p.1 p.2) :=
  ⟨tmListMemNat, polyTM2_listMemNat⟩

end PrimeDirichletTM2.TM2.AffineCounting
