import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.ArithSubroutines.GcdAndModInv
import PrimeDirichletTM2.ArithSubroutines.CappedPowAndRoot
import PrimeDirichletTM2.NumberTheory.BasicArith

/-!
# Integer Roots, Perfect-Power Test, and Range LCM (`IntRootAndLcm`)

Re-exports `tmNatPowCapped`, `intRoot`, and `tmIntRoot` from `CappedPowAndRoot`, and adds:

1. `isPerfectPower (n : ℕ) : Bool` and `tmIsPerfectPower : TM2Spec natEnc boolBitEnc isPerfectPower`
   deciding `∃ p k, 2 ≤ p ∧ 2 ≤ k ∧ p ^ k = n` (and for `n ≥ 2`, `∃ p k, 2 ≤ k ∧ p ^ k = n`)
   in `O((|n| + 1)^5)` time and `O(|n| + 1)` space.
2. `lcmRange (M : ℕ) : ℕ := NumberTheory.L_M M`, `lcmRange_le_two_pow : lcmRange M ≤ 2 ^ (2 * M)`
   (directly from `NumberTheory.L_M_le_two_pow_two_mul`), and
   `tmLcmRange : TM2Spec natEnc natEnc lcmRange` in `O((M + 1)^4)` time and `O(M + 1)` space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

set_option Elab.async false

private lemma loop_t_reassoc (a b c d : ℕ) : a + b + c + d = b + (a + c + d) := by omega
private lemma loop_s_reassoc (a b c d : ℕ) : a + b + c + d = a + (b + c + d) := by omega
private lemma poly_step4 {a b c d L : ℕ} (hL4 : L ≤ L ^ 4) :
    (2 * L) * (a * L ^ 3 + b) + (c * L ^ 4 + d) ≤ (2 * a + 2 * b + c) * L ^ 4 + d := by
  have h1 : (2 * L) * (a * L ^ 3 + b) + (c * L ^ 4 + d) = 2 * a * L ^ 4 + 2 * b * L + c * L ^ 4 + d := by ring
  have h2 : 2 * b * L ≤ 2 * b * L ^ 4 := Nat.mul_le_mul_left (2 * b) hL4
  have h3 : 2 * a * L ^ 4 + 2 * b * L ^ 4 + c * L ^ 4 = (2 * a + 2 * b + c) * L ^ 4 := by ring
  omega

private lemma pp_le_pow {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 2 ∧ n ≤ n ^ 3 ∧ n ≤ n ^ 4 ∧ n ≤ n ^ 5 := by
  have h2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left n h
  have h3 : n ^ 2 ≤ n ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h
  have h4 : n ^ 3 ≤ n ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h
  have h5 : n ^ 4 ≤ n ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h
  exact ⟨h2, le_trans h2 h3, le_trans h2 (le_trans h3 h4), le_trans h2 (le_trans h3 (le_trans h4 h5))⟩

lemma comp_ts_poly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {X Y c₁ c₂ s₁ s₂ cT cS : ℕ}
    (h1 : M₁.timeOf a ≤ c₁ * X + c₁ ∧ M₁.spaceOf a ≤ s₁ * Y + s₁)
    (h2 : M₂.timeOf (f a) ≤ c₂ * X + c₂ ∧ M₂.spaceOf (f a) ≤ s₂ * Y + s₂)
    (hlT : 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ≤ 200 * X + 200)
    (hlS : 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 ≤ 100 * Y + 100)
    (hT : 2 * c₁ + 2 * c₂ + 200 ≤ cT) (hS : s₁ + s₂ + 100 ≤ cS) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ cT * X + cT ∧ (TM2Spec.comp M₁ M₂).spaceOf a ≤ cS * Y + cS := by
  have hc := comp_ts M₁ M₂ a h1 h2
  have hTX := Nat.mul_le_mul_right X hT; have hSY := Nat.mul_le_mul_right Y hS
  have heT : (2 * c₁ + 2 * c₂ + 200) * X = 2 * (c₁ * X) + 2 * (c₂ * X) + 200 * X := by ring
  have heS : (s₁ + s₂ + 100) * Y = s₁ * Y + s₂ * Y + 100 * Y := by ring
  exact ⟨by omega, by omega⟩

lemma pair_ts_poly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {X Y c₁ c₂ s₁ s₂ cT cS : ℕ}
    (h1 : M₁.timeOf a ≤ c₁ * X + c₁ ∧ M₁.spaceOf a ≤ s₁ * Y + s₁)
    (h2 : M₂.timeOf a ≤ c₂ * X + c₂ ∧ M₂.spaceOf a ≤ s₂ * Y + s₂)
    (hlT : 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ≤ 200 * X + 200)
    (hlS : 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 ≤ 150 * Y + 150)
    (hT : 2 * c₁ + 2 * c₂ + 200 ≤ cT) (hS : s₁ + s₂ + 150 ≤ cS) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ cT * X + cT ∧ (TM2Spec.pair M₁ M₂).spaceOf a ≤ cS * Y + cS := by
  have hc := pair_ts M₁ M₂ a h1 h2
  have hTX := Nat.mul_le_mul_right X hT; have hSY := Nat.mul_le_mul_right Y hS
  have heT : (2 * c₁ + 2 * c₂ + 200) * X = 2 * (c₁ * X) + 2 * (c₂ * X) + 200 * X := by ring
  have heS : (s₁ + s₂ + 150) * Y = s₁ * Y + s₂ * Y + 150 * Y := by ring
  exact ⟨by omega, by omega⟩

lemma cond_ts_poly {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {X Y c₁ c₂ s₁ s₂ cT cS : ℕ}
    (h1 : Mt.timeOf a ≤ c₁ * X + c₁ ∧ Mt.spaceOf a ≤ s₁ * Y + s₁)
    (h2 : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ c₂ * X + c₂ ∧
          (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ s₂ * Y + s₂)
    (hlT : 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ≤ 200 * X + 200)
    (hlS : 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 ≤ 150 * Y + 150)
    (hT : 2 * c₁ + 2 * c₂ + 200 ≤ cT) (hS : s₁ + s₂ + 150 ≤ cS) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤ cT * X + cT ∧ (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤ cS * Y + cS := by
  have hc := cond_ts Mt M₁ M₂ a h1 h2
  have hTX := Nat.mul_le_mul_right X hT; have hSY := Nat.mul_le_mul_right Y hS
  have heT : (2 * c₁ + 2 * c₂ + 200) * X = 2 * (c₁ * X) + 2 * (c₂ * X) + 200 * X := by ring
  have heS : (s₁ + s₂ + 150) * Y = s₁ * Y + s₂ * Y + 150 * Y := by ring
  exact ⟨by omega, by omega⟩

/-! ## Section 1: Perfect-Power Decision (`isPerfectPower`, `tmIsPerfectPower`) -/

/-- Check exponents `k, k+1, ..., |n|` for a `k`-th root of `n`. -/
def ppSearch (k n : ℕ) : Bool :=
  if _h : (natEnc n).length < k then false
  else
    let r := intRoot n k
    if decide (2 ≤ r) ∧ decide (min (r ^ k) (n + 1) = n) then true
    else ppSearch (k + 1) n
termination_by (natEnc n).length + 1 - k
decreasing_by omega

/-- Decides whether `n` is a nontrivial perfect power `p ^ k` with `p ≥ 2` and `k ≥ 2`. -/
def isPerfectPower (n : ℕ) : Bool :=
  if n ≤ 3 then false else ppSearch 2 n

private lemma ppSearch_iff (n : ℕ) :
    ∀ d k, (natEnc n).length + 1 - k = d →
      (ppSearch k n = true ↔ ∃ j, k ≤ j ∧ j ≤ (natEnc n).length ∧
        2 ≤ intRoot n j ∧ min ((intRoot n j) ^ j) (n + 1) = n) := by
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k hd
    rw [ppSearch]
    by_cases hgt : (natEnc n).length < k
    · simp only [hgt, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists]
      intro j ⟨h1, h2, _⟩; omega
    · simp only [hgt, ↓reduceDIte]
      by_cases hit : decide (2 ≤ intRoot n k) = true ∧ decide (min ((intRoot n k) ^ k) (n + 1) = n) = true
      · simp only [hit.1, hit.2, and_self, ↓reduceIte, true_iff]
        exact ⟨k, le_rfl, by omega, by simpa using hit.1, by simpa using hit.2⟩
      · have hnot : ¬ (decide (2 ≤ intRoot n k) = true ∧ decide (min ((intRoot n k) ^ k) (n + 1) = n) = true) := hit
        simp only [hnot, ↓reduceIte]
        rw [ih ((natEnc n).length + 1 - (k + 1)) (by omega) (k + 1) rfl]
        constructor
        · rintro ⟨j, hj1, hj2, hr, hp⟩; exact ⟨j, by omega, hj2, hr, hp⟩
        · rintro ⟨j, hj1, hj2, hr, hp⟩
          by_cases hjk : j = k
          · subst hjk; exact absurd ⟨by simpa using hr, by simpa using hp⟩ hnot
          · exact ⟨j, by omega, hj2, hr, hp⟩

theorem isPerfectPower_iff (n : ℕ) :
    isPerfectPower n = true ↔ ∃ p k, 2 ≤ p ∧ 2 ≤ k ∧ p ^ k = n := by
  unfold isPerfectPower
  by_cases hn : n ≤ 3
  · simp only [hn, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro p k ⟨hp, hk, heq⟩
    have h4 : 4 ≤ p ^ k := le_trans (by decide : 4 ≤ 2 ^ 2)
      (le_trans (Nat.pow_le_pow_left hp 2) (Nat.pow_le_pow_right (by omega) hk))
    omega
  · simp only [hn, ↓reduceIte]
    rw [ppSearch_iff n ((natEnc n).length + 1 - 2) 2 rfl]
    constructor
    · rintro ⟨j, hj2, _, hr2, hmin⟩; exact ⟨intRoot n j, j, hr2, hj2, by omega⟩
    · rintro ⟨p, k, hp2, hk2, heq⟩
      have hk_le : k ≤ (natEnc n).length := by
        have hlt : 2 ^ k < 2 ^ (natEnc n).length := by
          calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
            _ = n := heq
            _ < 2 ^ (natEnc n).length := lt_two_pow_natEnc_length n
        by_contra h; push Not at h
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_lt h); omega
      have hroot : intRoot n k = p :=
        intRoot_unique (by omega) (le_of_eq heq) (by rw [← heq]; exact Nat.pow_lt_pow_left (by omega) (by omega))
      exact ⟨k, hk2, hk_le, by rw [hroot]; exact hp2, by rw [hroot, heq]; omega⟩

theorem isPerfectPower_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    isPerfectPower n = true ↔ ∃ p k, 2 ≤ k ∧ p ^ k = n := by
  rw [isPerfectPower_iff]
  constructor
  · rintro ⟨p, k, _, hk, heq⟩; exact ⟨p, k, hk, heq⟩
  · rintro ⟨p, k, hk, heq⟩
    have hp2 : 2 ≤ p := by
      by_contra h
      have : p ^ k ≤ 1 := le_trans (Nat.pow_le_pow_left (by omega : p ≤ 1) k) (by simp)
      omega
    exact ⟨p, k, hp2, hk, heq⟩

private noncomputable def tmPpRoot : TM2Spec nat2Enc natEnc (fun p => intRoot p.2 p.1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmIntRoot

private lemma tmPpRoot_cost (p : ℕ × ℕ) (hk : (natEnc p.1).length ≤ (natEnc p.2).length + 1) :
    let Ln := (natEnc p.2).length + 1
    tmPpRoot.timeOf p ≤ 5 * 10 ^ 22 * Ln ^ 4 + 5 * 10 ^ 22 ∧
    tmPpRoot.spaceOf p ≤ 7 * 10 ^ 9 * Ln + 7 * 10 ^ 9 := by
  intro Ln
  have hLn4 : Ln ≤ Ln ^ 4 := (pp_le_pow (by dsimp only [Ln]; omega)).2.2.1
  have hrL : (natEnc (intRoot p.2 p.1)).length ≤ Ln :=
    le_trans (natEnc_length_mono (intRoot_le_self p.2 p.1)) (by dsimp only [Ln]; omega)
  have hSw := pair_ts_poly (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p (X := Ln ^ 4) (Y := Ln)
    (c₁ := 10) (c₂ := 10) (s₁ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    ⟨by simp only [tm2Spec_snd_timeOf]; dsimp only [Ln] at hk hLn4 ⊢; omega,
     by simp only [tm2Spec_snd_spaceOf]; dsimp only [Ln] at hk ⊢; omega⟩
    ⟨by simp only [tm2Spec_fst_timeOf]; dsimp only [Ln] at hk hLn4 ⊢; omega,
     by simp only [tm2Spec_fst_spaceOf]; dsimp only [Ln] at hk ⊢; omega⟩
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hLn4 ⊢; omega)
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk ⊢; omega) (by norm_num) (by norm_num)
  have hR0 := tmIntRoot_cost (p.2, p.1)
  have hR : tmIntRoot.timeOf (p.2, p.1) ≤ 21 * 10 ^ 21 * Ln ^ 4 + 21 * 10 ^ 21 ∧
      tmIntRoot.spaceOf (p.2, p.1) ≤ 61 * 10 ^ 8 * Ln + 61 * 10 ^ 8 := by
    refine ⟨le_trans hR0.1 ?_, le_trans hR0.2 (by dsimp only [Ln] at hk ⊢; omega)⟩
    have hlj : 40000 * ((natEnc p.1).length + 1) ≤ 80000 * Ln ^ 4 + 80000 := by dsimp only [Ln] at hk hLn4 ⊢; omega
    calc _ ≤ 2 * 10 ^ 22 * Ln ^ 4 + (80000 * Ln ^ 4 + 80000) + 2 * 10 ^ 22 := Nat.add_le_add_right (Nat.add_le_add_left hlj _) _
      _ = (2 * 10 ^ 22 + 80000) * Ln ^ 4 + (2 * 10 ^ 22 + 80000) := by ring
      _ ≤ 21 * 10 ^ 21 * Ln ^ 4 + 21 * 10 ^ 21 := Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
  dsimp only [tmPpRoot]
  exact comp_ts_poly _ tmIntRoot p hSw hR
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hrL hLn4 ⊢; omega)
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hrL ⊢; omega) (by norm_num) (by norm_num)
attribute [irreducible] tmPpRoot

private noncomputable def tmPpPow : TM2Spec nat2Enc natEnc (fun p => min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1)) :=
  TM2Spec.comp (TM2Spec.pair tmPpRoot (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc))) tmNatPowCapped

private lemma tmPpPow_cost (p : ℕ × ℕ) (hk : (natEnc p.1).length ≤ (natEnc p.2).length + 1) :
    let Ln := (natEnc p.2).length + 1
    tmPpPow.timeOf p ≤ 3 * 10 ^ 23 * Ln ^ 4 + 3 * 10 ^ 23 ∧ tmPpPow.spaceOf p ≤ 8 * 10 ^ 9 * Ln + 8 * 10 ^ 9 := by
  intro Ln
  have hLn1 : 1 ≤ Ln := by dsimp only [Ln]; omega
  have hLn4 : Ln ≤ Ln ^ 4 := (pp_le_pow hLn1).2.2.1
  have hLn34 : Ln ^ 3 ≤ Ln ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hLn1
  have hrL : (natEnc (intRoot p.2 p.1)).length ≤ Ln := le_trans (natEnc_length_mono (intRoot_le_self p.2 p.1)) (by dsimp only [Ln]; omega)
  have hpowL : (natEnc (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1))).length ≤ Ln :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (by have := natEnc_length_succ_le p.2; dsimp only [Ln]; omega)
  have hId := pair_ts_poly (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p (X := Ln ^ 4) (Y := Ln)
    (c₁ := 10) (c₂ := 10) (s₁ := 10) (s₂ := 10) (cT := 300) (cS := 200)
    ⟨by simp only [tm2Spec_fst_timeOf]; dsimp only [Ln] at hk hLn4 ⊢; omega, by simp only [tm2Spec_fst_spaceOf]; dsimp only [Ln] at hk ⊢; omega⟩
    ⟨by simp only [tm2Spec_snd_timeOf]; dsimp only [Ln] at hk hLn4 ⊢; omega, by simp only [tm2Spec_snd_spaceOf]; dsimp only [Ln] at hk ⊢; omega⟩
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hLn4 ⊢; omega) (by simp only [nat2Enc_len]; dsimp only [Ln] at hk ⊢; omega) (by norm_num) (by norm_num)
  have hIn := pair_ts_poly tmPpRoot _ p (tmPpRoot_cost p hk) hId (cT := 11 * 10 ^ 22) (cS := 71 * 10 ^ 8)
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hrL hLn4 ⊢; omega) (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hrL ⊢; omega) (by norm_num) (by norm_num)
  have hP0 := tmNatPowCapped_cost (intRoot p.2 p.1, (p.1, p.2))
  have hSum : (natEnc (intRoot p.2 p.1)).length + (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 4 * Ln := by dsimp only [Ln] at hk hrL ⊢; omega
  have hCube : ((natEnc (intRoot p.2 p.1)).length + (natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 ≤ 64 * Ln ^ 4 := by
    have h1 := Nat.pow_le_pow_left hSum 3; have h2 : (4 * Ln) ^ 3 = 64 * Ln ^ 3 := by ring
    exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left 64 hLn34)
  have hPow : tmNatPowCapped.timeOf (intRoot p.2 p.1, (p.1, p.2)) ≤ 10 ^ 16 * Ln ^ 4 + 10 ^ 16 ∧
      tmNatPowCapped.spaceOf (intRoot p.2 p.1, (p.1, p.2)) ≤ 5 * 10 ^ 7 * Ln + 5 * 10 ^ 7 :=
    ⟨le_trans hP0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hCube) (le_trans (le_of_eq (by rw [← mul_assoc])) (Nat.mul_le_mul_right _ (by norm_num)))) (by norm_num)),
     le_trans hP0.2 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hSum) (le_trans (le_of_eq (by rw [← mul_assoc])) (Nat.mul_le_mul_right _ (by norm_num)))) (by norm_num))⟩
  dsimp only [tmPpPow]
  exact comp_ts_poly _ tmNatPowCapped p hIn hPow (cT := 3 * 10 ^ 23) (cS := 8 * 10 ^ 9)
    (by simp only [nat2Enc_len, nat3Enc_len]; dsimp only [Ln] at hk hrL hpowL hLn4 ⊢; omega)
    (by simp only [nat2Enc_len, nat3Enc_len]; dsimp only [Ln] at hk hrL hpowL ⊢; omega) (by norm_num) (by norm_num)
attribute [irreducible] tmPpPow

private noncomputable def tmPpHit :
    TM2Spec nat2Enc boolBitEnc
      (fun p => if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false) :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2) tmPpRoot) tmNatLe)
    (TM2Spec.comp (TM2Spec.pair tmPpPow (TM2Spec.snd natEnc natEnc)) tmNatEq)
    (TM2Spec.const nat2Enc boolBitEnc false)

private lemma tmPpHit_cost (p : ℕ × ℕ) (hk : (natEnc p.1).length ≤ (natEnc p.2).length + 1) :
    let Ln := (natEnc p.2).length + 1
    tmPpHit.timeOf p ≤ 3 * 10 ^ 24 * Ln ^ 4 + 3 * 10 ^ 24 ∧
    tmPpHit.spaceOf p ≤ 17 * 10 ^ 9 * Ln + 17 * 10 ^ 9 := by
  intro Ln
  have hLn4 : Ln ≤ Ln ^ 4 := (pp_le_pow (by dsimp only [Ln]; omega)).2.2.1
  have hrL : (natEnc (intRoot p.2 p.1)).length ≤ Ln :=
    le_trans (natEnc_length_mono (intRoot_le_self p.2 p.1)) (by dsimp only [Ln]; omega)
  have hpowL : (natEnc (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1))).length ≤ Ln :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (by have := natEnc_length_succ_le p.2; dsimp only [Ln]; omega)
  have h2L : (natEnc 2).length = 2 := by decide
  have hP1 := pair_ts_poly (TM2Spec.const nat2Enc natEnc 2) tmPpRoot p (X := Ln ^ 4) (Y := Ln) (c₁ := 20) (s₁ := 20) (cT := 11 * 10 ^ 22) (cS := 71 * 10 ^ 8)
    ⟨by simp only [tm2Spec_const_timeOf, nat2Enc_len]; dsimp only [Ln] at hk hLn4 ⊢; omega, by simp only [tm2Spec_const_spaceOf, nat2Enc_len, h2L]; dsimp only [Ln] at hk ⊢; omega⟩
    (tmPpRoot_cost p hk) (by simp only [nat2Enc_len, h2L]; dsimp only [Ln] at hk hrL hLn4 ⊢; omega) (by simp only [nat2Enc_len, h2L]; dsimp only [Ln] at hk hrL ⊢; omega) (by norm_num) (by norm_num)
  have hGe := comp_ts_poly _ tmNatLe p hP1 (c₂ := 50) (s₂ := 50) (cT := 23 * 10 ^ 22) (cS := 72 * 10 ^ 8)
    ⟨(tmNatLe_timeOf_le _).trans (by simp only [h2L]; dsimp only [Ln] at hrL hLn4 ⊢; omega), (tmNatLe_spaceOf_le _).trans (by simp only [h2L]; dsimp only [Ln] at hrL ⊢; omega)⟩
    (by simp only [nat2Enc_len, h2L, boolBitEnc_len]; dsimp only [Ln] at hk hrL hLn4 ⊢; omega) (by simp only [nat2Enc_len, h2L, boolBitEnc_len]; dsimp only [Ln] at hk hrL ⊢; omega) (by norm_num) (by norm_num)
  have hP2 := pair_ts_poly tmPpPow (TM2Spec.snd natEnc natEnc) p (X := Ln ^ 4) (Y := Ln) (c₂ := 20) (s₂ := 20) (cT := 61 * 10 ^ 22) (cS := 81 * 10 ^ 8)
    (tmPpPow_cost p hk) ⟨by simp only [tm2Spec_snd_timeOf]; dsimp only [Ln] at hk hLn4 ⊢; omega, by simp only [tm2Spec_snd_spaceOf]; dsimp only [Ln] at hk ⊢; omega⟩
    (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hpowL hLn4 ⊢; omega) (by simp only [nat2Enc_len]; dsimp only [Ln] at hk hpowL ⊢; omega) (by norm_num) (by norm_num)
  have hEq := comp_ts_poly _ tmNatEq p hP2 (c₂ := 50) (s₂ := 50) (cT := 123 * 10 ^ 22) (cS := 82 * 10 ^ 8)
    ⟨(tmNatEq_timeOf_le _).trans (by dsimp only [Ln] at hpowL hLn4 ⊢; omega), (tmNatEq_spaceOf_le _).trans (by dsimp only [Ln] at hpowL ⊢; omega)⟩
    (by simp only [nat2Enc_len, boolBitEnc_len]; dsimp only [Ln] at hk hpowL hLn4 ⊢; omega) (by simp only [nat2Enc_len, boolBitEnc_len]; dsimp only [Ln] at hk hpowL ⊢; omega) (by norm_num) (by norm_num)
  dsimp only [tmPpHit]
  exact cond_ts_poly _ _ (TM2Spec.const nat2Enc boolBitEnc false) p hGe (c₂ := 123 * 10 ^ 22) (s₂ := 82 * 10 ^ 8)
    (cT := 3 * 10 ^ 24) (cS := 17 * 10 ^ 9)
    ⟨by split_ifs
        · exact hEq.1
        · clear hP1 hGe hP2 hEq; simp only [tm2Spec_const_timeOf, nat2Enc_len]
          have h0 : 2 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 5 ≤ 20 * Ln ^ 4 + 20 := by
            dsimp only [Ln] at hk hLn4 ⊢; omega
          exact le_trans h0 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)),
     by split_ifs
        · exact hEq.2
        · clear hP1 hGe hP2 hEq; simp only [tm2Spec_const_spaceOf, nat2Enc_len, boolBitEnc_len]; dsimp only [Ln] at hk ⊢; omega⟩
    (by clear hP1 hGe hP2 hEq; simp only [nat2Enc_len, boolBitEnc_len]; dsimp only [Ln] at hk hLn4 ⊢; omega)
    (by clear hP1 hGe hP2 hEq; simp only [nat2Enc_len, boolBitEnc_len]; dsimp only [Ln] at hk ⊢; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmPpHit

private def ppStepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ Bool :=
  if decide ((natEnc p.2).length < p.1) then .inr false
  else if (if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false)
       then .inr true
       else .inl (p.1 + 1, p.2)

private noncomputable def tmPpInner :
    TM2Spec nat2Enc (sumBitEnc nat2Enc boolBitEnc)
      (fun p => if (if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false)
        then .inr true else .inl (p.1 + 1, p.2)) :=
  TM2Spec.cond tmPpHit
    (TM2Spec.const nat2Enc (sumBitEnc nat2Enc boolBitEnc) (.inr true))
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAddConst 1)) (TM2Spec.snd natEnc natEnc))
      (tmInl nat2Enc boolBitEnc))

private lemma tmPpInner_cost (p : ℕ × ℕ) (hk : (natEnc p.1).length ≤ (natEnc p.2).length + 1) :
    let Ln := (natEnc p.2).length + 1
    tmPpInner.timeOf p ≤ 7 * 10 ^ 24 * Ln ^ 4 + 7 * 10 ^ 24 ∧
    tmPpInner.spaceOf p ≤ 18 * 10 ^ 9 * Ln + 18 * 10 ^ 9 := by
  intro Ln
  have hLn4 : Ln ≤ Ln ^ 4 := (pp_le_pow (by dsimp only [Ln]; omega)).2.2.1
  have hk1L : (natEnc (p.1 + 1)).length ≤ Ln + 1 := by have := natEnc_length_succ_le p.1; dsimp only [Ln] at hk ⊢; omega
  have hAdd := comp_ts (TM2Spec.fst natEnc natEnc) (tmAddConst 1) p ⟨le_rfl, le_rfl⟩ (tmAddConst_cost 1 p.1)
  have hNx := pair_ts _ (TM2Spec.snd natEnc natEnc) p hAdd ⟨le_rfl, le_rfl⟩
  have hInl := comp_ts _ (tmInl nat2Enc boolBitEnc) p hNx ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    nat2Enc_len, natEnc_length_one, sumBitEnc_inl_len] at hInl
  dsimp only [tmPpInner]
  exact cond_ts_poly tmPpHit _ _ p (tmPpHit_cost p hk) (c₂ := 5000) (s₂ := 5000)
    (cT := 7 * 10 ^ 24) (cS := 18 * 10 ^ 9)
    ⟨by cases h : (if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hInl.1.trans (by dsimp only [Ln] at hk hk1L hLn4 ⊢; omega)
        · simp only [↓reduceIte, tm2Spec_const_timeOf, nat2Enc_len]
          dsimp only [Ln] at hk hLn4 ⊢; omega,
     by cases h : (if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hInl.2.trans (by dsimp only [Ln] at hk hk1L ⊢; omega)
        · simp only [↓reduceIte, tm2Spec_const_spaceOf, nat2Enc_len, sumBitEnc_inr_len, boolBitEnc_len]
          dsimp only [Ln] at hk ⊢; omega⟩
    (by cases h : (if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len, boolBitEnc_len] <;>
        (dsimp only [Ln] at hk hk1L hLn4 ⊢; omega))
    (by cases h : (if decide (2 ≤ intRoot p.2 p.1) then decide (min ((intRoot p.2 p.1) ^ p.1) (p.2 + 1) = p.2) else false) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len, boolBitEnc_len] <;>
        (dsimp only [Ln] at hk hk1L ⊢; omega))
    (by norm_num) (by norm_num)

attribute [irreducible] tmPpInner

private noncomputable def tmPpStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc boolBitEnc) ppStepFn :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatBitLen) (TM2Spec.fst natEnc natEnc)) tmNatLt)
    (TM2Spec.const nat2Enc (sumBitEnc nat2Enc boolBitEnc) (.inr false))
    tmPpInner

private lemma tmPpStep_cost (p : ℕ × ℕ) :
    let W := (natEnc p.1).length + (natEnc p.2).length + 1
    tmPpStep.timeOf p ≤ 15 * 10 ^ 24 * W ^ 4 + 15 * 10 ^ 24 ∧
    tmPpStep.spaceOf p ≤ 19 * 10 ^ 9 * W + 19 * 10 ^ 9 := by
  intro W
  have hW4 : W ≤ W ^ 4 := (pp_le_pow (by dsimp only [W]; omega)).2.2.1
  have hLnW : (natEnc p.2).length + 1 ≤ W := by dsimp only [W]; omega
  have hk1L : (natEnc (p.1 + 1)).length ≤ W + 1 := by have := natEnc_length_succ_le p.1; dsimp only [W]; omega
  have hblL : (natEnc (natEnc p.2).length).length ≤ W := by have := natEnc_length_le_self (natEnc p.2).length; dsimp only [W]; omega
  have hBL := comp_ts (TM2Spec.snd natEnc natEnc) tmNatBitLen p ⟨le_rfl, le_rfl⟩
    ⟨tmNatBitLen_timeOf_le p.2, tmNatBitLen_spaceOf_le p.2⟩
  have hLt := comp_ts _ tmNatLt p (pair_ts _ (TM2Spec.fst natEnc natEnc) p hBL ⟨le_rfl, le_rfl⟩)
    ⟨tmNatLt_timeOf_le _, tmNatLt_spaceOf_le _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    nat2Enc_len, boolBitEnc_len] at hLt
  have hT : (TM2Spec.comp _ tmNatLt).timeOf p ≤ 2000 * W ^ 4 + 2000 ∧
      (TM2Spec.comp _ tmNatLt).spaceOf p ≤ 500 * W + 500 :=
    ⟨hLt.1.trans (by dsimp only [W] at hblL hW4 ⊢; omega),
     hLt.2.trans (by dsimp only [W] at hblL ⊢; omega)⟩
  dsimp only [tmPpStep]
  exact cond_ts_poly _ _ tmPpInner p hT (c₂ := 7 * 10 ^ 24) (s₂ := 18 * 10 ^ 9)
    (cT := 15 * 10 ^ 24) (cS := 19 * 10 ^ 9)
    ⟨by split_ifs with hgt
        · simp only [tm2Spec_const_timeOf, nat2Enc_len]
          have h0 : 2 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 5 ≤ 20 * W ^ 4 + 20 := by
            dsimp only [W] at hW4 ⊢; omega
          exact le_trans h0 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
        · have hk : (natEnc p.1).length ≤ (natEnc p.2).length + 1 := by
            have hle : p.1 ≤ (natEnc p.2).length := by simp only [decide_eq_true_eq, not_lt] at hgt; exact hgt
            exact le_trans (natEnc_length_le_self p.1) (by omega)
          exact le_trans (tmPpInner_cost p hk).1
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLnW 4)) _),
     by split_ifs with hgt
        · simp only [tm2Spec_const_spaceOf, nat2Enc_len, sumBitEnc_inr_len, boolBitEnc_len]
          dsimp only [W]; omega
        · have hk : (natEnc p.1).length ≤ (natEnc p.2).length + 1 := by
            have hle : p.1 ≤ (natEnc p.2).length := by simp only [decide_eq_true_eq, not_lt] at hgt; exact hgt
            exact le_trans (natEnc_length_le_self p.1) (by omega)
          exact le_trans (tmPpInner_cost p hk).2
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLnW) _)⟩
    (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len, boolBitEnc_len] <;>
        (dsimp only [W] at hk1L hW4 ⊢; omega))
    (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len, boolBitEnc_len] <;>
        (dsimp only [W] at hk1L ⊢; omega))
    (by norm_num) (by norm_num)

attribute [irreducible] tmPpStep

private noncomputable def tmPpLoop : TM2Spec nat2Enc boolBitEnc (fun p => ppSearch p.1 p.2) :=
  let W0 : ℕ × ℕ → ℕ := fun p => (natEnc p.1).length + (natEnc p.2).length + 1
  tmLoopBounded (fun p => ppSearch p.1 p.2) tmPpStep
    (fun p => ((natEnc p.2).length + 2 - p.1 + 1) * (5 * 10 ^ 26 * W0 p ^ 4 + 5 * 10 ^ 26))
    (fun p => 4 * 10 ^ 10 * W0 p + 4 * 10 ^ 10)
    (fun p0 => by
      set W := (natEnc p0.1).length + (natEnc p0.2).length + 1
      have hW4 : W ≤ W ^ 4 := (pp_le_pow (by dsimp only [W]; omega)).2.2.1
      refine loopTrace_of_measure_le
        (fun p : ℕ × ℕ => ppSearch p.1 p.2 = ppSearch p0.1 p0.2 ∧ p.2 = p0.2 ∧
          (natEnc p.1).length ≤ W)
        (fun p => (natEnc p.2).length + 1 - p.1) (fun p => ppSearch p.1 p.2)
        ((natEnc p0.2).length + 2 - p0.1 + 1) (5 * 10 ^ 26 * W ^ 4 + 5 * 10 ^ 26) (4 * 10 ^ 10 * W + 4 * 10 ^ 10)
        (fun p hp => by
          rcases hp with ⟨hinv, hn, hkW⟩
          have hWp : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 2 * W := by rw [hn]; dsimp only [W] at hkW ⊢; omega
          have hk1L : (natEnc (p.1 + 1)).length ≤ W + 1 := by have := natEnc_length_succ_le p.1; omega
          have hsmT : 4 * (nat2Enc p).length +
              4 * (match ppStepFn p with | .inl x' => (nat2Enc x').length | .inr b => (boolBitEnc b).length) + 12 ≤
              200 * W ^ 4 + 200 := by
            dsimp only [ppStepFn]; split_ifs <;> simp only [nat2Enc_len, boolBitEnc_len] <;> (rw [hn]; dsimp only [W] at hkW hk1L hW4 ⊢; omega)
          have hsmS : max (nat2Enc p).length
              (match ppStepFn p with | .inl x' => (nat2Enc x').length | .inr b => (boolBitEnc b).length) ≤
              50 * W + 50 := by
            dsimp only [ppStepFn]; split_ifs <;> simp only [nat2Enc_len, boolBitEnc_len] <;> (rw [hn]; dsimp only [W] at hkW hk1L ⊢; omega)
          have hWp4 : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 4 ≤ 16 * W ^ 4 := by
            have h1 := Nat.pow_le_pow_left hWp 4
            have h2 : (2 * W) ^ 4 = 16 * W ^ 4 := by ring
            rwa [h2] at h1
          have hC := tmPpStep_cost p
          have hCT : tmPpStep.timeOf p ≤ 24 * 10 ^ 25 * W ^ 4 + 15 * 10 ^ 24 :=
            le_trans hC.1 (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hWp4)
              (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) _)
          have hCS : tmPpStep.spaceOf p ≤ 38 * 10 ^ 9 * W + 19 * 10 ^ 9 :=
            le_trans hC.2 (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hWp)
              (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) _)
          have hCombT : 2 * tmPpStep.timeOf p + (4 * (nat2Enc p).length +
              4 * (match ppStepFn p with | .inl x' => (nat2Enc x').length | .inr b => (boolBitEnc b).length) + 12) ≤
              5 * 10 ^ 26 * W ^ 4 + 5 * 10 ^ 26 := by
            calc _ ≤ 2 * (24 * 10 ^ 25 * W ^ 4 + 15 * 10 ^ 24) + (200 * W ^ 4 + 200) :=
                  Nat.add_le_add (Nat.mul_le_mul_left 2 hCT) hsmT
              _ = (48 * 10 ^ 25 + 200) * W ^ 4 + (30 * 10 ^ 24 + 200) := by ring
              _ ≤ 5 * 10 ^ 26 * W ^ 4 + 5 * 10 ^ 26 := Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
          have hCombS : max (tmPpStep.spaceOf p) (max (nat2Enc p).length
              (match ppStepFn p with | .inl x' => (nat2Enc x').length | .inr b => (boolBitEnc b).length)) ≤
              4 * 10 ^ 10 * W + 4 * 10 ^ 10 :=
            max_le
              (le_trans hCS (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
              (le_trans hsmS (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
          refine ⟨?_, ?_, ?_⟩
          · cases hst : ppStepFn p with
            | inl x' => simp only [hst] at hCombT ⊢; simpa only [add_assoc] using hCombT
            | inr b => simp only [hst] at hCombT ⊢; simpa only [add_assoc] using hCombT
          · cases hst : ppStepFn p with
            | inl x' => simp only [hst] at hCombS ⊢; exact hCombS
            | inr b => simp only [hst] at hCombS ⊢; exact hCombS
          · clear hC hCT hCS hCombT hCombS hsmT hsmS hWp4 hWp hk1L
            dsimp only [ppStepFn]
            by_cases hgt : (natEnc p.2).length < p.1
            · simp only [hgt, decide_true, ↓reduceIte]; rw [ppSearch]; simp [hgt]
            · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
              by_cases hit : (if decide (2 ≤ intRoot p.2 p.1) = true then decide (min (intRoot p.2 p.1 ^ p.1) (p.2 + 1) = p.2) else false) = true
              · simp only [hit, ↓reduceIte]; rw [ppSearch]
                have h2 : decide (2 ≤ intRoot p.2 p.1) = true ∧ decide (min (intRoot p.2 p.1 ^ p.1) (p.2 + 1) = p.2) = true := by
                  split_ifs at hit with h; simp_all
                simp [hgt, h2.1, h2.2]
              · simp only [hit, Bool.false_eq_true, ↓reduceIte]
                have hnot : ¬ (decide (2 ≤ intRoot p.2 p.1) = true ∧ decide (min (intRoot p.2 p.1 ^ p.1) (p.2 + 1) = p.2) = true) := by
                  intro ⟨h1, h2⟩; simp [h1, h2] at hit
                have hrec : ppSearch (p.1 + 1) p.2 = ppSearch p.1 p.2 := by
                  conv_rhs => rw [ppSearch]
                  simp only [hgt, ↓reduceDIte, hnot, ↓reduceIte]
                have hk1W : (natEnc (p.1 + 1)).length ≤ W := by
                  have hle : p.1 ≤ (natEnc p0.2).length := by rw [← hn]; omega
                  have := natEnc_length_le_self (p.1 + 1); dsimp only [W]; omega
                exact ⟨⟨hrec.trans hinv, hn, hk1W⟩, hrec, by omega⟩)
        p0 ⟨rfl, rfl, by dsimp only [W]; omega⟩ (by omega))

private lemma tmPpLoop_two_cost (n : ℕ) :
    let Ln := (natEnc n).length + 1
    tmPpLoop.timeOf (2, n) ≤ 5 * 10 ^ 28 * Ln ^ 5 + 5 * 10 ^ 28 ∧
    tmPpLoop.spaceOf (2, n) ≤ 2 * 10 ^ 11 * Ln + 2 * 10 ^ 11 := by
  intro Ln
  have hLn5 : Ln ≤ Ln ^ 5 := (pp_le_pow (by dsimp only [Ln]; omega)).2.2.2
  have h2L : (natEnc 2).length = 2 := by decide
  have hW4 : (2 + (natEnc n).length + 1) ^ 4 ≤ 81 * Ln ^ 4 := by
    have h1 := Nat.pow_le_pow_left (by dsimp only [Ln]; omega : 2 + (natEnc n).length + 1 ≤ 3 * Ln) 4
    have h2 : (3 * Ln) ^ 4 = 81 * Ln ^ 4 := by ring
    rwa [h2] at h1
  have hIter : (natEnc n).length + 2 - 2 + 1 ≤ Ln := by dsimp only [Ln]; omega
  have hTail : 4 * (2 * 2 + 2 + (natEnc n).length) + 4 * 1 + 14 ≤ 100 * Ln ^ 5 + 100 := by
    dsimp only [Ln] at hLn5 ⊢; omega
  have hIn : max (2 * 2 + 2 + (natEnc n).length) 1 ≤ 10 * Ln + 10 := by dsimp only [Ln]; omega
  have hSadd : 1 + (2 * 2 + 2 + (natEnc n).length) + 1 ≤ 10 * Ln + 10 := by dsimp only [Ln]; omega
  dsimp only [tmPpLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  dsimp only
  simp only [nat2Enc_len, h2L, boolBitEnc_len]
  refine ⟨?_, ?_⟩
  · have hBody : 5 * 10 ^ 26 * (2 + (natEnc n).length + 1) ^ 4 + 5 * 10 ^ 26 ≤
        41 * 10 ^ 27 * Ln ^ 4 + 5 * 10 ^ 26 :=
      Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hW4)
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) _
    rw [loop_t_reassoc]
    calc _ ≤ Ln * (41 * 10 ^ 27 * Ln ^ 4 + 5 * 10 ^ 26) + (100 * Ln ^ 5 + 100) :=
          Nat.add_le_add (Nat.mul_le_mul hIter hBody) hTail
      _ = 41 * 10 ^ 27 * Ln ^ 5 + 5 * 10 ^ 26 * Ln + 100 * Ln ^ 5 + 100 := by ring
      _ ≤ 41 * 10 ^ 27 * Ln ^ 5 + 5 * 10 ^ 26 * Ln ^ 5 + 100 * Ln ^ 5 + 100 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hLn5) _) _) _
      _ = (41 * 10 ^ 27 + 5 * 10 ^ 26 + 100) * Ln ^ 5 + 100 := by ring
      _ ≤ 5 * 10 ^ 28 * Ln ^ 5 + 5 * 10 ^ 28 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
  · have h3 : 2 + (natEnc n).length + 1 ≤ 3 * Ln := by dsimp only [Ln]; omega
    have hS1 : 4 * 10 ^ 10 * (2 + (natEnc n).length + 1) + 4 * 10 ^ 10 ≤ 12 * 10 ^ 10 * Ln + 4 * 10 ^ 10 := by
      calc _ ≤ 4 * 10 ^ 10 * (3 * Ln) + 4 * 10 ^ 10 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _
        _ = 12 * 10 ^ 10 * Ln + 4 * 10 ^ 10 := by ring
    have hMx : max (4 * 10 ^ 10 * (2 + (natEnc n).length + 1) + 4 * 10 ^ 10)
        (max (2 * 2 + 2 + (natEnc n).length) 1) ≤ 12 * 10 ^ 10 * Ln + 4 * 10 ^ 10 :=
      max_le hS1 (le_trans hIn (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
    rw [loop_s_reassoc]
    calc _ ≤ (12 * 10 ^ 10 * Ln + 4 * 10 ^ 10) + (10 * Ln + 10) := Nat.add_le_add hMx hSadd
      _ = (12 * 10 ^ 10 + 10) * Ln + (4 * 10 ^ 10 + 10) := by ring
      _ ≤ 2 * 10 ^ 11 * Ln + 2 * 10 ^ 11 := Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)

attribute [irreducible] tmPpLoop

private noncomputable def tmIsPerfectPowerRaw :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe)
    (TM2Spec.const natEnc boolBitEnc false)
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 2) (TM2Spec.id natEnc)) tmPpLoop)

private lemma tmIsPerfectPowerRaw_cost (n : ℕ) :
    let Ln := (natEnc n).length + 1
    tmIsPerfectPowerRaw.timeOf n ≤ 3 * 10 ^ 29 * Ln ^ 5 + 3 * 10 ^ 29 ∧
    tmIsPerfectPowerRaw.spaceOf n ≤ 10 ^ 12 * Ln + 10 ^ 12 := by
  intro Ln
  have hLn5 : Ln ≤ Ln ^ 5 := (pp_le_pow (by dsimp only [Ln]; omega)).2.2.2
  have h2L : (natEnc 2).length = 2 := by decide
  have h3L : (natEnc 3).length = 2 := by decide
  have hP3 := pair_ts_poly (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3) n (X := Ln ^ 5) (Y := Ln)
    (c₁ := 20) (c₂ := 20) (s₁ := 20) (s₂ := 20) (cT := 300) (cS := 200)
    ⟨by simp only [tm2Spec_id_timeOf]; dsimp only [Ln] at hLn5 ⊢; omega, by simp only [tm2Spec_id_spaceOf]; dsimp only [Ln]; omega⟩
    ⟨by simp only [tm2Spec_const_timeOf]; dsimp only [Ln] at hLn5 ⊢; omega, by simp only [tm2Spec_const_spaceOf, h3L]; dsimp only [Ln]; omega⟩
    (by simp only [h3L]; dsimp only [Ln] at hLn5 ⊢; omega) (by simp only [h3L]; dsimp only [Ln]; omega) (by norm_num) (by norm_num)
  have hLe := comp_ts_poly _ tmNatLe n hP3 (c₂ := 50) (s₂ := 50) (cT := 1000) (cS := 400)
    ⟨(tmNatLe_timeOf_le _).trans (by simp only [h3L]; dsimp only [Ln] at hLn5 ⊢; omega),
     (tmNatLe_spaceOf_le _).trans (by simp only [h3L]; dsimp only [Ln]; omega)⟩
    (by simp only [nat2Enc_len, h3L, boolBitEnc_len]; dsimp only [Ln] at hLn5 ⊢; omega)
    (by simp only [nat2Enc_len, h3L, boolBitEnc_len]; dsimp only [Ln]; omega) (by norm_num) (by norm_num)
  have hP2 := pair_ts_poly (TM2Spec.const natEnc natEnc 2) (TM2Spec.id natEnc) n (X := Ln ^ 5) (Y := Ln)
    (c₁ := 20) (c₂ := 20) (s₁ := 20) (s₂ := 20) (cT := 300) (cS := 200)
    ⟨by simp only [tm2Spec_const_timeOf]; dsimp only [Ln] at hLn5 ⊢; omega, by simp only [tm2Spec_const_spaceOf, h2L]; dsimp only [Ln]; omega⟩
    ⟨by simp only [tm2Spec_id_timeOf]; dsimp only [Ln] at hLn5 ⊢; omega, by simp only [tm2Spec_id_spaceOf]; dsimp only [Ln]; omega⟩
    (by simp only [h2L]; dsimp only [Ln] at hLn5 ⊢; omega) (by simp only [h2L]; dsimp only [Ln]; omega) (by norm_num) (by norm_num)
  have hLoop := comp_ts_poly _ tmPpLoop n hP2 (tmPpLoop_two_cost n) (cT := 11 * 10 ^ 28) (cS := 3 * 10 ^ 11)
    (by simp only [nat2Enc_len, h2L, boolBitEnc_len]; dsimp only [Ln] at hLn5 ⊢; omega)
    (by simp only [nat2Enc_len, h2L, boolBitEnc_len]; dsimp only [Ln]; omega) (by norm_num) (by norm_num)
  dsimp only [tmIsPerfectPowerRaw]
  exact cond_ts_poly _ (TM2Spec.const natEnc boolBitEnc false) _ n hLe (c₂ := 11 * 10 ^ 28) (s₂ := 3 * 10 ^ 11) (cT := 3 * 10 ^ 29) (cS := 10 ^ 12)
    ⟨by split_ifs
        · clear hP3 hLe hP2 hLoop; simp only [tm2Spec_const_timeOf]
          have h0 : 2 * (natEnc n).length + 5 ≤ 20 * Ln ^ 5 + 20 := by dsimp only [Ln] at hLn5 ⊢; omega
          exact le_trans h0 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
        · exact hLoop.1,
     by split_ifs
        · clear hP3 hLe hP2 hLoop; simp only [tm2Spec_const_spaceOf, boolBitEnc_len]; dsimp only [Ln]; omega
        · exact hLoop.2⟩
    (by clear hP3 hLe hP2 hLoop; simp only [boolBitEnc_len]; dsimp only [Ln] at hLn5 ⊢; omega)
    (by clear hP3 hLe hP2 hLoop; simp only [boolBitEnc_len]; dsimp only [Ln]; omega) (by norm_num) (by norm_num)
attribute [irreducible] tmIsPerfectPowerRaw

/-- `FinTM2` perfect-power decider `isPerfectPower` in `O((|n|+1)^5)` time and `O(|n|+1)` space. -/
noncomputable def tmIsPerfectPower : TM2Spec natEnc boolBitEnc isPerfectPower :=
  tmIsPerfectPowerRaw.weaken
    (fun n => (show (if decide (n ≤ 3) then false else ppSearch 2 n) = isPerfectPower n by
      unfold isPerfectPower; by_cases h : n ≤ 3 <;> simp [h]))
    tmIsPerfectPowerRaw.timeOf tmIsPerfectPowerRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmIsPerfectPower_cost (n : ℕ) :
    let Ln := (natEnc n).length + 1
    tmIsPerfectPower.timeOf n ≤ 3 * 10 ^ 29 * Ln ^ 5 + 3 * 10 ^ 29 ∧
    tmIsPerfectPower.spaceOf n ≤ 10 ^ 12 * Ln + 10 ^ 12 := by
  dsimp only [tmIsPerfectPower]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  exact tmIsPerfectPowerRaw_cost n

theorem tmIsPerfectPower_timeOf_le (n : ℕ) :
    tmIsPerfectPower.timeOf n ≤ 3 * 10 ^ 29 * ((natEnc n).length + 1) ^ 5 + 3 * 10 ^ 29 :=
  (tmIsPerfectPower_cost n).1

theorem tmIsPerfectPower_spaceOf_le (n : ℕ) :
    tmIsPerfectPower.spaceOf n ≤ 10 ^ 12 * ((natEnc n).length + 1) + 10 ^ 12 :=
  (tmIsPerfectPower_cost n).2

attribute [irreducible] tmIsPerfectPower

/-! ## Section 2: Range LCM `L_M = lcm(1, ..., M)` (`lcmRange`, `tmLcmRange`) -/

/-- Least common multiple `L_M = lcm(1, ..., M)`, directly equal to `NumberTheory.L_M M`. -/
def lcmRange (M : ℕ) : ℕ := NumberTheory.L_M M

theorem lcmRange_pos (M : ℕ) : 0 < lcmRange M := NumberTheory.L_M_pos M

theorem dvd_lcmRange {M m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ M) : m ∣ lcmRange M :=
  NumberTheory.dvd_L_M hm1 hm2

theorem lcmRange_le_two_pow (M : ℕ) : lcmRange M ≤ 2 ^ (2 * M) :=
  NumberTheory.L_M_le_two_pow_two_mul M

theorem natEnc_lcmRange_length_le (M : ℕ) : (natEnc (lcmRange M)).length ≤ 2 * M + 1 := by
  have h1 : (natEnc (lcmRange M)).length ≤ (natEnc (1 * 2 ^ (2 * M))).length := by
    rw [one_mul]; exact natEnc_length_mono (lcmRange_le_two_pow M)
  have h2 := natEnc_length_mul_two_pow_le 1 (2 * M)
  rw [natEnc_length_one] at h2
  omega

private lemma lcmRange_zero : lcmRange 0 = 1 := by decide

private lemma lcmRange_succ (k : ℕ) : lcmRange (k + 1) = Nat.lcm (lcmRange k) (k + 1) := by
  apply Nat.dvd_antisymm
  · change (Finset.Icc 1 (k + 1)).lcm id ∣ _
    refine Finset.lcm_dvd fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    by_cases hmk : m ≤ k
    · exact dvd_trans (NumberTheory.dvd_L_M hm.1 hmk) (Nat.dvd_lcm_left _ _)
    · have : m = k + 1 := by omega
      subst this; exact Nat.dvd_lcm_right _ _
  · refine Nat.lcm_dvd ?_ (NumberTheory.dvd_L_M (by omega) le_rfl)
    change (Finset.Icc 1 k).lcm id ∣ _
    refine Finset.lcm_dvd fun m hm => ?_
    rw [Finset.mem_Icc] at hm; dsimp only [id]
    exact NumberTheory.dvd_L_M hm.1 (by omega)

private lemma div_gcd_mul_eq_lcm (a b : ℕ) : a / Nat.gcd a b * b = Nat.lcm a b := by
  by_cases hg : Nat.gcd a b = 0
  · have ha : a = 0 := (Nat.gcd_eq_zero_iff.mp hg).1
    subst ha; simp
  · have hpos : 0 < Nat.gcd a b := Nat.pos_of_ne_zero hg
    rw [Nat.div_mul_right_comm (Nat.gcd_dvd_left a b), ← Nat.gcd_mul_lcm a b, Nat.mul_div_right _ hpos]

/-- Iterative LCM loop computing `lcm(acc, k, k+1, ..., M)`. -/
def lcmLoop (acc k M : ℕ) : ℕ :=
  if _h : M < k then acc
  else lcmLoop (acc / Nat.gcd acc k * k) (k + 1) M
termination_by M + 1 - k
decreasing_by omega

private lemma lcmLoop_eq (M : ℕ) :
    ∀ d k, M + 1 - k = d → 1 ≤ k → k ≤ M + 1 → lcmLoop (lcmRange (k - 1)) k M = lcmRange M := by
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k hd hk1 hk
    rw [lcmLoop]
    by_cases hgt : M < k
    · simp only [hgt, ↓reduceDIte]
      have : k - 1 = M := by omega
      rw [this]
    · simp only [hgt, ↓reduceDIte]
      rw [div_gcd_mul_eq_lcm]
      have hsucc : Nat.lcm (lcmRange (k - 1)) k = lcmRange k := by
        have hkm : k - 1 + 1 = k := by omega
        conv_rhs => rw [← hkm, lcmRange_succ, hkm]
      rw [hsucc]
      simpa using ih (M + 1 - (k + 1)) (by omega) (k + 1) rfl (by omega) (by omega)

private lemma lcmLoop_init_eq (M : ℕ) : lcmLoop 1 1 M = lcmRange M := by
  simpa [lcmRange_zero] using lcmLoop_eq M (M + 1 - 1) 1 rfl le_rfl (by omega)

private noncomputable def tmLcmQ : TM2Spec nat3Enc natEnc (fun s => s.1 / Nat.gcd s.1 s.2.1) :=
  TM2Spec.comp
    (TM2Spec.pair tmP3_1 (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmEuclidGcd))
    tmNatDiv

private lemma tmLcmQ_cost (s : ℕ × (ℕ × ℕ)) :
    let W := (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmLcmQ.timeOf s ≤ 2 * 10 ^ 12 * W ^ 3 + 2 * 10 ^ 12 ∧
    tmLcmQ.spaceOf s ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 := by
  intro W
  have hW3 : W ≤ W ^ 3 := (pp_le_pow (by dsimp only [W]; omega)).2.1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by dsimp only [W]; omega)
  have hgL : (natEnc (Nat.gcd s.1 s.2.1)).length ≤ (natEnc s.1).length + (natEnc s.2.1).length := by
    by_cases h0 : s.1 = 0
    · rw [h0]; simp
    · exact le_trans (natEnc_length_mono (Nat.gcd_le_left s.2.1 (Nat.pos_of_ne_zero h0))) (by omega)
  have hqL : (natEnc (s.1 / Nat.gcd s.1 s.2.1)).length ≤ (natEnc s.1).length :=
    natEnc_length_mono (Nat.div_le_self _ _)
  have hP := tmP3_cost s
  have hP1 : tmP3_1.timeOf s ≤ 200 * W ^ 3 + 200 ∧ tmP3_1.spaceOf s ≤ 100 * W + 100 :=
    ⟨hP.1.1.trans (by dsimp only [W] at hW3 ⊢; omega), hP.1.2.trans (by dsimp only [W]; omega)⟩
  have hP2 : tmP3_2.timeOf s ≤ 200 * W ^ 3 + 200 ∧ tmP3_2.spaceOf s ≤ 100 * W + 100 :=
    ⟨hP.2.1.1.trans (by dsimp only [W] at hW3 ⊢; omega), hP.2.1.2.trans (by dsimp only [W]; omega)⟩
  have hP12 := pair_ts_poly tmP3_1 tmP3_2 s hP1 hP2 (cT := 1000) (cS := 400)
    (by simp only [nat3Enc_len]; dsimp only [W] at hW3 ⊢; omega)
    (by simp only [nat3Enc_len]; dsimp only [W]; omega) (by norm_num) (by norm_num)
  have hG : tmEuclidGcd.timeOf (s.1, s.2.1) ≤ 10 ^ 11 * W ^ 3 + 10 ^ 11 ∧
      tmEuclidGcd.spaceOf (s.1, s.2.1) ≤ 60000 * W + 60000 :=
    ⟨le_trans (tmEuclidGcd_timeOf_le (s.1, s.2.1))
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [W]; omega) 3)) _),
     le_trans (tmEuclidGcd_spaceOf_le (s.1, s.2.1))
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp only [W]; omega)) _)⟩
  have hCG := comp_ts_poly _ tmEuclidGcd s hP12 hG (cT := 3 * 10 ^ 11) (cS := 10 ^ 5)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hgL hW3 ⊢; omega)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hgL ⊢; omega) (by norm_num) (by norm_num)
  have hPair := pair_ts_poly tmP3_1 _ s hP1 hCG (cT := 7 * 10 ^ 11) (cS := 2 * 10 ^ 5)
    (by simp only [nat3Enc_len]; dsimp only [W] at hgL hW3 ⊢; omega)
    (by simp only [nat3Enc_len]; dsimp only [W] at hgL ⊢; omega) (by norm_num) (by norm_num)
  have hD : tmNatDiv.timeOf (s.1, Nat.gcd s.1 s.2.1) ≤ 2 * 10 ^ 9 * W ^ 3 + 2 * 10 ^ 9 ∧
      tmNatDiv.spaceOf (s.1, Nat.gcd s.1 s.2.1) ≤ 10 ^ 5 * W + 10 ^ 5 := by
    have hsum : (natEnc s.1).length + (natEnc (Nat.gcd s.1 s.2.1)).length + 1 ≤ 2 * W := by
      dsimp only [W] at hgL ⊢; omega
    have hsq : ((natEnc s.1).length + (natEnc (Nat.gcd s.1 s.2.1)).length + 1) ^ 2 ≤ 4 * W ^ 3 := by
      have h1 := Nat.pow_le_pow_left hsum 2
      have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
      exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left 4 hW23)
    refine ⟨le_trans (tmNatDiv_timeOf_le _) (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
      le_trans (tmNatDiv_spaceOf_le _) (by dsimp only [W] at hgL ⊢; omega)⟩
  dsimp only [tmLcmQ]
  exact comp_ts_poly _ tmNatDiv s hPair hD (cT := 2 * 10 ^ 12) (cS := 4 * 10 ^ 5)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hgL hqL hW3 ⊢; omega)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hgL hqL ⊢; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmLcmQ

private noncomputable def tmLcmNextAcc :
    TM2Spec nat3Enc natEnc (fun s => s.1 / Nat.gcd s.1 s.2.1 * s.2.1) :=
  TM2Spec.comp (TM2Spec.pair tmLcmQ tmP3_2) tmSchoolMul

private lemma tmLcmNextAcc_cost (s : ℕ × (ℕ × ℕ)) :
    let W := (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmLcmNextAcc.timeOf s ≤ 9 * 10 ^ 12 * W ^ 3 + 9 * 10 ^ 12 ∧
    tmLcmNextAcc.spaceOf s ≤ 6 * 10 ^ 5 * W + 6 * 10 ^ 5 := by
  intro W
  have hW3 : W ≤ W ^ 3 := (pp_le_pow (by dsimp only [W]; omega)).2.1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by dsimp only [W]; omega)
  have hqL : (natEnc (s.1 / Nat.gcd s.1 s.2.1)).length ≤ (natEnc s.1).length :=
    natEnc_length_mono (Nat.div_le_self _ _)
  have hmulL : (natEnc (s.1 / Nat.gcd s.1 s.2.1 * s.2.1)).length ≤ W := by
    have := natEnc_length_mul_le (s.1 / Nat.gcd s.1 s.2.1) s.2.1; dsimp only [W]; omega
  have hP := tmP3_cost s
  have hP2 : tmP3_2.timeOf s ≤ 200 * W ^ 3 + 200 ∧ tmP3_2.spaceOf s ≤ 100 * W + 100 :=
    ⟨hP.2.1.1.trans (by dsimp only [W] at hW3 ⊢; omega), hP.2.1.2.trans (by dsimp only [W]; omega)⟩
  have hPair := pair_ts_poly tmLcmQ tmP3_2 s (X := W ^ 3) (Y := W) (tmLcmQ_cost s) hP2 (cT := 41 * 10 ^ 11) (cS := 45 * 10 ^ 4)
    (by simp only [nat3Enc_len]; dsimp only [W] at hW3 ⊢; omega)
    (by simp only [nat3Enc_len]; dsimp only [W]; omega) (by norm_num) (by norm_num)
  have hM : tmSchoolMul.timeOf (s.1 / Nat.gcd s.1 s.2.1, s.2.1) ≤ 10 ^ 8 * W ^ 3 + 10 ^ 8 ∧
      tmSchoolMul.spaceOf (s.1 / Nat.gcd s.1 s.2.1, s.2.1) ≤ 10 ^ 5 * W + 10 ^ 5 := by
    have hsum : (natEnc (s.1 / Nat.gcd s.1 s.2.1)).length + (natEnc s.2.1).length + 1 ≤ W := by
      dsimp only [W]; omega
    have hsq : ((natEnc (s.1 / Nat.gcd s.1 s.2.1)).length + (natEnc s.2.1).length + 1) ^ 2 ≤ W ^ 3 :=
      le_trans (Nat.pow_le_pow_left hsum 2) hW23
    refine ⟨le_trans (tmSchoolMul_timeOf_le _) (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
        (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
      le_trans (tmSchoolMul_spaceOf_le _) (by dsimp only [W]; omega)⟩
  dsimp only [tmLcmNextAcc]
  exact comp_ts_poly _ tmSchoolMul s hPair hM (cT := 9 * 10 ^ 12) (cS := 6 * 10 ^ 5)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hmulL hW3 ⊢; omega)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hmulL ⊢; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmLcmNextAcc

private def lcmStepFn (s : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (s.2.2 < s.2.1) then .inr s.1
  else .inl (s.1 / Nat.gcd s.1 s.2.1 * s.2.1, (s.2.1 + 1, s.2.2))

private noncomputable def tmLcmStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) lcmStepFn :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair tmP3_3 tmP3_2) tmNatLt)
    (TM2Spec.comp tmP3_1 (tmInr nat3Enc natEnc))
    (TM2Spec.comp
      (TM2Spec.pair tmLcmNextAcc (TM2Spec.pair (TM2Spec.comp tmP3_2 (tmAddConst 1)) tmP3_3))
      (tmInl nat3Enc natEnc))

private lemma tmLcmStep_cost (s : ℕ × (ℕ × ℕ)) :
    let W := (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmLcmStep.timeOf s ≤ 8 * 10 ^ 13 * W ^ 3 + 8 * 10 ^ 13 ∧
    tmLcmStep.spaceOf s ≤ 2 * 10 ^ 6 * W + 2 * 10 ^ 6 := by
  intro W
  have hW3 : W ≤ W ^ 3 := (pp_le_pow (by dsimp only [W]; omega)).2.1
  have hmulL : (natEnc (s.1 / Nat.gcd s.1 s.2.1 * s.2.1)).length ≤ W := by
    have hq := natEnc_length_mono (Nat.div_le_self s.1 (Nat.gcd s.1 s.2.1))
    have hm := natEnc_length_mul_le (s.1 / Nat.gcd s.1 s.2.1) s.2.1
    dsimp only [W]; omega
  have hk1L : (natEnc (s.2.1 + 1)).length ≤ W + 1 := by have := natEnc_length_succ_le s.2.1; dsimp only [W]; omega
  have hP := tmP3_cost s
  have hP1 : tmP3_1.timeOf s ≤ 200 * W ^ 3 + 200 ∧ tmP3_1.spaceOf s ≤ 100 * W + 100 :=
    ⟨hP.1.1.trans (by dsimp only [W] at hW3 ⊢; omega), hP.1.2.trans (by dsimp only [W]; omega)⟩
  have hP2 : tmP3_2.timeOf s ≤ 200 * W ^ 3 + 200 ∧ tmP3_2.spaceOf s ≤ 100 * W + 100 :=
    ⟨hP.2.1.1.trans (by dsimp only [W] at hW3 ⊢; omega), hP.2.1.2.trans (by dsimp only [W]; omega)⟩
  have hP3 : tmP3_3.timeOf s ≤ 200 * W ^ 3 + 200 ∧ tmP3_3.spaceOf s ≤ 100 * W + 100 :=
    ⟨hP.2.2.1.trans (by dsimp only [W] at hW3 ⊢; omega), hP.2.2.2.trans (by dsimp only [W]; omega)⟩
  have hTst := comp_ts_poly _ tmNatLt s
    (pair_ts_poly tmP3_3 tmP3_2 s hP3 hP2 (cT := 1000) (cS := 400)
      (by simp only [nat3Enc_len]; dsimp only [W] at hW3 ⊢; omega) (by simp only [nat3Enc_len]; dsimp only [W]; omega) (by norm_num) (by norm_num))
    (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 600)
    ⟨(tmNatLt_timeOf_le _).trans (by dsimp only [W] at hW3 ⊢; omega), (tmNatLt_spaceOf_le _).trans (by dsimp only [W]; omega)⟩
    (by simp only [nat3Enc_len, nat2Enc_len, boolBitEnc_len]; dsimp only [W] at hW3 ⊢; omega) (by simp only [nat3Enc_len, nat2Enc_len, boolBitEnc_len]; dsimp only [W]; omega) (by norm_num) (by norm_num)
  have hInr := comp_ts_poly tmP3_1 (tmInr nat3Enc natEnc) s hP1 (c₂ := 50) (s₂ := 50) (cT := 1000) (cS := 400)
    ⟨(tmInr_timeOf_le _ _ _).trans (by dsimp only [W] at hW3 ⊢; omega), (tmInr_spaceOf_le _ _ _).trans (by dsimp only [W]; omega)⟩
    (by simp only [nat3Enc_len, sumBitEnc_inr_len]; dsimp only [W] at hW3 ⊢; omega) (by simp only [nat3Enc_len, sumBitEnc_inr_len]; dsimp only [W]; omega) (by norm_num) (by norm_num)
  have hK1 := comp_ts_poly tmP3_2 (tmAddConst 1) s hP2 (c₂ := 500) (s₂ := 500) (cT := 2000) (cS := 1000)
    ⟨(tmAddConst_cost 1 s.2.1).1.trans (by rw [natEnc_length_one]; dsimp only [W] at hW3 ⊢; omega), (tmAddConst_cost 1 s.2.1).2.trans (by rw [natEnc_length_one]; dsimp only [W]; omega)⟩
    (by simp only [nat3Enc_len]; dsimp only [W] at hk1L hW3 ⊢; omega) (by simp only [nat3Enc_len]; dsimp only [W] at hk1L ⊢; omega) (by norm_num) (by norm_num)
  have hR := pair_ts_poly _ tmP3_3 s hK1 hP3 (cT := 5000) (cS := 2000)
    (by simp only [nat3Enc_len]; dsimp only [W] at hk1L hW3 ⊢; omega) (by simp only [nat3Enc_len]; dsimp only [W] at hk1L ⊢; omega) (by norm_num) (by norm_num)
  have hNx := pair_ts_poly tmLcmNextAcc _ s (tmLcmNextAcc_cost s) hR (cT := 19 * 10 ^ 12) (cS := 7 * 10 ^ 5)
    (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hmulL hk1L hW3 ⊢; omega) (by simp only [nat3Enc_len, nat2Enc_len]; dsimp only [W] at hmulL hk1L ⊢; omega) (by norm_num) (by norm_num)
  have hInl := comp_ts_poly _ (tmInl nat3Enc natEnc) s hNx (c₂ := 50) (s₂ := 50) (cT := 39 * 10 ^ 12) (cS := 8 * 10 ^ 5)
    ⟨(tmInl_timeOf_le _ _ _).trans (by simp only [nat3Enc_len]; dsimp only [W] at hmulL hk1L hW3 ⊢; omega), (tmInl_spaceOf_le _ _ _).trans (by simp only [nat3Enc_len]; dsimp only [W] at hmulL hk1L ⊢; omega)⟩
    (by simp only [nat3Enc_len, sumBitEnc_inl_len]; dsimp only [W] at hmulL hk1L hW3 ⊢; omega) (by simp only [nat3Enc_len, sumBitEnc_inl_len]; dsimp only [W] at hmulL hk1L ⊢; omega) (by norm_num) (by norm_num)
  dsimp only [tmLcmStep]
  exact cond_ts_poly _ _ _ s hTst (c₂ := 39 * 10 ^ 12) (s₂ := 8 * 10 ^ 5) (cT := 8 * 10 ^ 13) (cS := 2 * 10 ^ 6)
    ⟨by split_ifs
        · exact hInr.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
        · exact hInl.1,
     by split_ifs
        · exact hInr.2.trans (by omega)
        · exact hInl.2⟩
    (by split_ifs <;> simp only [nat3Enc_len, sumBitEnc_inl_len, sumBitEnc_inr_len] <;> (dsimp only [W] at hmulL hk1L hW3 ⊢; omega))
    (by split_ifs <;> simp only [nat3Enc_len, sumBitEnc_inl_len, sumBitEnc_inr_len] <;> (dsimp only [W] at hmulL hk1L ⊢; omega))
    (by norm_num) (by norm_num)

attribute [irreducible] tmLcmStep

private noncomputable def tmLcmLoop :
    TM2Spec nat3Enc natEnc (fun s => lcmLoop s.1 s.2.1 s.2.2) :=
  let B0 : ℕ × (ℕ × ℕ) → ℕ := fun s => (natEnc s.1).length + (natEnc s.2.1).length + s.2.2 + 1
  tmLoopBounded (fun s => lcmLoop s.1 s.2.1 s.2.2) tmLcmStep
    (fun s => (s.2.2 + 2 - s.2.1 + 1) * (11 * 10 ^ 15 * B0 s ^ 3 + 11 * 10 ^ 15))
    (fun s => 10 ^ 7 * B0 s + 10 ^ 7)
    (fun s0 => by
      set B := (natEnc s0.1).length + (natEnc s0.2.1).length + s0.2.2 + 1
      have hB3 : B ≤ B ^ 3 := (pp_le_pow (by dsimp only [B]; omega)).2.1
      refine loopTrace_of_measure_le
        (fun s : ℕ × (ℕ × ℕ) =>
          lcmLoop s.1 s.2.1 s.2.2 = lcmLoop s0.1 s0.2.1 s0.2.2 ∧
          s.2.2 = s0.2.2 ∧
          s.1 ≤ s0.1 * lcmRange s0.2.2 ∧
          (s.1 = 0 ∨ s.1 ∣ s0.1 * lcmRange s0.2.2) ∧
          (natEnc s.2.1).length ≤ (natEnc s0.2.1).length + s0.2.2 + 1)
        (fun s => s.2.2 + 1 - s.2.1) (fun s => lcmLoop s.1 s.2.1 s.2.2)
        (s0.2.2 + 2 - s0.2.1 + 1) (11 * 10 ^ 15 * B ^ 3 + 11 * 10 ^ 15) (10 ^ 7 * B + 10 ^ 7)
        (fun s hs => by
          rcases hs with ⟨hinv, hM, hle, hdvd, hkL⟩
          have haL : (natEnc s.1).length ≤ (natEnc s0.1).length + 2 * s0.2.2 := by
            have h1 : s.1 ≤ s0.1 * 2 ^ (2 * s0.2.2) :=
              le_trans hle (Nat.mul_le_mul_left s0.1 (lcmRange_le_two_pow s0.2.2))
            exact le_trans (natEnc_length_mono h1) (natEnc_length_mul_two_pow_le s0.1 (2 * s0.2.2))
          have hML : (natEnc s.2.2).length ≤ s0.2.2 + 1 := by
            rw [hM]; exact le_trans (natEnc_length_le_self s0.2.2) (by omega)
          have hWs : (natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1 ≤ 4 * B := by
            dsimp only [B] at haL hkL hML ⊢; omega
          have hWs3 : ((natEnc s.1).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1) ^ 3 ≤ 64 * B ^ 3 := by
            have h1 := Nat.pow_le_pow_left hWs 3
            have h2 : (4 * B) ^ 3 = 64 * B ^ 3 := by ring
            rwa [h2] at h1
          have hmulL : (natEnc (s.1 / Nat.gcd s.1 s.2.1 * s.2.1)).length ≤ 4 * B := by
            have hq := natEnc_length_mono (Nat.div_le_self s.1 (Nat.gcd s.1 s.2.1))
            have hm := natEnc_length_mul_le (s.1 / Nat.gcd s.1 s.2.1) s.2.1
            omega
          have hk1L : (natEnc (s.2.1 + 1)).length ≤ 2 * B := by
            have := natEnc_length_succ_le s.2.1; dsimp only [B] at hkL ⊢; omega
          have hsmT : 4 * (nat3Enc s).length +
              4 * (match lcmStepFn s with | .inl x' => (nat3Enc x').length | .inr b => (natEnc b).length) + 12 ≤
              200 * B ^ 3 + 200 := by
            dsimp only [lcmStepFn]; split_ifs <;> simp only [nat3Enc_len] <;> omega
          have hsmS : max (nat3Enc s).length
              (match lcmStepFn s with | .inl x' => (nat3Enc x').length | .inr b => (natEnc b).length) ≤
              50 * B + 50 := by
            dsimp only [lcmStepFn]; split_ifs <;> simp only [nat3Enc_len] <;> omega
          have hC := tmLcmStep_cost s
          have hCT : tmLcmStep.timeOf s ≤ 52 * 10 ^ 14 * B ^ 3 + 8 * 10 ^ 13 :=
            le_trans hC.1 (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hWs3)
              (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) _)
          have hCS : tmLcmStep.spaceOf s ≤ 8 * 10 ^ 6 * B + 2 * 10 ^ 6 :=
            le_trans hC.2 (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hWs)
              (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) _)
          have hCombT : 2 * tmLcmStep.timeOf s + (4 * (nat3Enc s).length +
              4 * (match lcmStepFn s with | .inl x' => (nat3Enc x').length | .inr b => (natEnc b).length) + 12) ≤
              11 * 10 ^ 15 * B ^ 3 + 11 * 10 ^ 15 := by
            calc _ ≤ 2 * (52 * 10 ^ 14 * B ^ 3 + 8 * 10 ^ 13) + (200 * B ^ 3 + 200) :=
                  Nat.add_le_add (Nat.mul_le_mul_left 2 hCT) hsmT
              _ = (104 * 10 ^ 14 + 200) * B ^ 3 + (16 * 10 ^ 13 + 200) := by ring
              _ ≤ 11 * 10 ^ 15 * B ^ 3 + 11 * 10 ^ 15 := Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
          have hCombS : max (tmLcmStep.spaceOf s) (max (nat3Enc s).length
              (match lcmStepFn s with | .inl x' => (nat3Enc x').length | .inr b => (natEnc b).length)) ≤
              10 ^ 7 * B + 10 ^ 7 :=
            max_le
              (le_trans hCS (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
              (le_trans hsmS (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
          refine ⟨?_, ?_, ?_⟩
          · cases hst : lcmStepFn s with
            | inl x' => simp only [hst] at hCombT ⊢; simpa only [add_assoc] using hCombT
            | inr b => simp only [hst] at hCombT ⊢; simpa only [add_assoc] using hCombT
          · cases hst : lcmStepFn s with
            | inl x' => simp only [hst] at hCombS ⊢; exact hCombS
            | inr b => simp only [hst] at hCombS ⊢; exact hCombS
          · clear hC hCT hCS hCombT hCombS hsmT hsmS hWs3 hWs hmulL hk1L
            dsimp only [lcmStepFn]
            by_cases hgt : s.2.2 < s.2.1
            · simp only [hgt, decide_true, ↓reduceIte]; rw [lcmLoop]; simp [hgt]
            · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
              have hrec : lcmLoop (s.1 / Nat.gcd s.1 s.2.1 * s.2.1) (s.2.1 + 1) s.2.2 =
                  lcmLoop s.1 s.2.1 s.2.2 := by
                conv_rhs => rw [lcmLoop]; simp [hgt]
              have hdvd' : s.1 / Nat.gcd s.1 s.2.1 * s.2.1 = 0 ∨ s.1 / Nat.gcd s.1 s.2.1 * s.2.1 ∣ s0.1 * lcmRange s0.2.2 := by
                rw [div_gcd_mul_eq_lcm]
                by_cases hk0 : s.2.1 = 0
                · left; simp [hk0]
                · rcases hdvd with h0 | hd
                  · left; simp [h0]
                  · right
                    exact Nat.lcm_dvd hd (dvd_trans (dvd_lcmRange (by omega) (by omega)) (dvd_mul_left _ _))
              have hle' : s.1 / Nat.gcd s.1 s.2.1 * s.2.1 ≤ s0.1 * lcmRange s0.2.2 := by
                rcases hdvd' with h0 | hd
                · omega
                · by_cases hs0 : s0.1 = 0
                  · have : s.1 = 0 := by rw [hs0, zero_mul] at hle; omega
                    simp [this]
                  · exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hs0) (lcmRange_pos _)) hd
              have hkL' : (natEnc (s.2.1 + 1)).length ≤ (natEnc s0.2.1).length + s0.2.2 + 1 :=
                le_trans (natEnc_length_le_self (s.2.1 + 1)) (by omega)
              exact ⟨⟨hrec.trans hinv, hM, hle', hdvd', hkL'⟩, hrec, by omega⟩)
        s0 ⟨rfl, rfl, Nat.le_mul_of_pos_right _ (lcmRange_pos _), Or.inr (dvd_mul_right _ _), by omega⟩ (by omega))

private lemma tmLcmLoop_init_cost (M : ℕ) :
    let L := M + 1
    tmLcmLoop.timeOf (1, (1, M)) ≤ 7 * 10 ^ 17 * L ^ 4 + 7 * 10 ^ 17 ∧
    tmLcmLoop.spaceOf (1, (1, M)) ≤ 5 * 10 ^ 7 * L + 5 * 10 ^ 7 := by
  intro L
  have hL4 : L ≤ L ^ 4 := (pp_le_pow (by dsimp only [L]; omega)).2.2.1
  have hML : (natEnc M).length ≤ L := le_trans (natEnc_length_le_self M) (by dsimp only [L]; omega)
  have hOutL : (natEnc (lcmRange M)).length ≤ 2 * L := by have := natEnc_lcmRange_length_le M; dsimp only [L]; omega
  have hB3 : (1 + 1 + M + 1) ^ 3 ≤ 27 * L ^ 3 := by
    have h1 := Nat.pow_le_pow_left (by dsimp only [L]; omega : 1 + 1 + M + 1 ≤ 3 * L) 3
    have h2 : (3 * L) ^ 3 = 27 * L ^ 3 := by ring
    rwa [h2] at h1
  have hIter : M + 2 - 1 + 1 ≤ 2 * L := by dsimp only [L]; omega
  have hTail : 4 * (2 * 1 + 2 * 1 + (natEnc M).length + 4) + 4 * (natEnc (lcmRange M)).length + 14 ≤
      100 * L ^ 4 + 100 := by dsimp only [L] at hML hOutL hL4 ⊢; omega
  have hIn : max (2 * 1 + 2 * 1 + (natEnc M).length + 4) (natEnc (lcmRange M)).length ≤ 20 * L + 20 := by
    dsimp only [L] at hML hOutL ⊢; omega
  have hSadd : 1 + (2 * 1 + 2 * 1 + (natEnc M).length + 4) + (natEnc (lcmRange M)).length ≤ 20 * L + 20 := by
    dsimp only [L] at hML hOutL ⊢; omega
  dsimp only [tmLcmLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  dsimp only
  simp only [nat3Enc_len, natEnc_length_one, lcmLoop_init_eq]
  refine ⟨?_, ?_⟩
  · have hBody : 11 * 10 ^ 15 * (1 + 1 + M + 1) ^ 3 + 11 * 10 ^ 15 ≤ 3 * 10 ^ 17 * L ^ 3 + 11 * 10 ^ 15 :=
      Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hB3)
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) _
    rw [loop_t_reassoc]
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul hIter hBody) hTail) ?_
    refine le_trans (poly_step4 hL4) ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
  · have h3 : 1 + 1 + M + 1 ≤ 3 * L := by dsimp only [L]; omega
    have hS1 : 10 ^ 7 * (1 + 1 + M + 1) + 10 ^ 7 ≤ 3 * 10 ^ 7 * L + 10 ^ 7 := by
      refine Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ h3) ?_) _
      rw [← mul_assoc, mul_comm (10 ^ 7) 3]
    have hMx : max (10 ^ 7 * (1 + 1 + M + 1) + 10 ^ 7)
        (max (2 * 1 + 2 * 1 + (natEnc M).length + 4) (natEnc (lcmRange M)).length) ≤ 3 * 10 ^ 7 * L + 10 ^ 7 :=
      max_le hS1 (le_trans hIn (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
    rw [loop_s_reassoc]
    refine le_trans (Nat.add_le_add hMx hSadd) ?_
    have hlin : (3 * 10 ^ 7 * L + 10 ^ 7) + (20 * L + 20) = (3 * 10 ^ 7 + 20) * L + (10 ^ 7 + 20) := by
      have : ∀ x y z w : ℕ, (x * L + y) + (z * L + w) = (x + z) * L + (y + w) := fun _ _ _ _ => by ring
      exact this _ _ _ _
    rw [hlin]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)

attribute [irreducible] tmLcmLoop

private noncomputable def tmLcmRangeRaw :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const natEnc natEnc 1)
      (TM2Spec.pair (TM2Spec.const natEnc natEnc 1) (TM2Spec.id natEnc)))
    tmLcmLoop

private lemma tmLcmRangeRaw_cost (M : ℕ) :
    tmLcmRangeRaw.timeOf M ≤ 2 * 10 ^ 18 * (M + 1) ^ 4 + 2 * 10 ^ 18 ∧
    tmLcmRangeRaw.spaceOf M ≤ 6 * 10 ^ 7 * (M + 1) + 6 * 10 ^ 7 := by
  set L := M + 1
  have hL4 : L ≤ L ^ 4 := (pp_le_pow (by dsimp only [L]; omega)).2.2.1
  have hML : (natEnc M).length ≤ L := le_trans (natEnc_length_le_self M) (by dsimp only [L]; omega)
  have hOutL : (natEnc (lcmRange M)).length ≤ 2 * L := by have := natEnc_lcmRange_length_le M; dsimp only [L]; omega
  have hP1 := pair_ts_poly (TM2Spec.const natEnc natEnc 1) (TM2Spec.id natEnc) M (X := L ^ 4) (Y := L)
    (c₁ := 20) (c₂ := 20) (s₁ := 20) (s₂ := 20) (cT := 300) (cS := 200)
    ⟨by simp only [tm2Spec_const_timeOf]; dsimp only [L] at hML hL4 ⊢; omega, by simp only [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [L] at hML ⊢; omega⟩
    ⟨by simp only [tm2Spec_id_timeOf]; dsimp only [L] at hML hL4 ⊢; omega, by simp only [tm2Spec_id_spaceOf]; dsimp only [L] at hML ⊢; omega⟩
    (by simp only [natEnc_length_one]; dsimp only [L] at hML hL4 ⊢; omega) (by simp only [natEnc_length_one]; dsimp only [L] at hML ⊢; omega) (by norm_num) (by norm_num)
  have hIn := pair_ts_poly (TM2Spec.const natEnc natEnc 1) _ M (c₁ := 20) (s₁ := 20) (cT := 1000) (cS := 400)
    ⟨by simp only [tm2Spec_const_timeOf]; dsimp only [L] at hML hL4 ⊢; omega, by simp only [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [L] at hML ⊢; omega⟩ hP1
    (by simp only [natEnc_length_one, nat2Enc_len]; dsimp only [L] at hML hL4 ⊢; omega) (by simp only [natEnc_length_one, nat2Enc_len]; dsimp only [L] at hML ⊢; omega) (by norm_num) (by norm_num)
  dsimp only [tmLcmRangeRaw]
  exact comp_ts_poly _ tmLcmLoop M hIn (tmLcmLoop_init_cost M) (cT := 2 * 10 ^ 18) (cS := 6 * 10 ^ 7)
    (by simp only [nat3Enc_len, natEnc_length_one, lcmLoop_init_eq]; dsimp only [L] at hML hOutL hL4 ⊢; omega)
    (by simp only [nat3Enc_len, natEnc_length_one, lcmLoop_init_eq]; dsimp only [L] at hML hOutL ⊢; omega) (by norm_num) (by norm_num)
attribute [irreducible] tmLcmRangeRaw

/-- `FinTM2` range LCM `lcmRange M = lcm(1, ..., M)` in `O((M+1)^4)` time and `O(M+1)` space. -/
noncomputable def tmLcmRange : TM2Spec natEnc natEnc lcmRange :=
  tmLcmRangeRaw.weaken (fun M => lcmLoop_init_eq M)
    tmLcmRangeRaw.timeOf tmLcmRangeRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmLcmRange_cost (M : ℕ) :
    tmLcmRange.timeOf M ≤ 2 * 10 ^ 18 * (M + 1) ^ 4 + 2 * 10 ^ 18 ∧
    tmLcmRange.spaceOf M ≤ 6 * 10 ^ 7 * (M + 1) + 6 * 10 ^ 7 := by
  dsimp only [tmLcmRange]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]; exact tmLcmRangeRaw_cost M
theorem tmLcmRange_timeOf_le (M : ℕ) : tmLcmRange.timeOf M ≤ 2 * 10 ^ 18 * (M + 1) ^ 4 + 2 * 10 ^ 18 := (tmLcmRange_cost M).1
theorem tmLcmRange_spaceOf_le (M : ℕ) : tmLcmRange.spaceOf M ≤ 6 * 10 ^ 7 * (M + 1) + 6 * 10 ^ 7 := (tmLcmRange_cost M).2
attribute [irreducible] tmLcmRange

end PrimeDirichletTM2.TM2.ArithSubroutines
