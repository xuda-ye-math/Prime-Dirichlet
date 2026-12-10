import PrimeDirichletTM2.TapeSubroutines.BinaryArithmetic
import PrimeDirichletTM2.Model.Encodings

/-!
# Shared Combinator Cost Lemmas, Tuple Projections, Shifts, and Schoolbook Multiplier

Lightweight, self-contained foundation for all `PrimeDirichletTM2.TM2.ArithSubroutines` modules:

1. Encoding-length lemmas for `nat2Enc`, `nat3Enc`, `nat4Enc`, `boolBitEnc`, `sumBitEnc`,
   and `natListBitEnc := listBitEnc natEnc`.
2. Combined `(time, space)` combinator bounds `comp_ts`, `pair_ts`, `cond_ts` (plus single-axis
   `comp_t`/`comp_s`, `pair_t`/`pair_s`, `cond_t`/`cond_s`).
3. Irreducible basic helpers: `tmIsZero`, `tmAddConst`, `tmSubConst`, `tmP3_1..3`, `tmP4_1..4`.
4. Irreducible schoolbook multiplier `tmSchoolMul` in `O((|a|+|b|+1)^2)` time and `O(|a|+|b|+1)`
   space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

/-! ## Section 1: Encoding-Length Helpers -/

abbrev natListBitEnc : List ℕ → List Bool := listBitEnc natEnc

lemma nat2Enc_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p
lemma nat3Enc_len (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega
lemma nat4Enc_len (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

lemma boolBitEnc_len (b : Bool) : (boolBitEnc b).length = 1 := rfl
lemma sumBitEnc_inl_len {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) :
    (sumBitEnc ea eb (.inl a)).length = (ea a).length + 1 := by simp [sumBitEnc]
lemma sumBitEnc_inr_len {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) :
    (sumBitEnc ea eb (.inr b)).length = (eb b).length + 1 := by simp [sumBitEnc]
lemma natListBitEnc_nil_len : (natListBitEnc []).length = 0 := rfl
lemma natListBitEnc_cons_len (x : ℕ) (xs : List ℕ) :
    (natListBitEnc (x :: xs)).length = 2 * (natEnc x).length + 2 + (natListBitEnc xs).length := by
  simp [natListBitEnc, listBitEnc, doubleBits_length]; omega

lemma natListBitEnc_length_le_of_forall {xs : List ℕ} {W : ℕ}
    (h : ∀ x ∈ xs, (natEnc x).length ≤ W) :
    (natListBitEnc xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [natListBitEnc_nil_len]
  | cons x xs ih =>
    rw [natListBitEnc_cons_len, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    linarith

lemma natEnc_length_succ_le (n : ℕ) : (natEnc (n + 1)).length ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_one]
  · have hpos : 1 ≤ (natEnc n).length := natEnc_length_pos_iff.mpr hn
    have h := natEnc_length_add_le n 1; simp only [natEnc_length_one] at h; omega

lemma natEnc_length_mul_two_pow_le (x k : ℕ) : (natEnc (x * 2 ^ k)).length ≤ (natEnc x).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (x * 2 ^ k) 2]
    have := natEnc_length_two_mul_le (x * 2 ^ k); omega

lemma natEnc_length_le_bitLen (n : ℕ) : (natEnc n).length ≤ bitLen n := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_zero, bitLen]
  · rw [natEnc_length, bitLen]
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    exact Nat.size_le.mpr hlt

lemma bitLen_le_natEnc_length_add_one (n : ℕ) : bitLen n ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [bitLen]
  · rw [natEnc_length, bitLen]
    have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hlog : Nat.log 2 n < n.size := by
      by_contra h
      push Not at h
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h
      omega
    omega

/-! ## Section 2: Combinator Cost Lemmas -/

lemma comp_t {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 := by
  rw [tm2Spec_comp_timeOf]; omega

lemma comp_s {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

lemma comp_ts {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ s₁ t₂ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf (f a) ≤ t₂ ∧ M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 :=
  ⟨comp_t M₁ M₂ a h₁.1 h₂.1, comp_s M₁ M₂ a h₁.2 h₂.2⟩

lemma pair_t {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 := by
  rw [tm2Spec_pair_timeOf]; omega

lemma pair_s {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

lemma pair_ts {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ s₁ t₂ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf a ≤ t₂ ∧ M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ∧
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 :=
  ⟨pair_t M₁ M₂ a h₁.1 h₂.1, pair_s M₁ M₂ a h₁.2 h₂.2⟩

lemma cond_t {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {tT tB : ℕ} (hT : Mt.timeOf a ≤ tT)
    (hB : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ tB) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤
      2 * tT + 2 * tB + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 := by
  rw [tm2Spec_cond_timeOf]; omega

lemma cond_s {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {sT sB : ℕ} (hT : Mt.spaceOf a ≤ sT)
    (hB : (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ sB) :
    (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤
      sT + sB + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 := by
  have := tm2Spec_cond_spaceOf_le Mt M₁ M₂ a; omega

lemma cond_ts {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {tT sT tB sB : ℕ} (hT : Mt.timeOf a ≤ tT ∧ Mt.spaceOf a ≤ sT)
    (hB : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ tB ∧
          (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ sB) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤
      2 * tT + 2 * tB + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ∧
    (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤
      sT + sB + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 :=
  ⟨cond_t Mt M₁ M₂ a hT.1 hB.1, cond_s Mt M₁ M₂ a hT.2 hB.2⟩

/-! ## Section 3: Basic Helpers & Tuple Projections -/

noncomputable def tmIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

lemma tmIsZero_cost (n : ℕ) :
    tmIsZero.timeOf n ≤ 80 * ((natEnc n).length + 1) + 120 ∧
    tmIsZero.spaceOf n ≤ 24 * ((natEnc n).length + 1) + 24 := by
  dsimp only [tmIsZero]
  have hp := pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hc := comp_ts _ tmNatEq n hp ⟨tmNatEq_timeOf_le (n, 0), tmNatEq_spaceOf_le (n, 0)⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    nat2Enc_len, natEnc_length_zero, boolBitEnc_len] at hc
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmIsZero

noncomputable def tmAddConst (c : ℕ) : TM2Spec natEnc natEnc (fun n => n + c) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c)) tmNatAdd

lemma tmAddConst_cost (c n : ℕ) :
    (tmAddConst c).timeOf n ≤ 120 * ((natEnc n).length + (natEnc c).length + 1) + 200 ∧
    (tmAddConst c).spaceOf n ≤ 40 * ((natEnc n).length + (natEnc c).length + 1) + 50 := by
  dsimp only [tmAddConst]
  have hL := natEnc_length_add_le n c
  have hp := pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hc := comp_ts _ tmNatAdd n hp ⟨tmNatAdd_timeOf_le (n, c), tmNatAdd_spaceOf_le (n, c)⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    nat2Enc_len] at hc
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmAddConst

noncomputable def tmSubConst (c : ℕ) : TM2Spec natEnc natEnc (fun n => n - c) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c)) tmNatSub

lemma tmSubConst_cost (c n : ℕ) :
    (tmSubConst c).timeOf n ≤ 120 * ((natEnc n).length + (natEnc c).length + 1) + 200 ∧
    (tmSubConst c).spaceOf n ≤ 40 * ((natEnc n).length + (natEnc c).length + 1) + 50 := by
  dsimp only [tmSubConst]
  have hL := natEnc_length_sub_le n c
  have hp := pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hc := comp_ts _ tmNatSub n hp ⟨tmNatSub_timeOf_le (n, c), tmNatSub_spaceOf_le (n, c)⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    nat2Enc_len] at hc
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmSubConst

noncomputable def tmP3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc
noncomputable def tmP3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
noncomputable def tmP3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

lemma tmP3_cost (p : ℕ × (ℕ × ℕ)) :
    let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    (tmP3_1.timeOf p ≤ 12 * L + 20 ∧ tmP3_1.spaceOf p ≤ 8 * L + 10) ∧
    (tmP3_2.timeOf p ≤ 52 * L + 80 ∧ tmP3_2.spaceOf p ≤ 26 * L + 30) ∧
    (tmP3_3.timeOf p ≤ 52 * L + 80 ∧ tmP3_3.spaceOf p ≤ 26 * L + 30) := by
  intro L
  have h2 := comp_ts (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h3 := comp_ts (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf,
    nat3Enc_len, nat2Enc_len] at h2 h3
  exact ⟨⟨by simp only [tmP3_1, tm2Spec_fst_timeOf, nat2Enc_len]; dsimp only [L]; omega,
          by simp only [tmP3_1, tm2Spec_fst_spaceOf, nat2Enc_len]; dsimp only [L]; omega⟩,
         ⟨by dsimp only [tmP3_2, L] at h2 ⊢; omega, by dsimp only [tmP3_2, L] at h2 ⊢; omega⟩,
         ⟨by dsimp only [tmP3_3, L] at h3 ⊢; omega, by dsimp only [tmP3_3, L] at h3 ⊢; omega⟩⟩

attribute [irreducible] tmP3_1 tmP3_2 tmP3_3

noncomputable def tmP4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
noncomputable def tmP4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
noncomputable def tmP4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
noncomputable def tmP4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

lemma tmP4_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc p.1.1).length + (natEnc p.1.2).length +
      (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    (tmP4_1.timeOf p ≤ 72 * L + 120 ∧ tmP4_1.spaceOf p ≤ 30 * L + 50) ∧
    (tmP4_2.timeOf p ≤ 72 * L + 120 ∧ tmP4_2.spaceOf p ≤ 30 * L + 50) ∧
    (tmP4_3.timeOf p ≤ 72 * L + 120 ∧ tmP4_3.spaceOf p ≤ 30 * L + 50) ∧
    (tmP4_4.timeOf p ≤ 72 * L + 120 ∧ tmP4_4.spaceOf p ≤ 30 * L + 50) := by
  intro L
  have h1 := comp_ts (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h2 := comp_ts (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h3 := comp_ts (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h4 := comp_ts (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    nat4Enc_len, nat2Enc_len] at h1 h2 h3 h4
  exact ⟨⟨by dsimp only [tmP4_1, L] at h1 ⊢; omega, by dsimp only [tmP4_1, L] at h1 ⊢; omega⟩,
         ⟨by dsimp only [tmP4_2, L] at h2 ⊢; omega, by dsimp only [tmP4_2, L] at h2 ⊢; omega⟩,
         ⟨by dsimp only [tmP4_3, L] at h3 ⊢; omega, by dsimp only [tmP4_3, L] at h3 ⊢; omega⟩,
         ⟨by dsimp only [tmP4_4, L] at h4 ⊢; omega, by dsimp only [tmP4_4, L] at h4 ⊢; omega⟩⟩

attribute [irreducible] tmP4_1 tmP4_2 tmP4_3 tmP4_4

/-! ## Section 4: Self-Contained Schoolbook Multiplication (`tmSchoolMul`) -/

private def schoolMulStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr x.1
  else .inl (if decide (x.2.2 % 2 = 1) then x.1 + x.2.1 else x.1, (2 * x.2.1, x.2.2 / 2))

private noncomputable def tmSchoolMulStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) schoolMulStepFn :=
  let mAcc := TM2Spec.cond (TM2Spec.comp tmP3_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmNatAdd) tmP3_1
  let mNext := TM2Spec.pair mAcc
    (TM2Spec.pair (TM2Spec.comp tmP3_2 tmNatShiftL1) (TM2Spec.comp tmP3_3 tmNatShiftR1))
  TM2Spec.cond (TM2Spec.comp tmP3_3 tmIsZero)
    (TM2Spec.comp tmP3_1 (tmInr nat3Enc natEnc)) (TM2Spec.comp mNext (tmInl nat3Enc natEnc))

private lemma tmSchoolMulStep_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmSchoolMulStep.timeOf x ≤ 25000 * L + 65000 ∧
    tmSchoolMulStep.spaceOf x ≤ 1200 * L + 1800 := by
  intro L
  have hp := tmP3_cost x
  have hAddL := natEnc_length_add_le x.1 x.2.1
  have hShL := natEnc_length_two_mul_le x.2.1
  have hShR := natEnc_length_div_le x.2.2 2
  have hT0 := comp_ts tmP3_3 tmIsZero x hp.2.2 (tmIsZero_cost x.2.2)
  have hDone := comp_ts tmP3_1 (tmInr nat3Enc natEnc) x hp.1
    ⟨tmInr_timeOf_le nat3Enc natEnc x.1, tmInr_spaceOf_le nat3Enc natEnc x.1⟩
  have hMod2 := comp_ts tmP3_3 tmNatMod2 x hp.2.2 ⟨tmNatMod2_timeOf_le x.2.2, tmNatMod2_spaceOf_le x.2.2⟩
  have hP12 := pair_ts tmP3_1 tmP3_2 x hp.1 hp.2.1
  have hAdd := comp_ts _ tmNatAdd x hP12 ⟨tmNatAdd_timeOf_le (x.1, x.2.1), tmNatAdd_spaceOf_le (x.1, x.2.1)⟩
  simp only [nat3Enc_len, nat2Enc_len, sumBitEnc_inr_len, boolBitEnc_len] at hT0 hDone hMod2 hAdd
  let mAcc := TM2Spec.cond (TM2Spec.comp tmP3_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmNatAdd) tmP3_1
  let mTail := TM2Spec.pair (TM2Spec.comp tmP3_2 tmNatShiftL1) (TM2Spec.comp tmP3_3 tmNatShiftR1)
  let mStep := TM2Spec.comp (TM2Spec.pair mAcc mTail) (tmInl nat3Enc natEnc)
  have hAcc : mAcc.timeOf x ≤ 2000 * L + 3200 ∧ mAcc.spaceOf x ≤ 300 * L + 400 := by
    have h := cond_ts (TM2Spec.comp tmP3_3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmNatAdd) tmP3_1 x hMod2
      (tB := 700 * L + 1100) (sB := 180 * L + 240)
      ⟨by split_ifs <;> (dsimp only [L] at hp hAdd ⊢; omega),
       by split_ifs <;> (dsimp only [L] at hp hAdd ⊢; omega)⟩
    simp only [nat3Enc_len] at h
    exact ⟨le_trans h.1 (by split_ifs <;> (dsimp only [L] at *; omega)),
           le_trans h.2 (by split_ifs <;> (dsimp only [L] at *; omega))⟩
  have h2a := comp_ts tmP3_2 tmNatShiftL1 x hp.2.1 ⟨tmNatShiftL1_timeOf_le x.2.1, tmNatShiftL1_spaceOf_le x.2.1⟩
  have hb2 := comp_ts tmP3_3 tmNatShiftR1 x hp.2.2 ⟨tmNatShiftR1_timeOf_le x.2.2, tmNatShiftR1_spaceOf_le x.2.2⟩
  have hTail : mTail.timeOf x ≤ 800 * L + 1400 ∧ mTail.spaceOf x ≤ 200 * L + 260 := by
    have h := pair_ts (TM2Spec.comp tmP3_2 tmNatShiftL1) (TM2Spec.comp tmP3_3 tmNatShiftR1) x h2a hb2
    simp only [nat3Enc_len] at h
    exact ⟨le_trans h.1 (by dsimp only [L] at *; omega), le_trans h.2 (by dsimp only [L] at *; omega)⟩
  have hStep : mStep.timeOf x ≤ 12000 * L + 30000 ∧ mStep.spaceOf x ≤ 800 * L + 1200 := by
    have hNext := pair_ts mAcc mTail x hAcc hTail
    have h := comp_ts (TM2Spec.pair mAcc mTail) (tmInl nat3Enc natEnc) x hNext
      ⟨tmInl_timeOf_le nat3Enc natEnc _, tmInl_spaceOf_le nat3Enc natEnc _⟩
    simp only [nat3Enc_len, nat2Enc_len, sumBitEnc_inl_len] at h
    exact ⟨le_trans h.1 (by split_ifs <;> (dsimp only [L] at *; omega)),
           le_trans h.2 (by split_ifs <;> (dsimp only [L] at *; omega))⟩
  have hAll := cond_ts (TM2Spec.comp tmP3_3 tmIsZero)
    (TM2Spec.comp tmP3_1 (tmInr nat3Enc natEnc)) mStep x hT0
    (tB := 12000 * L + 30000) (sB := 800 * L + 1200)
    ⟨by split_ifs <;> (dsimp only [L] at hDone hStep ⊢; omega),
     by split_ifs <;> (dsimp only [L] at hDone hStep ⊢; omega)⟩
  simp only [nat3Enc_len] at hAll
  refine ⟨?_, ?_⟩
  · exact le_trans hAll.1 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat3Enc_len] <;>
      (dsimp only [L] at *; omega))
  · exact le_trans hAll.2 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat3Enc_len] <;>
      (dsimp only [L] at *; omega))

private noncomputable def tmSchoolMulLoop :
    TM2Spec nat3Enc natEnc (fun x => x.1 + x.2.1 * x.2.2) :=
  let L0 : ℕ × (ℕ × ℕ) → ℕ :=
    fun x => (natEnc (x.1 + x.2.1 * x.2.2)).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => x.1 + x.2.1 * x.2.2) tmSchoolMulStep
    (fun x => ((natEnc x.2.2).length + 1) * (200000 * L0 x + 200000))
    (fun x => 5000 * L0 x + 5000)
    (fun x0 => by
      set W := (natEnc (x0.1 + x0.2.1 * x0.2.2)).length + (natEnc x0.2.1).length + (natEnc x0.2.2).length + 1
      have hI0 : (x0.1 + x0.2.1 * x0.2.2 = x0.1 + x0.2.1 * x0.2.2) ∧
          (natEnc x0.2.1).length + (natEnc x0.2.2).length ≤ W ∧ (natEnc x0.1).length ≤ W := by
        have := natEnc_length_mono (Nat.le_add_right x0.1 (x0.2.1 * x0.2.2)); dsimp only [W]; omega
      refine loopTrace_of_measure_le
        (fun x : ℕ × (ℕ × ℕ) => x.1 + x.2.1 * x.2.2 = x0.1 + x0.2.1 * x0.2.2 ∧
          (natEnc x.2.1).length + (natEnc x.2.2).length ≤ W ∧ (natEnc x.1).length ≤ W)
        (fun x => (natEnc x.2.2).length) (fun x => x.1 + x.2.1 * x.2.2)
        ((natEnc x0.2.2).length + 1) (200000 * W + 200000) (5000 * W + 5000)
        (fun x hx => by
          rcases hx with ⟨hinv, hab, hacc⟩
          have hC := tmSchoolMulStep_cost x
          have hAddL := natEnc_length_add_le x.1 x.2.1
          have hShL := natEnc_length_two_mul_le x.2.1
          have hShR := natEnc_length_div_le x.2.2 2
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [schoolMulStepFn]; split_ifs <;> simp only [nat3Enc_len] <;> omega
          · dsimp only [schoolMulStepFn]; split_ifs <;> simp only [nat3Enc_len] <;> omega
          · dsimp only [schoolMulStepFn]
            by_cases hb0 : x.2.2 = 0
            · simp [hb0]
            · simp only [decide_eq_false hb0, Bool.false_eq_true, ↓reduceIte]
              have hblen : (natEnc (x.2.2 / 2)).length + 1 = (natEnc x.2.2).length := by
                rw [natEnc_cons_div_mod hb0, List.length_cons]
              have hnext : (if decide (x.2.2 % 2 = 1) = true then x.1 + x.2.1 else x.1) +
                  2 * x.2.1 * (x.2.2 / 2) = x.1 + x.2.1 * x.2.2 := by
                rcases Nat.mod_two_eq_zero_or_one x.2.2 with h0 | h1
                · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have : 2 * (x.2.2 / 2) = x.2.2 := by omega
                  calc x.1 + 2 * x.2.1 * (x.2.2 / 2) = x.1 + x.2.1 * (2 * (x.2.2 / 2)) := by ring
                    _ = x.1 + x.2.1 * x.2.2 := by rw [this]
                · simp only [h1, decide_true, ↓reduceIte]
                  have : 2 * (x.2.2 / 2) + 1 = x.2.2 := by omega
                  calc x.1 + x.2.1 + 2 * x.2.1 * (x.2.2 / 2) = x.1 + x.2.1 * (2 * (x.2.2 / 2) + 1) := by ring
                    _ = x.1 + x.2.1 * x.2.2 := by rw [this]
              have hacc_le := natEnc_length_mono (show (if decide (x.2.2 % 2 = 1) = true then x.1 + x.2.1 else x.1) ≤
                x0.1 + x0.2.1 * x0.2.2 by omega)
              exact ⟨⟨hnext.trans hinv, by omega, by dsimp only [W]; omega⟩, hnext, by omega⟩)
        x0 hI0 le_rfl)

/-- Self-contained schoolbook binary multiplication `(a, b) ↦ a * b` in `O((|a|+|b|+1)^2)` time
and `O(|a|+|b|+1)` space. -/
noncomputable def tmSchoolMul : TM2Spec nat2Enc natEnc (fun p => p.1 * p.2) :=
  let mInit : TM2Spec nat2Enc nat3Enc (fun p => (0, p)) :=
    TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc)
  let mFull := TM2Spec.comp mInit tmSchoolMulLoop
  mFull.weaken (fun p => by simp) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmSchoolMul_timeOf_le (p : ℕ × ℕ) :
    tmSchoolMul.timeOf p ≤
      2000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 2000000 := by
  let L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmulL := natEnc_length_mul_le p.1 p.2
  have hInit : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc)).timeOf p ≤ 60 * L + 80 := by
    have hp := pair_t (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc) p le_rfl le_rfl
    simp only [tm2Spec_const_timeOf, tm2Spec_id_timeOf, nat2Enc_len, natEnc_length_zero] at hp
    dsimp only [L]; omega
  have hLoop : tmSchoolMulLoop.timeOf (0, p) ≤ 800000 * L ^ 2 + 800000 := by
    dsimp only [tmSchoolMulLoop]; rw [tmLoopBounded_timeOf]
    simp only [zero_add, nat3Enc_len, natEnc_length_zero]
    have hmul1 : ((natEnc p.2).length + 1) *
        (200000 * ((natEnc (p.1 * p.2)).length + (natEnc p.1).length + (natEnc p.2).length + 1) + 200000) ≤
        L * (400000 * L + 200000) := Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega)
    have hmul2 : L * (400000 * L + 200000) = 400000 * L ^ 2 + 200000 * L := by ring
    dsimp only [L] at hLsq hmul1 hmul2 ⊢; omega
  dsimp only [tmSchoolMul]; rw [tm2Spec_weaken_timeOf]
  have hc := comp_t (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc))
    tmSchoolMulLoop p hInit hLoop
  simp only [zero_add, nat2Enc_len, nat3Enc_len, natEnc_length_zero] at hc
  dsimp only [L] at hLsq hc ⊢; omega

lemma tmSchoolMul_spaceOf_le (p : ℕ × ℕ) :
    tmSchoolMul.spaceOf p ≤ 12000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12000 := by
  let L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hmulL := natEnc_length_mul_le p.1 p.2
  have hInit := pair_s (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc) p le_rfl le_rfl
  simp only [tm2Spec_const_spaceOf, tm2Spec_id_spaceOf, nat2Enc_len, natEnc_length_zero] at hInit
  have hLoop : tmSchoolMulLoop.spaceOf (0, p) ≤ 10500 * L + 10500 := by
    dsimp only [tmSchoolMulLoop]; rw [tmLoopBounded_spaceOf]
    simp only [zero_add, nat3Enc_len, natEnc_length_zero]; dsimp only [L]; omega
  dsimp only [tmSchoolMul]; rw [tm2Spec_weaken_spaceOf]
  have hc := comp_s (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc))
    tmSchoolMulLoop p hInit hLoop
  simp only [zero_add, nat2Enc_len, nat3Enc_len, natEnc_length_zero] at hc
  dsimp only [L] at hc; omega

attribute [irreducible] tmSchoolMul

end PrimeDirichletTM2.TM2.ArithSubroutines
