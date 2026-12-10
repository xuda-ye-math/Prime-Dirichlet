import PrimeDirichletTM2.TapeSubroutines.BinaryArithmetic
import PrimeDirichletTM2.Model.Encodings

/-!
# `PolyTM2` Polynomial Time-Space Algebra, List Combinators, and `natListEnc` Bridge

Lightweight foundation shared by `BTNEngine/CircuitEncoding.lean`,
`BTNEngine/CircuitNormalizeTM2.lean`, `BTNEngine/CircuitEvalTM2.lean`, and
`BTNEngine/FFTPrimeMachine.lean`:

1. `tm2Spec_output_length_le_spaceOf`: automatic output-length bound from `TM2Spec.spaceOf`.
2. `PolyTM2` polynomial time-and-space predicate closed under `id`, `const`, `fst`, `snd`,
   `comp`, `pair`, `cond`, `weaken`, `castEnc`, and universal `PolyTM2.loop`.
3. `PolyTM2` certificates for `TapeSubroutines` primitives plus generic `listBitEnc` machines
   (`tmListHeadTail`, `tmListHeadD`, `tmListTail`, `tmListRevAppend`, `tmListRev`, `tmListAppend`,
   `tmListLength`, `tmListGetD`, all `attribute [irreducible]`).
4. 1-pass `StackProg` bridge `tmNatListBitToOption : TM2Spec natListBitEnc Model.natListEnc id`
   (`attribute [irreducible]`).
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.BTNEngine

/-! ## Section 1: Encoding Length Helpers & `PolyTM2` Algebra -/

abbrev natListBitEnc : List ℕ → List Bool := listBitEnc natEnc
abbrev boolListBitEnc : List Bool → List Bool := listBitEnc boolBitEnc

lemma nat2Enc_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

lemma nat3Enc_len (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

lemma listBitEnc_nil_len {α : Type} (ea : α → List Bool) : (listBitEnc ea []).length = 0 := rfl

lemma listBitEnc_cons_len {α : Type} (ea : α → List Bool) (x : α) (xs : List α) :
    (listBitEnc ea (x :: xs)).length = 2 * (ea x).length + 2 + (listBitEnc ea xs).length := by
  simp [listBitEnc, doubleBits_length]; omega

lemma listBitEnc_append_len {α : Type} (ea : α → List Bool) (xs ys : List α) :
    (listBitEnc ea (xs ++ ys)).length = (listBitEnc ea xs).length + (listBitEnc ea ys).length := by
  induction xs with
  | nil => simp [listBitEnc_nil_len]
  | cons x xs ih => simp [listBitEnc_cons_len, ih]; omega

lemma listBitEnc_reverse_len {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs.reverse).length = (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, listBitEnc_append_len, ih, listBitEnc_cons_len,
      listBitEnc_cons_len, listBitEnc_nil_len]
    omega

lemma listBitEnc_length_ge_two_mul {α : Type} (ea : α → List Bool) (xs : List α) :
    2 * xs.length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [listBitEnc_cons_len, List.length_cons]; omega

lemma listBitEnc_tail_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs.tail).length ≤ (listBitEnc ea xs).length := by
  cases xs with
  | nil => simp
  | cons x xs => rw [List.tail_cons, listBitEnc_cons_len]; omega

lemma listBitEnc_mem_le {α : Type} (ea : α → List Bool) {xs : List α} {x : α} (hx : x ∈ xs) :
    2 * (ea x).length + 2 ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    rw [listBitEnc_cons_len]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

lemma natEnc_length_succ_le (n : ℕ) : (natEnc (n + 1)).length ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_one]
  · have hpos : 1 ≤ (natEnc n).length := natEnc_length_pos_iff.mpr hn
    have h := natEnc_length_add_le n 1; simp only [natEnc_length_one] at h; omega

/-- Every `TM2Spec` output length is bounded by `spaceOf` via the halting configuration. -/
lemma tm2Spec_output_length_le_spaceOf {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f) (a : α) :
    (eb (f a)).length ≤ M.spaceOf a := by
  rcases M.runs a with ⟨h, hsp⟩
  set c := haltList M.tm ((eb (f a)).map M.outputAlphabet.invFun)
  have hhalt : totalSubSpace M.tm c.stk ≤ M.spaceOf a := hsp h.steps le_rfl c h.evals_in_steps
  let _ := M.tm.kFin
  have hle : (c.stk M.tm.k₁).length ≤ totalSubSpace M.tm c.stk := by
    unfold totalSubSpace
    exact Finset.single_le_sum (f := fun k => (c.stk k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ M.tm.k₁)
  have hstk : (c.stk M.tm.k₁).length = (eb (f a)).length := by
    simp [c, haltList]
  omega

/-- Polynomial time and space certificate for a `TM2Spec` over `List Bool` encodings. -/
def PolyTM2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  ∃ C d : ℕ, ∀ a : α,
    M.timeOf a ≤ C * ((ea a).length + 1) ^ d ∧
    M.spaceOf a ≤ C * ((ea a).length + 1) ^ d

namespace PolyTM2

lemma id {α : Type} (ea : α → List Bool) : PolyTM2 (TM2Spec.id ea) :=
  ⟨10, 1, fun a => by simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, pow_one]; omega⟩

lemma const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    PolyTM2 (TM2Spec.const ea eb c) :=
  ⟨(eb c).length + 6, 1, fun a => by
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pow_one]
    have hmul : ((eb c).length + 6) * ((ea a).length + 1) =
        (eb c).length * (ea a).length + (eb c).length + 6 * (ea a).length + 6 := by ring
    omega⟩

lemma fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PolyTM2 (TM2Spec.fst ea eb) :=
  ⟨10, 1, fun p => by simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, pairBitEnc_length, pow_one]; omega⟩

lemma snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PolyTM2 (TM2Spec.snd ea eb) :=
  ⟨10, 1, fun p => by simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, pairBitEnc_length, pow_one]; omega⟩

lemma weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f g : α → β}
    {M : TM2Spec ea eb f} (hM : PolyTM2 M) (hfg : ∀ a, f a = g a) :
    PolyTM2 (M.weaken hfg M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)) := hM

lemma castEnc {α β : Type} {ea ea' : α → List Bool} {eb eb' : β → List Bool} {f : α → β}
    {M : TM2Spec ea eb f} (hM : PolyTM2 M) (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b) :
    PolyTM2 (tmCastEnc M ha hb) := by
  rcases hM with ⟨C, d, h⟩
  exact ⟨C, d, fun a => by simpa only [tmCastEnc, ← ha a] using h a⟩

lemma comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (h₁ : PolyTM2 M₁) (h₂ : PolyTM2 M₂) : PolyTM2 (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, d₁, hb₁⟩
  rcases h₂ with ⟨C₂, d₂, hb₂⟩
  set D := max 1 (max d₁ (d₁ * d₂))
  set K := 10 * (C₁ + 1) + 10 * (C₂ + 1) * (C₁ + 2) ^ d₂ + 25
  refine ⟨K, D, fun a => ?_⟩
  set L := (ea a).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_D : L ≤ L ^ D := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have h1 := hb₁ a
  change M₁.timeOf a ≤ C₁ * L ^ d₁ ∧ M₁.spaceOf a ≤ C₁ * L ^ d₁ at h1
  have h1_D : L ^ d₁ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have h1t : M₁.timeOf a ≤ C₁ * L ^ D := le_trans h1.1 (Nat.mul_le_mul_left _ h1_D)
  have h1s : M₁.spaceOf a ≤ C₁ * L ^ D := le_trans h1.2 (Nat.mul_le_mul_left _ h1_D)
  have heb_le : (eb (f a)).length + 1 ≤ (C₁ + 2) * L ^ d₁ := by
    have hout := tm2Spec_output_length_le_spaceOf M₁ a
    have hpow : 1 ≤ L ^ d₁ := one_le_pow₀ hL1
    have hr : (C₁ + 2) * L ^ d₁ = C₁ * L ^ d₁ + 2 * L ^ d₁ := by ring
    omega
  have h2 := hb₂ (f a)
  have hpow2 : ((eb (f a)).length + 1) ^ d₂ ≤ (C₁ + 2) ^ d₂ * L ^ D := by
    calc ((eb (f a)).length + 1) ^ d₂
        ≤ ((C₁ + 2) * L ^ d₁) ^ d₂ := Nat.pow_le_pow_left heb_le d₂
      _ = (C₁ + 2) ^ d₂ * L ^ (d₁ * d₂) := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ (C₁ + 2) ^ d₂ * L ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h2t : M₂.timeOf (f a) ≤ C₂ * (C₁ + 2) ^ d₂ * L ^ D := by
    simpa [mul_assoc] using le_trans h2.1 (Nat.mul_le_mul_left _ hpow2)
  have h2s : M₂.spaceOf (f a) ≤ C₂ * (C₁ + 2) ^ d₂ * L ^ D := by
    simpa [mul_assoc] using le_trans h2.2 (Nat.mul_le_mul_left _ hpow2)
  have hec_le : (ec (g (f a))).length ≤ C₂ * (C₁ + 2) ^ d₂ * L ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₂ (f a)) h2s
  have heb_D : (eb (f a)).length ≤ C₁ * L ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have hct := tm2Spec_comp_timeOf M₁ M₂ a
  have hcs := tm2Spec_comp_spaceOf_le M₁ M₂ a
  have hLD1 : 1 ≤ L ^ D := one_le_pow₀ hL1
  have hea_le : (ea a).length ≤ L ^ D := by omega
  have hK : K * L ^ D = 10 * (C₁ * L ^ D) + 10 * (C₂ * (C₁ + 2) ^ d₂ * L ^ D) +
      10 * ((C₁ + 2) ^ d₂ * L ^ D) + 35 * L ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

lemma pair {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (h₁ : PolyTM2 M₁) (h₂ : PolyTM2 M₂) : PolyTM2 (TM2Spec.pair M₁ M₂) := by
  rcases h₁ with ⟨C₁, d₁, hb₁⟩
  rcases h₂ with ⟨C₂, d₂, hb₂⟩
  set D := max 1 (max d₁ d₂)
  set K := 10 * (C₁ + C₂) + 30
  refine ⟨K, D, fun a => ?_⟩
  set L := (ea a).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_D : L ≤ L ^ D := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have h1D : L ^ d₁ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2D : L ^ d₂ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1t : M₁.timeOf a ≤ C₁ * L ^ D := le_trans (hb₁ a).1 (Nat.mul_le_mul_left _ h1D)
  have h1s : M₁.spaceOf a ≤ C₁ * L ^ D := le_trans (hb₁ a).2 (Nat.mul_le_mul_left _ h1D)
  have h2t : M₂.timeOf a ≤ C₂ * L ^ D := le_trans (hb₂ a).1 (Nat.mul_le_mul_left _ h2D)
  have h2s : M₂.spaceOf a ≤ C₂ * L ^ D := le_trans (hb₂ a).2 (Nat.mul_le_mul_left _ h2D)
  have heb : (eb (f a)).length ≤ C₁ * L ^ D := le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have hec : (ec (g a)).length ≤ C₂ * L ^ D := le_trans (tm2Spec_output_length_le_spaceOf M₂ a) h2s
  have hpt := tm2Spec_pair_timeOf M₁ M₂ a
  have hps := tm2Spec_pair_spaceOf_le M₁ M₂ a
  have hLD1 : 1 ≤ L ^ D := one_le_pow₀ hL1
  have hea_le : (ea a).length ≤ L ^ D := by omega
  have hK : K * L ^ D = 10 * (C₁ * L ^ D) + 10 * (C₂ * L ^ D) + 30 * L ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hpt]; skip] <;> omega

lemma cond {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    {Mt : TM2Spec ea boolBitEnc p} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea eb g}
    (ht : PolyTM2 Mt) (h₁ : PolyTM2 M₁) (h₂ : PolyTM2 M₂) :
    PolyTM2 (TM2Spec.cond Mt M₁ M₂) := by
  rcases ht with ⟨Ct, dt, hbt⟩
  rcases h₁ with ⟨C₁, d₁, hb₁⟩
  rcases h₂ with ⟨C₂, d₂, hb₂⟩
  set D := max 1 (max dt (max d₁ d₂))
  set K := 10 * (Ct + C₁ + C₂) + 30
  refine ⟨K, D, fun a => ?_⟩
  set L := (ea a).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_D : L ≤ L ^ D := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have htD : L ^ dt ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have h1D : L ^ d₁ ≤ L ^ D :=
    Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h2D : L ^ d₂ ≤ L ^ D :=
    Nat.pow_le_pow_right hL1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have htt : Mt.timeOf a ≤ Ct * L ^ D := le_trans (hbt a).1 (Nat.mul_le_mul_left _ htD)
  have hts : Mt.spaceOf a ≤ Ct * L ^ D := le_trans (hbt a).2 (Nat.mul_le_mul_left _ htD)
  have h1t : M₁.timeOf a ≤ C₁ * L ^ D := le_trans (hb₁ a).1 (Nat.mul_le_mul_left _ h1D)
  have h1s : M₁.spaceOf a ≤ C₁ * L ^ D := le_trans (hb₁ a).2 (Nat.mul_le_mul_left _ h1D)
  have h2t : M₂.timeOf a ≤ C₂ * L ^ D := le_trans (hb₂ a).1 (Nat.mul_le_mul_left _ h2D)
  have h2s : M₂.spaceOf a ≤ C₂ * L ^ D := le_trans (hb₂ a).2 (Nat.mul_le_mul_left _ h2D)
  have hbt' : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ C₁ * L ^ D + C₂ * L ^ D := by
    split_ifs <;> omega
  have hbs' : (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ C₁ * L ^ D + C₂ * L ^ D := by
    split_ifs <;> omega
  have hout : (eb (if p a then f a else g a)).length ≤ C₁ * L ^ D + C₂ * L ^ D := by
    split_ifs
    · have := tm2Spec_output_length_le_spaceOf M₁ a; omega
    · have := tm2Spec_output_length_le_spaceOf M₂ a; omega
  have hct := tm2Spec_cond_timeOf Mt M₁ M₂ a
  have hcs := tm2Spec_cond_spaceOf_le Mt M₁ M₂ a
  have hLD1 : 1 ≤ L ^ D := one_le_pow₀ hL1
  have hea_le : (ea a).length ≤ L ^ D := by omega
  have hK : K * L ^ D = 10 * (Ct * L ^ D) + 10 * (C₁ * L ^ D) + 10 * (C₂ * L ^ D) + 30 * L ^ D := by
    dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

/-- Universal polynomial loop builder: turns any `PolyTM2` step machine + invariant + polynomial
measure & intermediate state-length bounds into a `TM2Spec` with an automatic `PolyTM2` proof! -/
noncomputable def loop {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step) (hM : PolyTM2 M)
    (I : α → α → Prop) (Φ : α → α → ℕ)
    (hI0 : ∀ a, I a a)
    (hStep : ∀ a x, I a x →
      match step x with
      | .inr b => b = final a
      | .inl x' => I a x' ∧ Φ a x' < Φ a x)
    (hPhi : ∃ Cp dp, ∀ a, Φ a a + 1 ≤ Cp * ((ea a).length + 1) ^ dp)
    (hLen : ∃ Cl dl, ∀ a x, I a x → (ea x).length + 1 ≤ Cl * ((ea a).length + 1) ^ dl) :
    Σ' L : TM2Spec ea eb final, PolyTM2 L := by
  let Cm := Classical.choose hM
  let dm := Classical.choose (Classical.choose_spec hM)
  have hMb : ∀ x, M.timeOf x ≤ Cm * ((ea x).length + 1) ^ dm ∧
      M.spaceOf x ≤ Cm * ((ea x).length + 1) ^ dm :=
    Classical.choose_spec (Classical.choose_spec hM)
  let Cp := Classical.choose hPhi
  let dp := Classical.choose (Classical.choose_spec hPhi)
  have hPhib : ∀ a, Φ a a + 1 ≤ Cp * ((ea a).length + 1) ^ dp :=
    Classical.choose_spec (Classical.choose_spec hPhi)
  let Cl := Classical.choose hLen
  let dl := Classical.choose (Classical.choose_spec hLen)
  have hLenb : ∀ a x, I a x → (ea x).length + 1 ≤ Cl * ((ea a).length + 1) ^ dl :=
    Classical.choose_spec (Classical.choose_spec hLen)
  let stepT : α → ℕ := fun a =>
    (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * ((ea a).length + 1) ^ (dl * (dm + 1))
  let stepS : α → ℕ := fun a =>
    (Cm + 2) * (Cl + 1) ^ (dm + 1) * ((ea a).length + 1) ^ (dl * (dm + 1))
  have hstep_len : ∀ a x, I a x →
      let B := (Cl + 1) ^ (dm + 1) * ((ea a).length + 1) ^ (dl * (dm + 1))
      M.timeOf x ≤ Cm * B ∧ M.spaceOf x ≤ Cm * B ∧ (ea x).length + 1 ≤ B := by
    intro a x hx B
    set L := (ea a).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hxl : (ea x).length + 1 ≤ (Cl + 1) * L ^ dl := by
      have h1 := hLenb a x hx
      change (ea x).length + 1 ≤ Cl * L ^ dl at h1
      have hr : (Cl + 1) * L ^ dl = Cl * L ^ dl + L ^ dl := by ring
      omega
    have hxp : ((ea x).length + 1) ^ dm ≤ B := by
      calc ((ea x).length + 1) ^ dm
          ≤ ((Cl + 1) * L ^ dl) ^ dm := Nat.pow_le_pow_left hxl dm
        _ = (Cl + 1) ^ dm * L ^ (dl * dm) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.pow_le_pow_right hL1 (Nat.mul_le_mul_left dl (by omega)))
    have hxl1 : (ea x).length + 1 ≤ B := by
      calc (ea x).length + 1 ≤ (Cl + 1) * L ^ dl := hxl
        _ = (Cl + 1) ^ 1 * L ^ (dl * 1) := by simp
        _ ≤ (Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.pow_le_pow_right hL1 (Nat.mul_le_mul_left dl (by omega)))
    exact ⟨le_trans (hMb x).1 (Nat.mul_le_mul_left _ hxp),
      le_trans (hMb x).2 (Nat.mul_le_mul_left _ hxp), hxl1⟩
  let Mloop : TM2Spec ea eb final :=
    tmLoopBounded final M (fun a => (Cp * ((ea a).length + 1) ^ dp) * stepT a) stepS (fun a => by
      set L := (ea a).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      set B := (Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1))
      have hB1 : 1 ≤ B := Nat.mul_pos (one_le_pow₀ (by omega : 1 ≤ Cl + 1)) (one_le_pow₀ hL1)
      refine loopTrace_of_measure_le (I a) (Φ a) (fun _ => final a)
        (Cp * L ^ dp) (stepT a) (stepS a) (fun x hx => ?_) a (hI0 a) (hPhib a)
      have hMt : M.timeOf x ≤ Cm * B := (hstep_len a x hx).1
      have hMs : M.spaceOf x ≤ Cm * B := (hstep_len a x hx).2.1
      have hxl1 : (ea x).length + 1 ≤ B := (hstep_len a x hx).2.2
      have hOut : (match step x with | .inl x' => (ea x').length | .inr b => (eb b).length) ≤ M.spaceOf x := by
        have hout := tm2Spec_output_length_le_spaceOf M x
        cases hs : step x <;> rw [hs] at hout <;> simp only [sumBitEnc, List.length_cons] at hout ⊢ <;> omega
      have hstT : stepT a = 6 * (Cm * B) + 20 * B := by dsimp only [stepT, B, L]; ring
      have hstS : stepS a = Cm * B + 2 * B := by dsimp only [stepS, B, L]; ring
      refine ⟨by cases hs : step x <;> rw [hs] at hOut <;> dsimp only at hOut ⊢ <;> omega,
        by cases hs : step x <;> rw [hs] at hOut <;> dsimp only at hOut ⊢ <;> omega, ?_⟩
      have hs := hStep a x hx
      cases hst : step x with
      | inr b => rw [hst] at hs; exact hs
      | inl x' => rw [hst] at hs; exact ⟨hs.1, rfl, hs.2⟩)
  refine ⟨Mloop, ?_⟩
  set D := max 1 (dp + dl * (dm + 1))
  set C := (Cp + 1) * (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) + 20
  refine ⟨C, D, fun a => ?_⟩
  set L := (ea a).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_D : L ≤ L ^ D := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have hLD1 : 1 ≤ L ^ D := one_le_pow₀ hL1
  have hdp : L ^ (dp + dl * (dm + 1)) ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_max_right _ _)
  have hdl : L ^ (dl * (dm + 1)) ≤ L ^ D :=
    le_trans (Nat.pow_le_pow_right hL1 (Nat.le_add_left _ _)) hdp
  have hTmul : (Cp * L ^ dp) * stepT a ≤ Cp * (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ D := by
    have hmul : (Cp * L ^ dp) * ((6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1))) =
        Cp * (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * (L ^ dp * L ^ (dl * (dm + 1))) := by ring
    dsimp only [stepT]; change (Cp * L ^ dp) * ((6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1))) ≤ _
    rw [hmul, ← pow_add]; exact Nat.mul_le_mul_left _ hdp
  have hSb : stepS a ≤ (Cm + 2) * (Cl + 1) ^ (dm + 1) * L ^ D := by
    dsimp only [stepS]; exact Nat.mul_le_mul_left _ hdl
  have hOut : (eb (final a)).length ≤ stepS a := by
    have hex : ∃ x, I a x ∧ step x = .inr (final a) := by
      have hgo : ∀ n x, I a x → Φ a x ≤ n → ∃ y, I a y ∧ step y = .inr (final a) := by
        intro n; induction n with
        | zero =>
          intro x hx hle; have hs := hStep a x hx
          cases hst : step x with
          | inr b => rw [hst] at hs; exact ⟨x, hx, by rw [hst, hs]⟩
          | inl x' => rw [hst] at hs; omega
        | succ n ih =>
          intro x hx hle; have hs := hStep a x hx
          cases hst : step x with
          | inr b => rw [hst] at hs; exact ⟨x, hx, by rw [hst, hs]⟩
          | inl x' => rw [hst] at hs; exact ih x' hs.1 (by omega)
      exact hgo (Φ a a) a (hI0 a) le_rfl
    rcases hex with ⟨x, hx, hst⟩
    have hout := tm2Spec_output_length_le_spaceOf M x
    rw [hst, sumBitEnc, List.length_cons] at hout
    have hMs : M.spaceOf x ≤ Cm * ((Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1))) := (hstep_len a x hx).2.1
    have hstS : stepS a = Cm * ((Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1))) +
        2 * ((Cl + 1) ^ (dm + 1) * L ^ (dl * (dm + 1))) := by dsimp only [stepS, L]; ring
    omega
  have hCsplit : C * L ^ D =
      Cp * (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ D +
        (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ D + 20 * L ^ D := by
    dsimp only [C]; ring
  have hSbound : 5 * ((Cm + 2) * (Cl + 1) ^ (dm + 1) * L ^ D) ≤
      (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ D := by
    have : 5 * (Cm + 2) ≤ 6 * Cm + 20 := by omega
    calc 5 * ((Cm + 2) * (Cl + 1) ^ (dm + 1) * L ^ D)
        = (5 * (Cm + 2)) * ((Cl + 1) ^ (dm + 1) * L ^ D) := by ring
      _ ≤ (6 * Cm + 20) * ((Cl + 1) ^ (dm + 1) * L ^ D) := Nat.mul_le_mul_right _ this
      _ = (6 * Cm + 20) * (Cl + 1) ^ (dm + 1) * L ^ D := by ring
  have hea_le : (ea a).length ≤ L ^ D := by omega
  constructor
  · dsimp only [Mloop]; rw [tmLoopBounded_timeOf]; change 4 * (ea a).length + (Cp * L ^ dp) * stepT a + 4 * (eb (final a)).length + 14 ≤ _; omega
  · dsimp only [Mloop]; rw [tmLoopBounded_spaceOf]; omega

end PolyTM2

/-! ## Section 2: `PolyTM2` Certificates for `TapeSubroutines` & Generic List Machines -/

lemma polyTM2_inl {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : PolyTM2 (tmInl ea eb) :=
  ⟨10, 1, fun a => ⟨le_trans (tmInl_timeOf_le ea eb a) (by simp only [pow_one]; omega),
    le_trans (tmInl_spaceOf_le ea eb a) (by simp only [pow_one]; omega)⟩⟩

lemma polyTM2_inr {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : PolyTM2 (tmInr ea eb) :=
  ⟨10, 1, fun b => ⟨le_trans (tmInr_timeOf_le ea eb b) (by simp only [pow_one]; omega),
    le_trans (tmInr_spaceOf_le ea eb b) (by simp only [pow_one]; omega)⟩⟩

lemma polyTM2_boolNot : PolyTM2 tmBoolNot :=
  ⟨5, 1, fun b => ⟨le_trans (tmBoolNot_timeOf_le b) (by simp [boolBitEnc]),
    le_trans (tmBoolNot_spaceOf_le b) (by simp [boolBitEnc])⟩⟩

lemma polyTM2_listNil {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PolyTM2 (tmListNil ea eb) := PolyTM2.const ea (listBitEnc eb) []

lemma polyTM2_listCons {α : Type} (ea : α → List Bool) : PolyTM2 (tmListCons ea) :=
  ⟨16, 1, fun p => ⟨le_trans (tmListCons_timeOf_le ea p) (by simp only [pairBitEnc_length, pow_one]; omega),
    le_trans (tmListCons_spaceOf_le ea p) (by simp only [pairBitEnc_length, pow_one]; omega)⟩⟩

lemma polyTM2_listIsNil {α : Type} (ea : α → List Bool) : PolyTM2 (tmListIsNil ea) :=
  ⟨6, 1, fun xs => ⟨le_trans (tmListIsNil_timeOf_le ea xs) (by simp only [pow_one]; omega),
    le_trans (tmListIsNil_spaceOf_le ea xs) (by simp only [pow_one]; omega)⟩⟩

lemma polyTM2_natAdd : PolyTM2 tmNatAdd :=
  ⟨100, 1, fun p => ⟨le_trans (tmNatAdd_timeOf_le p) (by simp only [nat2Enc_len, pow_one]; omega),
    le_trans (tmNatAdd_spaceOf_le p) (by simp only [nat2Enc_len, pow_one]; omega)⟩⟩

lemma polyTM2_natSub : PolyTM2 tmNatSub :=
  ⟨100, 1, fun p => ⟨le_trans (tmNatSub_timeOf_le p) (by simp only [nat2Enc_len, pow_one]; omega),
    le_trans (tmNatSub_spaceOf_le p) (by simp only [nat2Enc_len, pow_one]; omega)⟩⟩

lemma polyTM2_natEq : PolyTM2 tmNatEq :=
  ⟨100, 1, fun p => ⟨le_trans (tmNatEq_timeOf_le p) (by simp only [nat2Enc_len, pow_one]; omega),
    le_trans (tmNatEq_spaceOf_le p) (by simp only [nat2Enc_len, pow_one]; omega)⟩⟩

lemma polyTM2_natLe : PolyTM2 tmNatLe :=
  ⟨100, 1, fun p => ⟨le_trans (tmNatLe_timeOf_le p) (by simp only [nat2Enc_len, pow_one]; omega),
    le_trans (tmNatLe_spaceOf_le p) (by simp only [nat2Enc_len, pow_one]; omega)⟩⟩

lemma polyTM2_natLt : PolyTM2 tmNatLt :=
  ⟨100, 1, fun p => ⟨le_trans (tmNatLt_timeOf_le p) (by simp only [nat2Enc_len, pow_one]; omega),
    le_trans (tmNatLt_spaceOf_le p) (by simp only [nat2Enc_len, pow_one]; omega)⟩⟩

lemma polyTM2_natShiftL1 : PolyTM2 tmNatShiftL1 :=
  ⟨50, 1, fun n => ⟨le_trans (tmNatShiftL1_timeOf_le n) (by simp only [pow_one]; omega),
    le_trans (tmNatShiftL1_spaceOf_le n) (by simp only [pow_one]; omega)⟩⟩

lemma polyTM2_natShiftR1 : PolyTM2 tmNatShiftR1 :=
  ⟨50, 1, fun n => ⟨le_trans (tmNatShiftR1_timeOf_le n) (by simp only [pow_one]; omega),
    le_trans (tmNatShiftR1_spaceOf_le n) (by simp only [pow_one]; omega)⟩⟩

lemma polyTM2_natMod2 : PolyTM2 tmNatMod2 :=
  ⟨50, 1, fun n => ⟨le_trans (tmNatMod2_timeOf_le n) (by simp only [pow_one]; omega),
    le_trans (tmNatMod2_spaceOf_le n) (by simp only [pow_one]; omega)⟩⟩

lemma polyTM2_natBitLen : PolyTM2 tmNatBitLen :=
  ⟨500, 2, fun n => by
    have h1 : 1 ≤ (natEnc n).length + 1 := Nat.succ_pos _
    have hsq : (natEnc n).length + 1 ≤ ((natEnc n).length + 1) ^ 2 := by nlinarith only [h1]
    exact ⟨le_trans (tmNatBitLen_timeOf_le n) (by omega), le_trans (tmNatBitLen_spaceOf_le n) (by omega)⟩⟩

lemma polyTM2_natLog2 : PolyTM2 tmNatLog2 :=
  ⟨2000, 2, fun n => by
    have h1 : 1 ≤ (natEnc n).length + 1 := Nat.succ_pos _
    have hsq : (natEnc n).length + 1 ≤ ((natEnc n).length + 1) ^ 2 := by nlinarith only [h1]
    exact ⟨le_trans (tmNatLog2_timeOf_le n) (by omega), le_trans (tmNatLog2_spaceOf_le n) (by omega)⟩⟩

lemma polyTM2_natDiv : PolyTM2 tmNatDiv :=
  ⟨10 ^ 9, 2, fun p => by
    set L := (nat2Enc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hle : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ L := by dsimp only [L]; rw [nat2Enc_len]; omega
    have hsq : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hle 2
    exact ⟨le_trans (tmNatDiv_timeOf_le p) (by nlinarith only [hsq, hL1, hLsq]),
      le_trans (tmNatDiv_spaceOf_le p) (by nlinarith only [hle, hL1, hLsq])⟩⟩

lemma polyTM2_natMod : PolyTM2 tmNatMod :=
  ⟨10 ^ 9, 2, fun p => by
    set L := (nat2Enc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _; have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hle : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ L := by dsimp only [L]; rw [nat2Enc_len]; omega
    have hsq : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hle 2
    exact ⟨le_trans (tmNatMod_timeOf_le p) (by nlinarith only [hsq, hL1, hLsq]),
      le_trans (tmNatMod_spaceOf_le p) (by nlinarith only [hle, hL1, hLsq])⟩⟩

noncomputable def tmIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq
lemma polyTM2_isZero : PolyTM2 tmIsZero :=
  ((PolyTM2.id _).pair (PolyTM2.const _ _ 0)).comp polyTM2_natEq
attribute [irreducible] tmIsZero

noncomputable def tmAddConst (c : ℕ) : TM2Spec natEnc natEnc (fun n => n + c) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c)) tmNatAdd
lemma polyTM2_addConst (c : ℕ) : PolyTM2 (tmAddConst c) :=
  ((PolyTM2.id _).pair (PolyTM2.const _ _ c)).comp polyTM2_natAdd
attribute [irreducible] tmAddConst

noncomputable def tmSubConst (c : ℕ) : TM2Spec natEnc natEnc (fun n => n - c) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c)) tmNatSub
lemma polyTM2_subConst (c : ℕ) : PolyTM2 (tmSubConst c) :=
  ((PolyTM2.id _).pair (PolyTM2.const _ _ c)).comp polyTM2_natSub
attribute [irreducible] tmSubConst

noncomputable def tmBoolAnd : TM2Spec (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => p.1 && p.2) :=
  let m := TM2Spec.cond (TM2Spec.fst boolBitEnc boolBitEnc) (TM2Spec.snd boolBitEnc boolBitEnc)
    (TM2Spec.const (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc false)
  m.weaken (fun p => by cases p.1 <;> rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_boolAnd : PolyTM2 tmBoolAnd :=
  ((PolyTM2.fst _ _).cond (PolyTM2.snd _ _) (PolyTM2.const _ _ false)).weaken (fun p => by cases p.1 <;> rfl)
attribute [irreducible] tmBoolAnd

noncomputable def tmBoolOr : TM2Spec (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => p.1 || p.2) :=
  let m := TM2Spec.cond (TM2Spec.fst boolBitEnc boolBitEnc)
    (TM2Spec.const (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc true) (TM2Spec.snd boolBitEnc boolBitEnc)
  m.weaken (fun p => by cases p.1 <;> rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_boolOr : PolyTM2 tmBoolOr :=
  ((PolyTM2.fst _ _).cond (PolyTM2.const _ _ true) (PolyTM2.snd _ _)).weaken (fun p => by cases p.1 <;> rfl)
attribute [irreducible] tmBoolOr

noncomputable def tmBoolEq : TM2Spec (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => p.1 == p.2) :=
  let m := TM2Spec.cond (TM2Spec.fst boolBitEnc boolBitEnc) (TM2Spec.snd boolBitEnc boolBitEnc)
    (TM2Spec.comp (TM2Spec.snd boolBitEnc boolBitEnc) tmBoolNot)
  m.weaken (fun p => by cases p.1 <;> cases p.2 <;> rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_boolEq : PolyTM2 tmBoolEq :=
  ((PolyTM2.fst _ _).cond (PolyTM2.snd _ _) ((PolyTM2.snd _ _).comp polyTM2_boolNot)).weaken
    (fun p => by cases p.1 <;> cases p.2 <;> rfl)
attribute [irreducible] tmBoolEq

noncomputable def tmBoolToNat : TM2Spec boolBitEnc natEnc Bool.toNat :=
  let m := TM2Spec.cond (TM2Spec.id boolBitEnc)
    (TM2Spec.const boolBitEnc natEnc 1) (TM2Spec.const boolBitEnc natEnc 0)
  m.weaken (fun b => by cases b <;> rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_boolToNat : PolyTM2 tmBoolToNat :=
  ((PolyTM2.id _).cond (PolyTM2.const _ _ 1) (PolyTM2.const _ _ 0)).weaken (fun b => by cases b <;> rfl)
attribute [irreducible] tmBoolToNat

noncomputable def tmListHeadTail {α : Type} (ea : α → List Bool) (d : α) :
    TM2Spec (listBitEnc ea) (pairBitEnc ea (listBitEnc ea)) (fun xs => (xs.headD d, xs.tail)) :=
  let mPad := TM2Spec.cond (tmListIsNil ea)
    (TM2Spec.const (listBitEnc ea) (listBitEnc ea) [d]) (TM2Spec.id (listBitEnc ea))
  { tm := mPad.tm, inputAlphabet := mPad.inputAlphabet, outputAlphabet := mPad.outputAlphabet,
    timeOf := mPad.timeOf, spaceOf := mPad.spaceOf,
    runs := fun xs => by
      have h := mPad.runs xs
      have henc : listBitEnc ea (if xs.isEmpty then [d] else xs) =
          pairBitEnc ea (listBitEnc ea) (xs.headD d, xs.tail) := by cases xs <;> rfl
      rw [← henc]; exact h }
lemma polyTM2_listHeadTail {α : Type} (ea : α → List Bool) (d : α) : PolyTM2 (tmListHeadTail ea d) :=
  (polyTM2_listIsNil ea).cond (PolyTM2.const _ _ [d]) (PolyTM2.id _)
attribute [irreducible] tmListHeadTail

noncomputable def tmListHeadD {α : Type} (ea : α → List Bool) (d : α) :
    TM2Spec (listBitEnc ea) ea (fun xs => xs.headD d) :=
  TM2Spec.comp (tmListHeadTail ea d) (TM2Spec.fst ea (listBitEnc ea))
lemma polyTM2_listHeadD {α : Type} (ea : α → List Bool) (d : α) : PolyTM2 (tmListHeadD ea d) :=
  (polyTM2_listHeadTail ea d).comp (PolyTM2.fst _ _)
attribute [irreducible] tmListHeadD

noncomputable def tmListTail {α : Type} (ea : α → List Bool) (d : α) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) List.tail :=
  let m := TM2Spec.comp (tmListHeadTail ea d) (TM2Spec.snd ea (listBitEnc ea))
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_listTail {α : Type} (ea : α → List Bool) (d : α) : PolyTM2 (tmListTail ea d) :=
  ((polyTM2_listHeadTail ea d).comp (PolyTM2.snd _ _)).weaken (fun _ => rfl)
attribute [irreducible] tmListTail

private noncomputable def tmListRevAppendPack {α : Type} (ea : α → List Bool) (d : α) :
    Σ' L : TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea)
      (fun p => p.1.reverse ++ p.2), PolyTM2 L := by
  let le := listBitEnc ea; let pe := pairBitEnc le le
  let mF := TM2Spec.fst le le; let mS := TM2Spec.snd le le
  let step : List α × List α → (List α × List α) ⊕ List α :=
    fun p => if p.1.isEmpty then .inr p.2 else .inl (p.1.tail, p.1.headD d :: p.2)
  let mStep : TM2Spec pe (sumBitEnc pe le) step :=
    TM2Spec.cond (TM2Spec.comp mF (tmListIsNil ea)) (TM2Spec.comp mS (tmInr pe le))
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mF (tmListTail ea d))
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mF (tmListHeadD ea d)) mS) (tmListCons ea)))
        (tmInl pe le))
  have hmStep : PolyTM2 mStep :=
    ((PolyTM2.fst _ _).comp (polyTM2_listIsNil ea)).cond
      ((PolyTM2.snd _ _).comp (polyTM2_inr pe le))
      ((((PolyTM2.fst _ _).comp (polyTM2_listTail ea d)).pair
        ((((PolyTM2.fst _ _).comp (polyTM2_listHeadD ea d)).pair (PolyTM2.snd _ _)).comp
          (polyTM2_listCons ea))).comp (polyTM2_inl pe le))
  exact PolyTM2.loop (fun p => p.1.reverse ++ p.2) mStep hmStep
    (fun p0 q => q.1.reverse ++ q.2 = p0.1.reverse ++ p0.2 ∧
      (listBitEnc ea q.1).length + (listBitEnc ea q.2).length ≤
        (listBitEnc ea p0.1).length + (listBitEnc ea p0.2).length)
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hle⟩ => by
      cases hq1 : q.1 with
      | nil => simp [step, hq1]; simpa [hq1] using hinv
      | cons x xs =>
        simp only [step, hq1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.headD_cons]
        rw [hq1, listBitEnc_cons_len] at hle
        exact ⟨⟨by simpa [hq1, List.reverse_cons, List.append_assoc] using hinv,
          by rw [listBitEnc_cons_len]; omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul ea p0.1
      simp only [pe, le, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨3, 1, fun p0 q ⟨_, hle⟩ => by simp only [pe, le, pairBitEnc_length, pow_one]; omega⟩

noncomputable def tmListRevAppend {α : Type} (ea : α → List Bool) (d : α) :=
  (tmListRevAppendPack ea d).1
lemma polyTM2_listRevAppend {α : Type} (ea : α → List Bool) (d : α) :
    PolyTM2 (tmListRevAppend ea d) := (tmListRevAppendPack ea d).2
attribute [irreducible] tmListRevAppend

noncomputable def tmListRev {α : Type} (ea : α → List Bool) (d : α) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) List.reverse :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id (listBitEnc ea)) (tmListNil (listBitEnc ea) ea))
    (tmListRevAppend ea d)
  m.weaken (fun xs => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_listRev {α : Type} (ea : α → List Bool) (d : α) : PolyTM2 (tmListRev ea d) :=
  (((PolyTM2.id _).pair (polyTM2_listNil _ _)).comp (polyTM2_listRevAppend ea d)).weaken (fun xs => by simp)
attribute [irreducible] tmListRev

noncomputable def tmListAppend {α : Type} (ea : α → List Bool) (d : α) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea) (fun p => p.1 ++ p.2) :=
  let le := listBitEnc ea
  let m := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst le le) (tmListRev ea d)) (TM2Spec.snd le le))
    (tmListRevAppend ea d)
  m.weaken (fun p => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma polyTM2_listAppend {α : Type} (ea : α → List Bool) (d : α) : PolyTM2 (tmListAppend ea d) :=
  ((((PolyTM2.fst _ _).comp (polyTM2_listRev ea d)).pair (PolyTM2.snd _ _)).comp
    (polyTM2_listRevAppend ea d)).weaken (fun p => by simp)
attribute [irreducible] tmListAppend

private noncomputable def tmListLengthPack {α : Type} (ea : α → List Bool) (d : α) :
    Σ' L : TM2Spec (listBitEnc ea) natEnc List.length, PolyTM2 L := by
  let le := listBitEnc ea; let pe := pairBitEnc le natEnc
  let mF := TM2Spec.fst le natEnc; let mS := TM2Spec.snd le natEnc
  let step : List α × ℕ → (List α × ℕ) ⊕ ℕ :=
    fun p => if p.1.isEmpty then .inr p.2 else .inl (p.1.tail, p.2 + 1)
  let mStep : TM2Spec pe (sumBitEnc pe natEnc) step :=
    TM2Spec.cond (TM2Spec.comp mF (tmListIsNil ea)) (TM2Spec.comp mS (tmInr pe natEnc))
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mF (tmListTail ea d)) (TM2Spec.comp mS (tmAddConst 1)))
        (tmInl pe natEnc))
  have hmStep : PolyTM2 mStep :=
    ((PolyTM2.fst _ _).comp (polyTM2_listIsNil ea)).cond
      ((PolyTM2.snd _ _).comp (polyTM2_inr pe natEnc))
      ((((PolyTM2.fst _ _).comp (polyTM2_listTail ea d)).pair
        ((PolyTM2.snd _ _).comp (polyTM2_addConst 1))).comp (polyTM2_inl pe natEnc))
  let lp := PolyTM2.loop (fun p : List α × ℕ => p.1.length + p.2) mStep hmStep
    (fun p0 q => q.1.length + q.2 = p0.1.length + p0.2 ∧ (listBitEnc ea q.1).length ≤ (listBitEnc ea p0.1).length)
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hle⟩ => by
      cases hq1 : q.1 with
      | nil => simp [step, hq1]; simpa [hq1] using hinv
      | cons x xs =>
        simp only [step, hq1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [hq1, listBitEnc_cons_len] at hle
        exact ⟨⟨by simp [hq1] at hinv ⊢; omega, by omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul ea p0.1
      simp only [pe, le, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨4, 1, fun p0 q ⟨hinv, hle⟩ => by
      have := listBitEnc_length_ge_two_mul ea p0.1
      have := natEnc_length_mono (show q.2 ≤ p0.1.length + p0.2 by omega)
      have := natEnc_length_add_le p0.1.length p0.2
      have := natEnc_length_le_self p0.1.length
      simp only [pe, le, pairBitEnc_length, pow_one]; omega⟩
  let mFull := TM2Spec.comp (TM2Spec.pair (TM2Spec.id le) (TM2Spec.const le natEnc 0)) lp.1
  exact ⟨mFull.weaken (fun xs => by simp) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    (((PolyTM2.id _).pair (PolyTM2.const _ _ 0)).comp lp.2).weaken (fun xs => by simp)⟩

noncomputable def tmListLength {α : Type} (ea : α → List Bool) (d : α) := (tmListLengthPack ea d).1
lemma polyTM2_listLength {α : Type} (ea : α → List Bool) (d : α) :
    PolyTM2 (tmListLength ea d) := (tmListLengthPack ea d).2
attribute [irreducible] tmListLength

private noncomputable def tmListGetDPack {α : Type} (ea : α → List Bool) (d : α) :
    Σ' L : TM2Spec (pairBitEnc (listBitEnc ea) natEnc) ea (fun p => p.1.getD p.2 d), PolyTM2 L := by
  let le := listBitEnc ea; let pe := pairBitEnc le natEnc
  let mF := TM2Spec.fst le natEnc; let mS := TM2Spec.snd le natEnc
  let step : List α × ℕ → (List α × ℕ) ⊕ α :=
    fun p => if p.1.isEmpty then .inr d else if decide (p.2 = 0) then .inr (p.1.headD d) else .inl (p.1.tail, p.2 - 1)
  let mStep : TM2Spec pe (sumBitEnc pe ea) step :=
    TM2Spec.cond (TM2Spec.comp mF (tmListIsNil ea)) (TM2Spec.const pe (sumBitEnc pe ea) (Sum.inr d))
      (TM2Spec.cond (TM2Spec.comp mS tmIsZero)
        (TM2Spec.comp (TM2Spec.comp mF (tmListHeadD ea d)) (tmInr pe ea))
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mF (tmListTail ea d)) (TM2Spec.comp mS (tmSubConst 1)))
          (tmInl pe ea)))
  have hmStep : PolyTM2 mStep :=
    ((PolyTM2.fst _ _).comp (polyTM2_listIsNil ea)).cond (PolyTM2.const pe (sumBitEnc pe ea) (Sum.inr d))
      (((PolyTM2.snd _ _).comp polyTM2_isZero).cond
        (((PolyTM2.fst _ _).comp (polyTM2_listHeadD ea d)).comp (polyTM2_inr pe ea))
        ((((PolyTM2.fst _ _).comp (polyTM2_listTail ea d)).pair
          ((PolyTM2.snd _ _).comp (polyTM2_subConst 1))).comp (polyTM2_inl pe ea)))
  exact PolyTM2.loop (fun p : List α × ℕ => p.1.getD p.2 d) mStep hmStep
    (fun p0 q => q.1.getD q.2 d = p0.1.getD p0.2 d ∧
      (listBitEnc ea q.1).length ≤ (listBitEnc ea p0.1).length ∧ (natEnc q.2).length ≤ (natEnc p0.2).length)
    (fun _ q => q.1.length) (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun p0 q ⟨hinv, hle1, hle2⟩ => by
      cases hq1 : q.1 with
      | nil => simp [step, hq1]; simpa [hq1] using hinv
      | cons x xs =>
        cases hq2 : q.2 with
        | zero => simp [step, hq1, hq2]; simpa [hq1, hq2] using hinv
        | succ k =>
          simp only [step, hq1, hq2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            Nat.succ_ne_zero, decide_false, List.tail_cons, Nat.add_sub_cancel]
          rw [hq1, listBitEnc_cons_len] at hle1
          have hdec := natEnc_length_mono (show k ≤ k + 1 by omega)
          exact ⟨⟨by simpa [hq1, hq2] using hinv, by omega, by rw [hq2] at hle2; omega⟩, by simp⟩)
    ⟨1, 1, fun p0 => by
      have := listBitEnc_length_ge_two_mul ea p0.1
      simp only [pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨2, 1, fun p0 q ⟨_, hle1, hle2⟩ => by simp only [pairBitEnc_length, pow_one]; omega⟩

noncomputable def tmListGetD {α : Type} (ea : α → List Bool) (d : α) := (tmListGetDPack ea d).1
lemma polyTM2_listGetD {α : Type} (ea : α → List Bool) (d : α) :
    PolyTM2 (tmListGetD ea d) := (tmListGetDPack ea d).2
attribute [irreducible] tmListGetD

/-! ## Section 3: 1-Pass `StackProg` Bridge `tmNatListBitToOption` -/

private inductive OptK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype OptK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def optΓ : OptK → Type
  | .kIn => Bool
  | .kTmp => Option Bool
  | .kOut => Option Bool

private abbrev Optσ := Option Bool × Option (Option Bool)

private def optSlOut : Slot Optσ (Option Bool) where
  get v := v.2
  set v o := (v.1, o)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def encodeOptToBits : List (Option Bool) → List Bool
  | [] => []
  | some b :: rs => false :: b :: encodeOptToBits rs
  | none :: rs => true :: false :: encodeOptToBits rs

private lemma encodeOptToBits_append (u v : List (Option Bool)) :
    encodeOptToBits (u ++ v) = encodeOptToBits u ++ encodeOptToBits v := by
  induction u with
  | nil => rfl
  | cons o os ih => cases o <;> simp [encodeOptToBits, ih]

private lemma encodeOptToBits_map_some (bs : List Bool) :
    encodeOptToBits (bs.map some) = doubleBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encodeOptToBits, doubleBits, ih]

private lemma encodeOptToBits_natListEnc (xs : List ℕ) :
    encodeOptToBits (Model.natListEnc xs) = natListBitEnc xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change encodeOptToBits ((natEnc x).map some ++ [none] ++ Model.natListEnc xs) = _
    rw [encodeOptToBits_append, encodeOptToBits_append, encodeOptToBits_map_some, ih]
    rfl

private def optPairStep : Action optΓ Optσ :=
  .pop .kIn (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.pop .kIn (fun v o => (v.1, some o))
        (.push .kTmp (fun v => if v.1 == some false then v.2.getD none else none)
          (.load (fun _ => (some true, none)) .done)))
      (.load (fun _ => (none, none)) .done))

private lemma optPairStep_noPush : optPairStep.noPush .kIn :=
  ⟨⟨by decide, trivial⟩, trivial⟩

private lemma optPairStep_noPop : optPairStep.noPop .kOut :=
  ⟨by decide, ⟨⟨by decide, trivial⟩, trivial⟩⟩

private lemma optPairLoop_spec (body : Unit → Prog Unit optΓ Optσ) (l : List (Option Bool))
    (acc : List (Option Bool)) (B : ℕ) (hB : l.length + acc.length ≤ B) :
    RunsWithin OptK.kIn OptK.kOut body (.loop (fun v => v.1.isSome) (.act optPairStep))
      ⟨(some true, none), fun k => match k with | .kIn => encodeOptToBits l | .kTmp => acc | .kOut => []⟩
      (2 * l.length + 3) 0 B
      ⟨(none, none), fun k => match k with | .kIn => [] | .kTmp => l.reverse ++ acc | .kOut => []⟩ := by
  have hfilt : (Finset.univ.filter (fun k : OptK => k ≠ OptK.kIn ∧ k ≠ OptK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  have hws : ∀ (v : Optσ) (sIn : List Bool) (sTmp sOut : List (Option Bool)),
      storeWorkSpace OptK.kIn OptK.kOut (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ : Store optΓ Optσ) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]
  induction l generalizing acc with
  | nil =>
    let s0 : Store optΓ Optσ := ⟨(some true, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
    let s1 : Store optΓ Optσ := ⟨(none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
    have hrun : optPairStep.run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [s0, Function.update]
    have r1 : RunsWithin OptK.kIn OptK.kOut body (.act optPairStep) s0 1 0 B s1 := by
      rw [← hrun]; exact RunsWithin.act_le _ s0 (by rw [hws]; simp at hB; omega) (by rw [hrun, hws]; simp at hB; omega)
    have r2 : RunsWithin OptK.kIn OptK.kOut body (.loop (fun v => v.1.isSome) (.act optPairStep)) s1 1 0 B s1 :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [hws]; simp at hB; omega)
    simpa [encodeOptToBits, s0, s1] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 r2).mono
      (by omega) (by simp) (by simp)
  | cons o os ih =>
    let s0 : Store optΓ Optσ := ⟨(some true, none), fun k => match k with | .kIn => encodeOptToBits (o :: os) | .kTmp => acc | .kOut => []⟩
    let s1 : Store optΓ Optσ := ⟨(some true, none), fun k => match k with | .kIn => encodeOptToBits os | .kTmp => o :: acc | .kOut => []⟩
    have hrun : optPairStep.run s0 = s1 := by
      cases o with
      | none =>
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [s0, encodeOptToBits, Function.update]
      | some b =>
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [s0, encodeOptToBits, Function.update]
    have r1 : RunsWithin OptK.kIn OptK.kOut body (.act optPairStep) s0 1 0 B s1 := by
      rw [← hrun]
      exact RunsWithin.act_le _ s0 (by rw [hws]; simp at hB ⊢; omega) (by rw [hrun, hws]; simp at hB ⊢; omega)
    have rRest := ih (o :: acc) (by simp at hB ⊢; omega)
    have hfin : os.reverse ++ (o :: acc) = (o :: os).reverse ++ acc := by simp [List.reverse_cons, List.append_assoc]
    rw [hfin] at rRest
    exact (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
      (T' := 2 * (o :: os).length + 3) (D' := 0) (S' := B)
      (by simp only [List.length_cons]; omega) (by simp) (max_le le_rfl le_rfl)

/-- Linear-time, linear-space `FinTM2` converter from `natListBitEnc` (`List Bool`) to
`Model.natListEnc` (`List (Option Bool)`). -/
noncomputable def tmNatListBitToOption :
    TM2Spec natListBitEnc Model.natListEnc _root_.id :=
  let prog : Prog Unit optΓ Optσ :=
    .seq (.act (.load (fun _ => (some true, none)) .done))
    (.seq (.loop (fun v => v.1.isSome) (.act optPairStep))
          (transferMapStackProg OptK.kTmp OptK.kOut _root_.id optSlOut))
  TM2Spec.of_stackProg (K := OptK) (Γ := optΓ) (σ := Optσ) (P := Unit)
    natListBitEnc Model.natListEnc _root_.id .kIn .kOut (none, none)
    (Equiv.refl Bool) (Equiv.refl (Option Bool)) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨optPairStep_noPush, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨optPairStep_noPop, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun xs => 4 * (Model.natListEnc xs).length + 6) 0 (fun xs => (Model.natListEnc xs).length)
    (fun xs => by
      set l := Model.natListEnc xs
      have hfilt : (Finset.univ.filter (fun k : OptK => k ≠ OptK.kIn ∧ k ≠ OptK.kOut)) = {.kTmp} := by
        ext k; cases k <;> simp
      have hws : ∀ (v : Optσ) (sIn : List Bool) (sTmp sOut : List (Option Bool)),
          storeWorkSpace OptK.kIn OptK.kOut (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ : Store optΓ Optσ) = sTmp.length := by
        intro v sIn sTmp sOut; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]
      let s0 : Store optΓ Optσ := ⟨(none, none), fun k => match k with | .kIn => encodeOptToBits l | .kTmp => [] | .kOut => []⟩
      let s1 : Store optΓ Optσ := ⟨(some true, none), fun k => match k with | .kIn => encodeOptToBits l | .kTmp => [] | .kOut => []⟩
      let s2 : Store optΓ Optσ := ⟨(none, none), fun k => match k with | .kIn => [] | .kTmp => l.reverse | .kOut => []⟩
      let s3 : Store optΓ Optσ := ⟨(none, none), fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => l⟩
      have hs0 : initStore OptK.kIn (none, none) ((natListBitEnc xs).map (Equiv.refl Bool)) = s0 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [l, encodeOptToBits_natListEnc]
      have hs3 : s3 = haltStore OptK.kOut (none, none) ((Model.natListEnc xs).map (Equiv.refl (Option Bool))) := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [l]
      have r0 : RunsWithin OptK.kIn OptK.kOut (fun _ => prog) (.act (.load (fun _ => (some true, none)) .done))
          s0 1 0 l.length s1 :=
        RunsWithin.act_le _ s0 (by rw [hws]; simp) (by change storeWorkSpace OptK.kIn OptK.kOut s1 ≤ l.length; rw [hws]; simp)
      have r1 := optPairLoop_spec (fun _ => prog) l [] l.length (by simp)
      have r1' : RunsWithin OptK.kIn OptK.kOut (fun _ => prog) (.loop (fun v => v.1.isSome) (.act optPairStep))
          s1 (2 * l.length + 3) 0 l.length s2 := by simpa [s1, s2] using r1
      have r2 : RunsWithin OptK.kIn OptK.kOut (fun _ => prog)
          (transferMapStackProg OptK.kTmp OptK.kOut _root_.id optSlOut) s2 (2 * l.length + 2) 0 l.length s3 := by
        have hr := transferMapStackProg_spec (k₀ := OptK.kIn) (k₁ := OptK.kOut) (body := fun _ => prog)
          OptK.kTmp OptK.kOut (by decide) _root_.id optSlOut s2
        have hws2 : storeWorkSpace OptK.kIn OptK.kOut s2 = l.length := by rw [hws]; simp
        have hlen2 : (s2.stk OptK.kTmp).length = l.length := by simp [s2]
        simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s2, Function.update]
      dsimp only [_root_.id]; rw [hs0, ← hs3]
      exact (r0.seq (r1'.seq r2)).mono (by omega) (by simp) (by simp))

lemma encodeOptToBits_length (l : List (Option Bool)) :
    (encodeOptToBits l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons o os ih => cases o <;> simp [encodeOptToBits, ih] <;> omega

lemma natListEnc_length_le_bitEnc (xs : List ℕ) :
    (Model.natListEnc xs).length ≤ (natListBitEnc xs).length := by
  have := encodeOptToBits_length (Model.natListEnc xs)
  rw [encodeOptToBits_natListEnc] at this; omega

lemma tmNatListBitToOption_cost (xs : List ℕ) :
    tmNatListBitToOption.timeOf xs ≤ 8 * ((natListBitEnc xs).length + 1) ∧
    tmNatListBitToOption.spaceOf xs ≤ 4 * ((natListBitEnc xs).length + 1) := by
  have h := natListEnc_length_le_bitEnc xs
  change 4 * (Model.natListEnc xs).length + 6 + 2 ≤ _ ∧
    (Model.natListEnc xs).length + 0 + 1 + (natListBitEnc xs).length + (Model.natListEnc xs).length ≤ _
  omega

attribute [irreducible] tmNatListBitToOption

/-! ## Section 4: Bundled `PTM2` Combinators (Zero-Duplication, Zero-Unification-Blowup) -/

/-- Bundled `TM2Spec` together with its `PolyTM2` certificate. Building composite machines
directly in `PTM2` constructs the machine and its polynomial proof in a single pass with zero
redundant unification of nested `TM2Spec` terms. -/
structure PTM2 {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) where
  spec : TM2Spec ea eb f
  poly : PolyTM2 spec

namespace PTM2

noncomputable def id {α : Type} (ea : α → List Bool) : PTM2 ea ea _root_.id :=
  ⟨TM2Spec.id ea, PolyTM2.id ea⟩

noncomputable def const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    PTM2 ea eb (fun _ => c) :=
  ⟨TM2Spec.const ea eb c, PolyTM2.const ea eb c⟩

noncomputable def fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PTM2 (pairBitEnc ea eb) ea Prod.fst :=
  ⟨TM2Spec.fst ea eb, PolyTM2.fst ea eb⟩

noncomputable def snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PTM2 (pairBitEnc ea eb) eb Prod.snd :=
  ⟨TM2Spec.snd ea eb, PolyTM2.snd ea eb⟩

noncomputable def comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : PTM2 ea eb f) (M₂ : PTM2 eb ec g) :
    PTM2 ea ec (fun a => g (f a)) :=
  ⟨TM2Spec.comp M₁.spec M₂.spec, M₁.poly.comp M₂.poly⟩

noncomputable def pair {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : PTM2 ea eb f) (M₂ : PTM2 ea ec g) :
    PTM2 ea (pairBitEnc eb ec) (fun a => (f a, g a)) :=
  ⟨TM2Spec.pair M₁.spec M₂.spec, M₁.poly.pair M₂.poly⟩

noncomputable def cond {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (Mt : PTM2 ea boolBitEnc p) (M₁ : PTM2 ea eb f) (M₂ : PTM2 ea eb g) :
    PTM2 ea eb (fun a => if p a then f a else g a) :=
  ⟨TM2Spec.cond Mt.spec M₁.spec M₂.spec, Mt.poly.cond M₁.poly M₂.poly⟩

noncomputable def weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f g : α → β}
    (M : PTM2 ea eb f) (hfg : ∀ a, f a = g a) : PTM2 ea eb g :=
  ⟨M.spec.weaken hfg M.spec.timeOf M.spec.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    M.poly.weaken hfg⟩

noncomputable def pullback {α α' β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : PTM2 ea eb f) (g : α' → α) (f' : α' → β) (hfg : ∀ a', f (g a') = f' a') :
    PTM2 (fun a' => ea (g a')) eb f' :=
  ⟨{ tm := M.spec.tm, inputAlphabet := M.spec.inputAlphabet, outputAlphabet := M.spec.outputAlphabet,
     timeOf := fun a' => M.spec.timeOf (g a'), spaceOf := fun a' => M.spec.spaceOf (g a'),
     runs := fun a' => by rw [← hfg a']; exact M.spec.runs (g a') },
   by rcases M.poly with ⟨C, d, h⟩; exact ⟨C, d, fun a' => h (g a')⟩⟩

noncomputable def loop {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β) (M : PTM2 ea (sumBitEnc ea eb) step)
    (I : α → α → Prop) (Φ : α → α → ℕ)
    (hI0 : ∀ a, I a a)
    (hStep : ∀ a x, I a x →
      match step x with
      | .inr b => b = final a
      | .inl x' => I a x' ∧ Φ a x' < Φ a x)
    (hPhi : ∃ Cp dp, ∀ a, Φ a a + 1 ≤ Cp * ((ea a).length + 1) ^ dp)
    (hLen : ∃ Cl dl, ∀ a x, I a x → (ea x).length + 1 ≤ Cl * ((ea a).length + 1) ^ dl) :
    PTM2 ea eb final :=
  let res := PolyTM2.loop final M.spec M.poly I Φ hI0 hStep hPhi hLen
  ⟨res.1, res.2⟩

noncomputable def inl {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PTM2 ea (sumBitEnc ea eb) Sum.inl := ⟨tmInl ea eb, polyTM2_inl ea eb⟩
noncomputable def inr {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PTM2 eb (sumBitEnc ea eb) Sum.inr := ⟨tmInr ea eb, polyTM2_inr ea eb⟩
noncomputable def boolNot : PTM2 boolBitEnc boolBitEnc (! ·) := ⟨tmBoolNot, polyTM2_boolNot⟩
noncomputable def boolAnd : PTM2 (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => p.1 && p.2) :=
  ⟨tmBoolAnd, polyTM2_boolAnd⟩
noncomputable def boolOr : PTM2 (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => p.1 || p.2) :=
  ⟨tmBoolOr, polyTM2_boolOr⟩
noncomputable def boolEq : PTM2 (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => p.1 == p.2) :=
  ⟨tmBoolEq, polyTM2_boolEq⟩
noncomputable def boolToNat : PTM2 boolBitEnc natEnc Bool.toNat := ⟨tmBoolToNat, polyTM2_boolToNat⟩
noncomputable def natAdd : PTM2 nat2Enc natEnc (fun p => p.1 + p.2) := ⟨tmNatAdd, polyTM2_natAdd⟩
noncomputable def natSub : PTM2 nat2Enc natEnc (fun p => p.1 - p.2) := ⟨tmNatSub, polyTM2_natSub⟩
noncomputable def natEq : PTM2 nat2Enc boolBitEnc (fun p => decide (p.1 = p.2)) := ⟨tmNatEq, polyTM2_natEq⟩
noncomputable def natLe : PTM2 nat2Enc boolBitEnc (fun p => decide (p.1 ≤ p.2)) := ⟨tmNatLe, polyTM2_natLe⟩
noncomputable def natLt : PTM2 nat2Enc boolBitEnc (fun p => decide (p.1 < p.2)) := ⟨tmNatLt, polyTM2_natLt⟩
noncomputable def natShiftL1 : PTM2 natEnc natEnc (fun n => 2 * n) := ⟨tmNatShiftL1, polyTM2_natShiftL1⟩
noncomputable def natShiftR1 : PTM2 natEnc natEnc (fun n => n / 2) := ⟨tmNatShiftR1, polyTM2_natShiftR1⟩
noncomputable def natMod2 : PTM2 natEnc boolBitEnc (fun n => decide (n % 2 = 1)) := ⟨tmNatMod2, polyTM2_natMod2⟩
noncomputable def natBitLen : PTM2 natEnc natEnc (fun n => (natEnc n).length) := ⟨tmNatBitLen, polyTM2_natBitLen⟩
noncomputable def natLog2 : PTM2 natEnc natEnc (Nat.log 2) := ⟨tmNatLog2, polyTM2_natLog2⟩
noncomputable def natDiv : PTM2 nat2Enc natEnc (fun p => p.1 / p.2) := ⟨tmNatDiv, polyTM2_natDiv⟩
noncomputable def natMod : PTM2 nat2Enc natEnc (fun p => p.1 % p.2) := ⟨tmNatMod, polyTM2_natMod⟩
noncomputable def isZero : PTM2 natEnc boolBitEnc (fun n => decide (n = 0)) := ⟨tmIsZero, polyTM2_isZero⟩
noncomputable def addConst (c : ℕ) : PTM2 natEnc natEnc (fun n => n + c) := ⟨tmAddConst c, polyTM2_addConst c⟩
noncomputable def subConst (c : ℕ) : PTM2 natEnc natEnc (fun n => n - c) := ⟨tmSubConst c, polyTM2_subConst c⟩
noncomputable def listNil {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    PTM2 ea (listBitEnc eb) (fun _ => ([] : List β)) := ⟨tmListNil ea eb, polyTM2_listNil ea eb⟩
noncomputable def listCons {α : Type} (ea : α → List Bool) :
    PTM2 (pairBitEnc ea (listBitEnc ea)) (listBitEnc ea) (fun p => p.1 :: p.2) :=
  ⟨tmListCons ea, polyTM2_listCons ea⟩
noncomputable def listIsNil {α : Type} (ea : α → List Bool) :
    PTM2 (listBitEnc ea) boolBitEnc List.isEmpty := ⟨tmListIsNil ea, polyTM2_listIsNil ea⟩
noncomputable def listHeadD {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (listBitEnc ea) ea (fun xs => xs.headD d) := ⟨tmListHeadD ea d, polyTM2_listHeadD ea d⟩
noncomputable def listTail {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (listBitEnc ea) (listBitEnc ea) List.tail := ⟨tmListTail ea d, polyTM2_listTail ea d⟩
noncomputable def listRevAppend {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea) (fun p => p.1.reverse ++ p.2) :=
  ⟨tmListRevAppend ea d, polyTM2_listRevAppend ea d⟩
noncomputable def listRev {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (listBitEnc ea) (listBitEnc ea) List.reverse := ⟨tmListRev ea d, polyTM2_listRev ea d⟩
noncomputable def listAppend {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea) (fun p => p.1 ++ p.2) :=
  ⟨tmListAppend ea d, polyTM2_listAppend ea d⟩
noncomputable def listLength {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (listBitEnc ea) natEnc List.length := ⟨tmListLength ea d, polyTM2_listLength ea d⟩
noncomputable def listGetD {α : Type} (ea : α → List Bool) (d : α) :
    PTM2 (pairBitEnc (listBitEnc ea) natEnc) ea (fun p => p.1.getD p.2 d) :=
  ⟨tmListGetD ea d, polyTM2_listGetD ea d⟩

end PTM2

end PrimeDirichletTM2.TM2.BTNEngine
