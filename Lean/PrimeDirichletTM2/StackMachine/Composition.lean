import PrimeDirichletTM2.StackMachine.MachineFamilyEmbedding

/-!
# Composable `TM2Spec` Algebra: Bit Encodings, Identity and Sequential Composition

Provides a closed, modular algebra of verified `Turing.FinTM2` machines with **per-input** time
and tight peak total-space bounds (`TM2Spec`), built directly on `StackProg` and `MachineFamilyEmbedding.lean`:
- Standard self-delimiting bit encodings (`boolBitEnc`, `sumBitEnc`, `pairBitEnc`, `listBitEnc`).
- `TM2Spec.of_tm2ComputableInTime`: lifts any black-box `TM2ComputableInTime` (including
  `MulInTime κ`) into `TM2Spec`.
- `TM2Spec.of_stackProg`: lifts any `StackProg` that obeys the input and output discipline
  into `TM2Spec` with tight total space.
- `TM2Spec.id`, `TM2Spec.comp`: identity and sequential composition with **additive time** and
  **`max`-based peak space** (no space leak across stages).
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

open StackProg

/-! ### Self-Delimiting Uniform Bit Encodings -/

/-- Encode a single `Bool` as a 1-bit list. -/
def boolBitEnc (b : Bool) : List Bool := [b]

/-- Prefix-free sum encoding over `Bool`: tag `false` for `.inl`, `true` for `.inr`. -/
def sumBitEnc {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α ⊕ β → List Bool
  | .inl a => false :: ea a
  | .inr b => true :: eb b

/-- Prefix-free bit doubling: `false ↦ [false, false]`, `true ↦ [false, true]`.
Terminated by `[true, false]`, this gives a 1-pass stack-decodable delimiter. -/
def doubleBits : List Bool → List Bool
  | [] => []
  | b :: bs => false :: b :: doubleBits bs

lemma doubleBits_length (l : List Bool) : (doubleBits l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]; omega

/-- Prefix-free pair encoding over `Bool`: doubled first component + `[true, false]` + raw second
component (1x bit density on the second component!). -/
def pairBitEnc {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) : List Bool :=
  doubleBits (ea p.1) ++ [true, false] ++ eb p.2

lemma pairBitEnc_length {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (pairBitEnc ea eb p).length = 2 * (ea p.1).length + 2 + (eb p.2).length := by
  simp [pairBitEnc, doubleBits_length]; omega

/-- Prefix-free list encoding over `Bool`. -/
def listBitEnc {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => []
  | x :: xs => doubleBits (ea x) ++ [true, false] ++ listBitEnc ea xs

lemma listBitEnc_length {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs).length = (xs.map (fun x => 2 * (ea x).length + 2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [listBitEnc, doubleBits_length, ih]; omega

/-! ### `TM2Spec`: Per-Input Time & Tight Total-Space Machine Specification -/

/-- A fixed deterministic `FinTM2` computing `f : α → β` with per-input worst-case step bound
`timeOf a` and per-input peak total stack size bound `spaceOf a` (summing ALL stacks of `tm`). -/
structure TM2Spec {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) extends
    TM2ComputableAux αΓ βΓ where
  timeOf : α → ℕ
  spaceOf : α → ℕ
  runs : ∀ a,
    ∃ h : TM2OutputsInTime tm ((ea a).map inputAlphabet.invFun)
            (some ((eb (f a)).map outputAlphabet.invFun)) (timeOf a),
      ∀ i ≤ h.steps, ∀ c : tm.Cfg,
        (flip bind tm.step)^[i] (some (initList tm ((ea a).map inputAlphabet.invFun))) = some c →
        totalSubSpace tm c.stk ≤ spaceOf a

/-- Weaken `timeOf`, `spaceOf`, or rewrite `f` by extensional equality. -/
def TM2Spec.weaken {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (M : TM2Spec ea eb f) (hfg : ∀ a, f a = g a)
    (T' S' : α → ℕ) (hT : ∀ a, M.timeOf a ≤ T' a) (hS : ∀ a, M.spaceOf a ≤ S' a) :
    TM2Spec ea eb g where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf := T'
  spaceOf := S'
  runs a := by
    rcases M.runs a with ⟨h, hsp⟩
    refine ⟨⟨⟨h.steps, ?_⟩, le_trans h.steps_le_m (hT a)⟩,
      fun i hi c hc => le_trans (hsp i hi c hc) (hS a)⟩
    rw [← hfg a]
    exact h.evals_in_steps

/-- Lift ANY Mathlib `TM2ComputableInTime` (including `MulInTime κ`) into `TM2Spec`! -/
def TM2Spec.of_tm2ComputableInTime
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInTime ea eb f) :
    TM2Spec ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf a := M.time (ea a).length
  spaceOf a := (ea a).length + M.time (ea a).length * maxPushCount M.tm
  runs a := by
    let _ := M.tm.kDecidableEq
    let _ := M.tm.kFin
    have hout := M.outputsFun a
    refine ⟨hout, fun i hi c hc => ?_⟩
    have htot : ∀ j ≤ i, ∀ c' : M.tm.Cfg,
        (flip bind M.tm.step)^[j] (some (initList M.tm ((ea a).map M.inputAlphabet.invFun))) = some c' →
        totalSubSpace M.tm c'.stk ≤ (ea a).length + j * maxPushCount M.tm := by
      intro j
      induction j with
      | zero =>
        intro _ c' hc'
        simp only [Function.iterate_zero_apply, Option.some.injEq] at hc'
        subst hc'
        simp [totalSubSpace_initList]
      | succ j ih =>
        intro hj c' hc'
        rw [Function.iterate_succ_apply'] at hc'
        cases hprev : (flip bind M.tm.step)^[j]
            (some (initList M.tm ((ea a).map M.inputAlphabet.invFun))) with
        | none => rw [hprev] at hc'; cases hc'
        | some c₀ =>
          rw [hprev] at hc'
          have h1 := ih (by omega) c₀ hprev
          have h2 := totalSubSpace_step M.tm hc'
          have : (j + 1) * maxPushCount M.tm = j * maxPushCount M.tm + maxPushCount M.tm := by ring
          omega
    have h1 := htot i le_rfl c hc
    have hi_le : i ≤ M.time (ea a).length := le_trans hi hout.steps_le_m
    have hmul : i * maxPushCount M.tm ≤ M.time (ea a).length * maxPushCount M.tm :=
      Nat.mul_le_mul_right _ hi_le
    omega

/-- Lift any `StackProg` that obeys the input and output discipline (`noPush k₀`, `noPop k₁`)
directly into `TM2Spec`! -/
noncomputable def TM2Spec.of_stackProg
    {K : Type} {Γ : K → Type} {σ P : Type}
    [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
    {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    (k₀ k₁ : K) (s₀ : σ)
    (eIn : αΓ ≃ Γ k₀) (eOut : βΓ ≃ Γ k₁)
    (body : P → Prog P Γ σ) (main : P)
    (hnoPush : ∀ g, (body g).noPush k₀)
    (hnoPop : ∀ g, (body g).noPop k₁)
    (T : α → ℕ) (D : ℕ) (S : α → ℕ)
    (hrun : ∀ a : α,
      RunsWithin k₀ k₁ body (body main)
        (initStore k₀ s₀ ((ea a).map eIn))
        (T a) D (S a)
        (haltStore k₁ s₀ ((eb (f a)).map eOut))) :
    TM2Spec ea eb f where
  tm := @toFinTM2 K Γ σ P _ _ _ _ k₀ k₁ (Fintype.ofEquiv αΓ eIn) s₀ body main
  inputAlphabet := eIn.symm
  outputAlphabet := eOut.symm
  timeOf a := T a + 2
  spaceOf a := S a + D + 1 + (ea a).length + (eb (f a)).length
  runs a := by
    let _ : Fintype (Γ k₀) := Fintype.ofEquiv αΓ eIn
    have hts : TM2OutputsInTimeSpace
        (@toFinTM2 K Γ σ P _ _ _ _ k₀ k₁ (Fintype.ofEquiv αΓ eIn) s₀ body main)
        ((ea a).map eIn) (some ((eb (f a)).map eOut)) (T a + 2) (S a + D + 1) :=
      (hrun a).toTM2OutputsInTimeSpace (s₀ := s₀) (main := main)
    refine ⟨by simpa [TM2OutputsInTime, Equiv.symm_symm] using hts.toEvalsToInTime, fun i hi c hc => ?_⟩
    have htot := totalSubSpace_le_of_io_monotone
      (@toFinTM2 K Γ σ P _ _ _ _ k₀ k₁ (Fintype.ofEquiv αΓ eIn) s₀ body main)
      (toFinTM2_noPush k₀ k₁ s₀ body main hnoPush)
      (toFinTM2_noPop k₀ k₁ s₀ body main hnoPop)
      hts i hi c (by simpa [Equiv.symm_symm] using hc)
    simp only [List.length_map] at htot
    exact htot

/-- Upgrade any `TM2Spec` whose bounds are bounded by length functions to a full
`TM2ComputableInTimeSpace`. -/
noncomputable def TM2Spec.toTM2ComputableInTimeSpace
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f) (time space : ℕ → ℕ)
    (hT : ∀ a, M.timeOf a ≤ time (ea a).length)
    (hS : ∀ a, M.spaceOf a ≤ space (ea a).length) :
    TM2ComputableInTimeSpace ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := time
  space := space
  outputsFun a :=
    let h := Classical.choose (M.runs a)
    let hsp := Classical.choose_spec (M.runs a)
    ⟨⟨⟨h.steps, h.evals_in_steps⟩, le_trans h.steps_le_m (hT a)⟩, fun i hi c hc => by
      have hws_le : workSpaceCfg M.tm c ≤ totalSubSpace M.tm c.stk := by
        let _ := M.tm.kDecidableEq
        let _ := M.tm.kFin
        unfold workSpaceCfg totalSubSpace
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact le_trans hws_le (le_trans (hsp i hi c hc) (hS a))⟩

/-! ### Helper: `transferMapStackProg` Preserves `noPush` / `noPop` -/

lemma transferMapStackProg_noPush {K : Type} {Γ : K → Type} {σ P : Type}
    (src dst k : K) [Inhabited (Γ dst)] (hne : dst ≠ k) (f : Γ src → Γ dst) (sl : Slot σ (Γ src)) :
    (transferMapStackProg (P := P) src dst f sl).noPush k :=
  ⟨trivial, ⟨hne, trivial⟩⟩

lemma transferMapStackProg_noPop {K : Type} {Γ : K → Type} {σ P : Type}
    (src dst k : K) [Inhabited (Γ dst)] (hne : src ≠ k) (f : Γ src → Γ dst) (sl : Slot σ (Γ src)) :
    (transferMapStackProg (P := P) src dst f sl).noPop k :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

lemma clearStackProg_noPush {K : Type} {Γ : K → Type} {σ P : Type}
    (k k' : K) (sl : Slot σ (Γ k)) :
    (clearStackProg (P := P) k sl).noPush k' :=
  ⟨trivial, trivial⟩

lemma clearStackProg_noPop {K : Type} {Γ : K → Type} {σ P : Type}
    (k k' : K) (hne : k ≠ k') (sl : Slot σ (Γ k)) :
    (clearStackProg (P := P) k sl).noPop k' :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

lemma runsWithin_congr_end {K : Type} {Γ : K → Type} {σ P : Type}
    [DecidableEq K] [Fintype K]
    {k₀ k₁ : K} {body : P → Prog P Γ σ} {p : Prog P Γ σ}
    {s u u' : Store Γ σ} {T D S : ℕ}
    (h : RunsWithin k₀ k₁ body p s T D S u) (hu : u = u') :
    RunsWithin k₀ k₁ body p s T D S u' := hu ▸ h

/-! ### Combinator 1: Identity (`TM2Spec.id`) -/

private inductive IdK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype IdK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

/-- Identity `TM2Spec` over any finite inhabited alphabet `γ`: copies `k₀` to `k₁` via `kTmp` in
`4 * |ea a| + 6` steps and total space `3 * |ea a| + 1`. -/
noncomputable def TM2Spec.id {α γ : Type} [Fintype γ] [Inhabited γ] (ea : α → List γ) :
    TM2Spec ea ea (fun a => a) := by
  let sl : Slot (Option γ) γ := ⟨fun x => x, fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let prog : Prog Unit (fun _ : IdK => γ) (Option γ) :=
    .seq (transferMapStackProg IdK.kIn IdK.kTmp _root_.id sl)
         (transferMapStackProg IdK.kTmp IdK.kOut _root_.id sl)
  refine TM2Spec.of_stackProg (K := IdK) (Γ := fun _ => γ) (σ := Option γ) (P := Unit)
    ea ea (fun a => a) .kIn .kOut none (Equiv.refl γ) (Equiv.refl γ)
    (fun _ => prog) ()
    (fun _ => ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
               transferMapStackProg_noPush _ _ _ (by decide) _ _⟩)
    (fun _ => ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
               transferMapStackProg_noPop _ _ _ (by decide) _ _⟩)
    (fun a => 4 * (ea a).length + 4) 0 (fun a => (ea a).length)
    (fun a => ?_)
  set l : List γ := ea a
  let s0 : Store (fun _ : IdK => γ) (Option γ) := initStore .kIn none (l.map (Equiv.refl γ))
  have hws0 : storeWorkSpace IdK.kIn IdK.kOut s0 = 0 := by
    unfold storeWorkSpace
    refine Finset.sum_eq_zero ?_
    intro k hk
    cases k <;> simp [s0, initStore] at hk ⊢
  let s1 : Store (fun _ : IdK => γ) (Option γ) :=
    ⟨none, fun k => match k with | .kTmp => l.reverse | _ => []⟩
  have r1 : RunsWithin IdK.kIn IdK.kOut (fun _ => prog)
      (transferMapStackProg IdK.kIn IdK.kTmp _root_.id sl) s0 (2 * l.length + 2) 0 l.length s1 := by
    have hr := transferMapStackProg_spec (k₀ := IdK.kIn) (k₁ := IdK.kOut) (body := fun _ => prog)
      IdK.kIn IdK.kTmp (by decide) _root_.id sl s0
    have hlen : (s0.stk IdK.kIn).length = l.length := by simp [s0, initStore]
    have hcond : ¬ ((IdK.kIn ≠ IdK.kIn ∧ IdK.kIn ≠ IdK.kOut) ∨ IdK.kTmp = IdK.kIn ∨ IdK.kTmp = IdK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, initStore, Function.update]
  have hws1 : storeWorkSpace IdK.kIn IdK.kOut s1 = l.length := by
    have hfilt : (Finset.univ.filter (fun k : IdK => k ≠ IdK.kIn ∧ k ≠ IdK.kOut)) = {IdK.kTmp} := by
      ext k; cases k <;> simp
    unfold storeWorkSpace
    rw [hfilt, Finset.sum_singleton]
    simp [s1]
  have r2 : RunsWithin IdK.kIn IdK.kOut (fun _ => prog)
      (transferMapStackProg IdK.kTmp IdK.kOut _root_.id sl) s1 (2 * l.length + 2) 0 l.length
      (haltStore IdK.kOut none (l.map (Equiv.refl γ))) := by
    have hr := transferMapStackProg_spec (k₀ := IdK.kIn) (k₁ := IdK.kOut) (body := fun _ => prog)
      IdK.kTmp IdK.kOut (by decide) _root_.id sl s1
    have hlen : (s1.stk IdK.kTmp).length = l.length := by simp [s1]
    simp only [or_true, ↓reduceIte, add_zero, hws1, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, Function.update]
  exact (r1.seq r2).mono (by omega) (by simp) (by simp)

/-! ### Combinator 2: Tight-Space Sequential Composition (`TM2Spec.comp`) -/

private inductive CompK | kIn | kTmp1 | kTmp2 | kTmp3 | kOut deriving DecidableEq
private instance : Fintype CompK where
  elems := {.kIn, .kTmp1, .kTmp2, .kTmp3, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def compΓ (αΓ βΓ γΓ : Type) : CompK → Type
  | .kIn => αΓ
  | .kTmp1 => αΓ
  | .kTmp2 => βΓ
  | .kTmp3 => γΓ
  | .kOut => γΓ

/-- Host register for `TM2Spec.comp`: a single option buffer over `αΓ ⊕ βΓ ⊕ γΓ`. -/
private abbrev Compσ (αΓ βΓ γΓ : Type) := Option (αΓ ⊕ βΓ ⊕ γΓ)

private def compSl1 {αΓ βΓ γΓ : Type} : Slot (Compσ αΓ βΓ γΓ) αΓ where
  get | some (.inl x) => some x | _ => none
  set _ | some x => some (.inl x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def compSl2 {αΓ βΓ γΓ : Type} : Slot (Compσ αΓ βΓ γΓ) βΓ where
  get | some (.inr (.inl x)) => some x | _ => none
  set _ | some x => some (.inr (.inl x)) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def compSl3 {αΓ βΓ γΓ : Type} : Slot (Compσ αΓ βΓ γΓ) γΓ where
  get | some (.inr (.inr x)) => some x | _ => none
  set _ | some x => some (.inr (.inr x)) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

/-- Lift a host `Slot σ α` to `Famσ σ subs` transported along `e : β ≃ α`. -/
def Slot.liftFamEquiv {I : Type} {subs : I → FinTM2} {σ α β : Type}
    (sl : Slot σ α) (e : β ≃ α) : Slot (Famσ σ subs) β where
  get v := (sl.get v.1).map e.symm
  set v o := (sl.set v.1 (o.map e), v.2)
  get_set v o := by simp [sl.get_set, Option.map_map, Function.comp_def]
  set_set v _ _ := by simp [sl.set_set]

/-- **Sequential Composition (`TM2Spec.comp`) with Exact Space Reuse (`max`, NOT sum!):**
Runs `M₁` on `a`, transfers `M₁`'s output cleanly to `M₂` (clearing `M₁`), runs `M₂` on `f a`,
and transfers `M₂`'s output to `kOut` (clearing `M₂`).
- Time: `2 * M₁.timeOf a + 2 * M₂.timeOf (f a) + 4 * |ea a| + 4 * |eb (f a)| + 4 * |ec (g (f a))| + 18`
- Total Space: `max (M₁.spaceOf a) (max (M₂.spaceOf (f a)) (max |ea a| (max |eb (f a)| |ec (g (f a))|))) + |ea a| + |ec (g (f a))| + 1`! -/
noncomputable def TM2Spec.comp
    {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ]
    [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) :
    TM2Spec ea ec (fun a => g (f a)) := by
  let subs : Bool → FinTM2 := fun b => if b then M₂.tm else M₁.tm
  letI : Inhabited (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kTmp1)) := ⟨(default : αΓ)⟩
  letI : Inhabited (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kTmp2)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kTmp3)) := ⟨(default : γΓ)⟩
  letI : Inhabited (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kOut)) := ⟨(default : γΓ)⟩
  letI : Inhabited (FamΓ (compΓ αΓ βΓ γΓ) subs (.inr ⟨false, M₁.tm.k₀⟩)) :=
    ⟨M₁.inputAlphabet.symm default⟩
  letI : Inhabited (FamΓ (compΓ αΓ βΓ γΓ) subs (.inr ⟨true, M₂.tm.k₀⟩)) :=
    ⟨M₂.inputAlphabet.symm default⟩
  let slIn : Slot (Famσ (Compσ αΓ βΓ γΓ) subs) (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kIn)) :=
    compSl1.liftFamEquiv (Equiv.refl αΓ)
  let slT1 : Slot (Famσ (Compσ αΓ βΓ γΓ) subs) (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kTmp1)) :=
    compSl1.liftFamEquiv (Equiv.refl αΓ)
  let slM1Out : Slot (Famσ (Compσ αΓ βΓ γΓ) subs) (FamΓ (compΓ αΓ βΓ γΓ) subs (.inr ⟨false, M₁.tm.k₁⟩)) :=
    compSl2.liftFamEquiv M₁.outputAlphabet
  let slT2 : Slot (Famσ (Compσ αΓ βΓ γΓ) subs) (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kTmp2)) :=
    compSl2.liftFamEquiv (Equiv.refl βΓ)
  let slM2Out : Slot (Famσ (Compσ αΓ βΓ γΓ) subs) (FamΓ (compΓ αΓ βΓ γΓ) subs (.inr ⟨true, M₂.tm.k₁⟩)) :=
    compSl3.liftFamEquiv M₂.outputAlphabet
  let slT3 : Slot (Famσ (Compσ αΓ βΓ γΓ) subs) (FamΓ (compΓ αΓ βΓ γΓ) subs (.inl .kTmp3)) :=
    compSl3.liftFamEquiv (Equiv.refl γΓ)
  let prog : Prog Unit (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    .seq (transferMapStackProg (.inl CompK.kIn) (.inl CompK.kTmp1) _root_.id slIn)
    (.seq (transferMapStackProg (.inl CompK.kTmp1) (.inr ⟨false, M₁.tm.k₀⟩) M₁.inputAlphabet.invFun slT1)
    (.seq (runFamilyProg subs false)
    (.seq (transferMapStackProg (.inr ⟨false, M₁.tm.k₁⟩) (.inl CompK.kTmp2) M₁.outputAlphabet slM1Out)
    (.seq (transferMapStackProg (.inl CompK.kTmp2) (.inr ⟨true, M₂.tm.k₀⟩) M₂.inputAlphabet.invFun slT2)
    (.seq (runFamilyProg subs true)
    (.seq (transferMapStackProg (.inr ⟨true, M₂.tm.k₁⟩) (.inl CompK.kTmp3) M₂.outputAlphabet slM2Out)
    (transferMapStackProg (.inl CompK.kTmp3) (.inl CompK.kOut) _root_.id slT3)))))))
  refine TM2Spec.of_stackProg
    (K := FamK CompK subs) (Γ := FamΓ (compΓ αΓ βΓ γΓ) subs)
    (σ := Famσ (Compσ αΓ βΓ γΓ) subs) (P := Unit)
    ea ec (fun a => g (f a)) (.inl .kIn) (.inl .kOut) (none, none)
    (Equiv.refl αΓ) (Equiv.refl γΓ) (fun _ => prog) ()
    (fun _ =>
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPush subs false CompK.kIn,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPush subs true CompK.kIn,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
       transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPop subs false CompK.kOut,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPop subs true CompK.kOut,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
       transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩⟩)
    (fun a => 2 * M₁.timeOf a + 2 * M₂.timeOf (f a) +
      4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 16)
    0
    (fun a => max (M₁.spaceOf a)
      (max (M₂.spaceOf (f a)) (max (ea a).length (max (eb (f a)).length (ec (g (f a))).length))))
    (fun a => ?_)
  let _ := M₁.tm.kDecidableEq
  let _ := M₁.tm.kFin
  let _ := M₂.tm.kDecidableEq
  let _ := M₂.tm.kFin
  set la : List αΓ := ea a
  set lb : List βΓ := eb (f a)
  set lc : List γΓ := ec (g (f a))
  set enc1In := la.map M₁.inputAlphabet.invFun
  set enc1Out := lb.map M₁.outputAlphabet.invFun
  set enc2In := lb.map M₂.inputAlphabet.invFun
  set enc2Out := lc.map M₂.outputAlphabet.invFun
  rcases M₁.runs a with ⟨hM1, hsp1⟩
  rcases M₂.runs (f a) with ⟨hM2, hsp2⟩
  set S : ℕ := max (M₁.spaceOf a) (max (M₂.spaceOf (f a)) (max la.length (max lb.length lc.length)))
  let h0 : ∀ k : CompK, List (compΓ αΓ βΓ γΓ k) := fun k => match k with | .kIn => la | _ => []
  let hNil : ∀ k : CompK, List (compΓ αΓ βΓ γΓ k) := fun _ => []
  let h1t : ∀ k : CompK, List (compΓ αΓ βΓ γΓ k) := fun k => match k with | .kTmp1 => la.reverse | _ => []
  let h2t : ∀ k : CompK, List (compΓ αΓ βΓ γΓ k) := fun k => match k with | .kTmp2 => lb.reverse | _ => []
  let h3t : ∀ k : CompK, List (compΓ αΓ βΓ γΓ k) := fun k => match k with | .kTmp3 => lc.reverse | _ => []
  let hOut : ∀ k : CompK, List (compΓ αΓ βΓ γΓ k) := fun k => match k with | .kOut => lc | _ => []
  have hfilt : (Finset.univ.filter (fun k : CompK => k ≠ CompK.kIn ∧ k ≠ CompK.kOut)) =
      {.kTmp1, .kTmp2, .kTmp3} := by ext k; cases k <;> simp
  have hws_hNil : storeWorkSpace CompK.kIn CompK.kOut (⟨none, hNil⟩ : Store (compΓ αΓ βΓ γΓ) (Compσ αΓ βΓ γΓ)) = 0 := by
    unfold storeWorkSpace; refine Finset.sum_eq_zero ?_; intro k _; cases k <;> rfl
  have hws_h0 : storeWorkSpace CompK.kIn CompK.kOut (⟨none, h0⟩ : Store (compΓ αΓ βΓ γΓ) (Compσ αΓ βΓ γΓ)) = 0 := by
    unfold storeWorkSpace; refine Finset.sum_eq_zero ?_; intro k hk; cases k <;> simp [h0] at hk ⊢
  have hws_h1t : storeWorkSpace CompK.kIn CompK.kOut (⟨none, h1t⟩ : Store (compΓ αΓ βΓ γΓ) (Compσ αΓ βΓ γΓ)) = la.length := by
    unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [h1t, List.length_reverse]
  have hws_h2t : storeWorkSpace CompK.kIn CompK.kOut (⟨none, h2t⟩ : Store (compΓ αΓ βΓ γΓ) (Compσ αΓ βΓ γΓ)) = lb.length := by
    unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [h2t, List.length_reverse]
  have hws_h3t : storeWorkSpace CompK.kIn CompK.kOut (⟨none, h3t⟩ : Store (compΓ αΓ βΓ γΓ) (Compσ αΓ βΓ γΓ)) = lc.length := by
    unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [h3t, List.length_reverse]
  let s0 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs h0 (emptyFamStk subs)⟩
  let s1 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs h1t (emptyFamStk subs)⟩
  let s2 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs hNil (Function.update (emptyFamStk subs) false (initList M₁.tm enc1In).stk)⟩
  let s3 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs hNil (Function.update (emptyFamStk subs) false (haltList M₁.tm enc1Out).stk)⟩
  let s4 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs h2t (emptyFamStk subs)⟩
  let s5 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs hNil (Function.update (emptyFamStk subs) true (initList M₂.tm enc2In).stk)⟩
  let s6 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs hNil (Function.update (emptyFamStk subs) true (haltList M₂.tm enc2Out).stk)⟩
  let s7 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs h3t (emptyFamStk subs)⟩
  let s8 : Store (FamΓ (compΓ αΓ βΓ γΓ) subs) (Famσ (Compσ αΓ βΓ γΓ) subs) :=
    ⟨(none, none), combineFamStk subs hOut (emptyFamStk subs)⟩
  have hs0_eq : initStore (K := FamK CompK subs) (Γ := FamΓ (compΓ αΓ βΓ γΓ) subs)
      (.inl CompK.kIn) ((none, none) : Famσ (Compσ αΓ βΓ γΓ) subs)
      (la.map (Equiv.refl αΓ : αΓ ≃ FamΓ (compΓ αΓ βΓ γΓ) subs (.inl CompK.kIn))) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [h0, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have hs8_eq : s8 = haltStore (K := FamK CompK subs) (Γ := FamΓ (compΓ αΓ βΓ γΓ) subs)
      (.inl CompK.kOut) ((none, none) : Famσ (Compσ αΓ βΓ γΓ) subs)
      (lc.map (Equiv.refl γΓ : γΓ ≃ FamΓ (compΓ αΓ βΓ γΓ) subs (.inl CompK.kOut))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [hOut, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  -- Stage 1: kIn -> kTmp1
  have r1 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl CompK.kIn) (.inl CompK.kTmp1) _root_.id slIn)
      s0 (2 * la.length + 2) 0 S s1 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CompK.kIn) (k₁ := .inl CompK.kOut) (body := fun _ => prog)
      (.inl CompK.kIn) (.inl CompK.kTmp1) (by simp) _root_.id slIn s0
    have hws : storeWorkSpace (.inl CompK.kIn) (.inl CompK.kOut) s0 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hws_h0]
    have hlen : (s0.stk (.inl CompK.kIn)).length = la.length := rfl
    have hcond : ¬ (((Sum.inl CompK.kIn : FamK CompK subs) ≠ .inl CompK.kIn ∧
        (Sum.inl CompK.kIn : FamK CompK subs) ≠ .inl CompK.kOut) ∨
        (Sum.inl CompK.kTmp1 : FamK CompK subs) = .inl CompK.kIn ∨
        (Sum.inl CompK.kTmp1 : FamK CompK subs) = .inl CompK.kOut) := by simp
    simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> (simp [s0, h0, h1t, combineFamStk, Function.update]; try exact List.append_nil _)
    · simp [s0, combineFamStk, Function.update]
  -- Stage 2: kTmp1 -> M₁.k₀
  have r2 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl CompK.kTmp1) (.inr ⟨false, M₁.tm.k₀⟩) M₁.inputAlphabet.invFun slT1)
      s1 (2 * la.length + 2) 0 S s2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CompK.kIn) (k₁ := .inl CompK.kOut) (body := fun _ => prog)
      (.inl CompK.kTmp1) (.inr ⟨false, M₁.tm.k₀⟩) Sum.inl_ne_inr M₁.inputAlphabet.invFun slT1 s1
    have hws : storeWorkSpace (.inl CompK.kIn) (.inl CompK.kOut) s1 = la.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hws_h1t, add_zero]
    have hlen : (s1.stk (.inl CompK.kTmp1)).length = la.length := by
      change (h1t CompK.kTmp1).length = _; simp [h1t, List.length_reverse]
    have hcond : ((Sum.inl CompK.kTmp1 : FamK CompK subs) ≠ .inl CompK.kIn ∧
        (Sum.inl CompK.kTmp1 : FamK CompK subs) ≠ .inl CompK.kOut) ∨
        (Sum.inr ⟨false, M₁.tm.k₀⟩ : FamK CompK subs) = .inl CompK.kIn ∨
        (Sum.inr ⟨false, M₁.tm.k₀⟩ : FamK CompK subs) = .inl CompK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hws, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s1, h1t, hNil, combineFamStk, Function.update]
    · cases b with
      | true => simp [s1, combineFamStk, emptyFamStk, Function.update]
      | false =>
        by_cases hk : k = M₁.tm.k₀
        · subst k
          simp [s1, h1t, combineFamStk, emptyFamStk, initList, enc1In, Function.update,
            List.map_reverse]
        · have hne : (Sum.inr ⟨false, k⟩ : FamK CompK subs) ≠ .inr ⟨false, M₁.tm.k₀⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  -- Stage 3: run M₁
  have r3 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (runFamilyProg subs false) s2 (2 * M₁.timeOf a + 2) 0 S s3 := by
    have hr := runFamilyProg_spec (K := CompK) (Γ := compΓ αΓ βΓ γΓ) (σ := Compσ αΓ βΓ γΓ)
      subs false CompK.kIn CompK.kOut (fun _ => prog) none hNil hM1 hsp1
    rw [hws_hNil, zero_add] at hr
    exact hr.mono le_rfl le_rfl (by omega)
  -- Stage 4: M₁.k₁ -> kTmp2
  have r4 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (transferMapStackProg (.inr ⟨false, M₁.tm.k₁⟩) (.inl CompK.kTmp2) M₁.outputAlphabet slM1Out)
      s3 (2 * lb.length + 2) 0 S s4 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CompK.kIn) (k₁ := .inl CompK.kOut) (body := fun _ => prog)
      (.inr ⟨false, M₁.tm.k₁⟩) (.inl CompK.kTmp2) Sum.inr_ne_inl M₁.outputAlphabet slM1Out s3
    have hws : storeWorkSpace (.inl CompK.kIn) (.inl CompK.kOut) s3 ≤ M₁.spaceOf a := by
      rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hNil, zero_add]
      exact hsp1 hM1.steps le_rfl (haltList M₁.tm enc1Out) hM1.evals_in_steps
    have hlen : (s3.stk (.inr ⟨false, M₁.tm.k₁⟩)).length = lb.length := by
      change ((Function.update (emptyFamStk subs) false (haltList M₁.tm enc1Out).stk) false M₁.tm.k₁).length = _
      simp [haltList, enc1Out]
    have hcond : ((Sum.inr ⟨false, M₁.tm.k₁⟩ : FamK CompK subs) ≠ .inl CompK.kIn ∧
        (Sum.inr ⟨false, M₁.tm.k₁⟩ : FamK CompK subs) ≠ .inl CompK.kOut) ∨
        (Sum.inl CompK.kTmp2 : FamK CompK subs) = .inl CompK.kIn ∨
        (Sum.inl CompK.kTmp2 : FamK CompK subs) = .inl CompK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> (simp [s3, hNil, h2t, combineFamStk, haltList, enc1Out, Function.update,
        Equiv.invFun_as_coe]; try exact List.append_nil _)
    · cases b with
      | true => simp [s3, combineFamStk, emptyFamStk, Function.update]
      | false =>
        by_cases hk : k = M₁.tm.k₁
        · subst k; simp [combineFamStk, emptyFamStk, Function.update]
        · have hne : (Sum.inr ⟨false, k⟩ : FamK CompK subs) ≠ .inr ⟨false, M₁.tm.k₁⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
  -- Stage 5: kTmp2 -> M₂.k₀
  have r5 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl CompK.kTmp2) (.inr ⟨true, M₂.tm.k₀⟩) M₂.inputAlphabet.invFun slT2)
      s4 (2 * lb.length + 2) 0 S s5 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CompK.kIn) (k₁ := .inl CompK.kOut) (body := fun _ => prog)
      (.inl CompK.kTmp2) (.inr ⟨true, M₂.tm.k₀⟩) Sum.inl_ne_inr M₂.inputAlphabet.invFun slT2 s4
    have hws : storeWorkSpace (.inl CompK.kIn) (.inl CompK.kOut) s4 = lb.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hws_h2t, add_zero]
    have hlen : (s4.stk (.inl CompK.kTmp2)).length = lb.length := by
      change (h2t CompK.kTmp2).length = _; simp [h2t, List.length_reverse]
    have hcond : ((Sum.inl CompK.kTmp2 : FamK CompK subs) ≠ .inl CompK.kIn ∧
        (Sum.inl CompK.kTmp2 : FamK CompK subs) ≠ .inl CompK.kOut) ∨
        (Sum.inr ⟨true, M₂.tm.k₀⟩ : FamK CompK subs) = .inl CompK.kIn ∨
        (Sum.inr ⟨true, M₂.tm.k₀⟩ : FamK CompK subs) = .inl CompK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hws, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> simp [s4, h2t, hNil, combineFamStk, Function.update]
    · cases b with
      | false => simp [s4, combineFamStk, emptyFamStk, Function.update]
      | true =>
        by_cases hk : k = M₂.tm.k₀
        · subst k
          simp [s4, h2t, combineFamStk, emptyFamStk, initList, enc2In, Function.update,
            List.map_reverse]
        · have hne : (Sum.inr ⟨true, k⟩ : FamK CompK subs) ≠ .inr ⟨true, M₂.tm.k₀⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s4, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  -- Stage 6: run M₂
  have r6 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (runFamilyProg subs true) s5 (2 * M₂.timeOf (f a) + 2) 0 S s6 := by
    have hr := runFamilyProg_spec (K := CompK) (Γ := compΓ αΓ βΓ γΓ) (σ := Compσ αΓ βΓ γΓ)
      subs true CompK.kIn CompK.kOut (fun _ => prog) none hNil hM2 hsp2
    rw [hws_hNil, zero_add] at hr
    exact hr.mono le_rfl le_rfl (by omega)
  -- Stage 7: M₂.k₁ -> kTmp3
  have r7 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (transferMapStackProg (.inr ⟨true, M₂.tm.k₁⟩) (.inl CompK.kTmp3) M₂.outputAlphabet slM2Out)
      s6 (2 * lc.length + 2) 0 S s7 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CompK.kIn) (k₁ := .inl CompK.kOut) (body := fun _ => prog)
      (.inr ⟨true, M₂.tm.k₁⟩) (.inl CompK.kTmp3) Sum.inr_ne_inl M₂.outputAlphabet slM2Out s6
    have hws : storeWorkSpace (.inl CompK.kIn) (.inl CompK.kOut) s6 ≤ M₂.spaceOf (f a) := by
      rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hNil, zero_add]
      exact hsp2 hM2.steps le_rfl (haltList M₂.tm enc2Out) hM2.evals_in_steps
    have hlen : (s6.stk (.inr ⟨true, M₂.tm.k₁⟩)).length = lc.length := by
      change ((Function.update (emptyFamStk subs) true (haltList M₂.tm enc2Out).stk) true M₂.tm.k₁).length = _
      simp [haltList, enc2Out]
    have hcond : ((Sum.inr ⟨true, M₂.tm.k₁⟩ : FamK CompK subs) ≠ .inl CompK.kIn ∧
        (Sum.inr ⟨true, M₂.tm.k₁⟩ : FamK CompK subs) ≠ .inl CompK.kOut) ∨
        (Sum.inl CompK.kTmp3 : FamK CompK subs) = .inl CompK.kIn ∨
        (Sum.inl CompK.kTmp3 : FamK CompK subs) = .inl CompK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> (simp [s6, hNil, h3t, combineFamStk, haltList, enc2Out, Function.update,
        Equiv.invFun_as_coe]; try exact List.append_nil _)
    · cases b with
      | false => simp [s6, combineFamStk, emptyFamStk, Function.update]
      | true =>
        by_cases hk : k = M₂.tm.k₁
        · subst k; simp [combineFamStk, emptyFamStk, Function.update]
        · have hne : (Sum.inr ⟨true, k⟩ : FamK CompK subs) ≠ .inr ⟨true, M₂.tm.k₁⟩ := by
            intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          simp [s6, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
  -- Stage 8: kTmp3 -> kOut
  have r8 : RunsWithin (.inl CompK.kIn) (.inl CompK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl CompK.kTmp3) (.inl CompK.kOut) _root_.id slT3)
      s7 (2 * lc.length + 2) 0 S s8 := by
    have hr := transferMapStackProg_spec (k₀ := .inl CompK.kIn) (k₁ := .inl CompK.kOut) (body := fun _ => prog)
      (.inl CompK.kTmp3) (.inl CompK.kOut) (by simp) _root_.id slT3 s7
    have hws : storeWorkSpace (.inl CompK.kIn) (.inl CompK.kOut) s7 = lc.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hws_h3t, add_zero]
    have hlen : (s7.stk (.inl CompK.kTmp3)).length = lc.length := by
      change (h3t CompK.kTmp3).length = _; simp [h3t, List.length_reverse]
    simp only [or_true, ↓reduceIte, add_zero, hws, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨b, k⟩
    · cases k <;> (simp [s7, h3t, hOut, combineFamStk, Function.update]; try exact List.append_nil _)
    · simp [s7, combineFamStk, Function.update]
  rw [hs0_eq, ← hs8_eq]
  have r78 := r7.seq r8
  have r68 := r6.seq r78
  have r58 := r5.seq r68
  have r48 := r4.seq r58
  have r38 := r3.seq r48
  have r28 := r2.seq r38
  have r18 := r1.seq r28
  exact r18.mono (by omega) (by simp) (by simp)

end PrimeDirichletTM2.TM2
