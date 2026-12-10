import PrimeDirichletTM2.ArithSubroutines.BarrettAndModExp
import PrimeDirichletTM2.ArithSubroutines.Alg2Horizon
import PrimeDirichletTM2.ArithSubroutines.LinearScanSieve
import PrimeDirichletTM2.NumberTheory.GRHArithmetic

/-!
# Paper Algorithm 2 (`MillerBachMachine`): Deterministic Miller–Bach Primality Test on `FinTM2`

Parameterised by an arbitrary multiplier `mulSpec : TM2Spec nat2Enc natEnc (fun p => p.1 * p.2)`,
compiles Paper Algorithm 2 (`tmMillerBach mulSpec : TM2Spec natEnc boolBitEnc millerBachAcceptsFn`)
with:

1. Precomputation of `(ν, u) := (twoAdicExponent n, oddPartPred n)` (`tmTwoAdicSplit`) and
   Barrett reciprocal `μ := barrettRecip n` (`tmBarrettRecip`) once per candidate `n`.
2. Early base-`2` strong probable prime check (`tmStrongProbablePrime mulSpec` at `a = 2`).
3. Horizon `H := alg2H n = min (n - 1) (2 * (bitLen n)^2)` (`tmHorizonH`), segment length
   `S := alg2S n = max 2 (Nat.sqrt H)` (`tmHorizonS`), and base sieve `tmBaseSieveLinear`.
4. Outer loop over segments `[L', R']` (`R' = min H (L' + S - 1)`), running `tmSegmentSieveLinear`
   and an inner unmarked-index loop (`tmNextUnmarkedAux`) checking `q ∣ n` (`tmNatMod`) and,
   for `q > 2`, `tmStrongProbablePrime mulSpec`.
5. Exact correctness via `NumberTheory.millerBachAccepts_iff_prime` and single-candidate bounds:
   - Time: `O((B^3 / log B) * (mulSpecTimeMax mulSpec (B + 2) + B))` where `B = Model.bitLen n`;
   - Space: `O(mulSpecSpaceMax mulSpec (B + 2) + B)`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.GRHSearch

/-! ## Section 1: Compact Combinator Helpers, `nat8Enc`, and Split-Cost Loop Induction -/

/-- 8-tuple state `((a, b), (c, d)), ((e, f), (g, h))` shared by Algorithm 2's inner and outer loops. -/
abbrev Nat8 := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev nat8Enc : Nat8 → List Bool := pairBitEnc nat4Enc nat4Enc

lemma mb_nat2_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

lemma mb_nat4_len (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length = 4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
      2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

lemma mb_nat5_len (p : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) :
    (nat5Enc p).length = 4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
      2 * (natEnc p.2.1).length + 2 * (natEnc p.2.2.1).length + (natEnc p.2.2.2).length + 10 := by
  simp only [nat5Enc, nat3Enc, nat2Enc, pairBitEnc_length]; omega

lemma mb_nat8_len (p : Nat8) :
    (nat8Enc p).length = 2 * (nat4Enc p.1).length + 2 + (nat4Enc p.2).length :=
  pairBitEnc_length nat4Enc nat4Enc p

lemma mb_comp_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ s₁ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf (f a) ≤ t₂ ∧ M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 :=
  ⟨by have := tm2Spec_comp_timeOf M₁ M₂ a; omega, by have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega⟩

lemma mb_pair_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ s₁ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf a ≤ t₂ ∧ M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ∧
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 :=
  ⟨by have := tm2Spec_pair_timeOf M₁ M₂ a; omega, by have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega⟩

lemma mb_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {tT sT tB sB : ℕ} (hT : Mt.timeOf a ≤ tT ∧ Mt.spaceOf a ≤ sT)
    (hB : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ tB ∧
          (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ sB) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤
      2 * tT + 2 * tB + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ∧
    (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤
      sT + sB + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 :=
  ⟨by have := tm2Spec_cond_timeOf Mt M₁ M₂ a; omega, by have := tm2Spec_cond_spaceOf_le Mt M₁ M₂ a; omega⟩

/-- Split-cost `LoopTrace` induction: active steps (and early exits where `1 ≤ Φ x`) cost
`≤ activeT`, while normal stopping exits cost `≤ doneT`, giving total time `≤ Φ x * activeT + doneT`. -/
private theorem loopTrace_of_measure_split {α β : Type} {step : α → α ⊕ β} {T S : α → ℕ}
    (I : α → Prop) (Φ : α → ℕ) (final : α → β) (activeT doneT stepS : ℕ)
    (hstep : ∀ x, I x →
      S x ≤ stepS ∧
      match step x with
      | .inr b => b = final x ∧ (T x ≤ doneT ∨ (1 ≤ Φ x ∧ T x ≤ activeT))
      | .inl x' => T x ≤ activeT ∧ I x' ∧ final x' = final x ∧ Φ x' < Φ x) :
    ∀ x, I x → ∃ t s, t ≤ Φ x * activeT + doneT ∧ s ≤ stepS ∧ LoopTrace step T S x (final x) t s := by
  intro x hx
  generalize hn : Φ x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases hstep x hx with ⟨hS, hcase⟩
    cases hsx : step x with
    | inr b =>
      rw [hsx] at hcase
      rcases hcase with ⟨rfl, hT | ⟨hΦ1, hT⟩⟩
      · exact ⟨T x, S x, by omega, hS, LoopTrace.done hsx⟩
      · refine ⟨T x, S x, ?_, hS, LoopTrace.done hsx⟩
        have h1 : 1 * activeT ≤ Φ x * activeT := Nat.mul_le_mul_right activeT hΦ1
        rw [← hn]; omega
    | inl x' =>
      rw [hsx] at hcase
      rcases hcase with ⟨hT, hx', hfin, hlt⟩
      rcases ih (Φ x') (hn ▸ hlt) x' hx' rfl with ⟨t', s', ht', hs', htr'⟩
      rw [hfin] at htr'
      refine ⟨T x + t', max (S x) s', ?_, max_le hS hs', LoopTrace.more hsx htr'⟩
      have hmul : (Φ x' + 1) * activeT ≤ Φ x * activeT := Nat.mul_le_mul_right activeT hlt
      have hadd : (Φ x' + 1) * activeT = activeT + Φ x' * activeT := by ring
      rw [← hn]; omega

noncomputable def mbIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

lemma mbIsZero_cost (n : ℕ) :
    mbIsZero.timeOf n ≤ 200 * ((natEnc n).length + 1) ∧
    mbIsZero.spaceOf n ≤ 40 * ((natEnc n).length + 1) := by
  have hp := mb_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hc := mb_comp_ts _ tmNatEq n hp ⟨tmNatEq_timeOf_le _, tmNatEq_spaceOf_le _⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    mb_nat2_len, natEnc_length_zero, boolBitEnc, List.length_singleton] at hp hc
  dsimp only [mbIsZero]
  exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩

noncomputable def mbMin : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => min p.1 p.2) :=
  (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)).weaken
    (fun p => by
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · simp [h, Nat.min_eq_right (by omega : p.2 ≤ p.1)])
    (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf
    (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma mbMin_cost (p : ℕ × ℕ) :
    let W := (natEnc p.1).length + (natEnc p.2).length + 1
    mbMin.timeOf p ≤ 300 * W ∧ mbMin.spaceOf p ≤ 120 * W := by
  intro W
  have hc := mb_cond_ts tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
    ⟨tmNatLe_timeOf_le p, tmNatLe_spaceOf_le p⟩ (tB := 30 * W) (sB := 20 * W)
    ⟨by simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf]; split_ifs <;> (dsimp only [W]; omega),
     by simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf]; split_ifs <;> (dsimp only [W]; omega)⟩
  simp only [mb_nat2_len] at hc
  exact ⟨le_trans hc.1 (by split_ifs <;> (dsimp only [W]; omega)),
         le_trans hc.2 (by split_ifs <;> (dsimp only [W]; omega))⟩

noncomputable def mbP4_1 : TM2Spec nat4Enc natEnc (fun x => x.1.1) := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
noncomputable def mbP4_2 : TM2Spec nat4Enc natEnc (fun x => x.1.2) := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
noncomputable def mbP4_3 : TM2Spec nat4Enc natEnc (fun x => x.2.1) := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
noncomputable def mbP4_4 : TM2Spec nat4Enc natEnc (fun x => x.2.2) := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

lemma mbP4_cost (x : (ℕ × ℕ) × (ℕ × ℕ)) {B : ℕ}
    (h1 : (natEnc x.1.1).length ≤ B) (h2 : (natEnc x.1.2).length ≤ B)
    (h3 : (natEnc x.2.1).length ≤ B) (h4 : (natEnc x.2.2).length ≤ B) (hB : 1 ≤ B) :
    (mbP4_1.timeOf x ≤ 300 * B ∧ mbP4_1.spaceOf x ≤ 100 * B) ∧
    (mbP4_2.timeOf x ≤ 300 * B ∧ mbP4_2.spaceOf x ≤ 100 * B) ∧
    (mbP4_3.timeOf x ≤ 300 * B ∧ mbP4_3.spaceOf x ≤ 100 * B) ∧
    (mbP4_4.timeOf x ≤ 300 * B ∧ mbP4_4.spaceOf x ≤ 100 * B) := by
  have g1 := mb_comp_ts (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g2 := mb_comp_ts (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g3 := mb_comp_ts (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g4 := mb_comp_ts (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, mb_nat4_len, mb_nat2_len] at g1 g2 g3 g4
  exact ⟨⟨le_trans g1.1 (by omega), le_trans g1.2 (by omega)⟩, ⟨le_trans g2.1 (by omega), le_trans g2.2 (by omega)⟩,
         ⟨le_trans g3.1 (by omega), le_trans g3.2 (by omega)⟩, ⟨le_trans g4.1 (by omega), le_trans g4.2 (by omega)⟩⟩

private noncomputable def mbP5_1 : TM2Spec nat5Enc natEnc (fun p => p.1.1) := TM2Spec.comp (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def mbP5_2 : TM2Spec nat5Enc natEnc (fun p => p.1.2) := TM2Spec.comp (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc)

private lemma mbP5_12_cost (p : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) {B : ℕ}
    (h1 : (natEnc p.1.1).length ≤ B) (h2 : (natEnc p.1.2).length ≤ B)
    (h3 : (natEnc p.2.1).length ≤ B) (h4 : (natEnc p.2.2.1).length ≤ B)
    (h5 : (natEnc p.2.2.2).length ≤ B) (hB : 1 ≤ B) :
    (mbP5_1.timeOf p ≤ 400 * B ∧ mbP5_1.spaceOf p ≤ 140 * B) ∧
    (mbP5_2.timeOf p ≤ 400 * B ∧ mbP5_2.spaceOf p ≤ 140 * B) := by
  have g1 := mb_comp_ts (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g2 := mb_comp_ts (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, mb_nat5_len, mb_nat2_len] at g1 g2
  have h3l : (nat3Enc p.2).length ≤ 9 * B := by simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega
  exact ⟨⟨le_trans g1.1 (by omega), le_trans g1.2 (by omega)⟩, ⟨le_trans g2.1 (by omega), le_trans g2.2 (by omega)⟩⟩

noncomputable def mbP8_1 : TM2Spec nat8Enc natEnc (fun x => x.1.1.1) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) mbP4_1
noncomputable def mbP8_2 : TM2Spec nat8Enc natEnc (fun x => x.1.1.2) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) mbP4_2
noncomputable def mbP8_3 : TM2Spec nat8Enc natEnc (fun x => x.1.2.1) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) mbP4_3
noncomputable def mbP8_4 : TM2Spec nat8Enc natEnc (fun x => x.1.2.2) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) mbP4_4
noncomputable def mbP8_5 : TM2Spec nat8Enc natEnc (fun x => x.2.1.1) := TM2Spec.comp (f := Prod.snd) (TM2Spec.snd nat4Enc nat4Enc) mbP4_1
noncomputable def mbP8_6 : TM2Spec nat8Enc natEnc (fun x => x.2.1.2) := TM2Spec.comp (f := Prod.snd) (TM2Spec.snd nat4Enc nat4Enc) mbP4_2
noncomputable def mbP8_7 : TM2Spec nat8Enc natEnc (fun x => x.2.2.1) := TM2Spec.comp (f := Prod.snd) (TM2Spec.snd nat4Enc nat4Enc) mbP4_3
noncomputable def mbP8_8 : TM2Spec nat8Enc natEnc (fun x => x.2.2.2) := TM2Spec.comp (f := Prod.snd) (TM2Spec.snd nat4Enc nat4Enc) mbP4_4

lemma mbP8_cost (x : Nat8) {B : ℕ}
    (h1 : (natEnc x.1.1.1).length ≤ B) (h2 : (natEnc x.1.1.2).length ≤ B)
    (h3 : (natEnc x.1.2.1).length ≤ B) (h4 : (natEnc x.1.2.2).length ≤ B)
    (h5 : (natEnc x.2.1.1).length ≤ B) (h6 : (natEnc x.2.1.2).length ≤ B)
    (h7 : (natEnc x.2.2.1).length ≤ B) (h8 : (natEnc x.2.2.2).length ≤ B) (hB : 1 ≤ B) :
    (mbP8_1.timeOf x ≤ 1600 * B ∧ mbP8_1.spaceOf x ≤ 400 * B) ∧
    (mbP8_2.timeOf x ≤ 1600 * B ∧ mbP8_2.spaceOf x ≤ 400 * B) ∧
    (mbP8_3.timeOf x ≤ 1600 * B ∧ mbP8_3.spaceOf x ≤ 400 * B) ∧
    (mbP8_4.timeOf x ≤ 1600 * B ∧ mbP8_4.spaceOf x ≤ 400 * B) ∧
    (mbP8_5.timeOf x ≤ 1600 * B ∧ mbP8_5.spaceOf x ≤ 400 * B) ∧
    (mbP8_6.timeOf x ≤ 1600 * B ∧ mbP8_6.spaceOf x ≤ 400 * B) ∧
    (mbP8_7.timeOf x ≤ 1600 * B ∧ mbP8_7.spaceOf x ≤ 400 * B) ∧
    (mbP8_8.timeOf x ≤ 1600 * B ∧ mbP8_8.spaceOf x ≤ 400 * B) := by
  have hl1 : (nat4Enc x.1).length ≤ 17 * B := by rw [mb_nat4_len]; omega
  have hl2 : (nat4Enc x.2).length ≤ 17 * B := by rw [mb_nat4_len]; omega
  rcases mbP4_cost x.1 h1 h2 h3 h4 hB with ⟨a1, a2, a3, a4⟩
  rcases mbP4_cost x.2 h5 h6 h7 h8 hB with ⟨b1, b2, b3, b4⟩
  have f1 := mb_comp_ts (TM2Spec.fst nat4Enc nat4Enc) mbP4_1 x ⟨le_rfl, le_rfl⟩ a1
  have f2 := mb_comp_ts (TM2Spec.fst nat4Enc nat4Enc) mbP4_2 x ⟨le_rfl, le_rfl⟩ a2
  have f3 := mb_comp_ts (TM2Spec.fst nat4Enc nat4Enc) mbP4_3 x ⟨le_rfl, le_rfl⟩ a3
  have f4 := mb_comp_ts (TM2Spec.fst nat4Enc nat4Enc) mbP4_4 x ⟨le_rfl, le_rfl⟩ a4
  have f5 := mb_comp_ts (TM2Spec.snd nat4Enc nat4Enc) mbP4_1 x ⟨le_rfl, le_rfl⟩ b1
  have f6 := mb_comp_ts (TM2Spec.snd nat4Enc nat4Enc) mbP4_2 x ⟨le_rfl, le_rfl⟩ b2
  have f7 := mb_comp_ts (TM2Spec.snd nat4Enc nat4Enc) mbP4_3 x ⟨le_rfl, le_rfl⟩ b3
  have f8 := mb_comp_ts (TM2Spec.snd nat4Enc nat4Enc) mbP4_4 x ⟨le_rfl, le_rfl⟩ b4
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, mb_nat8_len] at f1 f2 f3 f4 f5 f6 f7 f8
  exact ⟨⟨le_trans f1.1 (by omega), le_trans f1.2 (by omega)⟩, ⟨le_trans f2.1 (by omega), le_trans f2.2 (by omega)⟩,
         ⟨le_trans f3.1 (by omega), le_trans f3.2 (by omega)⟩, ⟨le_trans f4.1 (by omega), le_trans f4.2 (by omega)⟩,
         ⟨le_trans f5.1 (by omega), le_trans f5.2 (by omega)⟩, ⟨le_trans f6.1 (by omega), le_trans f6.2 (by omega)⟩,
         ⟨le_trans f7.1 (by omega), le_trans f7.2 (by omega)⟩, ⟨le_trans f8.1 (by omega), le_trans f8.2 (by omega)⟩⟩

lemma mb_precomp_lens {n : ℕ} (hn : 3 < n) :
    let B := Model.bitLen n
    3 ≤ B ∧ (natEnc n).length = B ∧
    (natEnc (barrettRecip n)).length ≤ 2 * B ∧
    (natEnc (twoAdicExponent n)).length ≤ B ∧
    (natEnc (oddPartPred n)).length ≤ B := by
  intro B
  have hLB : (natEnc n).length = B := natEnc_length_eq_log2_add_one (by omega)
  have hB3 : 3 ≤ B := by
    dsimp only [B, Model.bitLen]
    have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hνL : (natEnc (twoAdicExponent n)).length ≤ B := by
    have hdvd : 2 ^ ((n - 1).factorization 2) ∣ (n - 1) := Nat.ordProj_dvd (n - 1) 2
    have hle : 2 ^ ((n - 1).factorization 2) ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt : 2 ^ ((n - 1).factorization 2) < 2 ^ (natEnc n).length := lt_of_le_of_lt (by omega) (lt_two_pow_natEnc_length n)
    have hν : twoAdicExponent n ≤ (natEnc n).length := le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
    exact le_trans (natEnc_length_le_self _) (by omega)
  exact ⟨hB3, hLB, le_trans (barrettRecip_length_le n) (by omega), hνL,
    le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_sub_le _ _) (by omega))⟩

/-! ## Section 2: Pure Algorithm 2 Specification & Exact Correctness -/

/-- Per-prime check of Paper Algorithm 2: rejects if `q ∣ n`, otherwise accepts `q ≤ 2`,
otherwise runs the strong probable prime test `sppFn q n μ ν u`. -/
def mbCheckBase (q n μ ν u : ℕ) : Bool :=
  if decide (n % q = 0) then false
  else if decide (q ≤ 2) then true
  else sppFn q n μ ν u

theorem mbCheckBase_iff {q n : ℕ} (hn : 3 < n) (hqn : q < n) :
    mbCheckBase q n (barrettRecip n) (twoAdicExponent n) (oddPartPred n) = true ↔
      ¬ (q ∣ n) ∧ (2 < q → StrongProbablePrime n q) := by
  unfold mbCheckBase
  by_cases hdvd : n % q = 0
  · simp only [hdvd, decide_true, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro hndvd; exact absurd (Nat.dvd_of_mod_eq_zero hdvd) hndvd
  · have hndvd : ¬ (q ∣ n) := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
    simp only [hdvd, decide_false, Bool.false_eq_true, ↓reduceIte, hndvd, not_false_eq_true, true_and]
    by_cases hq2 : q ≤ 2
    · simp only [hq2, decide_true, ↓reduceIte, true_iff]; intro hlt; omega
    · simp only [hq2, decide_false, Bool.false_eq_true, ↓reduceIte,
        sppFn_eq_decide_strongProbablePrime (by omega : 2 < n) hqn, decide_eq_true_iff]
      exact ⟨fun h _ => h, fun h => h (by omega)⟩

/-- Inner loop step over unmarked indices of one sieved segment `((i, segLen), (L', segMask))`. -/
def segCheckStepFn (x : Nat8) : Nat8 ⊕ Bool :=
  if decide (x.1.1.2 ≤ x.1.1.1) then .inr true
  else if mbCheckBase (x.1.2.1 + x.1.1.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then
    .inl (((nextUnmarkedAux x.1.2.2 (x.1.1.1 + 1) (x.1.1.2 - (x.1.1.1 + 1)), x.1.1.2), x.1.2), x.2)
  else .inr false

/-- Pure inner segment-check recursion. -/
def segCheckAux (i segLen L' segMask n μ ν u : ℕ) : Bool :=
  if h : segLen ≤ i then true
  else if mbCheckBase (L' + i) n μ ν u then
    segCheckAux (nextUnmarkedAux segMask (i + 1) (segLen - (i + 1))) segLen L' segMask n μ ν u
  else false
termination_by segLen - i
decreasing_by
  have := nextUnmarkedAux_ge segMask (i + 1) (segLen - (i + 1)); omega

private lemma segCheckAux_iff (segLen L' segMask n μ ν u : ℕ) :
    ∀ i, i ≤ segLen → (i < segLen → segMask.testBit i = false) →
      (segCheckAux i segLen L' segMask n μ ν u = true ↔
        ∀ j, i ≤ j → j < segLen → segMask.testBit j = false → mbCheckBase (L' + j) n μ ν u = true) := by
  intro i
  generalize hd : segLen - i = d
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    intro hi hbit
    rw [segCheckAux]
    by_cases hle : segLen ≤ i
    · simp only [hle, ↓reduceDIte, true_iff]; intro j hij hj; omega
    · simp only [hle, ↓reduceDIte]
      have hilt : i < segLen := by omega
      have hbi : segMask.testBit i = false := hbit hilt
      set i' := nextUnmarkedAux segMask (i + 1) (segLen - (i + 1))
      have hi'ge : i + 1 ≤ i' := nextUnmarkedAux_ge _ _ _
      have hi'le : i' ≤ segLen := by have := nextUnmarkedAux_le segMask (i + 1) (segLen - (i + 1)); omega
      cases hcb : mbCheckBase (L' + i) n μ ν u with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
        exact ⟨i, le_rfl, hilt, hbi, by simp [hcb]⟩
      | true =>
        simp only [↓reduceIte]
        have hrec := ih (segLen - i') (by omega) i' rfl hi'le
          (fun hlt => nextUnmarkedAux_unmarked_of_lt segMask (i + 1) (segLen - (i + 1)) (by omega))
        rw [hrec]
        constructor
        · intro hall j hij hj hbj
          rcases eq_or_lt_of_le hij with rfl | hgt
          · exact hcb
          · by_cases hj' : i' ≤ j
            · exact hall j hj' hj hbj
            · exfalso
              have hmt := nextUnmarkedAux_marked_lt segMask (i + 1) (segLen - (i + 1)) j (by omega) (by omega)
              rw [hbj] at hmt; cases hmt
        · intro hall j hj' hj hbj
          exact hall j (by omega) hj hbj

/-- Outer loop step over segments `((L', H), (S, baseMask))` with precomputed `((n, μ), (ν, u))`. -/
def outerStepFn (x : Nat8) : Nat8 ⊕ Bool :=
  if decide (x.1.1.2 < x.1.1.1) || decide (x.1.2.1 = 0) then .inr true
  else
    let R' := min x.1.1.2 (x.1.1.1 + x.1.2.1 - 1)
    let segMask := segSieveLinear x.1.1.1 R' x.1.2.1 x.1.2.2
    let segLen := R' - x.1.1.1 + 1
    let i0 := nextUnmarkedAux segMask 0 segLen
    if segCheckAux i0 segLen x.1.1.1 segMask x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then
      .inl (((x.1.1.1 + x.1.2.1, x.1.1.2), x.1.2), x.2)
    else .inr false

/-- Pure outer segment-loop recursion. -/
def outerLoopFn (L' H S baseMask n μ ν u : ℕ) : Bool :=
  if _h : H < L' ∨ S = 0 then true
  else
    let R' := min H (L' + S - 1)
    let segMask := segSieveLinear L' R' S baseMask
    let segLen := R' - L' + 1
    let i0 := nextUnmarkedAux segMask 0 segLen
    if segCheckAux i0 segLen L' segMask n μ ν u then
      outerLoopFn (L' + S) H S baseMask n μ ν u
    else false
termination_by H + 1 - L'
decreasing_by omega

private lemma outerLoopFn_iff {n : ℕ} (hn : 3 < n) :
    ∀ L', 2 ≤ L' →
      (outerLoopFn L' (alg2H n) (alg2S n) (baseSieveMaskLinear (alg2S n))
        n (barrettRecip n) (twoAdicExponent n) (oddPartPred n) = true ↔
       ∀ q, L' ≤ q → q ≤ alg2H n → q.Prime → ¬ (q ∣ n) ∧ (2 < q → StrongProbablePrime n q)) := by
  set H := alg2H n; set S := alg2S n; set bm := baseSieveMaskLinear S
  set μ := barrettRecip n; set ν := twoAdicExponent n; set u := oddPartPred n
  have hS2 : 2 ≤ S := (alg2S_bounds n).1
  have hHle : H ≤ n - 1 := Nat.min_le_left _ _
  intro L'
  generalize hd : H + 1 - L' = d
  induction d using Nat.strong_induction_on generalizing L' with
  | h d ih =>
    intro hL2
    rw [outerLoopFn]
    by_cases hgt : H < L'
    · have hc : H < L' ∨ S = 0 := Or.inl hgt
      simp only [hc, ↓reduceDIte, true_iff]; intro q hq1 hq2; omega
    · have hne : ¬ (H < L' ∨ S = 0) := by omega
      simp only [hne, ↓reduceDIte]
      set R' := min H (L' + S - 1)
      set segMask := segSieveLinear L' R' S bm
      set segLen := R' - L' + 1
      set i0 := nextUnmarkedAux segMask 0 segLen
      have hLR : L' ≤ R' := le_min (by omega) (by omega)
      have hRH : R' ≤ H := Nat.min_le_left _ _
      have hseg := segSieveLinear_correct (H := H) (L' := L') (R' := R') (S := S) rfl hL2 hLR hRH
      have hi0_le : i0 ≤ segLen := by simpa using nextUnmarkedAux_le segMask 0 segLen
      have hsc_iff := segCheckAux_iff segLen L' segMask n μ ν u i0 hi0_le
        (fun hlt => nextUnmarkedAux_unmarked_of_lt segMask 0 segLen (by omega))
      have hseg_equiv : segCheckAux i0 segLen L' segMask n μ ν u = true ↔
          ∀ q, L' ≤ q → q ≤ R' → q.Prime → ¬ (q ∣ n) ∧ (2 < q → StrongProbablePrime n q) := by
        rw [hsc_iff]
        constructor
        · intro hall q hqL hqR hqP
          have hbit : segMask.testBit (q - L') = false :=
            (hseg.2 (q - L') (by omega)).mpr (by rwa [Nat.add_sub_of_le hqL])
          have hge : i0 ≤ q - L' := by
            by_contra hlt
            have hmt := nextUnmarkedAux_marked_lt segMask 0 segLen (q - L') (Nat.zero_le _) (by omega)
            rw [hbit] at hmt; cases hmt
          have hcb := hall (q - L') hge (by omega) hbit
          rw [Nat.add_sub_of_le hqL] at hcb
          exact (mbCheckBase_iff hn (by omega : q < n)).mp hcb
        · intro hall j hj0 hj hbit
          have hqP : (L' + j).Prime := (hseg.2 j (by omega)).mp hbit
          exact (mbCheckBase_iff hn (by omega : L' + j < n)).mpr (hall (L' + j) (by omega) (by omega) hqP)
      cases hsc : segCheckAux i0 segLen L' segMask n μ ν u with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        intro hall
        have htr : segCheckAux i0 segLen L' segMask n μ ν u = true :=
          hseg_equiv.mpr fun q hq1 hq2 hqP => hall q hq1 (le_trans hq2 hRH) hqP
        rw [hsc] at htr; cases htr
      | true =>
        simp only [↓reduceIte]
        have hcur := hseg_equiv.mp hsc
        rw [ih (H + 1 - (L' + S)) (by omega) (L' + S) rfl (by omega)]
        constructor
        · intro hrest q hqL hqH hqP
          by_cases hqR : q ≤ R'
          · exact hcur q hqL hqR hqP
          · exact hrest q (by dsimp only [R'] at hqR; omega) hqH hqP
        · intro hall q hq1 hq2 hqP
          exact hall q (by omega) hq2 hqP

/-- Pure computable Paper Algorithm 2 decision function. -/
def millerBachAcceptsFn (n : ℕ) : Bool :=
  if decide (n ≤ 3) then false
  else
    let μ := barrettRecip n
    let ν := twoAdicExponent n
    let u := oddPartPred n
    if sppFn 2 n μ ν u then
      let H := alg2H n
      let S := alg2S n
      outerLoopFn 2 H S (baseSieveMaskLinear S) n μ ν u
    else false

/-- Exact equivalence with `GRHArithmetic.millerBachAccepts (alg2H n) n` for all `n > 3`. -/
theorem millerBachAcceptsFn_iff {n : ℕ} (hn : 3 < n) :
    millerBachAcceptsFn n = true ↔ millerBachAccepts (alg2H n) n := by
  unfold millerBachAcceptsFn millerBachAccepts
  have hle : ¬ (n ≤ 3) := by omega
  simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte,
    sppFn_eq_decide_strongProbablePrime (by omega : 2 < n) (by omega : 2 < n)]
  by_cases h2 : StrongProbablePrime n 2
  · simp only [h2, decide_true, ↓reduceIte, true_and, outerLoopFn_iff hn 2 le_rfl]
    exact ⟨fun h q hqH hqP => h q hqP.two_le hqH hqP, fun h q _ hqH hqP => h q hqH hqP⟩
  · simp [h2]

/-- Under `DirichletGRHConsequences`, `millerBachAcceptsFn n = true ↔ n.Prime` for all odd `n > 3`
not divisible by `3`. -/
theorem millerBachAcceptsFn_iff_prime (oracle : DirichletGRHConsequences) {n : ℕ}
    (hn : 3 < n) (hodd : Odd n) (h3 : ¬ (3 ∣ n)) :
    millerBachAcceptsFn n = true ↔ n.Prime := by
  rw [millerBachAcceptsFn_iff hn]
  have ⟨hlo, hhi⟩ := alg2H_validHorizon n hn hodd h3
  exact millerBachAccepts_iff_prime oracle (by omega : 2 < n) hodd hlo hhi

/-! ## Section 3: Per-Base Check Machine (`tmCheckBase`) and Inner Loop (`tmSegCheckLoop`) -/

private noncomputable def tmCheckBase
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat5Enc boolBitEnc (fun x => mbCheckBase x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let mDivZero := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mbP5_2 mbP5_1) tmNatMod) mbIsZero
  let mQLe2 := TM2Spec.comp (TM2Spec.pair mbP5_1 (TM2Spec.const nat5Enc natEnc 2)) tmNatLe
  let mInner := TM2Spec.cond mQLe2 (TM2Spec.const nat5Enc boolBitEnc true) (tmStrongProbablePrime mulSpec)
  let mRaw := TM2Spec.cond mDivZero (TM2Spec.const nat5Enc boolBitEnc false) mInner
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCheckBase_valid_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {q n : ℕ} (hn : 3 < n) (hqn : q < n) :
    let B := Model.bitLen n
    let x := ((q, n), (barrettRecip n, (twoAdicExponent n, oddPartPred n)))
    (tmCheckBase mulSpec).timeOf x ≤
      5 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 4 * 10 ^ 13 * B ^ 2 ∧
    (tmCheckBase mulSpec).spaceOf x ≤
      30 * mulSpecSpaceMax mulSpec (B + 2) + 4 * 10 ^ 6 * B := by
  intro B x
  rcases mb_precomp_lens hn with ⟨hB3, hLB, hμL, hνL, huL⟩
  have hBsq : B ≤ B ^ 2 := by nlinarith only [hB3]
  have hqL : (natEnc q).length ≤ B := le_trans (natEnc_length_mono (le_of_lt hqn)) (by omega)
  have hxL : (nat5Enc x).length ≤ 25 * B := by rw [mb_nat5_len]; dsimp only [x]; omega
  rcases mbP5_12_cost x (B := 2 * B) (by dsimp only [x]; omega) (by dsimp only [x]; omega)
    (by dsimp only [x]; omega) (by dsimp only [x]; omega) (by dsimp only [x]; omega) (by omega) with ⟨hp1, hp2⟩
  have hmodL : (natEnc (n % q)).length ≤ B := le_trans (natEnc_length_mod_le n q) (by omega)
  have hDivZero : (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mbP5_2 mbP5_1) tmNatMod) mbIsZero).timeOf x ≤ 12 * 10 ^ 9 * B ^ 2 ∧
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mbP5_2 mbP5_1) tmNatMod) mbIsZero).spaceOf x ≤ 10 ^ 5 * B := by
    have hpair := mb_pair_ts mbP5_2 mbP5_1 x hp2 hp1
    have hmsq : ((natEnc n).length + (natEnc q).length + 1) ^ 2 ≤ 9 * B ^ 2 :=
      calc ((natEnc n).length + (natEnc q).length + 1) ^ 2 ≤ (3 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * B ^ 2 := by ring
    have hmod_ts : tmNatMod.timeOf (n, q) ≤ 28 * 10 ^ 8 * B ^ 2 ∧ tmNatMod.spaceOf (n, q) ≤ 70000 * B := by
      have ht := tmNatMod_timeOf_le (n, q); have hs := tmNatMod_spaceOf_le (n, q); dsimp only at ht hs
      have h1 : 300000000 * ((natEnc n).length + (natEnc q).length + 1) ^ 2 ≤ 27 * 10 ^ 8 * B ^ 2 := by linarith
      exact ⟨by linarith, by omega⟩
    have hmod := mb_comp_ts (TM2Spec.pair mbP5_2 mbP5_1) tmNatMod x hpair hmod_ts
    have hiz := mb_comp_ts _ mbIsZero x hmod (mbIsZero_cost (n % q))
    simp only [mb_nat2_len, boolBitEnc, List.length_singleton] at hpair hmod hiz
    exact ⟨le_trans hiz.1 (by dsimp only [x] at *; omega), le_trans hiz.2 (by dsimp only [x] at *; omega)⟩
  have hQLe2 : (TM2Spec.comp (TM2Spec.pair mbP5_1 (TM2Spec.const nat5Enc natEnc 2)) tmNatLe).timeOf x ≤ 10 ^ 4 * B ∧
      (TM2Spec.comp (TM2Spec.pair mbP5_1 (TM2Spec.const nat5Enc natEnc 2)) tmNatLe).spaceOf x ≤ 3000 * B := by
    have h2l : (natEnc 2).length = 2 := by decide
    have hp := mb_pair_ts mbP5_1 (TM2Spec.const nat5Enc natEnc 2) x hp1 ⟨le_rfl, le_rfl⟩
    have hle := mb_comp_ts _ tmNatLe x hp ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, mb_nat2_len, h2l, boolBitEnc, List.length_singleton] at hp hle
    exact ⟨le_trans hle.1 (by dsimp only [x] at *; omega), le_trans hle.2 (by dsimp only [x] at *; omega)⟩
  have hSpp0 := tmStrongProbablePrime_valid_cost mulSpec (a := q) (n := n) (by omega) hqn
  dsimp only at hSpp0
  have hSpp : (tmStrongProbablePrime mulSpec).timeOf x ≤
      12 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) + 8 * 10 ^ 12 * B ^ 2 ∧
      (tmStrongProbablePrime mulSpec).spaceOf x ≤
      20 * mulSpecSpaceMax mulSpec (B + 2) + 3 * 10 ^ 6 * B := by
    rw [hLB] at hSpp0
    have h1 : 6 * 10 ^ 6 * (B + 1) ≤ 12 * 10 ^ 6 * B := by omega
    have hm1 := Nat.mul_le_mul_right (mulSpecTimeMax mulSpec (B + 2)) h1
    have hsq2 : (B + 1) ^ 2 ≤ 2 * B ^ 2 := by nlinarith only [hB3]
    have h2 : 4 * 10 ^ 12 * (B + 1) ^ 2 ≤ 8 * 10 ^ 12 * B ^ 2 := by
      have := Nat.mul_le_mul_left (4 * 10 ^ 12) hsq2; omega
    exact ⟨by linarith only [hSpp0.1, hm1, h2], by have hsp := hSpp0.2; dsimp only [B, x] at hsp ⊢; omega⟩
  have hnn : 0 ≤ B * mulSpecTimeMax mulSpec (B + 2) := Nat.zero_le _
  have hInnerB : (if decide (q ≤ 2) then (TM2Spec.const nat5Enc boolBitEnc true).timeOf x else (tmStrongProbablePrime mulSpec).timeOf x) ≤
      12 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) + 8 * 10 ^ 12 * B ^ 2 ∧
      (if decide (q ≤ 2) then (TM2Spec.const nat5Enc boolBitEnc true).spaceOf x else (tmStrongProbablePrime mulSpec).spaceOf x) ≤
      20 * mulSpecSpaceMax mulSpec (B + 2) + 3 * 10 ^ 6 * B := by
    constructor <;> split_ifs
    · simp only [tm2Spec_const_timeOf]; linarith
    · exact hSpp.1
    · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    · exact hSpp.2
  have hInner := mb_cond_ts _ (TM2Spec.const nat5Enc boolBitEnc true) (tmStrongProbablePrime mulSpec) x hQLe2 hInnerB
  simp only [boolBitEnc, List.length_singleton] at hInner
  have hOuterB : (if decide (n % q = 0) then (TM2Spec.const nat5Enc boolBitEnc false).timeOf x
        else (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mbP5_1 (TM2Spec.const nat5Enc natEnc 2)) tmNatLe)
          (TM2Spec.const nat5Enc boolBitEnc true) (tmStrongProbablePrime mulSpec)).timeOf x) ≤
      24 * 10 ^ 6 * B * mulSpecTimeMax mulSpec (B + 2) + 17 * 10 ^ 12 * B ^ 2 ∧
      (if decide (n % q = 0) then (TM2Spec.const nat5Enc boolBitEnc false).spaceOf x
        else (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mbP5_1 (TM2Spec.const nat5Enc natEnc 2)) tmNatLe)
          (TM2Spec.const nat5Enc boolBitEnc true) (tmStrongProbablePrime mulSpec)).spaceOf x) ≤
      20 * mulSpecSpaceMax mulSpec (B + 2) + 31 * 10 ^ 5 * B := by
    constructor <;> split_ifs
    · simp only [tm2Spec_const_timeOf]; linarith
    · exact le_trans hInner.1 (by dsimp only [x] at *; linarith)
    · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    · exact le_trans hInner.2 (by dsimp only [x] at *; omega)
  have hFin := mb_cond_ts _ (TM2Spec.const nat5Enc boolBitEnc false) _ x hDivZero hOuterB
  simp only [boolBitEnc, List.length_singleton] at hFin
  dsimp only [tmCheckBase, TM2Spec.weaken]
  exact ⟨le_trans hFin.1 (by dsimp only [x] at *; linarith),
         le_trans hFin.2 (by dsimp only [x] at *; omega)⟩

attribute [irreducible] tmCheckBase

private noncomputable def scStop : TM2Spec nat8Enc boolBitEnc (fun x => decide (x.1.1.2 ≤ x.1.1.1)) :=
  TM2Spec.comp (TM2Spec.pair mbP8_2 mbP8_1) tmNatLe

private noncomputable def scTrue : TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) (fun _ => .inr true) :=
  TM2Spec.comp (TM2Spec.const nat8Enc boolBitEnc true) (tmInr nat8Enc boolBitEnc)

private noncomputable def scFalse : TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) (fun _ => .inr false) :=
  TM2Spec.comp (TM2Spec.const nat8Enc boolBitEnc false) (tmInr nat8Enc boolBitEnc)

private noncomputable def scTest
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat8Enc boolBitEnc (fun x => mbCheckBase (x.1.2.1 + x.1.1.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let mQ := TM2Spec.comp (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd
  let mBaseIn := TM2Spec.pair (TM2Spec.pair mQ mbP8_5) (TM2Spec.pair mbP8_6 (TM2Spec.pair mbP8_7 mbP8_8))
  TM2Spec.comp mBaseIn (tmCheckBase mulSpec)

private noncomputable def scNext :
    TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc)
      (fun x => .inl (((nextUnmarkedAux x.1.2.2 (x.1.1.1 + 1) (x.1.1.2 - (x.1.1.1 + 1)), x.1.1.2), x.1.2), x.2)) :=
  let mI1 := TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd
  let mRem := TM2Spec.comp (TM2Spec.pair mbP8_2 mI1) tmNatSub
  let mI' := TM2Spec.comp (TM2Spec.pair mbP8_4 (TM2Spec.pair mI1 mRem)) tmNextUnmarkedAux
  let mLeft2 := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) (TM2Spec.snd nat2Enc nat2Enc)
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mI' mbP8_2) mLeft2) (TM2Spec.snd nat4Enc nat4Enc))
    (tmInl nat8Enc boolBitEnc)

private noncomputable def tmSegCheckStep
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat8Enc (sumBitEnc nat8Enc boolBitEnc) segCheckStepFn :=
  let mRaw := TM2Spec.cond scStop scTrue (TM2Spec.cond (scTest mulSpec) scNext scFalse)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

def segCheckValid (x : Nat8) : Prop :=
  3 < x.2.1.1 ∧ x.1.2.1 + x.1.1.2 ≤ x.2.1.1 ∧
  x.2.1.2 = barrettRecip x.2.1.1 ∧ x.2.2.1 = twoAdicExponent x.2.1.1 ∧ x.2.2.2 = oddPartPred x.2.1.1 ∧
  x.1.1.2 ≤ 2 * Model.bitLen x.2.1.1 ∧ (natEnc x.1.2.2).length ≤ x.1.1.2 ∧ x.1.1.1 ≤ x.1.1.2

lemma segCheckValid_enc_len {x : Nat8} (hv : segCheckValid x) :
    let B := Model.bitLen x.2.1.1
    (natEnc x.1.1.1).length ≤ 2 * B ∧ (natEnc x.1.1.2).length ≤ 2 * B ∧
    (natEnc x.1.2.1).length ≤ 2 * B ∧ (natEnc x.1.2.2).length ≤ 2 * B ∧
    (natEnc x.2.1.1).length ≤ 2 * B ∧ (natEnc x.2.1.2).length ≤ 2 * B ∧
    (natEnc x.2.2.1).length ≤ 2 * B ∧ (natEnc x.2.2.2).length ≤ 2 * B ∧
    (nat8Enc x).length ≤ 110 * B := by
  intro B
  rcases hv with ⟨hn, hsum, hμ, hν, hu, hsl, hml, hil⟩
  rcases mb_precomp_lens hn with ⟨hB3, hLB, hμL, hνL, huL⟩
  have h1 : (natEnc x.1.1.1).length ≤ 2 * B := le_trans (natEnc_length_le_self _) (by omega)
  have h2 : (natEnc x.1.1.2).length ≤ 2 * B := le_trans (natEnc_length_le_self _) (by omega)
  have h3 : (natEnc x.1.2.1).length ≤ 2 * B := le_trans (natEnc_length_mono (by omega : x.1.2.1 ≤ x.2.1.1)) (by omega)
  have h4 : (natEnc x.1.2.2).length ≤ 2 * B := by omega
  have h8l : (nat8Enc x).length ≤ 110 * B := by rw [mb_nat8_len, mb_nat4_len, mb_nat4_len, hμ, hν, hu]; omega
  exact ⟨h1, h2, h3, h4, by omega, by rw [hμ]; omega, by rw [hν]; omega, by rw [hu]; omega, h8l⟩

private lemma tmSegCheckStep_done_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {x : Nat8} (hv : segCheckValid x) (hd : x.1.1.2 ≤ x.1.1.1) :
    let B := Model.bitLen x.2.1.1
    (tmSegCheckStep mulSpec).timeOf x ≤ 5 * 10 ^ 5 * B ∧
    (tmSegCheckStep mulSpec).spaceOf x ≤ 10 ^ 5 * B := by
  intro B
  have hB3 : 3 ≤ B := (mb_precomp_lens hv.1).1
  rcases segCheckValid_enc_len hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hxL⟩
  rcases mbP8_cost x h1 h2 h3 h4 h5 h6 h7 h8 (by omega) with ⟨p1, p2, _, _, _, _, _, _⟩
  have hStop := mb_comp_ts (TM2Spec.pair mbP8_2 mbP8_1) tmNatLe x (mb_pair_ts mbP8_2 mbP8_1 x p2 p1)
    ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
  have hTrue := mb_comp_ts (TM2Spec.const nat8Enc boolBitEnc true) (tmInr nat8Enc boolBitEnc) x
    ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, mb_nat2_len, boolBitEnc, sumBitEnc,
    List.length_cons, List.length_nil] at hStop hTrue
  have hCond := mb_cond_ts scStop scTrue (TM2Spec.cond (scTest mulSpec) scNext scFalse) x hStop
    (tB := 5000 * B) (sB := 2000 * B)
    ⟨by simp only [hd, decide_true, ↓reduceIte]; exact le_trans hTrue.1 (by dsimp only [B]; omega),
     by simp only [hd, decide_true, ↓reduceIte]; exact le_trans hTrue.2 (by dsimp only [B]; omega)⟩
  dsimp only [tmSegCheckStep, TM2Spec.weaken]
  simp only [hd, decide_true, ↓reduceIte, sumBitEnc, boolBitEnc, List.length_cons, List.length_nil] at hCond
  dsimp only [B] at *
  exact ⟨le_trans hCond.1 (by omega), le_trans hCond.2 (by omega)⟩

private lemma tmSegCheckStep_active_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {x : Nat8} (hv : segCheckValid x) (ha : x.1.1.1 < x.1.1.2) :
    let B := Model.bitLen x.2.1.1
    (tmSegCheckStep mulSpec).timeOf x ≤
      10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 10 ^ 15 * B ^ 2 ∧
    (tmSegCheckStep mulSpec).spaceOf x ≤
      100 * mulSpecSpaceMax mulSpec (B + 2) + 10 ^ 7 * B := by
  intro B
  rcases hv with ⟨hn, hsum, hμ, hν, hu, hsl, hml, hil⟩
  rcases mb_precomp_lens hn with ⟨hB3, hLB, hμL, hνL, huL⟩
  have hBsq : B ≤ B ^ 2 := by nlinarith
  rcases segCheckValid_enc_len ⟨hn, hsum, hμ, hν, hu, hsl, hml, hil⟩ with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hxL⟩
  rcases mbP8_cost x h1 h2 h3 h4 h5 h6 h7 h8 (by omega) with ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  have hStop0 := mb_comp_ts (TM2Spec.pair mbP8_2 mbP8_1) tmNatLe x (mb_pair_ts mbP8_2 mbP8_1 x p2 p1)
    ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
  simp only [mb_nat2_len, boolBitEnc, List.length_singleton] at hStop0
  have hStop : scStop.timeOf x ≤ 50000 * B ∧ scStop.spaceOf x ≤ 10000 * B :=
    ⟨le_trans hStop0.1 (by dsimp only [B]; omega), le_trans hStop0.2 (by dsimp only [B]; omega)⟩
  have hq_lt : x.1.2.1 + x.1.1.1 < x.2.1.1 := by omega
  have hqL : (natEnc (x.1.2.1 + x.1.1.1)).length ≤ B :=
    le_trans (natEnc_length_mono (le_of_lt hq_lt)) (by dsimp only [B] at hLB ⊢; omega)
  have hQ0 := mb_comp_ts (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd x (mb_pair_ts mbP8_3 mbP8_1 x p3 p1)
    ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
  simp only [mb_nat2_len] at hQ0
  have hQ : (TM2Spec.comp (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd).timeOf x ≤ 50000 * B ∧
      (TM2Spec.comp (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd).spaceOf x ≤ 10000 * B :=
    ⟨le_trans hQ0.1 (by dsimp only [B]; omega), le_trans hQ0.2 (by dsimp only [B]; omega)⟩
  have hBaseIn0 := mb_pair_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd) mbP8_5)
    (TM2Spec.pair mbP8_6 (TM2Spec.pair mbP8_7 mbP8_8)) x
    (mb_pair_ts _ mbP8_5 x hQ p5) (mb_pair_ts mbP8_6 _ x p6 (mb_pair_ts mbP8_7 mbP8_8 x p7 p8))
  simp only [pairBitEnc_length] at hBaseIn0
  have hBaseIn : (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd) mbP8_5)
      (TM2Spec.pair mbP8_6 (TM2Spec.pair mbP8_7 mbP8_8))).timeOf x ≤ 500000 * B ∧
      (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mbP8_3 mbP8_1) tmNatAdd) mbP8_5)
      (TM2Spec.pair mbP8_6 (TM2Spec.pair mbP8_7 mbP8_8))).spaceOf x ≤ 100000 * B :=
    ⟨le_trans hBaseIn0.1 (by dsimp only [B]; omega), le_trans hBaseIn0.2 (by dsimp only [B]; omega)⟩
  have hCB0 := tmCheckBase_valid_cost mulSpec hn hq_lt
  dsimp only at hCB0
  have hCB : (tmCheckBase mulSpec).timeOf ((x.1.2.1 + x.1.1.1, x.2.1.1), (x.2.1.2, (x.2.2.1, x.2.2.2))) ≤
      5 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 4 * 10 ^ 13 * B ^ 2 ∧
      (tmCheckBase mulSpec).spaceOf ((x.1.2.1 + x.1.1.1, x.2.1.1), (x.2.1.2, (x.2.2.1, x.2.2.2))) ≤
      30 * mulSpecSpaceMax mulSpec (B + 2) + 4 * 10 ^ 6 * B := by
    rw [hμ, hν, hu]; exact hCB0
  have hTest0 := mb_comp_ts _ (tmCheckBase mulSpec) x hBaseIn hCB
  simp only [mb_nat5_len, boolBitEnc, List.length_singleton] at hTest0
  have hnn : 0 ≤ B * mulSpecTimeMax mulSpec (B + 2) := Nat.zero_le _
  have hTest : (scTest mulSpec).timeOf x ≤
      15 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 10 ^ 14 * B ^ 2 ∧
      (scTest mulSpec).spaceOf x ≤
      30 * mulSpecSpaceMax mulSpec (B + 2) + 42 * 10 ^ 5 * B :=
    ⟨le_trans hTest0.1 (by dsimp only [B] at *; linarith), le_trans hTest0.2 (by dsimp only [B] at *; omega)⟩
  have hi1L : (natEnc (x.1.1.1 + 1)).length ≤ 2 * B := le_trans (natEnc_length_le_self _) (by dsimp only [B]; omega)
  have hremL : (natEnc (x.1.1.2 - (x.1.1.1 + 1))).length ≤ 2 * B := le_trans (natEnc_length_le_self _) (by dsimp only [B]; omega)
  have hi'L : (natEnc (nextUnmarkedAux x.1.2.2 (x.1.1.1 + 1) (x.1.1.2 - (x.1.1.1 + 1)))).length ≤ 2 * B :=
    le_trans (natEnc_length_le_self _) (le_trans (nextUnmarkedAux_le _ _ _) (by dsimp only [B]; omega))
  have hI10 := mb_comp_ts (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd x
    (mb_pair_ts mbP8_1 _ x p1 ⟨le_rfl, le_rfl⟩) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, mb_nat2_len, natEnc_length_one] at hI10
  have hI1 : (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd).timeOf x ≤ 50000 * B ∧
      (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd).spaceOf x ≤ 10000 * B :=
    ⟨le_trans hI10.1 (by dsimp only [B]; omega), le_trans hI10.2 (by dsimp only [B]; omega)⟩
  have hRem0 := mb_comp_ts (TM2Spec.pair mbP8_2 _) tmNatSub x (mb_pair_ts mbP8_2 _ x p2 hI1)
    ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
  simp only [mb_nat2_len] at hRem0
  have hRem : (TM2Spec.comp (TM2Spec.pair mbP8_2 (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd)) tmNatSub).timeOf x ≤ 250000 * B ∧
      (TM2Spec.comp (TM2Spec.pair mbP8_2 (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd)) tmNatSub).spaceOf x ≤ 40000 * B :=
    ⟨le_trans hRem0.1 (by dsimp only [B]; omega), le_trans hRem0.2 (by dsimp only [B]; omega)⟩
  have hnu0 := tmNextUnmarkedAux_cost (x.1.2.2, (x.1.1.1 + 1, x.1.1.2 - (x.1.1.1 + 1)))
  have hnu : tmNextUnmarkedAux.timeOf (x.1.2.2, (x.1.1.1 + 1, x.1.1.2 - (x.1.1.1 + 1))) ≤ 60000 * B ∧
      tmNextUnmarkedAux.spaceOf (x.1.2.2, (x.1.1.1 + 1, x.1.1.2 - (x.1.1.1 + 1))) ≤ 5000 * B :=
    ⟨le_trans hnu0.1 (by dsimp only [B]; omega), le_trans hnu0.2 (by dsimp only [B]; omega)⟩
  have hI'0 := mb_comp_ts _ tmNextUnmarkedAux x (mb_pair_ts mbP8_4 _ x p4 (mb_pair_ts _ _ x hI1 hRem)) hnu
  simp only [pairBitEnc_length] at hI'0
  have hI' : (TM2Spec.comp (TM2Spec.pair mbP8_4 (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd)
      (TM2Spec.comp (TM2Spec.pair mbP8_2 (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd)) tmNatSub))) tmNextUnmarkedAux).timeOf x ≤ 4 * 10 ^ 6 * B ∧
      (TM2Spec.comp (TM2Spec.pair mbP8_4 (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd)
      (TM2Spec.comp (TM2Spec.pair mbP8_2 (TM2Spec.comp (TM2Spec.pair mbP8_1 (TM2Spec.const nat8Enc natEnc 1)) tmNatAdd)) tmNatSub))) tmNextUnmarkedAux).spaceOf x ≤ 200000 * B :=
    ⟨le_trans hI'0.1 (by dsimp only [B]; omega), le_trans hI'0.2 (by dsimp only [B]; omega)⟩
  have hLeft2 := mb_comp_ts (f := Prod.fst) (TM2Spec.fst nat4Enc nat4Enc) (TM2Spec.snd nat2Enc nat2Enc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, mb_nat8_len, mb_nat4_len, mb_nat2_len] at hLeft2
  have hNext0 := mb_comp_ts _ (tmInl nat8Enc boolBitEnc) x
    (mb_pair_ts _ (TM2Spec.snd nat4Enc nat4Enc) x
      (mb_pair_ts _ _ x (mb_pair_ts _ mbP8_2 x hI' p2) hLeft2) ⟨le_rfl, le_rfl⟩)
    ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, sumBitEnc, List.length_cons, mb_nat8_len, mb_nat4_len, mb_nat2_len] at hNext0
  have hFalse0 := mb_comp_ts (TM2Spec.const nat8Enc boolBitEnc false) (tmInr nat8Enc boolBitEnc) x
    ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, sumBitEnc, boolBitEnc, List.length_cons, List.length_nil] at hFalse0
  have hInnerB : (if mbCheckBase (x.1.2.1 + x.1.1.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then scNext.timeOf x else scFalse.timeOf x) ≤ 80 * 10 ^ 6 * B ∧
      (if mbCheckBase (x.1.2.1 + x.1.1.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then scNext.spaceOf x else scFalse.spaceOf x) ≤ 10 ^ 6 * B := by
    constructor <;> split_ifs
    · exact le_trans hNext0.1 (by dsimp only [B]; omega)
    · exact le_trans hFalse0.1 (by dsimp only [B]; omega)
    · exact le_trans hNext0.2 (by dsimp only [B]; omega)
    · exact le_trans hFalse0.2 (by dsimp only [B]; omega)
  have hInner := mb_cond_ts (scTest mulSpec) scNext scFalse x hTest hInnerB
  have hOutL : (sumBitEnc nat8Enc boolBitEnc (if mbCheckBase (x.1.2.1 + x.1.1.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 then
      .inl (((nextUnmarkedAux x.1.2.2 (x.1.1.1 + 1) (x.1.1.2 - (x.1.1.1 + 1)), x.1.1.2), x.1.2), x.2) else .inr false)).length ≤ 115 * B := by
    split_ifs <;> simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil, mb_nat8_len, mb_nat4_len] <;> (dsimp only [B]; omega)
  have hNotStop : ¬ (x.1.1.2 ≤ x.1.1.1) := by omega
  have hOuter := mb_cond_ts scStop scTrue (TM2Spec.cond (scTest mulSpec) scNext scFalse) x hStop
    (tB := 35 * 10 ^ 7 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 14 * B ^ 2)
    (sB := 40 * mulSpecSpaceMax mulSpec (B + 2) + 6 * 10 ^ 6 * B)
    ⟨by simp only [hNotStop, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hI1' := hInner.1; dsimp only [B] at hI1' hOutL hxL hB3 hBsq hnn ⊢
        linarith only [hI1', hOutL, hxL, hB3, hBsq, hnn],
     by simp only [hNotStop, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hI2' := hInner.2; dsimp only [B] at hI2' hOutL hxL hB3 ⊢; omega⟩
  dsimp only [tmSegCheckStep, TM2Spec.weaken]
  simp only [hNotStop, decide_false, Bool.false_eq_true, ↓reduceIte] at hOuter
  exact ⟨by have hO1 := hOuter.1; dsimp only [B] at hO1 hOutL hxL hB3 hBsq hnn ⊢; linarith only [hO1, hOutL, hxL, hB3, hBsq, hnn],
         by have hO2 := hOuter.2; dsimp only [B] at hO2 hOutL hxL hB3 ⊢; omega⟩

attribute [irreducible] tmSegCheckStep

def segUnmarkedRem (x : Nat8) : ℕ :=
  ((Finset.Ico x.1.1.1 x.1.1.2).filter (fun j => x.1.2.2.testBit j = false)).card

def segCheckFastCond (x : Nat8) : Prop :=
  segCheckValid x ∧ (x.1.1.1 < x.1.1.2 → x.1.2.2.testBit x.1.1.1 = false)

noncomputable def tmSegCheckLoop
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat8Enc boolBitEnc (fun x => segCheckAux x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let stepT : Nat8 → ℕ := fun z =>
    2 * (tmSegCheckStep mulSpec).timeOf z + 4 * (nat8Enc z).length +
      4 * Sum.elim (fun z' => (nat8Enc z').length) (fun b => (boolBitEnc b).length) (segCheckStepFn z) + 12
  let stepS : Nat8 → ℕ := fun z =>
    max ((tmSegCheckStep mulSpec).spaceOf z)
      (max (nat8Enc z).length (Sum.elim (fun z' => (nat8Enc z').length) (fun b => (boolBitEnc b).length) (segCheckStepFn z)))
  let Tfn : Nat8 → ℕ := fun a =>
    if segCheckFastCond a then
      let B := Model.bitLen a.2.1.1
      segUnmarkedRem a * (3 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 15 * B ^ 2) + 2 * 10 ^ 6 * B
    else
      (a.1.1.2 - a.1.1.1 + 1) * ((Finset.Icc a.1.1.1 (max a.1.1.1 a.1.1.2)).sup fun j => stepT (((j, a.1.1.2), a.1.2), a.2))
  let Sfn : Nat8 → ℕ := fun a =>
    if segCheckFastCond a then
      let B := Model.bitLen a.2.1.1
      200 * mulSpecSpaceMax mulSpec (B + 2) + 2 * 10 ^ 7 * B
    else
      (Finset.Icc a.1.1.1 (max a.1.1.1 a.1.1.2)).sup fun j => stepS (((j, a.1.1.2), a.1.2), a.2)
  tmLoopBounded (fun x => segCheckAux x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    (tmSegCheckStep mulSpec) Tfn Sfn (fun a => by
      by_cases hf : segCheckFastCond a
      · simp only [Tfn, Sfn, hf, ↓reduceIte]
        set B := Model.bitLen a.2.1.1
        have hB3 : 3 ≤ B := (mb_precomp_lens hf.1.1).1
        have hBsq : B ≤ B ^ 2 := by nlinarith
        refine loopTrace_of_measure_split
          (I := fun y => y.1.1.2 = a.1.1.2 ∧ y.1.2 = a.1.2 ∧ y.2 = a.2 ∧ segCheckFastCond y)
          (Φ := segUnmarkedRem)
          (fun y => segCheckAux y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2)
          (3 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 15 * B ^ 2)
          (2 * 10 ^ 6 * B)
          (200 * mulSpecSpaceMax mulSpec (B + 2) + 2 * 10 ^ 7 * B)
          ?_ a ⟨rfl, rfl, rfl, hf⟩
        intro y ⟨hyl, hy12, hy2, hyf⟩
        have hyB : Model.bitLen y.2.1.1 = B := by rw [hy2]
        have hyL : (nat8Enc y).length ≤ 110 * B := hyB ▸ (segCheckValid_enc_len hyf.1).2.2.2.2.2.2.2.2
        by_cases hdone : y.1.1.2 ≤ y.1.1.1
        · have hdc := tmSegCheckStep_done_cost mulSpec hyf.1 hdone
          dsimp only at hdc; rw [hyB] at hdc
          have hs : segCheckStepFn y = .inr true := by unfold segCheckStepFn; simp [hdone]
          rw [hs]; refine ⟨?_, ?_, Or.inl ?_⟩
          · simp only [boolBitEnc, List.length_singleton]; omega
          · rw [segCheckAux]; simp [hdone]
          · simp only [boolBitEnc, List.length_singleton]; omega
        · have halt : y.1.1.1 < y.1.1.2 := by omega
          have hac := tmSegCheckStep_active_cost mulSpec hyf.1 halt
          dsimp only at hac; rw [hyB] at hac
          have hbit : y.1.2.2.testBit y.1.1.1 = false := hyf.2 halt
          have hPhi1 : 1 ≤ segUnmarkedRem y := Finset.one_le_card.mpr
            ⟨y.1.1.1, by simp [Finset.mem_filter, Finset.mem_Ico, halt, hbit]⟩
          unfold segCheckStepFn; simp only [hdone, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hcb : mbCheckBase (y.1.2.1 + y.1.1.1) y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnn : 0 ≤ B * mulSpecTimeMax mulSpec (B + 2) := Nat.zero_le _
            refine ⟨?_, ?_, Or.inr ⟨hPhi1, ?_⟩⟩
            · simp only [boolBitEnc, List.length_singleton]; omega
            · rw [segCheckAux]; simp [hdone, hcb]
            · simp only [boolBitEnc, List.length_singleton]; nlinarith
          | true =>
            simp only [↓reduceIte]
            set i' := nextUnmarkedAux y.1.2.2 (y.1.1.1 + 1) (y.1.1.2 - (y.1.1.1 + 1))
            have hi'ge : y.1.1.1 + 1 ≤ i' := nextUnmarkedAux_ge _ _ _
            have hi'le : i' ≤ y.1.1.2 := by have := nextUnmarkedAux_le y.1.2.2 (y.1.1.1 + 1) (y.1.1.2 - (y.1.1.1 + 1)); omega
            set y' : Nat8 := (((i', y.1.1.2), y.1.2), y.2)
            have hy'v : segCheckValid y' := ⟨hyf.1.1, hyf.1.2.1, hyf.1.2.2.1, hyf.1.2.2.2.1, hyf.1.2.2.2.2.1,
              hyf.1.2.2.2.2.2.1, hyf.1.2.2.2.2.2.2.1, hi'le⟩
            have hy'f : segCheckFastCond y' := ⟨hy'v, fun hlt =>
              nextUnmarkedAux_unmarked_of_lt y.1.2.2 (y.1.1.1 + 1) (y.1.1.2 - (y.1.1.1 + 1)) (by dsimp only [y', i'] at hlt ⊢; omega)⟩
            have hy'L : (nat8Enc y').length ≤ 110 * B := by
              have := (segCheckValid_enc_len hy'v).2.2.2.2.2.2.2.2; dsimp only [y'] at this ⊢; rwa [hyB] at this
            have hcard : segUnmarkedRem y' < segUnmarkedRem y := by
              apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_Ico, y'] at hj ⊢
                exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩, fun heq => ?_⟩
              have hmem : y.1.1.1 ∈ (Finset.Ico y.1.1.1 y.1.1.2).filter (fun j => y.1.2.2.testBit j = false) := by
                simp [halt, hbit]
              rw [← heq] at hmem; simp only [Finset.mem_filter, Finset.mem_Ico, y'] at hmem; omega
            have hnn : 0 ≤ B * mulSpecTimeMax mulSpec (B + 2) := Nat.zero_le _
            refine ⟨by dsimp only [y'] at hy'L ⊢; omega, by dsimp only [y'] at hy'L ⊢; nlinarith,
              ⟨hyl, hy12, hy2, hy'f⟩, ?_, hcard⟩
            conv_rhs => rw [segCheckAux]; simp [hdone, hcb]
      · simp only [Tfn, Sfn, hf, ↓reduceIte]
        set Sset := Finset.Icc a.1.1.1 (max a.1.1.1 a.1.1.2)
        refine loopTrace_of_measure
          (I := fun y => y.1.1.2 = a.1.1.2 ∧ y.1.2 = a.1.2 ∧ y.2 = a.2 ∧ y.1.1.1 ∈ Sset)
          (Φ := fun y => y.1.1.2 - y.1.1.1)
          (fun y => segCheckAux y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2)
          (Sset.sup fun j => stepT (((j, a.1.1.2), a.1.2), a.2))
          (Sset.sup fun j => stepS (((j, a.1.1.2), a.1.2), a.2)) ?_ a
          ⟨rfl, rfl, rfl, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
        intro y ⟨hyl, hy12, hy2, hymem⟩
        have hy_eq : y = (((y.1.1.1, a.1.1.2), a.1.2), a.2) := by
          rcases y with ⟨⟨⟨i, l⟩, c⟩, d⟩; dsimp only at hyl hy12 hy2; subst l c d; rfl
        have hTle : stepT y ≤ Sset.sup (fun j => stepT (((j, a.1.1.2), a.1.2), a.2)) := by
          rw [hy_eq]; exact Finset.le_sup (f := fun j => stepT (((j, a.1.1.2), a.1.2), a.2)) hymem
        have hSle : stepS y ≤ Sset.sup (fun j => stepS (((j, a.1.1.2), a.1.2), a.2)) := by
          rw [hy_eq]; exact Finset.le_sup (f := fun j => stepS (((j, a.1.1.2), a.1.2), a.2)) hymem
        refine ⟨by cases hs : segCheckStepFn y <;> (dsimp only [stepT] at hTle; rw [hs] at hTle; exact hTle),
                by cases hs : segCheckStepFn y <;> (dsimp only [stepS] at hSle; rw [hs] at hSle; exact hSle), ?_⟩
        unfold segCheckStepFn
        by_cases hdone : y.1.1.2 ≤ y.1.1.1
        · simp only [hdone, decide_true, ↓reduceIte]; rw [segCheckAux]; simp [hdone]
        · simp only [hdone, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hcb : mbCheckBase (y.1.2.1 + y.1.1.1) y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [segCheckAux]; simp [hdone, hcb]
          | true =>
            simp only [↓reduceIte]
            have hge := nextUnmarkedAux_ge y.1.2.2 (y.1.1.1 + 1) (y.1.1.2 - (y.1.1.1 + 1))
            have hle := nextUnmarkedAux_le y.1.2.2 (y.1.1.1 + 1) (y.1.1.2 - (y.1.1.1 + 1))
            have hmem1 := Finset.mem_Icc.mp hymem
            refine ⟨⟨hyl, hy12, hy2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, by omega⟩
            conv_rhs => rw [segCheckAux]; simp [hdone, hcb])

lemma tmSegCheckLoop_fast_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {x : Nat8} (hf : segCheckFastCond x) :
    let B := Model.bitLen x.2.1.1
    (tmSegCheckLoop mulSpec).timeOf x ≤
      segUnmarkedRem x * (3 * 10 ^ 9 * B * mulSpecTimeMax mulSpec (B + 2) + 3 * 10 ^ 15 * B ^ 2) + 3 * 10 ^ 6 * B ∧
    (tmSegCheckLoop mulSpec).spaceOf x ≤
      200 * mulSpecSpaceMax mulSpec (B + 2) + 3 * 10 ^ 7 * B := by
  intro B
  have hB3 : 3 ≤ B := (mb_precomp_lens hf.1.1).1
  have hxL : (nat8Enc x).length ≤ 110 * B := (segCheckValid_enc_len hf.1).2.2.2.2.2.2.2.2
  dsimp only [tmSegCheckLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  simp only [hf, ↓reduceIte, boolBitEnc, List.length_singleton]
  dsimp only [B] at hB3 hxL ⊢
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmSegCheckLoop


end PrimeDirichletTM2.TM2.GRHSearch
