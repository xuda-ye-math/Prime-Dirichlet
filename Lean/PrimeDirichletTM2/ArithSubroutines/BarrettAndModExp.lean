import PrimeDirichletTM2.TapeSubroutines.BinaryArithmetic
import PrimeDirichletTM2.StackMachine.SpacePreservingEmbed
import PrimeDirichletTM2.Model.TargetFunctions

/-!
# Barrett Modular Arithmetic, Modular Exponentiation, and Strong Probable Prime Test on `FinTM2`

Parameterized by an arbitrary `mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)`,
providing space-preserving adapters for both `Model.LinearSpaceMulTM2 κ` (`O(L)` working space)
and `Model.SubNLogNMul` (`O(L (log L)^(1 - κ))` working space):

1. `mulSpecOfLinearSpace` & `mulSpecOfSubNLogN` + monotone envelopes `mulSpecTimeMax` / `mulSpecSpaceMax`.
2. `tmDropLenBits : TM2Spec nat2Enc natEnc (fun p => p.1 / 2 ^ (natEnc p.2).length)` in **`O(|x| + |guide| + 1)`**
   steps and **`O(|x| + |guide| + 1)`** space (enabling `O(L)`-overhead Barrett right-shifts!).
3. `tmNatPow2 : TM2Spec natEnc natEnc (fun k => 2 ^ k)` in amortized linear **`O(k + 1)`** time and
   **`O(k + 1)`** space via a binary decrement counter.
4. `tmBarrettRecip : TM2Spec natEnc natEnc barrettRecip` computing `⌊2^(2L) / n⌋` once in `O(L^2)` time
   and `O(L)` space.
5. `tmBarrettMulMod (mulSpec)` computing `(a * b) % n` (for `a, b < n`, `n ≥ 1`, `μ = barrettRecip n`)
   using 3 calls to `mulSpec` on `≤ (L + 2)`-bit operands + `O(L)` steps, and `O(mulSpace(L + 2) + L)` space.
6. `tmBarrettPowMod (mulSpec)` computing `a ^ e % n` in `O((|e| + 1) * (mulTime(L + 2) + |e| + L + 1))`
   time and `O(mulSpace(L + 2) + |e| + L + 1)` space.
7. `tmTwoAdicSplit : TM2Spec natEnc nat2Enc (fun n => (twoAdicExponent n, oddPartPred n))` in
   `O((|n| + 1)^2)` time and `O(|n| + 1)` space.
8. `tmStrongProbablePrime (mulSpec)` computing `decide (Model.StrongProbablePrime n a)` in
   `O(L * (mulTime(L + 2) + L))` time and `O(mulSpace(L + 2) + L)` space.
-/

open scoped Classical
open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

/-! ## Section 1: Multiplier Envelopes & Adapters (`LinearSpaceMulTM2`, `SubNLogNMul`) -/

/-- Worst-case time of `mulSpec` on all pairs `(a, b)` whose bit-lengths are both `≤ k`. -/
noncomputable def mulSpecTimeMax
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)) ×ˢ (Finset.range (2 ^ k))).sup mulSpec.timeOf

/-- Worst-case total space of `mulSpec` on all pairs `(a, b)` whose bit-lengths are both `≤ k`. -/
noncomputable def mulSpecSpaceMax
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)) ×ˢ (Finset.range (2 ^ k))).sup mulSpec.spaceOf

lemma le_mulSpecTimeMax
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {a b k : ℕ} (ha : (natEnc a).length ≤ k) (hb : (natEnc b).length ≤ k) :
    mulSpec.timeOf (a, b) ≤ mulSpecTimeMax mulSpec k := by
  unfold mulSpecTimeMax
  refine Finset.le_sup (f := mulSpec.timeOf) ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨lt_of_lt_of_le (lt_two_pow_natEnc_length a) (Nat.pow_le_pow_right (by decide) ha),
         lt_of_lt_of_le (lt_two_pow_natEnc_length b) (Nat.pow_le_pow_right (by decide) hb)⟩

lemma le_mulSpecSpaceMax
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {a b k : ℕ} (ha : (natEnc a).length ≤ k) (hb : (natEnc b).length ≤ k) :
    mulSpec.spaceOf (a, b) ≤ mulSpecSpaceMax mulSpec k := by
  unfold mulSpecSpaceMax
  refine Finset.le_sup (f := mulSpec.spaceOf) ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨lt_of_lt_of_le (lt_two_pow_natEnc_length a) (Nat.pow_le_pow_right (by decide) ha),
         lt_of_lt_of_le (lt_two_pow_natEnc_length b) (Nat.pow_le_pow_right (by decide) hb)⟩

lemma mulSpecTimeMax_mono
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    mulSpecTimeMax mulSpec k₁ ≤ mulSpecTimeMax mulSpec k₂ := by
  unfold mulSpecTimeMax
  refine Finset.sup_mono (Finset.product_subset_product ?_ ?_)
  · exact Finset.range_mono (Nat.pow_le_pow_right (by decide) h)
  · exact Finset.range_mono (Nat.pow_le_pow_right (by decide) h)

lemma mulSpecSpaceMax_mono
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    mulSpecSpaceMax mulSpec k₁ ≤ mulSpecSpaceMax mulSpec k₂ := by
  unfold mulSpecSpaceMax
  refine Finset.sup_mono (Finset.product_subset_product ?_ ?_)
  · exact Finset.range_mono (Nat.pow_le_pow_right (by decide) h)
  · exact Finset.range_mono (Nat.pow_le_pow_right (by decide) h)

lemma mulSpecTimeMax_le
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) {k B : ℕ}
    (h : ∀ a b, (natEnc a).length ≤ k → (natEnc b).length ≤ k → mulSpec.timeOf (a, b) ≤ B) :
    mulSpecTimeMax mulSpec k ≤ B := by
  unfold mulSpecTimeMax
  refine Finset.sup_le fun p hp => ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  exact h p.1 p.2 (by rw [natEnc_length]; exact Nat.size_le.mpr hp.1)
    (by rw [natEnc_length]; exact Nat.size_le.mpr hp.2)

lemma mulSpecSpaceMax_le
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) {k B : ℕ}
    (h : ∀ a b, (natEnc a).length ≤ k → (natEnc b).length ≤ k → mulSpec.spaceOf (a, b) ≤ B) :
    mulSpecSpaceMax mulSpec k ≤ B := by
  unfold mulSpecSpaceMax
  refine Finset.sup_le fun p hp => ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  exact h p.1 p.2 (by rw [natEnc_length]; exact Nat.size_le.mpr hp.1)
    (by rw [natEnc_length]; exact Nat.size_le.mpr hp.2)

/-- Space-preserving `TM2Spec` multiplier built from any `TM2ComputableInTimeSpace` obeying
`Model.TM2IODiscipline` (such as `Model.LinearSpaceMulTM2 κ`), preserving `O(L)` linear space. -/
noncomputable def mulSpecOfLinearSpace
    (M : TM2ComputableInTimeSpace pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (hIO : Model.TM2IODiscipline M.tm) :
    TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
  TM2Spec.comp TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTimeSpace M hIO)

theorem mulSpecOfLinearSpace_timeOf_le
    (M : TM2ComputableInTimeSpace pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (hIO : Model.TM2IODiscipline M.tm) (p : ℕ × ℕ) :
    (mulSpecOfLinearSpace M hIO).timeOf p ≤
      2 * M.time ((natEnc p.1).length + (natEnc p.2).length) +
        32 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 50 := by
  have hcomp := tm2Spec_comp_timeOf TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTimeSpace M hIO) p
  have hprod : (pairEnc p).length = (natEnc p.1).length + (natEnc p.2).length := by
    simp [pairEnc, encodingProd, natEnc]
  have hmul_len := natEnc_length_mul_le p.1 p.2
  have hp1 : TM2Spec.pairBitToProd.timeOf p = 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 12 := rfl
  have hp2 : (TM2Spec.of_tm2ComputableInTimeSpace M hIO).timeOf p =
      M.time ((natEnc p.1).length + (natEnc p.2).length) := by
    change M.time (pairEnc p).length = _; rw [hprod]
  dsimp only [mulSpecOfLinearSpace]
  rw [hcomp]; simp only [id_eq]
  rw [hp1, hp2, hprod, pairBitEnc_length]
  dsimp only [natEnc] at hmul_len ⊢; omega

theorem mulSpecOfLinearSpace_spaceOf_le
    (M : TM2ComputableInTimeSpace pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (hIO : Model.TM2IODiscipline M.tm) (p : ℕ × ℕ) :
    (mulSpecOfLinearSpace M hIO).spaceOf p ≤
      M.space ((natEnc p.1).length + (natEnc p.2).length) +
        16 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12 := by
  have hcomp := tm2Spec_comp_spaceOf_le TM2Spec.pairBitToProd (TM2Spec.of_tm2ComputableInTimeSpace M hIO) p
  have hprod : (pairEnc p).length = (natEnc p.1).length + (natEnc p.2).length := by
    simp [pairEnc, encodingProd, natEnc]
  have hmul_len := natEnc_length_mul_le p.1 p.2
  have hp1 : TM2Spec.pairBitToProd.spaceOf p = 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 3 := by
    change (natEnc p.1).length + (natEnc p.2).length + 0 + 1 +
      (pairBitEnc natEnc natEnc p).length + (pairEnc p).length = _
    rw [pairBitEnc_length, hprod]; omega
  have hp2 : (TM2Spec.of_tm2ComputableInTimeSpace M hIO).spaceOf p =
      M.space ((natEnc p.1).length + (natEnc p.2).length) +
        ((natEnc p.1).length + (natEnc p.2).length) + (natEnc (p.1 * p.2)).length := by
    change M.space (pairEnc p).length + (pairEnc p).length + (natEnc (p.1 * p.2)).length = _
    rw [hprod]
  dsimp only [mulSpecOfLinearSpace]
  simp only [id_eq] at hcomp
  rw [hp1, hp2, hprod, pairBitEnc_length] at hcomp
  dsimp only [natEnc] at hcomp hmul_len ⊢; omega

/-- `TM2Spec` multiplier built from any time-only `TM2ComputableInTime` (e.g. `Model.SubNLogNMul`),
with `O(M.time(L) * maxPushCount M.tm + L)` space (`O(L (log L)^(1 - κ))`). -/
noncomputable def mulSpecOfSubNLogN
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
  tmNatMul M

theorem mulSpecOfSubNLogN_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ℕ × ℕ) :
    (mulSpecOfSubNLogN M).timeOf p ≤
      2 * M.time ((natEnc p.1).length + (natEnc p.2).length) +
        32 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 50 :=
  tmNatMul_timeOf_le M p

theorem mulSpecOfSubNLogN_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ℕ × ℕ) :
    (mulSpecOfSubNLogN M).spaceOf p ≤
      M.time ((natEnc p.1).length + (natEnc p.2).length) * maxPushCount M.tm +
        14 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12 :=
  tmNatMul_spaceOf_le M p

/-! ## Section 2: Combinator Cost Helpers & `nat5Enc` -/

/-- Encoding for 5-tuples `((a, n), (μ, (ν, u)))` used by `tmStrongProbablePrime`. -/
abbrev nat5Enc : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → List Bool :=
  pairBitEnc nat2Enc nat3Enc

private lemma ba_nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma ba_nat3Enc_length (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma ba_nat4Enc_length (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

private lemma ba_nat5Enc_length (p : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) :
    (nat5Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + 2 * (natEnc p.2.2.1).length + (natEnc p.2.2.2).length + 10 := by
  simp only [nat5Enc, nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma ba_comp_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 18 * l := by
  rw [tm2Spec_comp_timeOf]; omega

private lemma ba_comp_s {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ l : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s₁ + s₂ + 2 * l := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

private lemma ba_pair_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 22 * l := by
  rw [tm2Spec_pair_timeOf]; omega

private lemma ba_pair_s {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ l : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s₁ + s₂ + 3 * l := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

private lemma ba_cond_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {t0 t1 l : ℕ} (h0 : M_test.timeOf a ≤ t0)
    (h1 : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ t1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ 2 * t0 + 2 * t1 + 20 * l := by
  rw [tm2Spec_cond_timeOf]; omega

private lemma ba_cond_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {s0 s1 l : ℕ} (h0 : M_test.spaceOf a ≤ s0)
    (h1 : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ s1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ s0 + s1 + 3 * l := by
  have := tm2Spec_cond_spaceOf_le M_test M_t M_f a; omega

private lemma ba_natEnc_length_succ_le (n : ℕ) : (natEnc (n + 1)).length ≤ (natEnc n).length + 1 := by
  have h := natEnc_length_add_le n 1; rw [natEnc_length_one] at h
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_zero, natEnc_length_one]
  · have hpos : 0 < (natEnc n).length := natEnc_length_pos_iff.mpr hn; omega

private noncomputable def baIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

private lemma baIsZero_cost (n : ℕ) :
    baIsZero.timeOf n ≤ 500 * ((natEnc n).length + 1) ∧
    baIsZero.spaceOf n ≤ 60 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  dsimp only [baIsZero]
  constructor
  · have hp := ba_pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (ba_comp_t _ tmNatEq n hp (tmNatEq_timeOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_zero, L]; omega
  · have hp := ba_pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (ba_comp_s _ tmNatEq n hp (tmNatEq_spaceOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_zero, L]; omega

private noncomputable def baSucc : TM2Spec natEnc natEnc (fun n => n + 1) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma baSucc_cost (n : ℕ) :
    baSucc.timeOf n ≤ 650 * ((natEnc n).length + 1) ∧
    baSucc.spaceOf n ≤ 80 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  have hS := ba_natEnc_length_succ_le n
  dsimp only [baSucc, TM2Spec.weaken]
  constructor
  · have hp := ba_pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (ba_comp_t _ tmNatAdd n hp (tmNatAdd_timeOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hS ⊢; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_one, L]; omega
  · have hp := ba_pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (ba_comp_s _ tmNatAdd n hp (tmNatAdd_spaceOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hS ⊢; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_one, L]; omega

private noncomputable def baPred : TM2Spec natEnc natEnc (fun n => n - 1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub

private lemma baPred_cost (n : ℕ) :
    baPred.timeOf n ≤ 650 * ((natEnc n).length + 1) ∧
    baPred.spaceOf n ≤ 80 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  have hP := natEnc_length_sub_le n 1
  dsimp only [baPred]
  constructor
  · have hp := ba_pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (ba_comp_t _ tmNatSub n hp (tmNatSub_timeOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hP ⊢; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_one, L]; omega
  · have hp := ba_pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (ba_comp_s _ tmNatSub n hp (tmNatSub_spaceOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hP ⊢; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_one, L]; omega

private noncomputable def baProj4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def baProj4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def baProj4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def baProj4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma baProj4_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    baProj4_1.timeOf p ≤ 400 * L ∧ baProj4_1.spaceOf p ≤ 80 * L ∧
    baProj4_2.timeOf p ≤ 400 * L ∧ baProj4_2.spaceOf p ≤ 80 * L ∧
    baProj4_3.timeOf p ≤ 400 * L ∧ baProj4_3.spaceOf p ≤ 80 * L ∧
    baProj4_4.timeOf p ≤ 400 * L ∧ baProj4_4.spaceOf p ≤ 80 * L := by
  intro L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [baProj4_1]
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_1]
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_2]
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_2]
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_3]
    refine le_trans (ba_comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_3]
    refine le_trans (ba_comp_s (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_4]
    refine le_trans (ba_comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj4_4]
    refine le_trans (ba_comp_s (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [ba_nat4Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, L]; omega

private noncomputable def baProj5_1 : TM2Spec nat5Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def baProj5_2 : TM2Spec nat5Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def baProj5_3 : TM2Spec nat5Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.fst natEnc nat2Enc)
private noncomputable def baProj5_4 : TM2Spec nat5Enc natEnc (fun p => p.2.2.1) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
private noncomputable def baProj5_5 : TM2Spec nat5Enc natEnc (fun p => p.2.2.2) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)

private lemma baProj5_cost (p : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) :
    let L := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length +
      (natEnc p.2.2.1).length + (natEnc p.2.2.2).length + 1
    baProj5_1.timeOf p ≤ 1600 * L ∧ baProj5_1.spaceOf p ≤ 200 * L ∧
    baProj5_2.timeOf p ≤ 1600 * L ∧ baProj5_2.spaceOf p ≤ 200 * L ∧
    baProj5_3.timeOf p ≤ 1600 * L ∧ baProj5_3.spaceOf p ≤ 200 * L ∧
    baProj5_4.timeOf p ≤ 1600 * L ∧ baProj5_4.spaceOf p ≤ 200 * L ∧
    baProj5_5.timeOf p ≤ 1600 * L ∧ baProj5_5.spaceOf p ≤ 200 * L := by
  intro L
  have hSnd_t : (TM2Spec.snd nat2Enc nat3Enc).timeOf p ≤ 60 * L := by
    simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  have hSnd_s : (TM2Spec.snd nat2Enc nat3Enc).spaceOf p ≤ 40 * L := by
    simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  have hSnd2_t : (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)).timeOf p ≤ 500 * L := by
    refine le_trans (ba_comp_t (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc) p hSnd_t le_rfl (l := 18 * L)
      (by simp only [ba_nat5Enc_length, ba_nat3Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, L]; omega
  have hSnd2_s : (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)).spaceOf p ≤ 100 * L := by
    refine le_trans (ba_comp_s (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc) p hSnd_s le_rfl (l := 18 * L)
      (by simp only [ba_nat5Enc_length, ba_nat3Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, L]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [baProj5_1]
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  · dsimp only [baProj5_1]
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  · dsimp only [baProj5_2]
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  · dsimp only [baProj5_2]
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  · dsimp only [baProj5_3]
    refine le_trans (ba_comp_t (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.fst natEnc nat2Enc) p hSnd_t le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat3Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj5_3]
    refine le_trans (ba_comp_s (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.fst natEnc nat2Enc) p hSnd_s le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat3Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length, L]; omega
  · dsimp only [baProj5_4]
    refine le_trans (ba_comp_t _ (TM2Spec.fst natEnc natEnc) p hSnd2_t le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, L]; omega
  · dsimp only [baProj5_4]
    refine le_trans (ba_comp_s _ (TM2Spec.fst natEnc natEnc) p hSnd2_s le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, L]; omega
  · dsimp only [baProj5_5]
    refine le_trans (ba_comp_t _ (TM2Spec.snd natEnc natEnc) p hSnd2_t le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, L]; omega
  · dsimp only [baProj5_5]
    refine le_trans (ba_comp_s _ (TM2Spec.snd natEnc natEnc) p hSnd2_s le_rfl (l := 20 * L)
      (by simp only [ba_nat5Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, L]; omega

/-! ## Section 3: `O(L)`-Time Guided Right Shift `tmDropLenBits` -/

lemma natEnc_div_two_pow (x k : ℕ) : natEnc (x / 2 ^ k) = (natEnc x).drop k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ih (x / 2), natEnc_div_two]
    cases natEnc x <;> simp

private inductive DropK | kIn | kTmp | kX | kOut deriving DecidableEq
private instance : Fintype DropK where
  elems := {.kIn, .kTmp, .kX, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def dropΓ : DropK → Type := fun _ => Bool
private abbrev Dropσ := Option Bool × Option Bool × Bool

private def dropSl : Slot Dropσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma drop_storeWorkSpace (st : Store dropΓ Dropσ) :
    storeWorkSpace DropK.kIn DropK.kOut st =
      (st.stk DropK.kTmp).length + (st.stk DropK.kX).length := by
  have hfilt : (Finset.univ.filter (fun k : DropK => k ≠ DropK.kIn ∧ k ≠ DropK.kOut)) =
      {.kTmp, .kX} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]

private def dropPopPair : Action dropΓ Dropσ :=
  .pop .kIn (fun v o => (v.1, o, v.2.2))
    (.pop .kIn (fun v o => (o, none, !(v.2.1.getD true)))
      (.branch (fun v => v.2.2)
        (.push .kTmp (fun v => v.1.getD false) (.load (fun _ => (none, none, true)) .done))
        (.load (fun _ => (none, none, false)) .done)))

private lemma dropPopPairLoop_spec (body : Unit → Prog Unit dropΓ Dropσ)
    (l1 l2 acc : List Bool) (B : ℕ) (hB : l1.length + acc.length ≤ B) :
    RunsWithin DropK.kIn DropK.kOut body
      (.loop (fun v => v.2.2) (.act dropPopPair))
      ⟨(none, none, true), fun k => match k with
        | .kIn => doubleBits l1 ++ [true, false] ++ l2 | .kTmp => acc | _ => []⟩
      (2 * l1.length + 3) 0 B
      ⟨(none, none, false), fun k => match k with
        | .kIn => l2 | .kTmp => l1.reverse ++ acc | _ => []⟩ := by
  induction l1 generalizing acc with
  | nil =>
    let stIn : Store dropΓ Dropσ := ⟨(none, none, true), fun k => match k with
      | .kIn => [true, false] ++ l2 | .kTmp => acc | _ => []⟩
    let stOut : Store dropΓ Dropσ := ⟨(none, none, false), fun k => match k with
      | .kIn => l2 | .kTmp => acc | _ => []⟩
    have hrun : dropPopPair.run stIn = stOut := by
      dsimp only [dropPopPair, Action.run, stIn]
      simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin DropK.kIn DropK.kOut body (.act dropPopPair) stIn 1 0 B stOut := by
      rw [← hrun]; exact RunsWithin.act_le _ stIn
        (by rw [drop_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
        (by rw [hrun, drop_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
    have r2 : RunsWithin DropK.kIn DropK.kOut body (.loop (fun v => v.2.2) (.act dropPopPair)) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [drop_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
    simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 r2).mono
      (by simp) (by simp) (by simp)
  | cons b bs ih =>
    let stIn : Store dropΓ Dropσ := ⟨(none, none, true), fun k => match k with
      | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ l2) | .kTmp => acc | _ => []⟩
    let stNext : Store dropΓ Dropσ := ⟨(none, none, true), fun k => match k with
      | .kIn => doubleBits bs ++ [true, false] ++ l2 | .kTmp => b :: acc | _ => []⟩
    have hrun : dropPopPair.run stIn = stNext := by
      dsimp only [dropPopPair, Action.run, stIn]
      simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin DropK.kIn DropK.kOut body (.act dropPopPair) stIn 1 0 B stNext := by
      rw [← hrun]; exact RunsWithin.act_le _ stIn
        (by rw [drop_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
        (by rw [hrun, drop_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
    have rRest := ih (b :: acc) (by simp at hB ⊢; omega)
    have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ] at rRest
    simpa [doubleBits, List.cons_append, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)

private def dropSyncStep : Action dropΓ Dropσ :=
  .pop .kIn (fun _ o => (none, none, o.isSome))
    (.branch (fun v => v.2.2)
      (.pop .kX (fun _ _ => (none, none, true)) .done)
      (.load (fun _ => (none, none, false)) .done))

private lemma dropSyncLoop_spec (body : Unit → Prog Unit dropΓ Dropσ) (B : ℕ) :
    ∀ (lg lx : List Bool), lx.length ≤ B →
      RunsWithin DropK.kIn DropK.kOut body
        (.loop (fun v => v.2.2) (.act dropSyncStep))
        ⟨(none, none, true), fun k => match k with | .kIn => lg | .kX => lx | _ => []⟩
        (2 * lg.length + 3) 0 B
        ⟨(none, none, false), fun k => match k with | .kX => lx.drop lg.length | _ => []⟩ := by
  intro lg
  induction lg with
  | nil =>
    intro lx hB
    let stIn : Store dropΓ Dropσ := ⟨(none, none, true), fun k => match k with | .kX => lx | _ => []⟩
    let stOut : Store dropΓ Dropσ := ⟨(none, none, false), fun k => match k with | .kX => lx | _ => []⟩
    have hrun : dropSyncStep.run stIn = stOut := by
      dsimp only [dropSyncStep, Action.run, stIn]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin DropK.kIn DropK.kOut body (.act dropSyncStep) stIn 1 0 B stOut := by
      rw [← hrun]; exact RunsWithin.act_le _ stIn
        (by rw [drop_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
        (by rw [hrun, drop_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
    have r2 : RunsWithin DropK.kIn DropK.kOut body (.loop (fun v => v.2.2) (.act dropSyncStep)) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [drop_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
    have hstIn : (⟨(none, none, true), fun k => match k with | .kIn => [] | .kX => lx | _ => []⟩ : Store dropΓ Dropσ) = stIn := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    rw [hstIn]
    simpa [stOut] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 r2).mono (by simp) (by simp) (by simp)
  | cons g gs ih =>
    intro lx hB
    let stIn : Store dropΓ Dropσ := ⟨(none, none, true), fun k => match k with | .kIn => g :: gs | .kX => lx | _ => []⟩
    let stNext : Store dropΓ Dropσ := ⟨(none, none, true), fun k => match k with | .kIn => gs | .kX => lx.tail | _ => []⟩
    have hrun : dropSyncStep.run stIn = stNext := by
      dsimp only [dropSyncStep, Action.run, stIn]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin DropK.kIn DropK.kOut body (.act dropSyncStep) stIn 1 0 B stNext := by
      rw [← hrun]; exact RunsWithin.act_le _ stIn
        (by rw [drop_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
        (by rw [hrun, drop_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
    have rRest := ih lx.tail (by simp; omega)
    have hdrop : lx.tail.drop gs.length = lx.drop (g :: gs).length := by
      cases lx <;> simp
    rw [hdrop] at rRest
    simpa [stIn] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)

/-- **`O(|x| + |guide|)`-time guided right shift**: computes `(x, guide) ↦ x / 2 ^ (natEnc guide).length`
by popping exactly `(natEnc guide).length` LSBs off `natEnc x` in a single linear pass! -/
noncomputable def tmDropLenBits :
    TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 / 2 ^ (natEnc p.2).length) := by
  let prog : Prog Unit dropΓ Dropσ :=
    .seq (.act (.load (fun _ => (none, none, true)) .done))
    (.seq (.loop (fun v => v.2.2) (.act dropPopPair))
    (.seq (transferMapStackProg DropK.kTmp DropK.kX _root_.id dropSl)
    (.seq (.act (.load (fun _ => (none, none, true)) .done))
    (.seq (.loop (fun v => v.2.2) (.act dropSyncStep))
    (.seq (transferMapStackProg DropK.kX DropK.kTmp _root_.id dropSl)
          (transferMapStackProg DropK.kTmp DropK.kOut _root_.id dropSl))))))
  refine TM2Spec.of_stackProg (K := DropK) (Γ := dropΓ) (σ := Dropσ) (P := Unit)
    nat2Enc natEnc (fun p : ℕ × ℕ => p.1 / 2 ^ (natEnc p.2).length)
    .kIn .kOut (none, none, false) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial, ⟨⟨trivial, trivial⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial, ⟨⟨by decide, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩)
    (fun p => 8 * (natEnc p.1).length + 2 * (natEnc p.2).length + 14)
    0
    (fun p => (natEnc p.1).length)
    (fun p => ?_)
  set lx := natEnc p.1; set lg := natEnc p.2
  set lres := lx.drop lg.length
  have hlres_eq : lres = natEnc (p.1 / 2 ^ lg.length) := (natEnc_div_two_pow p.1 lg.length).symm
  have hlres_le : lres.length ≤ lx.length := by simp [lres]
  let s0 : Store dropΓ Dropσ :=
    ⟨(none, none, false), fun k => match k with | .kIn => doubleBits lx ++ [true, false] ++ lg | _ => []⟩
  let s1 : Store dropΓ Dropσ :=
    ⟨(none, none, true), fun k => match k with | .kIn => doubleBits lx ++ [true, false] ++ lg | _ => []⟩
  let s2 : Store dropΓ Dropσ :=
    ⟨(none, none, false), fun k => match k with | .kIn => lg | .kTmp => lx.reverse | _ => []⟩
  let s3 : Store dropΓ Dropσ :=
    ⟨(none, none, false), fun k => match k with | .kIn => lg | .kX => lx | _ => []⟩
  let s4 : Store dropΓ Dropσ :=
    ⟨(none, none, true), fun k => match k with | .kIn => lg | .kX => lx | _ => []⟩
  let s5 : Store dropΓ Dropσ :=
    ⟨(none, none, false), fun k => match k with | .kX => lres | _ => []⟩
  let s6 : Store dropΓ Dropσ :=
    ⟨(none, none, false), fun k => match k with | .kTmp => lres.reverse | _ => []⟩
  let s7 : Store dropΓ Dropσ :=
    ⟨(none, none, false), fun k => match k with | .kOut => lres | _ => []⟩
  have hs0 : initStore DropK.kIn ((none, none, false) : Dropσ) ((nat2Enc p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [nat2Enc, pairBitEnc, lx, lg]
  have hs7 : s7 = haltStore DropK.kOut ((none, none, false) : Dropσ) ((natEnc (p.1 / 2 ^ lg.length)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [hlres_eq]
  have r0 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog) (.act (.load (fun _ => (none, none, true)) .done))
      s0 1 0 lx.length s1 :=
    RunsWithin.act_le _ s0 (by rw [drop_storeWorkSpace]; simp [s0]) (by change storeWorkSpace _ _ s1 ≤ _; rw [drop_storeWorkSpace]; simp [s1])
  have r1 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog) (.loop (fun v => v.2.2) (.act dropPopPair))
      s1 (2 * lx.length + 3) 0 lx.length s2 := by
    have hr := dropPopPairLoop_spec (fun _ => prog) lx lg [] lx.length (by simp)
    have hs1' : s1 = ⟨(none, none, true), fun k => match k with
        | .kIn => doubleBits lx ++ [true, false] ++ lg | .kTmp => [] | _ => []⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    have hs2' : (⟨(none, none, false), fun k => match k with
        | .kIn => lg | .kTmp => lx.reverse ++ [] | _ => []⟩ : Store dropΓ Dropσ) = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
    rw [hs1']; exact runsWithin_congr_end hr hs2'
  have r2 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog)
      (transferMapStackProg DropK.kTmp DropK.kX _root_.id dropSl) s2 (2 * lx.length + 2) 0 lx.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := DropK.kIn) (k₁ := DropK.kOut) (body := fun _ => prog)
      DropK.kTmp DropK.kX (by decide) _root_.id dropSl s2
    have hws2 : storeWorkSpace DropK.kIn DropK.kOut s2 = lx.length := by rw [drop_storeWorkSpace]; simp [s2]
    have hlen2 : (s2.stk DropK.kTmp).length = lx.length := by simp [s2]
    have hcond : (DropK.kTmp ≠ DropK.kIn ∧ DropK.kTmp ≠ DropK.kOut) ∨ DropK.kX = DropK.kIn ∨ DropK.kX = DropK.kOut := .inl (by decide)
    simp only [hcond, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog) (.act (.load (fun _ => (none, none, true)) .done))
      s3 1 0 lx.length s4 :=
    RunsWithin.act_le _ s3 (by rw [drop_storeWorkSpace]; simp [s3]) (by change storeWorkSpace _ _ s4 ≤ _; rw [drop_storeWorkSpace]; simp [s4])
  have r4 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog) (.loop (fun v => v.2.2) (.act dropSyncStep))
      s4 (2 * lg.length + 3) 0 lx.length s5 :=
    dropSyncLoop_spec (fun _ => prog) lx.length lg lx le_rfl
  have r5 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog)
      (transferMapStackProg DropK.kX DropK.kTmp _root_.id dropSl) s5 (2 * lres.length + 2) 0 lx.length s6 := by
    have hr := transferMapStackProg_spec (k₀ := DropK.kIn) (k₁ := DropK.kOut) (body := fun _ => prog)
      DropK.kX DropK.kTmp (by decide) _root_.id dropSl s5
    have hws5 : storeWorkSpace DropK.kIn DropK.kOut s5 = lres.length := by rw [drop_storeWorkSpace]; simp [s5]
    have hlen5 : (s5.stk DropK.kX).length = lres.length := rfl
    have hcond : (DropK.kX ≠ DropK.kIn ∧ DropK.kX ≠ DropK.kOut) ∨ DropK.kTmp = DropK.kIn ∨ DropK.kTmp = DropK.kOut := .inl (by decide)
    simp only [hcond, ↓reduceIte, add_zero, hws5, hlen5] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hlres_le) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s5, Function.update]
  have r6 : RunsWithin DropK.kIn DropK.kOut (fun _ => prog)
      (transferMapStackProg DropK.kTmp DropK.kOut _root_.id dropSl) s6 (2 * lres.length + 2) 0 lx.length s7 := by
    have hr := transferMapStackProg_spec (k₀ := DropK.kIn) (k₁ := DropK.kOut) (body := fun _ => prog)
      DropK.kTmp DropK.kOut (by decide) _root_.id dropSl s6
    have hws6 : storeWorkSpace DropK.kIn DropK.kOut s6 = lres.length := by rw [drop_storeWorkSpace]; simp [s6]
    have hlen6 : (s6.stk DropK.kTmp).length = lres.length := by simp [s6]
    simp only [or_true, ↓reduceIte, add_zero, hws6, hlen6] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hlres_le) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, Function.update]
  rw [hs0, ← hs7]
  exact (r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6)))))).mono (by omega) (by simp) (by simp)

theorem tmDropLenBits_timeOf_le (p : ℕ × ℕ) :
    tmDropLenBits.timeOf p ≤ 8 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 16 := by
  change 8 * (natEnc p.1).length + 2 * (natEnc p.2).length + 14 + 2 ≤ _; omega

theorem tmDropLenBits_spaceOf_le (p : ℕ × ℕ) :
    tmDropLenBits.spaceOf p ≤ 4 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 := by
  change (natEnc p.1).length + 0 + 1 + (nat2Enc p).length +
    (natEnc (p.1 / 2 ^ (natEnc p.2).length)).length ≤ _
  have h1 := natEnc_length_div_le p.1 (2 ^ (natEnc p.2).length)
  rw [ba_nat2Enc_length]; omega

/-! ## Section 4: Amortized Linear-Time `tmNatPow2 : k ↦ 2 ^ k` -/

lemma natEnc_two_pow (k : ℕ) : natEnc (2 ^ k) = List.replicate k false ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ', natEnc_two_mul (by positivity), ih, List.replicate_succ, List.cons_append]

private def decBits : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: decBits bs

private def decFlips : List Bool → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: bs => decFlips bs + 1

private def countFalses : List Bool → ℕ
  | [] => 0
  | true :: bs => countFalses bs
  | false :: bs => countFalses bs + 1

private lemma decFlips_add_countFalses (l : List Bool) :
    decFlips l + countFalses (decBits l) ≤ countFalses l + 1 := by
  induction l with
  | nil => simp [decFlips, decBits, countFalses]
  | cons b bs ih =>
    cases b with
    | false => simp [decFlips, decBits, countFalses]; omega
    | true =>
      cases bs with
      | nil => simp [decFlips, decBits, countFalses]
      | cons b' bs' => simp [decFlips, decBits, countFalses]

private lemma countFalses_le_length (l : List Bool) : countFalses l ≤ l.length := by
  induction l with
  | nil => simp [countFalses]
  | cons b bs ih => cases b <;> simp [countFalses] <;> omega

private lemma decBits_natEnc {c : ℕ} (hc : 0 < c) : decBits (natEnc c) = natEnc (c - 1) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    have hne : c ≠ 0 := by omega
    rw [natEnc_cons_div_mod hne]
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · have hd_pos : 0 < c / 2 := by omega
      have hrec := ih (c / 2) (Nat.div_lt_self hc (by decide)) hd_pos
      simp only [h0, zero_ne_one, decide_false, decBits]
      rw [hrec]
      have heq : c - 1 = 2 * (c / 2 - 1) + 1 := by omega
      rw [heq, natEnc_two_mul_add_one]
    · simp only [h1, decide_true]
      by_cases h1c : c = 1
      · subst h1c; rfl
      · have hd_ne : c / 2 ≠ 0 := by omega
        have htail : natEnc (c / 2) ≠ [] := fun hz => hd_ne (natEnc_eq_nil_iff.mp hz)
        cases htl : natEnc (c / 2) with
        | nil => exact absurd htl htail
        | cons x xs =>
          simp only [decBits]
          have heq : c - 1 = 2 * (c / 2) := by omega
          rw [heq, natEnc_two_mul hd_ne, htl]

private lemma decBits_length_le (l : List Bool) : (decBits l).length ≤ l.length := by
  induction l with
  | nil => simp [decBits]
  | cons b bs ih =>
    cases b with
    | false => simp [decBits]; omega
    | true => cases bs <;> simp [decBits]

private inductive Pow2K | kIn | kCnt | kTmp | kOut deriving DecidableEq
private instance : Fintype Pow2K where
  elems := {.kIn, .kCnt, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def pow2Γ : Pow2K → Type := fun _ => Bool
private abbrev Pow2σ := Option Bool × Bool × Bool

private def pow2Sl : Slot Pow2σ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma pow2_storeWorkSpace (st : Store pow2Γ Pow2σ) :
    storeWorkSpace Pow2K.kIn Pow2K.kOut st =
      (st.stk Pow2K.kCnt).length + (st.stk Pow2K.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : Pow2K => k ≠ Pow2K.kIn ∧ k ≠ Pow2K.kOut)) =
      {.kCnt, .kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]

private def pow2DecStep : Action pow2Γ Pow2σ :=
  .pop .kCnt (fun v o => (o, v.2))
    (.branch (fun v => v.1 == some false)
      (.push .kTmp (fun _ => true) (.load (fun v => (none, v.2.1, true)) .done))
      (.peek .kCnt (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push .kCnt (fun _ => false) (.load (fun v => (none, v.2.1, false)) .done))
          (.load (fun v => (none, v.2.1, false)) .done))))

private lemma pow2DecLoop_spec (body : Unit → Prog Unit pow2Γ Pow2σ) (B : ℕ) :
    ∀ (l out tmp : List Bool) (_hl : ∀ h : l ≠ [], l.getLast h = true),
      l ≠ [] → l.length + tmp.length ≤ B →
      RunsWithin Pow2K.kIn Pow2K.kOut body
        (.loop (fun v => v.2.2) (.act pow2DecStep))
        ⟨(none, true, true), fun k => match k with | .kCnt => l | .kTmp => tmp | .kOut => out | _ => []⟩
        (2 * decFlips l + 3) 0 B
        ⟨(none, true, false), fun k => match k with
          | .kCnt => (decBits l).drop (decFlips l)
          | .kTmp => List.replicate (decFlips l) true ++ tmp
          | .kOut => out
          | _ => []⟩ := by
  intro l
  induction l with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons b bs ih =>
    intro out tmp hlast _ hB
    cases b with
    | true =>
      cases bs with
      | nil =>
        let stIn : Store pow2Γ Pow2σ := ⟨(none, true, true), fun k => match k with | .kCnt => [true] | .kTmp => tmp | .kOut => out | _ => []⟩
        let stOut : Store pow2Γ Pow2σ := ⟨(none, true, false), fun k => match k with | .kCnt => [] | .kTmp => tmp | .kOut => out | _ => []⟩
        have hrun : pow2DecStep.run stIn = stOut := by
          dsimp only [pow2DecStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin Pow2K.kIn Pow2K.kOut body (.act pow2DecStep) stIn 1 0 B stOut := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn
            (by rw [pow2_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, pow2_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        have r2 : RunsWithin Pow2K.kIn Pow2K.kOut body (.loop (fun v => v.2.2) (.act pow2DecStep)) stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [pow2_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        simpa [decFlips, decBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b' bs' =>
        let stIn : Store pow2Γ Pow2σ := ⟨(none, true, true), fun k => match k with | .kCnt => true :: b' :: bs' | .kTmp => tmp | .kOut => out | _ => []⟩
        let stOut : Store pow2Γ Pow2σ := ⟨(none, true, false), fun k => match k with | .kCnt => false :: b' :: bs' | .kTmp => tmp | .kOut => out | _ => []⟩
        have hrun : pow2DecStep.run stIn = stOut := by
          dsimp only [pow2DecStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin Pow2K.kIn Pow2K.kOut body (.act pow2DecStep) stIn 1 0 B stOut := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn
            (by rw [pow2_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, pow2_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        have r2 : RunsWithin Pow2K.kIn Pow2K.kOut body (.loop (fun v => v.2.2) (.act pow2DecStep)) stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [pow2_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        simpa [decFlips, decBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 r2).mono (by simp) (by simp) (by simp)
    | false =>
      have hbs_ne : bs ≠ [] := by
        intro hnil; subst hnil
        have h := hlast (by simp); simp at h
      have hbs_last : ∀ h : bs ≠ [], bs.getLast h = true := fun h => by
        have h1 := hlast (by simp)
        rwa [List.getLast_cons h] at h1
      let stIn : Store pow2Γ Pow2σ := ⟨(none, true, true), fun k => match k with | .kCnt => false :: bs | .kTmp => tmp | .kOut => out | _ => []⟩
      let stNext : Store pow2Γ Pow2σ := ⟨(none, true, true), fun k => match k with | .kCnt => bs | .kTmp => true :: tmp | .kOut => out | _ => []⟩
      have hrun : pow2DecStep.run stIn = stNext := by
        dsimp only [pow2DecStep, Action.run, stIn]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin Pow2K.kIn Pow2K.kOut body (.act pow2DecStep) stIn 1 0 B stNext := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn
          (by rw [pow2_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
          (by rw [hrun, pow2_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
      have rRest := ih out (true :: tmp) hbs_last hbs_ne (by simp at hB ⊢; omega)
      have hrep : List.replicate (decFlips bs) true ++ (true :: tmp) =
          List.replicate (decFlips bs + 1) true ++ tmp := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have hdrop : (decBits (false :: bs)).drop (decFlips (false :: bs)) = (decBits bs).drop (decFlips bs) := rfl
      rw [hrep, ← hdrop] at rRest
      simpa [decFlips, stIn] using (RunsWithin.loop_true (f := fun v => v.2.2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)

private lemma replicate_true_append_drop_decBits (l : List Bool) :
    List.replicate (decFlips l) true ++ (decBits l).drop (decFlips l) = decBits l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => cases bs <;> rfl
    | false =>
      simp only [decFlips, decBits, List.drop_succ_cons]
      rw [List.replicate_succ, List.cons_append, ih]

/-- Amortized **linear-time** power of two `k ↦ 2 ^ k` (`natEnc (2 ^ k) = replicate k false ++ [true]`),
running in `O(k + 1)` time and `O(k + 1)` space! -/
noncomputable def tmNatPow2 : TM2Spec natEnc natEnc (fun k => 2 ^ k) := by
  let peekCntAct : Action pow2Γ Pow2σ :=
    .peek .kCnt (fun _ o => (none, o.isSome, o.isSome)) .done
  let outerBody : Prog Unit pow2Γ Pow2σ :=
    .seq (.loop (fun v => v.2.2) (.act pow2DecStep))
    (.seq (transferMapStackProg Pow2K.kTmp Pow2K.kCnt _root_.id pow2Sl)
    (.seq (.act (.push .kOut (fun _ => false) .done))
          (.act peekCntAct)))
  let prog : Prog Unit pow2Γ Pow2σ :=
    .seq (transferMapStackProg Pow2K.kIn Pow2K.kTmp _root_.id pow2Sl)
    (.seq (transferMapStackProg Pow2K.kTmp Pow2K.kCnt _root_.id pow2Sl)
    (.seq (.act (.push .kOut (fun _ => true) .done))
    (.seq (.act peekCntAct)
          (.loop (fun v => v.2.1) outerBody))))
  refine TM2Spec.of_stackProg (K := Pow2K) (Γ := pow2Γ) (σ := Pow2σ) (P := Unit)
    natEnc natEnc (fun k => 2 ^ k) .kIn .kOut (none, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨by decide, trivial⟩, ⟨trivial,
      ⟨⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
       ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨⟨by decide, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
    (fun _ => ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial, ⟨trivial,
      ⟨⟨by decide, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
       ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩)
    (fun k => 16 * k + 8 * (natEnc k).length + 14)
    0
    (fun k => (natEnc k).length)
    (fun k => ?_)
  set lk := natEnc k
  have houter : ∀ (c : ℕ) (out : List Bool), (natEnc c).length ≤ lk.length →
      RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.1) outerBody)
        ⟨(none, decide (c ≠ 0), decide (c ≠ 0)), fun s => match s with | .kCnt => natEnc c | .kOut => out | _ => []⟩
        (16 * c + 4 * countFalses (natEnc c) + 1) 0 lk.length
        ⟨(none, false, false), fun s => match s with | .kOut => List.replicate c false ++ out | _ => []⟩ := by
    intro c
    induction c with
    | zero =>
      intro out _
      have h0 : (⟨(none, decide (0 ≠ 0), decide (0 ≠ 0)), fun s => match s with | .kCnt => natEnc 0 | .kOut => out | _ => []⟩ : Store pow2Γ Pow2σ) =
          ⟨(none, false, false), fun s => match s with | .kOut => List.replicate 0 false ++ out | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext s; cases s <;> simp [natEnc_zero]
      rw [h0]
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [pow2_storeWorkSpace]; simp)
    | succ c ih =>
      intro out hlen
      have hne : natEnc (c + 1) ≠ [] := fun hz => Nat.succ_ne_zero c (natEnc_eq_nil_iff.mp hz)
      have hdec_eq : decBits (natEnc (c + 1)) = natEnc c := by simpa using decBits_natEnc (Nat.succ_pos c)
      have hlen_c : (natEnc c).length ≤ lk.length :=
        le_trans (by rw [← hdec_eq]; exact decBits_length_le _) hlen
      have hpot := decFlips_add_countFalses (natEnc (c + 1))
      rw [hdec_eq] at hpot
      let sA : Store pow2Γ Pow2σ := ⟨(none, true, true), fun s => match s with | .kCnt => natEnc (c + 1) | .kOut => out | _ => []⟩
      let sB : Store pow2Γ Pow2σ := ⟨(none, true, false), fun s => match s with
        | .kCnt => (natEnc c).drop (decFlips (natEnc (c + 1)))
        | .kTmp => List.replicate (decFlips (natEnc (c + 1))) true
        | .kOut => out
        | _ => []⟩
      let sC : Store pow2Γ Pow2σ := ⟨(none, true, false), fun s => match s with | .kCnt => natEnc c | .kOut => out | _ => []⟩
      let sD : Store pow2Γ Pow2σ := ⟨(none, true, false), fun s => match s with | .kCnt => natEnc c | .kOut => false :: out | _ => []⟩
      let sE : Store pow2Γ Pow2σ := ⟨(none, decide (c ≠ 0), decide (c ≠ 0)), fun s => match s with | .kCnt => natEnc c | .kOut => false :: out | _ => []⟩
      have rDec : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.2) (.act pow2DecStep))
          sA (2 * decFlips (natEnc (c + 1)) + 3) 0 lk.length sB := by
        have hr := pow2DecLoop_spec (fun _ => prog) lk.length (natEnc (c + 1)) out []
          (fun h => natEnc_getLast h) hne (by simp; omega)
        have hsA' : sA = ⟨(none, true, true), fun k => match k with | .kCnt => natEnc (c + 1) | .kTmp => [] | .kOut => out | _ => []⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext s; cases s <;> rfl
        have hsB' : (⟨(none, true, false), fun k => match k with
            | .kCnt => (decBits (natEnc (c + 1))).drop (decFlips (natEnc (c + 1)))
            | .kTmp => List.replicate (decFlips (natEnc (c + 1))) true ++ []
            | .kOut => out
            | _ => []⟩ : Store pow2Γ Pow2σ) = sB := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext s; cases s <;> simp [hdec_eq]
        rw [hsA']; exact runsWithin_congr_end hr hsB'
      have rBack : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (transferMapStackProg Pow2K.kTmp Pow2K.kCnt _root_.id pow2Sl)
          sB (2 * decFlips (natEnc (c + 1)) + 2) 0 lk.length sC := by
        have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
          Pow2K.kTmp Pow2K.kCnt (by decide) _root_.id pow2Sl sB
        have hlenB : (sB.stk Pow2K.kTmp).length = decFlips (natEnc (c + 1)) := by simp [sB]
        have hcond : (Pow2K.kTmp ≠ Pow2K.kIn ∧ Pow2K.kTmp ≠ Pow2K.kOut) ∨ Pow2K.kCnt = Pow2K.kIn ∨ Pow2K.kCnt = Pow2K.kOut := .inl (by decide)
        simp only [hcond, ↓reduceIte, add_zero, hlenB] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rDec.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext s; cases s <;> simp [sB, Function.update]
        rw [← hdec_eq, replicate_true_append_drop_decBits]
      have rPush : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (.act (.push .kOut (fun _ => false) .done)) sC 1 0 lk.length sD := by
        have hrun : (Action.push (Γ := pow2Γ) (σ := Pow2σ) .kOut (fun _ => false) .done).run sC = sD := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext s; cases s <;> simp [sC, Function.update]
        rw [← hrun]; exact RunsWithin.act_le _ sC
          (by rw [pow2_storeWorkSpace]; simp [sC]; omega)
          (by rw [hrun, pow2_storeWorkSpace]; simp [sD]; omega)
      have rPeek : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (.act peekCntAct) sD 1 0 lk.length sE := by
        have hhead : (natEnc c).head?.isSome = decide (c ≠ 0) := by
          cases hc : natEnc c with
          | nil => have := natEnc_eq_nil_iff.mp hc; subst this; rfl
          | cons _ _ => have : c ≠ 0 := fun h => by rw [h, natEnc_zero] at hc; cases hc
                        simp [this]
        have hrun : peekCntAct.run sD = sE := by
          refine (Store.mk.injEq ..).mpr ⟨by simp [sD, hhead], ?_⟩
          funext s; cases s <;> rfl
        rw [← hrun]; exact RunsWithin.act_le _ sD
          (by rw [pow2_storeWorkSpace]; simp [sD]; omega)
          (by rw [hrun, pow2_storeWorkSpace]; simp [sE]; omega)
      have rStep : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) outerBody
          sA (4 * decFlips (natEnc (c + 1)) + 7) 0 lk.length sE :=
        (rDec.seq (rBack.seq (rPush.seq rPeek))).mono (by omega) (by simp) (by simp)
      have rRest := ih (false :: out) hlen_c
      have hrep : List.replicate c false ++ (false :: out) = List.replicate (c + 1) false ++ out := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at rRest
      have hsA_eq : (⟨(none, decide (c + 1 ≠ 0), decide (c + 1 ≠ 0)),
          fun s => match s with | .kCnt => natEnc (c + 1) | .kOut => out | _ => []⟩ : Store pow2Γ Pow2σ) = sA := by
        simp [sA]
      rw [hsA_eq]
      refine (RunsWithin.loop_true (f := fun v => v.2.1) rfl rStep rRest).mono ?_ ?_ ?_
      · omega
      · simp
      · simp
  let s0 : Store pow2Γ Pow2σ := ⟨(none, false, false), fun s => match s with | .kIn => lk | _ => []⟩
  let s1 : Store pow2Γ Pow2σ := ⟨(none, false, false), fun s => match s with | .kTmp => lk.reverse | _ => []⟩
  let s2 : Store pow2Γ Pow2σ := ⟨(none, false, false), fun s => match s with | .kCnt => lk | _ => []⟩
  let s3 : Store pow2Γ Pow2σ := ⟨(none, false, false), fun s => match s with | .kCnt => lk | .kOut => [true] | _ => []⟩
  let s4 : Store pow2Γ Pow2σ := ⟨(none, decide (k ≠ 0), decide (k ≠ 0)), fun s => match s with | .kCnt => lk | .kOut => [true] | _ => []⟩
  let s5 : Store pow2Γ Pow2σ := ⟨(none, false, false), fun s => match s with | .kOut => List.replicate k false ++ [true] | _ => []⟩
  have hs0 : initStore Pow2K.kIn ((none, false, false) : Pow2σ) (lk.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext s; cases s <;> simp
  have hs5 : s5 = haltStore Pow2K.kOut ((none, false, false) : Pow2σ) ((natEnc (2 ^ k)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext s; cases s <;> simp [natEnc_two_pow]
  have r1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (transferMapStackProg Pow2K.kIn Pow2K.kTmp _root_.id pow2Sl) s0 (2 * lk.length + 2) 0 lk.length s1 := by
    have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kIn Pow2K.kTmp (by decide) _root_.id pow2Sl s0
    have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut s0 = 0 := by rw [pow2_storeWorkSpace]; rfl
    have hlen0 : (s0.stk Pow2K.kIn).length = lk.length := rfl
    have hcond : ¬ ((Pow2K.kIn ≠ Pow2K.kIn ∧ Pow2K.kIn ≠ Pow2K.kOut) ∨ Pow2K.kTmp = Pow2K.kIn ∨ Pow2K.kTmp = Pow2K.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen0] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext s; cases s <;> simp [s0, Function.update]
  have r2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (transferMapStackProg Pow2K.kTmp Pow2K.kCnt _root_.id pow2Sl) s1 (2 * lk.length + 2) 0 lk.length s2 := by
    have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kTmp Pow2K.kCnt (by decide) _root_.id pow2Sl s1
    have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut s1 = lk.length := by rw [pow2_storeWorkSpace]; simp [s1]
    have hlen1 : (s1.stk Pow2K.kTmp).length = lk.length := by simp [s1]
    have hcond : (Pow2K.kTmp ≠ Pow2K.kIn ∧ Pow2K.kTmp ≠ Pow2K.kOut) ∨ Pow2K.kCnt = Pow2K.kIn ∨ Pow2K.kCnt = Pow2K.kOut := .inl (by decide)
    simp only [hcond, ↓reduceIte, add_zero, hws1, hlen1] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext s; cases s <;> simp [s1, Function.update]
  have r3 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (.act (.push .kOut (fun _ => true) .done)) s2 1 0 lk.length s3 := by
    have hrun : (Action.push (Γ := pow2Γ) (σ := Pow2σ) .kOut (fun _ => true) .done).run s2 = s3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext s; cases s <;> simp [s2, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s2
      (by rw [pow2_storeWorkSpace]; simp [s2])
      (by rw [hrun, pow2_storeWorkSpace]; simp [s3])
  have r4 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act peekCntAct) s3 1 0 lk.length s4 := by
    have hhead : lk.head?.isSome = decide (k ≠ 0) := by
      cases hk : natEnc k with
      | nil => have := natEnc_eq_nil_iff.mp hk; subst this; simp [lk, natEnc_zero]
      | cons _ _ =>
        have hne : k ≠ 0 := fun h => by rw [h, natEnc_zero] at hk; cases hk
        simp [lk, hk, hne]
    have hrun : peekCntAct.run s3 = s4 := by
      refine (Store.mk.injEq ..).mpr ⟨by simp [s3, hhead], ?_⟩
      funext s; cases s <;> rfl
    rw [← hrun]; exact RunsWithin.act_le _ s3
      (by rw [pow2_storeWorkSpace]; simp [s3])
      (by rw [hrun, pow2_storeWorkSpace]; simp [s4])
  have r5 := houter k [true] le_rfl
  have hcf : countFalses (natEnc k) ≤ lk.length := countFalses_le_length (natEnc k)
  rw [hs0, ← hs5]
  exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)

theorem tmNatPow2_timeOf_le (k : ℕ) :
    tmNatPow2.timeOf k ≤ 24 * (k + 1) := by
  change 16 * k + 8 * (natEnc k).length + 14 + 2 ≤ _
  have := natEnc_length_le_self k; omega

theorem tmNatPow2_spaceOf_le (k : ℕ) :
    tmNatPow2.spaceOf k ≤ 3 * (k + 1) := by
  change (natEnc k).length + 0 + 1 + (natEnc k).length + (natEnc (2 ^ k)).length ≤ _
  rw [natEnc_two_pow, List.length_append, List.length_replicate, List.length_singleton]
  have := natEnc_length_le_self k; omega

/-! ## Section 5: Barrett Reciprocal `tmBarrettRecip` & Barrett Multiplication `tmBarrettMulMod` -/

/-- Barrett reciprocal `μ(n) := ⌊2^(2L) / n⌋` where `L = (natEnc n).length` (and `0` for `n = 0`). -/
def barrettRecip (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2 ^ (2 * (natEnc n).length) / n

lemma barrettRecip_length_le (n : ℕ) :
    (natEnc (barrettRecip n)).length ≤ (natEnc n).length + 2 := by
  unfold barrettRecip
  by_cases hn : n = 0
  · simp [hn, natEnc_length_zero]
  · simp only [hn, ↓reduceIte]
    set L := (natEnc n).length
    have hLpos : 1 ≤ L := natEnc_length_pos_iff.mpr hn
    have hlow : 2 ^ (L - 1) ≤ n := two_pow_natEnc_length_sub_one_le hn
    have hdiv : 2 ^ (2 * L) / n ≤ 2 ^ (L + 1) := by
      refine Nat.div_le_of_le_mul ?_
      have h1 : 2 ^ (2 * L) = 2 ^ (L - 1) * 2 ^ (L + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1]
      exact Nat.mul_le_mul_right _ hlow
    have hlt : 2 ^ (2 * L) / n < 2 ^ (L + 2) :=
      lt_of_le_of_lt hdiv (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [natEnc_length]; exact Nat.size_le.mpr hlt

/-- Computes `barrettRecip n = ⌊2^(2L) / n⌋` ONCE in `O((L + 1)^2)` time and `O(L + 1)` space. -/
noncomputable def tmBarrettRecip : TM2Spec natEnc natEnc barrettRecip :=
  let mPow := TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2
  let mDiv := TM2Spec.comp (TM2Spec.pair mPow (TM2Spec.id natEnc)) tmNatDiv
  let mRaw := TM2Spec.cond baIsZero (TM2Spec.const natEnc natEnc 0) mDiv
  mRaw.weaken (fun n => by
    unfold barrettRecip
    by_cases hn : n = 0 <;> simp [hn])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmBarrettRecip_timeOf_le (n : ℕ) :
    tmBarrettRecip.timeOf n ≤ 2 * 10 ^ 10 * ((natEnc n).length + 1) ^ 2 := by
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hbl := natEnc_length_le_self (natEnc n).length
  have h2bl : (natEnc (2 * (natEnc n).length)).length ≤ L := by
    have := natEnc_length_two_mul_le (natEnc n).length; dsimp only [L]; omega
  have hpowL : (natEnc (2 ^ (2 * (natEnc n).length))).length ≤ 2 * L := by
    rw [natEnc_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    dsimp only [L]; omega
  have hdivL : (natEnc (2 ^ (2 * (natEnc n).length) / n)).length ≤ 2 * L :=
    le_trans (natEnc_length_div_le _ _) hpowL
  dsimp only [tmBarrettRecip, TM2Spec.weaken]
  have hZ : baIsZero.timeOf n ≤ 500 * L := (baIsZero_cost n).1
  have hBL : tmNatBitLen.timeOf n ≤ 40 * L := by
    have := tmNatBitLen_timeOf_le n; dsimp only [L]; omega
  have hSh : (TM2Spec.comp tmNatBitLen tmNatShiftL1).timeOf n ≤ 200 * L := by
    refine le_trans (ba_comp_t tmNatBitLen tmNatShiftL1 n hBL (tmNatShiftL1_timeOf_le _)
      (l := 4 * L) (by dsimp only [L] at hbl h2bl ⊢; omega)) ?_
    dsimp only [L] at hbl ⊢; omega
  have hPow : (TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2).timeOf n ≤ 700 * L := by
    refine le_trans (ba_comp_t _ tmNatPow2 n hSh (tmNatPow2_timeOf_le _)
      (l := 5 * L) (by dsimp only [L] at h2bl hpowL ⊢; omega)) ?_
    dsimp only [L]; omega
  have hPair : (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2) (TM2Spec.id natEnc)).timeOf n ≤ 1700 * L := by
    refine le_trans (ba_pair_t _ (TM2Spec.id natEnc) n hPow le_rfl (l := 5 * L)
      (by dsimp only [L] at hpowL ⊢; omega)) ?_
    simp only [tm2Spec_id_timeOf, L]; omega
  have hDivRaw : tmNatDiv.timeOf (2 ^ (2 * (natEnc n).length), n) ≤ 3 * 10 ^ 9 * L ^ 2 := by
    have h1 := tmNatDiv_timeOf_le (2 ^ (2 * (natEnc n).length), n)
    dsimp only at h1
    have hle : (natEnc (2 ^ (2 * (natEnc n).length))).length + (natEnc n).length + 1 ≤ 3 * L := by
      dsimp only [L] at hpowL ⊢; omega
    have hsq : ((natEnc (2 ^ (2 * (natEnc n).length))).length + (natEnc n).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
      nlinarith only [hle]
    have h2 := Nat.mul_le_mul_left 300000000 hsq
    have h3 : 300000000 ≤ 300000000 * L ^ 2 := by nlinarith only [hL1, hLsq]
    linarith only [h1, h2, h3]
  have hDiv : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2) (TM2Spec.id natEnc)) tmNatDiv).timeOf n ≤ 7 * 10 ^ 9 * L ^ 2 := by
    refine le_trans (ba_comp_t _ tmNatDiv n hPair hDivRaw (l := 9 * L)
      (by simp only [ba_nat2Enc_length]; dsimp only [L] at hpowL hdivL ⊢; omega)) ?_
    linarith only [hL1, hLsq]
  have hC0 : (TM2Spec.const natEnc natEnc 0).timeOf n ≤ 10 * L := by
    simp only [tm2Spec_const_timeOf, L]; omega
  refine le_trans (ba_cond_t baIsZero (TM2Spec.const natEnc natEnc 0) _ n hZ (t1 := 7 * 10 ^ 9 * L ^ 2)
    (by split_ifs
        · linarith only [hC0, hL1, hLsq]
        · exact hDiv)
    (l := 4 * L) (by split_ifs; simp only [natEnc_length_zero, L]; omega; dsimp only [L] at hdivL ⊢; omega)) ?_
  linarith only [hL1, hLsq]

theorem tmBarrettRecip_spaceOf_le (n : ℕ) :
    tmBarrettRecip.spaceOf n ≤ 200000 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  have hbl := natEnc_length_le_self (natEnc n).length
  have h2bl : (natEnc (2 * (natEnc n).length)).length ≤ L := by
    have := natEnc_length_two_mul_le (natEnc n).length; dsimp only [L]; omega
  have hpowL : (natEnc (2 ^ (2 * (natEnc n).length))).length ≤ 2 * L := by
    rw [natEnc_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    dsimp only [L]; omega
  have hdivL : (natEnc (2 ^ (2 * (natEnc n).length) / n)).length ≤ 2 * L :=
    le_trans (natEnc_length_div_le _ _) hpowL
  dsimp only [tmBarrettRecip, TM2Spec.weaken]
  have hZ : baIsZero.spaceOf n ≤ 60 * L := (baIsZero_cost n).2
  have hBL : tmNatBitLen.spaceOf n ≤ 10 * L := by
    have := tmNatBitLen_spaceOf_le n; dsimp only [L]; omega
  have hSh : (TM2Spec.comp tmNatBitLen tmNatShiftL1).spaceOf n ≤ 30 * L := by
    refine le_trans (ba_comp_s tmNatBitLen tmNatShiftL1 n hBL (tmNatShiftL1_spaceOf_le _)
      (l := 4 * L) (by dsimp only [L] at hbl h2bl ⊢; omega)) ?_
    dsimp only [L] at hbl ⊢; omega
  have hPow : (TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2).spaceOf n ≤ 50 * L := by
    refine le_trans (ba_comp_s _ tmNatPow2 n hSh (tmNatPow2_spaceOf_le _)
      (l := 5 * L) (by dsimp only [L] at h2bl hpowL ⊢; omega)) ?_
    dsimp only [L]; omega
  have hPair : (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2) (TM2Spec.id natEnc)).spaceOf n ≤ 100 * L := by
    refine le_trans (ba_pair_s _ (TM2Spec.id natEnc) n hPow le_rfl (l := 5 * L)
      (by dsimp only [L] at hpowL ⊢; omega)) ?_
    simp only [tm2Spec_id_spaceOf, L]; omega
  have hDivRaw : tmNatDiv.spaceOf (2 ^ (2 * (natEnc n).length), n) ≤ 180000 * L := by
    have h1 := tmNatDiv_spaceOf_le (2 ^ (2 * (natEnc n).length), n)
    dsimp only at h1; dsimp only [L] at hpowL ⊢; omega
  have hDiv : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp tmNatBitLen tmNatShiftL1) tmNatPow2) (TM2Spec.id natEnc)) tmNatDiv).spaceOf n ≤ 190000 * L := by
    refine le_trans (ba_comp_s _ tmNatDiv n hPair hDivRaw (l := 9 * L)
      (by simp only [ba_nat2Enc_length]; dsimp only [L] at hpowL hdivL ⊢; omega)) ?_
    omega
  have hC0 : (TM2Spec.const natEnc natEnc 0).spaceOf n ≤ 5 * L := by
    simp only [tm2Spec_const_spaceOf, natEnc_length_zero, L]; omega
  refine le_trans (ba_cond_s baIsZero (TM2Spec.const natEnc natEnc 0) _ n hZ (s1 := 190000 * L)
    (by split_ifs; omega; exact hDiv)
    (l := 4 * L) (by split_ifs; simp only [natEnc_length_zero, L]; omega; dsimp only [L] at hdivL ⊢; omega)) ?_
  omega

attribute [irreducible] tmBarrettRecip

/-- One conditional subtraction `if n ≤ r then r - n else r`. -/
def condSub (n r : ℕ) : ℕ := if n ≤ r then r - n else r

private lemma condSub_modEq (n r : ℕ) : condSub n r % n = r % n := by
  unfold condSub
  split_ifs with h
  · have hr : r = (r - n) + n := by omega
    conv_rhs => rw [hr]
    rw [Nat.add_mod_right]
  · rfl

private lemma condSub_lt {n r k : ℕ} (hk : r < (k + 1) * n) : condSub n r < max k 1 * n := by
  unfold condSub
  split_ifs with h
  · have h1 : k = 0 ∨ 1 ≤ k := by omega
    rcases h1 with rfl | hk1
    · omega
    · have : max k 1 = k := by omega
      rw [this]
      have : (k + 1) * n = k * n + n := by ring
      omega
  · have hlt : r < n := by omega
    have h1 : 1 ≤ max k 1 := le_max_right _ _
    have h2 : 1 * n ≤ max k 1 * n := Nat.mul_le_mul_right n h1
    omega

/-- Pure Barrett modular multiplication specification. Returns `(a * b) % n` whenever `n ≥ 1`,
`a < n`, `b < n`, and `μ = barrettRecip n`, and ALWAYS returns a value `< n` (or `0` if `n = 0`). -/
def barrettMulModFn (a b n μ : ℕ) : ℕ :=
  let z := a * b
  let zHi := z / 2 ^ (natEnc n).length
  let q := (zHi * μ) / 2 ^ (natEnc n).length
  let r0 := z - q * n
  let r1 := condSub n r0
  let r2 := condSub n r1
  let r3 := condSub n r2
  if r3 < n then r3 else 0

lemma barrettMulModFn_lt {a b n μ : ℕ} (hn : 1 ≤ n) :
    barrettMulModFn a b n μ < n := by
  unfold barrettMulModFn; dsimp only; split_ifs with h <;> omega

lemma barrettMulModFn_length_le (a b n μ : ℕ) :
    (natEnc (barrettMulModFn a b n μ)).length ≤ (natEnc n).length := by
  unfold barrettMulModFn; dsimp only
  split_ifs with h
  · exact natEnc_length_mono (le_of_lt h)
  · simp [natEnc_length_zero]

/-- Exact correctness of Barrett multiplication: for `n ≥ 1`, `a < n`, `b < n`, and `μ = ⌊2^(2L)/n⌋`,
`barrettMulModFn a b n μ = (a * b) % n`. -/
theorem barrettMulModFn_eq {a b n : ℕ} (hn : 1 ≤ n) (ha : a < n) (hb : b < n) :
    barrettMulModFn a b n (barrettRecip n) = (a * b) % n := by
  have hn0 : n ≠ 0 := by omega
  set L := (natEnc n).length
  have hLpos : 1 ≤ L := natEnc_length_pos_iff.mpr hn0
  set B := 2 ^ L
  have hBpos : 0 < B := by positivity
  have hB2pos : 0 < B * B := Nat.mul_pos hBpos hBpos
  have hB2_eq : 2 ^ (2 * L) = B * B := by rw [two_mul, Nat.pow_add]
  have hn_lt_B : n < B := lt_two_pow_natEnc_length n
  have hB_le_2n : B ≤ 2 * n := by
    have hlow : 2 ^ (L - 1) ≤ n := two_pow_natEnc_length_sub_one_le hn0
    have hpow : B = 2 * 2 ^ (L - 1) := by
      dsimp only [B]; rw [← Nat.pow_succ']; congr 1; omega
    omega
  set μ := barrettRecip n
  have hμ_eq : μ = (B * B) / n := by
    dsimp only [μ, barrettRecip]; simp only [hn0, ↓reduceIte]
    rw [show 2 ^ (2 * (natEnc n).length) = B * B from hB2_eq]
  have hμn_le : μ * n ≤ B * B := by
    rw [hμ_eq, Nat.mul_comm]; exact Nat.mul_div_le (B * B) n
  have hB2_lt : B * B < (μ + 1) * n := by
    rw [hμ_eq]
    have h := Nat.div_add_mod (B * B) n
    have hmod := Nat.mod_lt (B * B) hn
    have hring : ((B * B) / n + 1) * n = n * ((B * B) / n) + n := by ring
    omega
  set z := a * b
  have hz_lt_B2 : z < B * B :=
    Nat.mul_lt_mul_of_lt_of_lt (lt_trans ha hn_lt_B) (lt_trans hb hn_lt_B)
  set zHi := z / B
  have hzHi_le : zHi * B ≤ z := by rw [Nat.mul_comm]; exact Nat.mul_div_le z B
  have hz_lt_zHi : z < (zHi + 1) * B := by
    have h := Nat.div_add_mod z B
    have hmod := Nat.mod_lt z hBpos
    have hring : (zHi + 1) * B = B * (z / B) + B := by dsimp only [zHi]; ring
    omega
  set qTmp := zHi * μ
  set q := qTmp / B
  have hq_le : q * B ≤ qTmp := by rw [Nat.mul_comm]; exact Nat.mul_div_le qTmp B
  have hqTmp_lt : qTmp < (q + 1) * B := by
    have h := Nat.div_add_mod qTmp B
    have hmod := Nat.mod_lt qTmp hBpos
    have hring : (q + 1) * B = B * (qTmp / B) + B := by dsimp only [q]; ring
    omega
  -- Step 1: Upper bound `q * n ≤ z`
  have hqn_le_z : q * n ≤ z := by
    have h1 : q * n * (B * B) ≤ z * (B * B) := by
      calc q * n * (B * B) = (q * B) * B * n := by ring
        _ ≤ qTmp * B * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right B hq_le)
        _ = (zHi * B) * (μ * n) := by dsimp only [qTmp]; ring
        _ ≤ z * (B * B) := Nat.mul_le_mul hzHi_le hμn_le
    exact Nat.le_of_mul_le_mul_right h1 hB2pos
  -- Step 2: Lower bound `z < (q + 4) * n`
  have hz_lt_q4 : z < (q + 4) * n := by
    by_cases hz0 : z = 0
    · rw [hz0]; exact Nat.mul_pos (Nat.succ_pos _) hn
    · have h1 : z * (B * B) < (q + 4) * n * (B * B) := by
        have ha1 : z * (B * B) < z * ((μ + 1) * n) :=
          Nat.mul_lt_mul_of_pos_left hB2_lt (Nat.pos_of_ne_zero hz0)
        have ha2 : z * μ ≤ (zHi + 1) * B * μ := Nat.mul_le_mul_right μ (le_of_lt hz_lt_zHi)
        have ha3 : (zHi + 1) * B * μ = qTmp * B + μ * B := by dsimp only [qTmp]; ring
        have ha4 : qTmp * B < (q + 1) * (B * B) := by
          have h := Nat.mul_lt_mul_of_pos_right hqTmp_lt hBpos
          linarith only [h, show (q + 1) * B * B = (q + 1) * (B * B) by ring]
        have ha5 : z * μ * n < (q + 1) * n * (B * B) + (μ * n) * B := by
          have hlt : z * μ < (q + 1) * (B * B) + μ * B := by linarith only [ha2, ha3, ha4]
          have hmn := Nat.mul_lt_mul_of_pos_right hlt hn
          linarith only [hmn, show ((q + 1) * (B * B) + μ * B) * n = (q + 1) * n * (B * B) + (μ * n) * B by ring]
        have ha6 : (μ * n) * B ≤ 2 * n * (B * B) := by
          have h := Nat.mul_le_mul hμn_le hB_le_2n
          linarith only [h, show B * B * (2 * n) = 2 * n * (B * B) by ring]
        have ha7 : z * n < n * (B * B) := by
          have h := Nat.mul_lt_mul_of_pos_right hz_lt_B2 hn
          linarith only [h, show B * B * n = n * (B * B) by ring]
        have ha8 : z * ((μ + 1) * n) = z * μ * n + z * n := by ring
        have ha9 : (q + 4) * n * (B * B) = (q + 1) * n * (B * B) + 2 * n * (B * B) + n * (B * B) := by ring
        linarith only [ha1, ha5, ha6, ha7, ha8, ha9]
      exact Nat.lt_of_mul_lt_mul_right h1
  set r0 := z - q * n
  have hr0_lt : r0 < 4 * n := by
    have : (q + 4) * n = q * n + 4 * n := by ring
    omega
  have hr1_lt : condSub n r0 < 3 * n := by simpa using condSub_lt (k := 3) hr0_lt
  have hr2_lt : condSub n (condSub n r0) < 2 * n := by simpa using condSub_lt (k := 2) hr1_lt
  have hr3_lt : condSub n (condSub n (condSub n r0)) < n := by
    simpa using condSub_lt (k := 1) hr2_lt
  have hr0_mod : r0 % n = z % n := by
    have hz_eq : z = r0 + q * n := by omega
    conv_rhs => rw [hz_eq]
    rw [Nat.add_mul_mod_self_right]
  have hr3_mod : condSub n (condSub n (condSub n r0)) % n = z % n := by
    rw [condSub_modEq, condSub_modEq, condSub_modEq, hr0_mod]
  unfold barrettMulModFn
  dsimp only
  change (if condSub n (condSub n (condSub n r0)) < n then condSub n (condSub n (condSub n r0)) else 0) = z % n
  simp only [hr3_lt, ↓reduceIte, ← hr3_mod, Nat.mod_eq_of_lt hr3_lt]

private noncomputable def tmCondSub : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => condSub p.1 p.2) :=
  let m := TM2Spec.cond tmNatLe
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatSub)
    (TM2Spec.snd natEnc natEnc)
  m.weaken (fun p => by simp [condSub]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCondSub_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmCondSub.timeOf p ≤ 1200 * L ∧ tmCondSub.spaceOf p ≤ 120 * L := by
  intro L
  have hsubL : (natEnc (p.2 - p.1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; omega)
  have hcondL : (natEnc (if decide (p.1 ≤ p.2) then p.2 - p.1 else p.2)).length ≤ L := by
    split_ifs; exact hsubL; dsimp only [L]; omega
  dsimp only [tmCondSub, TM2Spec.weaken]
  constructor
  · have hLe : tmNatLe.timeOf p ≤ 34 * L := by have := tmNatLe_timeOf_le p; dsimp only [L]; omega
    have hSwap : (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 130 * L := by
      refine le_trans (ba_pair_t (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
        (l := 4 * L) (by simp only [ba_nat2Enc_length, L]; omega)) ?_
      simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, L]; omega
    have hSub : (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatSub).timeOf p ≤ 480 * L := by
      refine le_trans (ba_comp_t _ tmNatSub p hSwap (tmNatSub_timeOf_le (p.2, p.1))
        (l := 7 * L) (by simp only [ba_nat2Enc_length, L] at hsubL ⊢; omega)) ?_
      dsimp only [L]; omega
    have hSnd : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 20 * L := by simp only [tm2Spec_snd_timeOf, L]; omega
    refine le_trans (ba_cond_t tmNatLe _ (TM2Spec.snd natEnc natEnc) p hLe (t1 := 480 * L)
      (by split_ifs; exact hSub; omega) (l := 5 * L)
      (by simp only [ba_nat2Enc_length]; dsimp only [L] at hcondL ⊢; omega)) ?_
    omega
  · have hLe : tmNatLe.spaceOf p ≤ 10 * L := by have := tmNatLe_spaceOf_le p; dsimp only [L]; omega
    have hSwap : (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).spaceOf p ≤ 28 * L := by
      refine le_trans (ba_pair_s (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
        (l := 4 * L) (by simp only [ba_nat2Enc_length, L]; omega)) ?_
      simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, L]; omega
    have hSub : (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatSub).spaceOf p ≤ 60 * L := by
      refine le_trans (ba_comp_s _ tmNatSub p hSwap (tmNatSub_spaceOf_le (p.2, p.1))
        (l := 7 * L) (by simp only [ba_nat2Enc_length, L] at hsubL ⊢; omega)) ?_
      dsimp only [L]; omega
    have hSnd : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf, L]; omega
    refine le_trans (ba_cond_s tmNatLe _ (TM2Spec.snd natEnc natEnc) p hLe (s1 := 60 * L)
      (by split_ifs; exact hSub; omega) (l := 5 * L)
      (by simp only [ba_nat2Enc_length]; dsimp only [L] at hcondL ⊢; omega)) ?_
    omega

/-- Barrett reduction post-processing: given `(n, r0)` computes 3 conditional subtractions + clamp `< n`. -/
private noncomputable def tmBarrettClamp :
    TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ =>
      let r1 := condSub p.1 p.2
      let r2 := condSub p.1 r1
      let r3 := condSub p.1 r2
      if r3 < p.1 then r3 else 0) :=
  let mStep : TM2Spec nat2Enc nat2Enc (fun p : ℕ × ℕ => (p.1, condSub p.1 p.2)) :=
    TM2Spec.pair (TM2Spec.fst natEnc natEnc) tmCondSub
  let m3 := TM2Spec.comp mStep (TM2Spec.comp mStep mStep)
  let mFin := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatLt)
    (TM2Spec.snd natEnc natEnc)
    (TM2Spec.const nat2Enc natEnc 0)
  let m := TM2Spec.comp m3 mFin
  m.weaken (fun p => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma condSub_length_le (n r : ℕ) : (natEnc (condSub n r)).length ≤ (natEnc r).length := by
  unfold condSub; split_ifs; exact natEnc_length_sub_le r n; exact le_rfl

private lemma tmBarrettClamp_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmBarrettClamp.timeOf p ≤ 60000 * L ∧ tmBarrettClamp.spaceOf p ≤ 1000 * L := by
  intro L
  let mStep : TM2Spec nat2Enc nat2Enc (fun q : ℕ × ℕ => (q.1, condSub q.1 q.2)) :=
    TM2Spec.pair (TM2Spec.fst natEnc natEnc) tmCondSub
  have hmStep_cost : ∀ q : ℕ × ℕ,
      let M := (natEnc q.1).length + (natEnc q.2).length + 1
      mStep.timeOf q ≤ 2600 * M ∧ mStep.spaceOf q ≤ 200 * M := by
    intro q M
    have hcs := tmCondSub_cost q
    have hcL := condSub_length_le q.1 q.2
    dsimp only [mStep]
    constructor
    · refine le_trans (ba_pair_t (TM2Spec.fst natEnc natEnc) tmCondSub q le_rfl hcs.1
        (l := 5 * M) (by simp only [ba_nat2Enc_length, M] at hcL ⊢; omega)) ?_
      simp only [tm2Spec_fst_timeOf, M]; omega
    · refine le_trans (ba_pair_s (TM2Spec.fst natEnc natEnc) tmCondSub q le_rfl hcs.2
        (l := 5 * M) (by simp only [ba_nat2Enc_length, M] at hcL ⊢; omega)) ?_
      simp only [tm2Spec_fst_spaceOf, M]; omega
  set r1 := condSub p.1 p.2
  set r2 := condSub p.1 r1
  set r3 := condSub p.1 r2
  have hr1L : (natEnc r1).length ≤ (natEnc p.2).length := condSub_length_le p.1 p.2
  have hr2L : (natEnc r2).length ≤ (natEnc p.2).length := le_trans (condSub_length_le p.1 r1) hr1L
  have hr3L : (natEnc r3).length ≤ (natEnc p.2).length := le_trans (condSub_length_le p.1 r2) hr2L
  have h1 := hmStep_cost p
  have h2 := hmStep_cost (p.1, r1)
  have h3 := hmStep_cost (p.1, r2)
  dsimp only at h1 h2 h3
  have hmFin_cost : ∀ q : ℕ × ℕ,
      let M := (natEnc q.1).length + (natEnc q.2).length + 1
      (TM2Spec.cond
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatLt)
        (TM2Spec.snd natEnc natEnc)
        (TM2Spec.const nat2Enc natEnc 0)).timeOf q ≤ 1000 * M ∧
      (TM2Spec.cond
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatLt)
        (TM2Spec.snd natEnc natEnc)
        (TM2Spec.const nat2Enc natEnc 0)).spaceOf q ≤ 100 * M := by
    intro q M
    have hOutL : (natEnc (if decide (q.2 < q.1) then q.2 else 0)).length ≤ M := by
      split_ifs; dsimp only [M]; omega; simp [natEnc_length_zero]
    constructor
    · have hSwap : (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf q ≤ 130 * M := by
        refine le_trans (ba_pair_t (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) q le_rfl le_rfl
          (l := 4 * M) (by simp only [ba_nat2Enc_length, M]; omega)) ?_
        simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, M]; omega
      have hLt : (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatLt).timeOf q ≤ 430 * M := by
        refine le_trans (ba_comp_t _ tmNatLt q hSwap (tmNatLt_timeOf_le (q.2, q.1))
          (l := 7 * M) (by simp only [ba_nat2Enc_length, boolBitEnc, List.length_singleton, M]; omega)) ?_
        dsimp only [M]; omega
      refine le_trans (ba_cond_t _ (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 0) q hLt
        (t1 := 20 * M) (by split_ifs <;> simp only [tm2Spec_snd_timeOf, tm2Spec_const_timeOf, ba_nat2Enc_length, M] <;> omega)
        (l := 5 * M) (by simp only [ba_nat2Enc_length]; dsimp only [M] at hOutL ⊢; omega)) ?_
      omega
    · have hSwap : (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).spaceOf q ≤ 28 * M := by
        refine le_trans (ba_pair_s (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) q le_rfl le_rfl
          (l := 4 * M) (by simp only [ba_nat2Enc_length, M]; omega)) ?_
        simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, M]; omega
      have hLt : (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatLt).spaceOf q ≤ 55 * M := by
        refine le_trans (ba_comp_s _ tmNatLt q hSwap (tmNatLt_spaceOf_le (q.2, q.1))
          (l := 7 * M) (by simp only [ba_nat2Enc_length, boolBitEnc, List.length_singleton, M]; omega)) ?_
        dsimp only [M]; omega
      refine le_trans (ba_cond_s _ (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 0) q hLt
        (s1 := 15 * M) (by split_ifs <;> simp only [tm2Spec_snd_spaceOf, tm2Spec_const_spaceOf, ba_nat2Enc_length, natEnc_length_zero, M] <;> omega)
        (l := 5 * M) (by simp only [ba_nat2Enc_length]; dsimp only [M] at hOutL ⊢; omega)) ?_
      omega
  have hFin := hmFin_cost (p.1, r3)
  dsimp only at hFin
  dsimp only [tmBarrettClamp, TM2Spec.weaken]
  constructor
  · have h23 := ba_comp_t mStep mStep (p.1, r1) (t₁ := 2600 * L) (t₂ := 2600 * L)
      (le_trans h2.1 (by dsimp only [L]; omega)) (le_trans h3.1 (by dsimp only [L]; omega))
      (l := 10 * L) (by simp only [pairBitEnc_length, L] at hr1L hr2L hr3L ⊢; dsimp only [r1, r2, r3] at hr1L hr2L hr3L ⊢; omega)
    have h123 := ba_comp_t mStep (TM2Spec.comp mStep mStep) p h1.1 h23
      (l := 10 * L) (by simp only [pairBitEnc_length, L] at hr1L hr3L ⊢; dsimp only [r1, r2, r3] at hr1L hr3L ⊢; omega)
    refine le_trans (ba_comp_t _ _ p h123 (t₂ := 1000 * L) (le_trans hFin.1 (by dsimp only [L]; omega))
      (l := 10 * L) (by
        simp only [pairBitEnc_length]
        dsimp only [r1, r2, r3, L] at hr3L ⊢
        split_ifs
        · omega
        · simp only [natEnc_length_zero]; omega)) ?_
    omega
  · have h23 := ba_comp_s mStep mStep (p.1, r1) (s₁ := 200 * L) (s₂ := 200 * L)
      (le_trans h2.2 (by dsimp only [L]; omega)) (le_trans h3.2 (by dsimp only [L]; omega))
      (l := 10 * L) (by simp only [pairBitEnc_length, L] at hr1L hr2L hr3L ⊢; dsimp only [r1, r2, r3] at hr1L hr2L hr3L ⊢; omega)
    have h123 := ba_comp_s mStep (TM2Spec.comp mStep mStep) p h1.2 h23
      (l := 10 * L) (by simp only [pairBitEnc_length, L] at hr1L hr3L ⊢; dsimp only [r1, r2, r3] at hr1L hr3L ⊢; omega)
    refine le_trans (ba_comp_s _ _ p h123 (s₂ := 100 * L) (le_trans hFin.2 (by dsimp only [L]; omega))
      (l := 10 * L) (by
        simp only [pairBitEnc_length]
        dsimp only [r1, r2, r3, L] at hr3L ⊢
        split_ifs
        · omega
        · simp only [natEnc_length_zero]; omega)) ?_
    omega

attribute [irreducible] tmBarrettClamp

private noncomputable def tmBarrettStage1
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (pairBitEnc nat2Enc natEnc) (fun x => ((x.1.1 * x.1.2, x.2.1), x.2.2)) :=
  TM2Spec.pair
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) mulSpec) baProj4_3)
    baProj4_4

private lemma tmBarrettStage1_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmBarrettStage1 mulSpec).timeOf x ≤ 8 * mulSpec.timeOf (x.1.1, x.1.2) + 5000 * L ∧
    (tmBarrettStage1 mulSpec).spaceOf x ≤ mulSpec.spaceOf (x.1.1, x.1.2) + 400 * L := by
  intro L
  have hzL : (natEnc (x.1.1 * x.1.2)).length ≤ L := by
    have := natEnc_length_mul_le x.1.1 x.1.2; dsimp only [L]; omega
  have hp4 := baProj4_cost x; dsimp only at hp4
  dsimp only [tmBarrettStage1]
  constructor
  · have hMul1 := ba_comp_t (TM2Spec.fst nat2Enc nat2Enc) mulSpec x le_rfl le_rfl (l := 12 * L)
      (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length, L] at hzL ⊢; omega)
    have hMul1' : (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) mulSpec).timeOf x ≤
        2 * mulSpec.timeOf (x.1.1, x.1.2) + 300 * L := by
      simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length] at hMul1
      have heta : x.1 = (x.1.1, x.1.2) := Prod.eta x.1
      rw [heta] at hMul1; dsimp only [L] at hMul1 ⊢; omega
    have hZN1 := ba_pair_t _ baProj4_3 x hMul1' hp4.2.2.2.2.1 (l := 10 * L)
      (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length, L] at hzL ⊢; omega)
    refine le_trans (ba_pair_t _ baProj4_4 x hZN1 hp4.2.2.2.2.2.2.1 (l := 14 * L)
      (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length, L] at hzL ⊢; omega)) ?_
    omega
  · have hMul1 := ba_comp_s (TM2Spec.fst nat2Enc nat2Enc) mulSpec x le_rfl le_rfl (l := 12 * L)
      (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length, L] at hzL ⊢; omega)
    have hMul1' : (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) mulSpec).spaceOf x ≤
        mulSpec.spaceOf (x.1.1, x.1.2) + 80 * L := by
      simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length] at hMul1
      have heta : x.1 = (x.1.1, x.1.2) := Prod.eta x.1
      rw [heta] at hMul1; dsimp only [L] at hMul1 ⊢; omega
    have hZN1 := ba_pair_s _ baProj4_3 x hMul1' hp4.2.2.2.2.2.1 (l := 10 * L)
      (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length, L] at hzL ⊢; omega)
    refine le_trans (ba_pair_s _ baProj4_4 x hZN1 hp4.2.2.2.2.2.2.2 (l := 14 * L)
      (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length, L] at hzL ⊢; omega)) ?_
    omega

attribute [irreducible] tmBarrettStage1

private noncomputable def tmBarrettStage2
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc nat2Enc natEnc)
      (fun y : (ℕ × ℕ) × ℕ => ((y.1.1, y.1.2), ((y.1.1 / 2 ^ (natEnc y.1.2).length) * y.2) / 2 ^ (natEnc y.1.2).length)) :=
  let pZN := TM2Spec.fst nat2Enc natEnc
  let pN := TM2Spec.comp pZN (TM2Spec.snd natEnc natEnc)
  let pMu := TM2Spec.snd nat2Enc natEnc
  let mZHi := TM2Spec.comp pZN tmDropLenBits
  let mQTmp := TM2Spec.comp (TM2Spec.pair mZHi pMu) mulSpec
  let mQ := TM2Spec.comp (TM2Spec.pair mQTmp pN) tmDropLenBits
  TM2Spec.pair pZN mQ

private lemma tmBarrettStage2_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (y : (ℕ × ℕ) × ℕ) :
    let M := (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2).length + 1
    let zHi := y.1.1 / 2 ^ (natEnc y.1.2).length
    (tmBarrettStage2 mulSpec).timeOf y ≤ 16 * mulSpec.timeOf (zHi, y.2) + 25000 * M ∧
    (tmBarrettStage2 mulSpec).spaceOf y ≤ mulSpec.spaceOf (zHi, y.2) + 600 * M := by
  intro M zHi
  have hzHiL : (natEnc zHi).length ≤ M := le_trans (natEnc_length_div_le _ _) (by dsimp only [M]; omega)
  have hqTmpL : (natEnc (zHi * y.2)).length ≤ 2 * M := by
    have := natEnc_length_mul_le zHi y.2; dsimp only [M] at hzHiL ⊢; omega
  have hqL : (natEnc ((zHi * y.2) / 2 ^ (natEnc y.1.2).length)).length ≤ 2 * M :=
    le_trans (natEnc_length_div_le _ _) hqTmpL
  have hyL : (pairBitEnc nat2Enc natEnc y).length ≤ 6 * M := by
    simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega
  have hpZN_t : (TM2Spec.fst nat2Enc natEnc).timeOf y ≤ 30 * M := by
    simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length, M]; omega
  have hpZN_s : (TM2Spec.fst nat2Enc natEnc).spaceOf y ≤ 20 * M := by
    simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length, M]; omega
  have hpMu_t : (TM2Spec.snd nat2Enc natEnc).timeOf y ≤ 30 * M := by
    simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, M]; omega
  have hpMu_s : (TM2Spec.snd nat2Enc natEnc).spaceOf y ≤ 20 * M := by
    simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, M]; omega
  have hpN_t : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf y ≤ 350 * M := by
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc) y hpZN_t le_rfl (l := 12 * M)
      (by simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, M]; omega
  have hpN_s : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).spaceOf y ≤ 70 * M := by
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc) y hpZN_s le_rfl (l := 12 * M)
      (by simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, M]; omega
  dsimp only [tmBarrettStage2]
  constructor
  · have hZHi := ba_comp_t (TM2Spec.fst nat2Enc natEnc) tmDropLenBits y hpZN_t (tmDropLenBits_timeOf_le y.1)
      (l := 10 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hzHiL ⊢; omega)
    have hPairZM := ba_pair_t _ (TM2Spec.snd nat2Enc natEnc) y hZHi hpMu_t
      (l := 10 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hzHiL ⊢; omega)
    have hQTmp := ba_comp_t _ mulSpec y hPairZM le_rfl
      (l := 16 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hzHiL hqTmpL ⊢; omega)
    have hPairQN := ba_pair_t _ (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)) y hQTmp hpN_t
      (l := 16 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hqTmpL ⊢; omega)
    have hQ := ba_comp_t _ tmDropLenBits y hPairQN (tmDropLenBits_timeOf_le (zHi * y.2, y.1.2))
      (l := 20 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hqTmpL hqL ⊢; omega)
    dsimp only [zHi] at hQ
    refine le_trans (ba_pair_t (TM2Spec.fst nat2Enc natEnc) _ y hpZN_t hQ
      (l := 18 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hqL ⊢; omega)) ?_
    dsimp only [zHi, M] at hzHiL hqTmpL ⊢; omega
  · have hZHi := ba_comp_s (TM2Spec.fst nat2Enc natEnc) tmDropLenBits y hpZN_s (tmDropLenBits_spaceOf_le y.1)
      (l := 10 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hzHiL ⊢; omega)
    have hPairZM := ba_pair_s _ (TM2Spec.snd nat2Enc natEnc) y hZHi hpMu_s
      (l := 10 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hzHiL ⊢; omega)
    have hQTmp := ba_comp_s _ mulSpec y hPairZM le_rfl
      (l := 16 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hzHiL hqTmpL ⊢; omega)
    have hPairQN := ba_pair_s _ (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)) y hQTmp hpN_s
      (l := 16 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hqTmpL ⊢; omega)
    have hQ := ba_comp_s _ tmDropLenBits y hPairQN (tmDropLenBits_spaceOf_le (zHi * y.2, y.1.2))
      (l := 20 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hqTmpL hqL ⊢; omega)
    dsimp only [zHi] at hQ
    refine le_trans (ba_pair_s (TM2Spec.fst nat2Enc natEnc) _ y hpZN_s hQ
      (l := 18 * M) (by simp only [pairBitEnc_length]; dsimp only [zHi, M] at hyL hqL ⊢; omega)) ?_
    dsimp only [zHi, M] at hzHiL hqTmpL ⊢; omega

attribute [irreducible] tmBarrettStage2

private noncomputable def tmBarrettStage3
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc
      (fun y : (ℕ × ℕ) × ℕ =>
        let r0 := y.1.1 - y.2 * y.1.2
        let r1 := condSub y.1.2 r0
        let r2 := condSub y.1.2 r1
        let r3 := condSub y.1.2 r2
        if r3 < y.1.2 then r3 else 0) :=
  let pZN := TM2Spec.fst nat2Enc natEnc
  let pZ := TM2Spec.comp pZN (TM2Spec.fst natEnc natEnc)
  let pN := TM2Spec.comp pZN (TM2Spec.snd natEnc natEnc)
  let mQN := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd nat2Enc natEnc) pN) mulSpec
  let mR0 := TM2Spec.comp (TM2Spec.pair pZ mQN) tmNatSub
  TM2Spec.comp (TM2Spec.pair pN mR0) tmBarrettClamp

private lemma tmBarrettStage3_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (y : (ℕ × ℕ) × ℕ) :
    let M := (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2).length + 1
    (tmBarrettStage3 mulSpec).timeOf y ≤ 32 * mulSpec.timeOf (y.2, y.1.2) + 600000 * M ∧
    (tmBarrettStage3 mulSpec).spaceOf y ≤ mulSpec.spaceOf (y.2, y.1.2) + 2500 * M := by
  intro M
  have hqnL : (natEnc (y.2 * y.1.2)).length ≤ M := by
    have := natEnc_length_mul_le y.2 y.1.2; dsimp only [M]; omega
  have hr0L : (natEnc (y.1.1 - y.2 * y.1.2)).length ≤ M := le_trans (natEnc_length_sub_le _ _) (by dsimp only [M]; omega)
  have hyL : (pairBitEnc nat2Enc natEnc y).length ≤ 6 * M := by
    simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega
  have hOutL : (natEnc (let r0 := y.1.1 - y.2 * y.1.2; let r1 := condSub y.1.2 r0;
      let r2 := condSub y.1.2 r1; let r3 := condSub y.1.2 r2; if r3 < y.1.2 then r3 else 0)).length ≤ M := by
    dsimp only; split_ifs with h
    · exact le_trans (natEnc_length_mono (le_of_lt h)) (by dsimp only [M]; omega)
    · simp [natEnc_length_zero]
  have hpZN_t : (TM2Spec.fst nat2Enc natEnc).timeOf y ≤ 30 * M := by
    simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length, M]; omega
  have hpZN_s : (TM2Spec.fst nat2Enc natEnc).spaceOf y ≤ 20 * M := by
    simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length, M]; omega
  have hpQ_t : (TM2Spec.snd nat2Enc natEnc).timeOf y ≤ 30 * M := by
    simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, M]; omega
  have hpQ_s : (TM2Spec.snd nat2Enc natEnc).spaceOf y ≤ 20 * M := by
    simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, M]; omega
  have hpZ_t : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf y ≤ 350 * M := by
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc) y hpZN_t le_rfl (l := 12 * M)
      (by simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, M]; omega
  have hpZ_s : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).spaceOf y ≤ 70 * M := by
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc) y hpZN_s le_rfl (l := 12 * M)
      (by simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, M]; omega
  have hpN_t : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf y ≤ 350 * M := by
    refine le_trans (ba_comp_t (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc) y hpZN_t le_rfl (l := 12 * M)
      (by simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, M]; omega
  have hpN_s : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).spaceOf y ≤ 70 * M := by
    refine le_trans (ba_comp_s (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc) y hpZN_s le_rfl (l := 12 * M)
      (by simp only [pairBitEnc_length, ba_nat2Enc_length, M]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, M]; omega
  have hCl := tmBarrettClamp_cost (y.1.2, y.1.1 - y.2 * y.1.2); dsimp only at hCl
  dsimp only [tmBarrettStage3]
  constructor
  · have hP1 := ba_pair_t (TM2Spec.snd nat2Enc natEnc) (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)) y
      hpQ_t hpN_t (l := 10 * M) (by dsimp only [M] at hyL ⊢; omega)
    have hQN := ba_comp_t _ mulSpec y hP1 le_rfl
      (l := 12 * M) (by simp only [pairBitEnc_length, ba_nat2Enc_length, M] at hyL hqnL ⊢; omega)
    have hP2 := ba_pair_t (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)) _ y
      hpZ_t hQN (l := 10 * M) (by dsimp only [M] at hyL hqnL ⊢; omega)
    have hR0 := ba_comp_t _ tmNatSub y hP2 (tmNatSub_timeOf_le (y.1.1, y.2 * y.1.2))
      (l := 12 * M) (by simp only [pairBitEnc_length, ba_nat2Enc_length, M] at hyL hqnL hr0L ⊢; omega)
    have hP3 := ba_pair_t (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)) _ y
      hpN_t hR0 (l := 10 * M) (by dsimp only [M] at hyL hr0L ⊢; omega)
    refine le_trans (ba_comp_t _ tmBarrettClamp y hP3 hCl.1
      (l := 12 * M) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [M] at hyL hr0L hOutL ⊢; omega)) ?_
    dsimp only [M] at hqnL hr0L ⊢; omega
  · have hP1 := ba_pair_s (TM2Spec.snd nat2Enc natEnc) (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)) y
      hpQ_s hpN_s (l := 10 * M) (by dsimp only [M] at hyL ⊢; omega)
    have hQN := ba_comp_s _ mulSpec y hP1 le_rfl
      (l := 12 * M) (by simp only [pairBitEnc_length, ba_nat2Enc_length, M] at hyL hqnL ⊢; omega)
    have hP2 := ba_pair_s (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)) _ y
      hpZ_s hQN (l := 10 * M) (by dsimp only [M] at hyL hqnL ⊢; omega)
    have hR0 := ba_comp_s _ tmNatSub y hP2 (tmNatSub_spaceOf_le (y.1.1, y.2 * y.1.2))
      (l := 12 * M) (by simp only [pairBitEnc_length, ba_nat2Enc_length, M] at hyL hqnL hr0L ⊢; omega)
    have hP3 := ba_pair_s (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)) _ y
      hpN_s hR0 (l := 10 * M) (by dsimp only [M] at hyL hr0L ⊢; omega)
    refine le_trans (ba_comp_s _ tmBarrettClamp y hP3 hCl.2
      (l := 12 * M) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [M] at hyL hr0L hOutL ⊢; omega)) ?_
    dsimp only [M] at hqnL hr0L ⊢; omega

attribute [irreducible] tmBarrettStage3

/-- **Barrett modular multiplication `tmBarrettMulMod (mulSpec)`**:
Given `((a, b), (n, μ))`, executes 3 calls to `mulSpec` plus 2 calls to `tmDropLenBits` (`O(L)` each!)
and 3 conditional subtractions (`O(L)`), returning `barrettMulModFn a b n μ` (`= (a * b) % n` for
`n ≥ 1`, `a < n`, `b < n`, `μ = barrettRecip n`). -/
noncomputable def tmBarrettMulMod
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc natEnc (fun x => barrettMulModFn x.1.1 x.1.2 x.2.1 x.2.2) :=
  let mAll := TM2Spec.comp (tmBarrettStage1 mulSpec)
    (TM2Spec.comp (tmBarrettStage2 mulSpec) (tmBarrettStage3 mulSpec))
  mAll.weaken (fun _ => rfl) mAll.timeOf mAll.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Exact per-instance time and space cost of `tmBarrettMulMod` in terms of the 3 `mulSpec` calls
and linear bit-length overhead `O(|a| + |b| + |n| + |μ| + 1)`. -/
theorem tmBarrettMulMod_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let z := x.1.1 * x.1.2
    let zHi := z / 2 ^ (natEnc x.2.1).length
    let q := (zHi * x.2.2) / 2 ^ (natEnc x.2.1).length
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmBarrettMulMod mulSpec).timeOf x ≤
      16 * mulSpec.timeOf (x.1.1, x.1.2) +
        64 * mulSpec.timeOf (zHi, x.2.2) +
        128 * mulSpec.timeOf (q, x.2.1) +
        12000000 * L ∧
    (tmBarrettMulMod mulSpec).spaceOf x ≤
      mulSpec.spaceOf (x.1.1, x.1.2) +
        mulSpec.spaceOf (zHi, x.2.2) +
        mulSpec.spaceOf (q, x.2.1) +
        15000 * L := by
  intro z zHi q L
  have hzL : (natEnc z).length ≤ L := by have := natEnc_length_mul_le x.1.1 x.1.2; dsimp only [z, L]; omega
  have hzHiL : (natEnc zHi).length ≤ L := le_trans (natEnc_length_div_le z _) hzL
  have hqTmpL : (natEnc (zHi * x.2.2)).length ≤ 2 * L := by
    have := natEnc_length_mul_le zHi x.2.2; dsimp only [L] at hzHiL ⊢; omega
  have hqL : (natEnc q).length ≤ 2 * L := le_trans (natEnc_length_div_le _ _) hqTmpL
  have houtL : (natEnc (barrettMulModFn x.1.1 x.1.2 x.2.1 x.2.2)).length ≤ L :=
    le_trans (barrettMulModFn_length_le _ _ _ _) (by dsimp only [L]; omega)
  dsimp only [barrettMulModFn] at houtL
  set y1 : (ℕ × ℕ) × ℕ := ((z, x.2.1), x.2.2)
  set y2 : (ℕ × ℕ) × ℕ := ((z, x.2.1), q)
  have hy1M : (natEnc y1.1.1).length + (natEnc y1.1.2).length + (natEnc y1.2).length + 1 ≤ 3 * L := by
    dsimp only [y1, L] at hzL ⊢; omega
  have hy2M : (natEnc y2.1.1).length + (natEnc y2.1.2).length + (natEnc y2.2).length + 1 ≤ 4 * L := by
    dsimp only [y2, L] at hzL hqL ⊢; omega
  have hy1L : (pairBitEnc nat2Enc natEnc y1).length ≤ 10 * L := by
    simp only [pairBitEnc_length, ba_nat2Enc_length, y1]; dsimp only [L] at hzL ⊢; omega
  have hy2L : (pairBitEnc nat2Enc natEnc y2).length ≤ 12 * L := by
    simp only [pairBitEnc_length, ba_nat2Enc_length, y2]; dsimp only [L] at hzL hqL ⊢; omega
  have hS1 := tmBarrettStage1_cost mulSpec x; dsimp only at hS1
  have hS2 := tmBarrettStage2_cost mulSpec y1; dsimp only at hS2
  have hS3 := tmBarrettStage3_cost mulSpec y2; dsimp only at hS3
  dsimp only [tmBarrettMulMod, TM2Spec.weaken]
  constructor
  · have h23 := ba_comp_t (tmBarrettStage2 mulSpec) (tmBarrettStage3 mulSpec) y1 hS2.1 hS3.1
      (l := 24 * L) (by dsimp only [y1, y2, z, zHi, q, L] at hy1L hy2L houtL ⊢; omega)
    refine le_trans (ba_comp_t (tmBarrettStage1 mulSpec) _ x hS1.1 h23
      (l := 30 * L) (by simp only [ba_nat4Enc_length]; dsimp only [y1, z, zHi, q, L] at hy1L houtL ⊢; omega)) ?_
    dsimp only [y1, y2, z, zHi, q, L] at hy1M hy2M ⊢; omega
  · have h23 := ba_comp_s (tmBarrettStage2 mulSpec) (tmBarrettStage3 mulSpec) y1 hS2.2 hS3.2
      (l := 24 * L) (by dsimp only [y1, y2, z, zHi, q, L] at hy1L hy2L houtL ⊢; omega)
    refine le_trans (ba_comp_s (tmBarrettStage1 mulSpec) _ x hS1.2 h23
      (l := 30 * L) (by simp only [ba_nat4Enc_length]; dsimp only [y1, z, zHi, q, L] at hy1L houtL ⊢; omega)) ?_
    dsimp only [y1, y2, z, zHi, q, L] at hy1M hy2M ⊢; omega

attribute [irreducible] tmBarrettMulMod

/-- Clean corollary of `tmBarrettMulMod_cost` under the Barrett precondition (`n ≥ 1`, `a < n`,
`b < n`, `μ = barrettRecip n`): all 3 `mulSpec` calls have operand bit-lengths `≤ (natEnc n).length + 2`! -/
theorem tmBarrettMulMod_valid_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {a b n : ℕ} (hn : 1 ≤ n) (ha : a < n) (hb : b < n) :
    let L := (natEnc n).length
    (tmBarrettMulMod mulSpec).timeOf ((a, b), (n, barrettRecip n)) ≤
      220 * mulSpecTimeMax mulSpec (L + 2) + 8 * 10 ^ 7 * (L + 1) ∧
    (tmBarrettMulMod mulSpec).spaceOf ((a, b), (n, barrettRecip n)) ≤
      3 * mulSpecSpaceMax mulSpec (L + 2) + 90000 * (L + 1) := by
  intro L
  have hn0 : n ≠ 0 := by omega
  have haL : (natEnc a).length ≤ L := natEnc_length_mono (le_of_lt ha)
  have hbL : (natEnc b).length ≤ L := natEnc_length_mono (le_of_lt hb)
  have hμL : (natEnc (barrettRecip n)).length ≤ L + 2 := barrettRecip_length_le n
  set z := a * b
  set zHi := z / 2 ^ L
  set q := (zHi * barrettRecip n) / 2 ^ L
  have hzHiL : (natEnc zHi).length ≤ L := by
    have hlt : z < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_lt_of_lt
      (lt_trans ha (lt_two_pow_natEnc_length n)) (lt_trans hb (lt_two_pow_natEnc_length n))
    have hdiv : zHi < 2 ^ L := Nat.div_lt_of_lt_mul hlt
    rw [natEnc_length]; exact Nat.size_le.mpr hdiv
  have hqL : (natEnc q).length ≤ L := by
    have hμn : barrettRecip n * n ≤ 2 ^ (2 * L) := by
      unfold barrettRecip; simp only [hn0, ↓reduceIte]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have hBpos : 0 < 2 ^ L := by positivity
    have hB2_eq : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, Nat.pow_add]
    have hqn_le : q * n ≤ z := by
      have h1 : q * n * (2 ^ L * 2 ^ L) ≤ z * (2 ^ L * 2 ^ L) := by
        calc q * n * (2 ^ L * 2 ^ L) = (q * 2 ^ L) * 2 ^ L * n := by ring
          _ ≤ (zHi * barrettRecip n) * 2 ^ L * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _))
          _ = (zHi * 2 ^ L) * (barrettRecip n * n) := by ring
          _ ≤ z * (2 ^ L * 2 ^ L) :=
            Nat.mul_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _) (hB2_eq ▸ hμn)
      exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hBpos hBpos)
    have hq_lt_n : q < n := by
      have : z < n * n := Nat.mul_lt_mul_of_lt_of_lt ha hb
      nlinarith
    exact natEnc_length_mono (le_of_lt hq_lt_n)
  have hc := tmBarrettMulMod_cost mulSpec ((a, b), (n, barrettRecip n))
  dsimp only at hc
  have hm1t := le_mulSpecTimeMax mulSpec (a := a) (b := b) (k := L + 2) (by omega) (by omega)
  have hm2t := le_mulSpecTimeMax mulSpec (a := zHi) (b := barrettRecip n) (k := L + 2) (by omega) hμL
  have hm3t := le_mulSpecTimeMax mulSpec (a := q) (b := n) (k := L + 2) (by omega) (by omega)
  have hm1s := le_mulSpecSpaceMax mulSpec (a := a) (b := b) (k := L + 2) (by omega) (by omega)
  have hm2s := le_mulSpecSpaceMax mulSpec (a := zHi) (b := barrettRecip n) (k := L + 2) (by omega) hμL
  have hm3s := le_mulSpecSpaceMax mulSpec (a := q) (b := n) (k := L + 2) (by omega) (by omega)
  have hLsum : (natEnc a).length + (natEnc b).length + L + (natEnc (barrettRecip n)).length + 1 ≤ 6 * (L + 1) := by
    omega
  dsimp only [z, zHi, q, L] at hm1t hm2t hm3t hm1s hm2s hm3s ⊢
  exact ⟨by omega, by omega⟩

/-! ## Section 6: Fast Modular Exponentiation `tmBarrettPowMod` -/

/-- Pure Barrett binary square-and-multiply loop on `((acc, base), (e, (n, μ)))`. -/
def barrettPowLoopFn (acc base e n μ : ℕ) : ℕ :=
  if e = 0 then acc
  else
    let acc' := if e % 2 = 1 then barrettMulModFn acc base n μ else acc
    let base' := barrettMulModFn base base n μ
    barrettPowLoopFn acc' base' (e / 2) n μ
termination_by e
decreasing_by omega

lemma barrettPowLoopFn_eq {acc base e n : ℕ} (hn : 1 ≤ n) (hacc : acc < n) (hbase : base < n) :
    barrettPowLoopFn acc base e n (barrettRecip n) = (acc * base ^ e) % n := by
  induction e using Nat.strong_induction_on generalizing acc base with
  | h e ih =>
    rw [barrettPowLoopFn]
    by_cases he : e = 0
    · simp [he, Nat.mod_eq_of_lt hacc]
    · simp only [he, ↓reduceIte]
      have hsq : barrettMulModFn base base n (barrettRecip n) = (base * base) % n :=
        barrettMulModFn_eq hn hbase hbase
      have hsq_lt : barrettMulModFn base base n (barrettRecip n) < n := barrettMulModFn_lt hn
      have hmul : barrettMulModFn acc base n (barrettRecip n) = (acc * base) % n :=
        barrettMulModFn_eq hn hacc hbase
      have hmul_lt : barrettMulModFn acc base n (barrettRecip n) < n := barrettMulModFn_lt hn
      have hrec := ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide))
        (acc := if e % 2 = 1 then barrettMulModFn acc base n (barrettRecip n) else acc)
        (base := barrettMulModFn base base n (barrettRecip n))
        (by split_ifs; exact hmul_lt; exact hacc) hsq_lt
      rw [hrec, hsq]
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte]
        have he2 : e = 2 * (e / 2) := by omega
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        conv_rhs => rw [he2, pow_mul, sq]
      · simp only [h1, ↓reduceIte, hmul]
        have he2 : e = 2 * (e / 2) + 1 := by omega
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        conv_rhs => rw [he2, pow_succ, pow_mul, sq]
        ring_nf

/-- Pure Barrett modular exponentiation `((a, e), (n, μ)) ↦ a ^ e % n` (for `n ≥ 1`, `a < n`, `μ = barrettRecip n`). -/
def barrettPowModFn (a e n μ : ℕ) : ℕ :=
  if n ≤ 1 then 0 else barrettPowLoopFn 1 a e n μ

theorem barrettPowModFn_eq {a e n : ℕ} (hn : 1 ≤ n) (ha : a < n) :
    barrettPowModFn a e n (barrettRecip n) = a ^ e % n := by
  unfold barrettPowModFn
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1; simp [Nat.mod_one]
  · simp only [h1, ↓reduceIte]
    rw [barrettPowLoopFn_eq hn (by omega) ha, one_mul]

private def barrettPowStepFn (x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) :
    ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) ⊕ ℕ :=
  if decide (x.2.1 = 0) then .inr x.1.1
  else
    let acc' := if decide (x.2.1 % 2 = 1) then barrettMulModFn x.1.1 x.1.2 x.2.2.1 x.2.2.2 else x.1.1
    let base' := barrettMulModFn x.1.2 x.1.2 x.2.2.1 x.2.2.2
    .inl ((acc', base'), (x.2.1 / 2, (x.2.2.1, x.2.2.2)))

private noncomputable def tmBarrettPowStep
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat5Enc (sumBitEnc nat5Enc natEnc) barrettPowStepFn :=
  let mTest := TM2Spec.comp baProj5_3 baIsZero
  let mDone := TM2Spec.comp baProj5_1 (tmInr nat5Enc natEnc)
  let mOdd := TM2Spec.comp baProj5_3 tmNatMod2
  let mNmu := TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)
  let mAccMul := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst nat2Enc nat3Enc) mNmu) (tmBarrettMulMod mulSpec)
  let mNewAcc := TM2Spec.cond mOdd mAccMul baProj5_1
  let mNewBase := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair baProj5_2 baProj5_2) mNmu) (tmBarrettMulMod mulSpec)
  let mNewE := TM2Spec.comp baProj5_3 tmNatShiftR1
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mNewAcc mNewBase) (TM2Spec.pair mNewE mNmu)) (tmInl nat5Enc natEnc)
  let mRaw := TM2Spec.cond mTest mDone mNext
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBarrettPowStep_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) {tM sM : ℕ}
    (ht1 : (tmBarrettMulMod mulSpec).timeOf ((x.1.1, x.1.2), (x.2.2.1, x.2.2.2)) ≤ tM)
    (ht2 : (tmBarrettMulMod mulSpec).timeOf ((x.1.2, x.1.2), (x.2.2.1, x.2.2.2)) ≤ tM)
    (hs1 : (tmBarrettMulMod mulSpec).spaceOf ((x.1.1, x.1.2), (x.2.2.1, x.2.2.2)) ≤ sM)
    (hs2 : (tmBarrettMulMod mulSpec).spaceOf ((x.1.2, x.1.2), (x.2.2.1, x.2.2.2)) ≤ sM) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length +
      (natEnc x.2.2.1).length + (natEnc x.2.2.2).length + 1
    (tmBarrettPowStep mulSpec).timeOf x ≤ 128 * tM + 1500000 * L ∧
    (tmBarrettPowStep mulSpec).spaceOf x ≤ 2 * sM + 20000 * L := by
  intro L
  have hp5 := baProj5_cost x; dsimp only at hp5
  have hNmu_t : (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)).timeOf x ≤ 500 * L := by
    refine le_trans (ba_comp_t (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc) x le_rfl le_rfl
      (l := 20 * L) (by simp only [ba_nat5Enc_length, ba_nat3Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  have hNmu_s : (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc)).spaceOf x ≤ 100 * L := by
    refine le_trans (ba_comp_s (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc) x le_rfl le_rfl
      (l := 20 * L) (by simp only [ba_nat5Enc_length, ba_nat3Enc_length, ba_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
  have hInL : (nat5Enc x).length ≤ 14 * L := by simp only [ba_nat5Enc_length, L]; omega
  have hMul1L : (natEnc (barrettMulModFn x.1.1 x.1.2 x.2.2.1 x.2.2.2)).length ≤ L :=
    le_trans (barrettMulModFn_length_le _ _ _ _) (by dsimp only [L]; omega)
  have hMul2L : (natEnc (barrettMulModFn x.1.2 x.1.2 x.2.2.1 x.2.2.2)).length ≤ L :=
    le_trans (barrettMulModFn_length_le _ _ _ _) (by dsimp only [L]; omega)
  have hAccL : (natEnc (if decide (x.2.1 % 2 = 1) then barrettMulModFn x.1.1 x.1.2 x.2.2.1 x.2.2.2 else x.1.1)).length ≤ L := by
    split_ifs; exact hMul1L; dsimp only [L]; omega
  have hDivL : (natEnc (x.2.1 / 2)).length ≤ L := le_trans (natEnc_length_div_le _ _) (by dsimp only [L]; omega)
  have hNextL : (nat5Enc ((if decide (x.2.1 % 2 = 1) then barrettMulModFn x.1.1 x.1.2 x.2.2.1 x.2.2.2 else x.1.1,
      barrettMulModFn x.1.2 x.1.2 x.2.2.1 x.2.2.2), (x.2.1 / 2, (x.2.2.1, x.2.2.2)))).length ≤ 21 * L := by
    simp only [ba_nat5Enc_length]; dsimp only [L] at hAccL hMul2L hDivL ⊢; omega
  have hOutL : (sumBitEnc nat5Enc natEnc (if decide (x.2.1 = 0) then .inr x.1.1
      else .inl ((if decide (x.2.1 % 2 = 1) then barrettMulModFn x.1.1 x.1.2 x.2.2.1 x.2.2.2 else x.1.1,
        barrettMulModFn x.1.2 x.1.2 x.2.2.1 x.2.2.2), (x.2.1 / 2, (x.2.2.1, x.2.2.2))))).length ≤ 22 * L := by
    by_cases he : x.2.1 = 0
    · simp only [he, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, L]; omega
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      dsimp only [L] at hNextL ⊢; omega
  dsimp only [tmBarrettPowStep, TM2Spec.weaken]
  constructor
  · have hTest := ba_comp_t baProj5_3 baIsZero x hp5.2.2.2.2.1 (t₂ := 500 * L)
      (le_trans (baIsZero_cost x.2.1).1 (by dsimp only [L]; omega))
      (l := 18 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hDone := ba_comp_t baProj5_1 (tmInr nat5Enc natEnc) x hp5.1 (tmInr_timeOf_le nat5Enc natEnc x.1.1)
      (l := 18 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hInL ⊢; omega)
    have hOdd := ba_comp_t baProj5_3 tmNatMod2 x hp5.2.2.2.2.1 (tmNatMod2_timeOf_le x.2.1)
      (l := 18 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hFst_t : (TM2Spec.fst nat2Enc nat3Enc).timeOf x ≤ 60 * L := by
      simp only [tm2Spec_fst_timeOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
    have hPairAcc := ba_pair_t (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc))
      x hFst_t hNmu_t (l := 25 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL ⊢; omega)
    have hAccMul := ba_comp_t _ (tmBarrettMulMod mulSpec) x hPairAcc ht1
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hMul1L ⊢; omega)
    have hNewAcc := ba_cond_t (TM2Spec.comp baProj5_3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc))) (tmBarrettMulMod mulSpec))
      baProj5_1 x hOdd (t1 := 2 * tM + 4000 * L)
      (by split_ifs; exact le_trans hAccMul (by dsimp only [L]; omega); exact le_trans hp5.1 (by dsimp only [L]; omega))
      (l := 16 * L) (by dsimp only [L] at hInL hAccL ⊢; omega)
    have hPairBB := ba_pair_t baProj5_2 baProj5_2 x hp5.2.2.1 hp5.2.2.1
      (l := 18 * L) (by dsimp only [L] at hInL ⊢; omega)
    have hPairBase := ba_pair_t _ (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc))
      x hPairBB hNmu_t (l := 25 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL ⊢; omega)
    have hNewBase := ba_comp_t _ (tmBarrettMulMod mulSpec) x hPairBase ht2
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hMul2L ⊢; omega)
    have hNewE := ba_comp_t baProj5_3 tmNatShiftR1 x hp5.2.2.2.2.1 (tmNatShiftR1_timeOf_le x.2.1)
      (l := 18 * L) (by dsimp only [L] at hInL hDivL ⊢; omega)
    have hPairAB := ba_pair_t _ _ x hNewAcc hNewBase
      (l := 18 * L) (by dsimp only [L] at hInL hAccL hMul2L ⊢; omega)
    have hPairEM := ba_pair_t _ _ x hNewE hNmu_t
      (l := 22 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hDivL ⊢; omega)
    have hPairAll := ba_pair_t _ _ x hPairAB hPairEM
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length, ba_nat3Enc_length]; dsimp only [L] at hInL hAccL hMul2L hDivL ⊢; omega)
    have hNext := ba_comp_t _ (tmInl nat5Enc natEnc) x hPairAll (tmInl_timeOf_le nat5Enc natEnc _)
      (l := 60 * L) (by simp only [sumBitEnc, List.length_cons, pairBitEnc_length, ba_nat5Enc_length, ba_nat3Enc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hAccL hMul2L hDivL ⊢; omega)
    refine le_trans (ba_cond_t _ _ _ x hTest (t1 := 64 * tM + 700000 * L)
      (by split_ifs
          · exact le_trans hDone (by dsimp only [L]; omega)
          · refine le_trans hNext ?_
            simp only [ba_nat5Enc_length]
            dsimp only [L] at hAccL hMul2L hDivL ⊢; omega)
      (l := 40 * L) (by
        by_cases he : x.2.1 = 0
        · simp only [he, decide_true, ↓reduceIte]; change (nat5Enc x).length + (true :: natEnc x.1.1).length + 1 ≤ 40 * L
          simp only [List.length_cons]; dsimp only [L] at hInL ⊢; omega
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
          change (nat5Enc x).length + (false :: nat5Enc _).length + 1 ≤ 40 * L
          simp only [List.length_cons, ba_nat5Enc_length]; dsimp only [L] at hInL hAccL hMul2L hDivL ⊢; omega)) ?_
    dsimp only [L] at hTest ⊢; omega
  · have hTest := ba_comp_s baProj5_3 baIsZero x hp5.2.2.2.2.2.1 (s₂ := 60 * L)
      (le_trans (baIsZero_cost x.2.1).2 (by dsimp only [L]; omega))
      (l := 18 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hDone := ba_comp_s baProj5_1 (tmInr nat5Enc natEnc) x hp5.2.1 (tmInr_spaceOf_le nat5Enc natEnc x.1.1)
      (l := 18 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hInL ⊢; omega)
    have hOdd := ba_comp_s baProj5_3 tmNatMod2 x hp5.2.2.2.2.2.1 (tmNatMod2_spaceOf_le x.2.1)
      (l := 18 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hFst_s : (TM2Spec.fst nat2Enc nat3Enc).spaceOf x ≤ 40 * L := by
      simp only [tm2Spec_fst_spaceOf, ba_nat2Enc_length, ba_nat3Enc_length, L]; omega
    have hPairAcc := ba_pair_s (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc))
      x hFst_s hNmu_s (l := 25 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL ⊢; omega)
    have hAccMul := ba_comp_s _ (tmBarrettMulMod mulSpec) x hPairAcc hs1
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hMul1L ⊢; omega)
    have hNewAcc := ba_cond_s (TM2Spec.comp baProj5_3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc))) (tmBarrettMulMod mulSpec))
      baProj5_1 x hOdd (s1 := sM + 350 * L)
      (by split_ifs; exact le_trans hAccMul (by dsimp only [L]; omega); exact le_trans hp5.2.1 (by dsimp only [L]; omega))
      (l := 16 * L) (by dsimp only [L] at hInL hAccL ⊢; omega)
    have hPairBB := ba_pair_s baProj5_2 baProj5_2 x hp5.2.2.2.1 hp5.2.2.2.1
      (l := 18 * L) (by dsimp only [L] at hInL ⊢; omega)
    have hPairBase := ba_pair_s _ (TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) (TM2Spec.snd natEnc nat2Enc))
      x hPairBB hNmu_s (l := 25 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL ⊢; omega)
    have hNewBase := ba_comp_s _ (tmBarrettMulMod mulSpec) x hPairBase hs2
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat4Enc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hMul2L ⊢; omega)
    have hNewE := ba_comp_s baProj5_3 tmNatShiftR1 x hp5.2.2.2.2.2.1 (tmNatShiftR1_spaceOf_le x.2.1)
      (l := 18 * L) (by dsimp only [L] at hInL hDivL ⊢; omega)
    have hPairAB := ba_pair_s _ _ x hNewAcc hNewBase
      (l := 18 * L) (by dsimp only [L] at hInL hAccL hMul2L ⊢; omega)
    have hPairEM := ba_pair_s _ _ x hNewE hNmu_s
      (l := 22 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hDivL ⊢; omega)
    have hPairAll := ba_pair_s _ _ x hPairAB hPairEM
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length, ba_nat3Enc_length]; dsimp only [L] at hInL hAccL hMul2L hDivL ⊢; omega)
    have hNext := ba_comp_s _ (tmInl nat5Enc natEnc) x hPairAll (tmInl_spaceOf_le nat5Enc natEnc _)
      (l := 60 * L) (by simp only [sumBitEnc, List.length_cons, pairBitEnc_length, ba_nat5Enc_length, ba_nat3Enc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hAccL hMul2L hDivL ⊢; omega)
    refine le_trans (ba_cond_s _ _ _ x hTest (s1 := 2 * sM + 15000 * L)
      (by split_ifs
          · exact le_trans hDone (by dsimp only [L]; omega)
          · refine le_trans hNext ?_
            simp only [ba_nat5Enc_length]
            dsimp only [L] at hAccL hMul2L hDivL ⊢; omega)
      (l := 40 * L) (by
        by_cases he : x.2.1 = 0
        · simp only [he, decide_true, ↓reduceIte]; change (nat5Enc x).length + (true :: natEnc x.1.1).length + 1 ≤ 40 * L
          simp only [List.length_cons]; dsimp only [L] at hInL ⊢; omega
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
          change (nat5Enc x).length + (false :: nat5Enc _).length + 1 ≤ 40 * L
          simp only [List.length_cons, ba_nat5Enc_length]; dsimp only [L] at hInL hAccL hMul2L hDivL ⊢; omega)) ?_
    dsimp only [L] at hTest ⊢; omega

/-- Helper per-step `tmBarrettMulMod` bound choosing tight `L + 2` on valid inputs and `3 * B + 2` on malformed inputs. -/
private noncomputable def powStepMulT
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) : ℕ :=
  let B := max (natEnc x.1.1).length (max (natEnc x.1.2).length (max (natEnc x.2.2.1).length (natEnc x.2.2.2).length))
  if 1 ≤ x.2.2.1 ∧ x.1.1 < x.2.2.1 ∧ x.1.2 < x.2.2.1 ∧ x.2.2.2 = barrettRecip x.2.2.1 then
    220 * mulSpecTimeMax mulSpec ((natEnc x.2.2.1).length + 2) + 8 * 10 ^ 7 * ((natEnc x.2.2.1).length + 1)
  else
    220 * mulSpecTimeMax mulSpec (3 * B + 2) + 8 * 10 ^ 7 * (B + 1)

private noncomputable def powStepMulS
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) : ℕ :=
  let B := max (natEnc x.1.1).length (max (natEnc x.1.2).length (max (natEnc x.2.2.1).length (natEnc x.2.2.2).length))
  if 1 ≤ x.2.2.1 ∧ x.1.1 < x.2.2.1 ∧ x.1.2 < x.2.2.1 ∧ x.2.2.2 = barrettRecip x.2.2.1 then
    3 * mulSpecSpaceMax mulSpec ((natEnc x.2.2.1).length + 2) + 90000 * ((natEnc x.2.2.1).length + 1)
  else
    3 * mulSpecSpaceMax mulSpec (3 * B + 2) + 90000 * (B + 1)

private lemma tmBarrettMulMod_uncond_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {a b n μ B : ℕ}
    (ha : (natEnc a).length ≤ B) (hb : (natEnc b).length ≤ B)
    (hn : (natEnc n).length ≤ B) (hμ : (natEnc μ).length ≤ B) :
    (tmBarrettMulMod mulSpec).timeOf ((a, b), (n, μ)) ≤
      220 * mulSpecTimeMax mulSpec (3 * B + 2) + 8 * 10 ^ 7 * (B + 1) ∧
    (tmBarrettMulMod mulSpec).spaceOf ((a, b), (n, μ)) ≤
      3 * mulSpecSpaceMax mulSpec (3 * B + 2) + 90000 * (B + 1) := by
  have hc := tmBarrettMulMod_cost mulSpec ((a, b), (n, μ))
  dsimp only at hc
  have hzL : (natEnc (a * b)).length ≤ 2 * B := le_trans (natEnc_length_mul_le a b) (by omega)
  have hzHiL : (natEnc (a * b / 2 ^ (natEnc n).length)).length ≤ 2 * B :=
    le_trans (natEnc_length_div_le _ _) hzL
  have hqL : (natEnc (a * b / 2 ^ (natEnc n).length * μ / 2 ^ (natEnc n).length)).length ≤ 3 * B :=
    le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_mul_le _ _) (by omega))
  have hm1t := le_mulSpecTimeMax mulSpec (a := a) (b := b) (k := 3 * B + 2) (by omega) (by omega)
  have hm2t := le_mulSpecTimeMax mulSpec (a := a * b / 2 ^ (natEnc n).length) (b := μ) (k := 3 * B + 2) (by omega) (by omega)
  have hm3t := le_mulSpecTimeMax mulSpec (a := a * b / 2 ^ (natEnc n).length * μ / 2 ^ (natEnc n).length) (b := n) (k := 3 * B + 2) (by omega) (by omega)
  have hm1s := le_mulSpecSpaceMax mulSpec (a := a) (b := b) (k := 3 * B + 2) (by omega) (by omega)
  have hm2s := le_mulSpecSpaceMax mulSpec (a := a * b / 2 ^ (natEnc n).length) (b := μ) (k := 3 * B + 2) (by omega) (by omega)
  have hm3s := le_mulSpecSpaceMax mulSpec (a := a * b / 2 ^ (natEnc n).length * μ / 2 ^ (natEnc n).length) (b := n) (k := 3 * B + 2) (by omega) (by omega)
  exact ⟨by omega, by omega⟩

private noncomputable def tmBarrettPowLoop
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat5Enc natEnc (fun x => barrettPowLoopFn x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let B : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → ℕ := fun x =>
    max (natEnc x.1.1).length (max (natEnc x.1.2).length (max (natEnc x.2.2.1).length (natEnc x.2.2.2).length))
  let W : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → ℕ := fun x => 4 * B x + (natEnc x.2.1).length + 1
  tmLoopBounded (fun x => barrettPowLoopFn x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (tmBarrettPowStep mulSpec)
    (fun x => ((natEnc x.2.1).length + 1) * (260 * powStepMulT mulSpec x + 3100000 * W x))
    (fun x => 2 * powStepMulS mulSpec x + 21000 * W x)
    (fun x0 => by
      set B0 := B x0
      set W0 := W x0
      let valid0 : Prop :=
        1 ≤ x0.2.2.1 ∧ x0.1.1 < x0.2.2.1 ∧ x0.1.2 < x0.2.2.1 ∧ x0.2.2.2 = barrettRecip x0.2.2.1
      let I : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → Prop := fun y =>
        y.2.2.1 = x0.2.2.1 ∧ y.2.2.2 = x0.2.2.2 ∧
        (natEnc y.1.1).length ≤ B0 ∧ (natEnc y.1.2).length ≤ B0 ∧
        (natEnc y.2.1).length ≤ (natEnc x0.2.1).length ∧
        (valid0 → y.1.1 < y.2.2.1 ∧ y.1.2 < y.2.2.1)
      let Φ : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → ℕ := fun y => (natEnc y.2.1).length
      refine loopTrace_of_measure I Φ (fun y => barrettPowLoopFn y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
        (260 * powStepMulT mulSpec x0 + 3100000 * W0)
        (2 * powStepMulS mulSpec x0 + 21000 * W0)
        (fun y hy => by
          rcases hy with ⟨hyn, hyμ, hy1, hy2, hye, hyval⟩
          have hynL : (natEnc y.2.2.1).length ≤ B0 := by rw [hyn]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          have hyμL : (natEnc y.2.2.2).length ≤ B0 := by rw [hyμ]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length +
              (natEnc y.2.2.1).length + (natEnc y.2.2.2).length + 1 ≤ W0 := by
            dsimp only [W0, W, B0]; omega
          have hB0W : B0 ≤ W0 := by dsimp only [W0, W, B0]; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hmul_bds :
              (tmBarrettMulMod mulSpec).timeOf ((y.1.1, y.1.2), (y.2.2.1, y.2.2.2)) ≤ powStepMulT mulSpec x0 ∧
              (tmBarrettMulMod mulSpec).timeOf ((y.1.2, y.1.2), (y.2.2.1, y.2.2.2)) ≤ powStepMulT mulSpec x0 ∧
              (tmBarrettMulMod mulSpec).spaceOf ((y.1.1, y.1.2), (y.2.2.1, y.2.2.2)) ≤ powStepMulS mulSpec x0 ∧
              (tmBarrettMulMod mulSpec).spaceOf ((y.1.2, y.1.2), (y.2.2.1, y.2.2.2)) ≤ powStepMulS mulSpec x0 := by
            by_cases hv : valid0
            · rcases hv with ⟨hn1, _, _, hμeq⟩
              rcases hyval ⟨hn1, ‹_›, ‹_›, hμeq⟩ with ⟨hylt1, hylt2⟩
              have h1 := tmBarrettMulMod_valid_cost mulSpec (a := y.1.1) (b := y.1.2) (n := x0.2.2.1) hn1 (hyn ▸ hylt1) (hyn ▸ hylt2)
              have h2 := tmBarrettMulMod_valid_cost mulSpec (a := y.1.2) (b := y.1.2) (n := x0.2.2.1) hn1 (hyn ▸ hylt2) (hyn ▸ hylt2)
              dsimp only [powStepMulT, powStepMulS]
              have hv' : 1 ≤ x0.2.2.1 ∧ x0.1.1 < x0.2.2.1 ∧ x0.1.2 < x0.2.2.1 ∧ x0.2.2.2 = barrettRecip x0.2.2.1 :=
                ⟨hn1, ‹_›, ‹_›, hμeq⟩
              simp only [hv', ↓reduceIte, hyn, hyμ, hμeq]
              exact ⟨h1.1, h2.1, h1.2, h2.2⟩
            · have h1 := tmBarrettMulMod_uncond_cost mulSpec (B := B0) hy1 hy2 hynL hyμL
              have h2 := tmBarrettMulMod_uncond_cost mulSpec (B := B0) hy2 hy2 hynL hyμL
              dsimp only [powStepMulT, powStepMulS]
              dsimp only [valid0] at hv
              simp only [hv, ↓reduceIte]
              exact ⟨h1.1, h2.1, h1.2, h2.2⟩
          have hst := tmBarrettPowStep_cost mulSpec y hmul_bds.1 hmul_bds.2.1 hmul_bds.2.2.1 hmul_bds.2.2.2
          dsimp only at hst
          have hInL : (nat5Enc y).length ≤ 14 * W0 := by simp only [ba_nat5Enc_length]; omega
          have hOutL : (match barrettPowStepFn y with
              | .inl y' => (nat5Enc y').length | .inr b => (natEnc b).length) ≤ 21 * W0 := by
            dsimp only [barrettPowStepFn]
            by_cases he : y.2.1 = 0
            · simp only [he, decide_true, ↓reduceIte]; omega
            · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
              change (nat5Enc _).length ≤ 21 * W0
              rw [ba_nat5Enc_length]; dsimp only
              have h1 := le_trans (barrettMulModFn_length_le y.1.1 y.1.2 y.2.2.1 y.2.2.2) hynL
              have h2 := le_trans (barrettMulModFn_length_le y.1.2 y.1.2 y.2.2.1 y.2.2.2) hynL
              have h3 := natEnc_length_div_le y.2.1 2
              by_cases hodd : y.2.1 % 2 = 1
              · simp only [hodd, decide_true, ↓reduceIte]; omega
              · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨?_, ?_, ?_⟩
          · cases hs : barrettPowStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · cases hs : barrettPowStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · dsimp only [barrettPowStepFn]
            by_cases he : y.2.1 = 0
            · simp only [he, decide_true, ↓reduceIte]; rw [barrettPowLoopFn]; simp
            · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hdiv_lt : (natEnc (y.2.1 / 2)).length < (natEnc y.2.1).length := by
                have hlen := congrArg List.length (natEnc_cons_div_mod he)
                simp only [List.length_cons] at hlen; omega
              have hm1L : (natEnc (barrettMulModFn y.1.1 y.1.2 y.2.2.1 y.2.2.2)).length ≤ B0 :=
                le_trans (barrettMulModFn_length_le _ _ _ _) hynL
              have hm2L : (natEnc (barrettMulModFn y.1.2 y.1.2 y.2.2.1 y.2.2.2)).length ≤ B0 :=
                le_trans (barrettMulModFn_length_le _ _ _ _) hynL
              refine ⟨⟨hyn, hyμ, ?_, hm2L, le_trans (le_of_lt hdiv_lt) hye, fun hv => ?_⟩, ?_, hdiv_lt⟩
              · by_cases hodd : y.2.1 % 2 = 1
                · simp only [hodd, decide_true, ↓reduceIte]; exact hm1L
                · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hy1
              · have hn1 : 1 ≤ y.2.2.1 := hyn ▸ hv.1
                exact ⟨by split_ifs; exact barrettMulModFn_lt hn1; exact (hyval hv).1,
                       barrettMulModFn_lt hn1⟩
              · conv_rhs => rw [barrettPowLoopFn]
                simp only [he, ↓reduceIte]
                by_cases hodd : y.2.1 % 2 = 1
                · simp only [hodd, decide_true, ↓reduceIte]
                · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte])
        x0 ⟨rfl, rfl, le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), le_rfl,
          fun hv => ⟨hv.2.1, hv.2.2.1⟩⟩)

/-- **Barrett modular exponentiation `tmBarrettPowMod (mulSpec)`**:
Given `((a, e), (n, μ))`, computes `barrettPowModFn a e n μ` (`= a ^ e % n` for `n ≥ 1`, `a < n`,
`μ = barrettRecip n`) in `O((|e| + 1) * (mulTime(L + 2) + |e| + L + 1))` time and
`O(mulSpace(L + 2) + |e| + L + 1)` space! -/
noncomputable def tmBarrettPowMod
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc natEnc (fun x => barrettPowModFn x.1.1 x.1.2 x.2.1 x.2.2) :=
  let mLe1 := TM2Spec.comp (TM2Spec.pair baProj4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatLe
  let mInit := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 1) baProj4_1)
    (TM2Spec.pair baProj4_2 (TM2Spec.snd nat2Enc nat2Enc))
  let mPos := TM2Spec.comp mInit (tmBarrettPowLoop mulSpec)
  let mRaw := TM2Spec.cond mLe1 (TM2Spec.const nat4Enc natEnc 0) mPos
  mRaw.weaken (fun x => by simp [barrettPowModFn]) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Tight time and space bounds for `tmBarrettPowMod` on valid Barrett inputs (`n ≥ 1`, `a < n`, `μ = barrettRecip n`). -/
theorem tmBarrettPowMod_valid_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {a e n : ℕ} (hn : 1 ≤ n) (ha : a < n) :
    let L := (natEnc n).length
    let E := (natEnc e).length + 1
    (tmBarrettPowMod mulSpec).timeOf ((a, e), (n, barrettRecip n)) ≤
      3 * 10 ^ 5 * E * mulSpecTimeMax mulSpec (L + 2) + 10 ^ 11 * E * (E + L) ∧
    (tmBarrettPowMod mulSpec).spaceOf ((a, e), (n, barrettRecip n)) ≤
      10 * mulSpecSpaceMax mulSpec (L + 2) + 600000 * (E + L) := by
  intro L E
  set μ := barrettRecip n
  set x : (ℕ × ℕ) × (ℕ × ℕ) := ((a, e), (n, μ))
  have haL : (natEnc a).length ≤ L := natEnc_length_mono (le_of_lt ha)
  have hμL : (natEnc μ).length ≤ L + 2 := barrettRecip_length_le n
  have hEL1 : 1 ≤ E + L := by dsimp only [E]; omega
  have hE1 : 1 ≤ E := by dsimp only [E]; omega
  have hE_le : E + L ≤ E * (E + L) := by nlinarith only [hE1, hEL1]
  have hLn : (natEnc n).length ≤ E + L := by dsimp only [E, L]; omega
  have hLe : (natEnc e).length ≤ E + L := by dsimp only [E, L]; omega
  have hLa : (natEnc a).length ≤ E + L := le_trans haL hLn
  have hLμ : (natEnc μ).length ≤ 3 * (E + L) := by dsimp only [E, L] at hμL ⊢; omega
  have hLsum : (natEnc a).length + (natEnc e).length + (natEnc n).length + (natEnc μ).length + 1 ≤ 6 * (E + L) := by
    dsimp only [E, L] at haL hμL ⊢; omega
  have hp4 := baProj4_cost x; dsimp only [x] at hp4
  have hInL : (nat4Enc x).length ≤ 20 * (E + L) := by
    simp only [ba_nat4Enc_length, x]; omega
  dsimp only [x] at hInL
  have hOutL : (natEnc (barrettPowModFn a e n μ)).length ≤ E + L := by
    rw [barrettPowModFn_eq hn ha]; exact le_trans (natEnc_length_mod_le_right (by omega)) hLn
  dsimp only [tmBarrettPowMod, TM2Spec.weaken]
  constructor
  · have hC1_t : (TM2Spec.const nat4Enc natEnc 1).timeOf x ≤ 50 * (E + L) := by
      simp only [tm2Spec_const_timeOf, natEnc_length_one, x]; omega
    have hPairN1 := ba_pair_t baProj4_3 (TM2Spec.const nat4Enc natEnc 1) x
      (t₁ := 2500 * (E + L)) (le_trans hp4.2.2.2.2.1 (by omega)) hC1_t
      (l := 24 * (E + L)) (by simp only [natEnc_length_one, x]; omega)
    have hLe1 := ba_comp_t _ tmNatLe x hPairN1 (tmNatLe_timeOf_le (n, 1))
      (l := 28 * (E + L)) (by simp only [pairBitEnc_length, natEnc_length_one, boolBitEnc, List.length_singleton, x]; omega)
    have hC0_t : (TM2Spec.const nat4Enc natEnc 0).timeOf x ≤ 50 * (E + L) := by
      simp only [tm2Spec_const_timeOf, natEnc_length_zero, x]; omega
    refine le_trans (ba_cond_t _ (TM2Spec.const nat4Enc natEnc 0) _ x hLe1
      (t1 := 130000 * E * mulSpecTimeMax mulSpec (L + 2) + 48 * 10 ^ 9 * E * (E + L)) ?_
      (l := 24 * (E + L)) (by
        have h := (show (natEnc (if decide (n ≤ 1) then 0 else barrettPowLoopFn 1 a e n μ)).length ≤ E + L by
          simpa only [barrettPowModFn, decide_eq_true_eq] using hOutL)
        dsimp only [x]; omega)) ?_
    · split_ifs with hn1
      · nlinarith only [hC0_t, hE_le, Nat.zero_le (E * mulSpecTimeMax mulSpec (L + 2))]
      · have hn2 : 1 < n := by
          have : ¬ n ≤ 1 := by simpa [decide_eq_true_eq] using hn1
          omega
        set xInit : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) := ((1, a), (e, (n, μ)))
        have hInitL : (nat5Enc xInit).length ≤ 30 * (E + L) := by
          simp only [ba_nat5Enc_length, natEnc_length_one, xInit]; omega
        dsimp only [xInit] at hInitL
        have hP1 := ba_pair_t (TM2Spec.const nat4Enc natEnc 1) baProj4_1 x hC1_t
          (t₂ := 2500 * (E + L)) (le_trans hp4.1 (by omega)) (l := 24 * (E + L))
          (by simp only [natEnc_length_one, x]; omega)
        have hSnd_t : (TM2Spec.snd nat2Enc nat2Enc).timeOf x ≤ 60 * (E + L) := by
          simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, x]; omega
        have hP2 := ba_pair_t baProj4_2 (TM2Spec.snd nat2Enc nat2Enc) x
          (t₁ := 2500 * (E + L)) (le_trans hp4.2.2.1 (by omega)) hSnd_t (l := 32 * (E + L))
          (by simp only [pairBitEnc_length, ba_nat2Enc_length, x]; omega)
        have hInit_t := ba_pair_t _ _ x hP1 hP2 (l := 44 * (E + L))
          (by simp only [pairBitEnc_length, ba_nat2Enc_length, natEnc_length_one, x]; omega)
        have hLoop_t : (tmBarrettPowLoop mulSpec).timeOf xInit ≤
            60000 * E * mulSpecTimeMax mulSpec (L + 2) + 23 * 10 ^ 9 * E * (E + L) := by
          dsimp only [tmBarrettPowLoop]
          rw [tmLoopBounded_timeOf]
          have hval : 1 ≤ xInit.2.2.1 ∧ xInit.1.1 < xInit.2.2.1 ∧ xInit.1.2 < xInit.2.2.1 ∧
              xInit.2.2.2 = barrettRecip xInit.2.2.1 := ⟨hn, hn2, ha, rfl⟩
          have hpm : powStepMulT mulSpec xInit =
              220 * mulSpecTimeMax mulSpec (L + 2) + 8 * 10 ^ 7 * (L + 1) := by
            dsimp only [powStepMulT]; simp only [hval, ↓reduceIte]; rfl
          rw [hpm]
          have hB_le : max (natEnc 1).length (max (natEnc a).length (max L (natEnc μ).length)) ≤ L + 2 := by
            rw [natEnc_length_one]; omega
          have hW_le : 4 * max (natEnc 1).length (max (natEnc a).length (max L (natEnc μ).length)) +
              (natEnc e).length + 1 ≤ 12 * (E + L) := by
            dsimp only [E, L]; omega
          have hFinL : (natEnc (barrettPowLoopFn 1 a e n μ)).length ≤ L := by
            rw [barrettPowLoopFn_eq hn hn2 ha]; exact natEnc_length_mod_le_right (by omega)
          have hStep : 260 * (220 * mulSpecTimeMax mulSpec (L + 2) + 8 * 10 ^ 7 * (L + 1)) +
              3100000 * (4 * max (natEnc 1).length (max (natEnc a).length (max L (natEnc μ).length)) + (natEnc e).length + 1) ≤
              58000 * mulSpecTimeMax mulSpec (L + 2) + 22 * 10 ^ 9 * (E + L) := by
            dsimp only [E, L] at hW_le ⊢; omega
          have hmul := Nat.mul_le_mul_left E hStep
          have hring : E * (58000 * mulSpecTimeMax mulSpec (L + 2) + 22 * 10 ^ 9 * (E + L)) =
              58000 * E * mulSpecTimeMax mulSpec (L + 2) + 22 * 10 ^ 9 * E * (E + L) := by ring
          have hrest : 4 * (nat5Enc xInit).length + 4 * (natEnc (barrettPowLoopFn 1 a e n μ)).length + 14 ≤
              200 * (E + L) := by dsimp only [xInit]; omega
          have hnn : 0 ≤ E * mulSpecTimeMax mulSpec (L + 2) := Nat.zero_le _
          change 4 * (nat5Enc xInit).length + E * _ + 4 * (natEnc (barrettPowLoopFn 1 a e n μ)).length + 14 ≤ _
          nlinarith only [hmul, hring, hrest, hE_le, hnn]
        have hFinL' : (natEnc (barrettPowLoopFn 1 a e n μ)).length ≤ E + L := by
          rw [barrettPowLoopFn_eq hn hn2 ha]; exact le_trans (natEnc_length_mod_le_right (by omega)) hLn
        refine le_trans (ba_comp_t _ (tmBarrettPowLoop mulSpec) x hInit_t hLoop_t
          (l := 60 * (E + L)) (by dsimp only [x]; omega)) ?_
        have hnn : 0 ≤ E * mulSpecTimeMax mulSpec (L + 2) := Nat.zero_le _
        nlinarith only [hInit_t, hE_le, hnn]
    · have hnn : 0 ≤ E * mulSpecTimeMax mulSpec (L + 2) := Nat.zero_le _
      simp only [natEnc_length_one]
      nlinarith only [hLn, hEL1, hE_le, hnn]
  · have hC1_s : (TM2Spec.const nat4Enc natEnc 1).spaceOf x ≤ 24 * (E + L) := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_one, x]; omega
    have hPairN1 := ba_pair_s baProj4_3 (TM2Spec.const nat4Enc natEnc 1) x
      (s₁ := 500 * (E + L)) (le_trans hp4.2.2.2.2.2.1 (by omega)) hC1_s
      (l := 24 * (E + L)) (by simp only [natEnc_length_one, x]; omega)
    have hLe1 := ba_comp_s _ tmNatLe x hPairN1 (tmNatLe_spaceOf_le (n, 1))
      (l := 28 * (E + L)) (by simp only [pairBitEnc_length, natEnc_length_one, boolBitEnc, List.length_singleton, x]; omega)
    have hC0_s : (TM2Spec.const nat4Enc natEnc 0).spaceOf x ≤ 24 * (E + L) := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_zero, x]; omega
    refine le_trans (ba_cond_s _ (TM2Spec.const nat4Enc natEnc 0) _ x hLe1
      (s1 := 8 * mulSpecSpaceMax mulSpec (L + 2) + 550000 * (E + L)) ?_
      (l := 24 * (E + L)) (by
        have h := (show (natEnc (if decide (n ≤ 1) then 0 else barrettPowLoopFn 1 a e n μ)).length ≤ E + L by
          simpa only [barrettPowModFn, decide_eq_true_eq] using hOutL)
        dsimp only [x]; omega)) ?_
    · split_ifs with hn1
      · omega
      · have hn2 : 1 < n := by
          have : ¬ n ≤ 1 := by simpa [decide_eq_true_eq] using hn1
          omega
        set xInit : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) := ((1, a), (e, (n, μ)))
        have hInitL : (nat5Enc xInit).length ≤ 30 * (E + L) := by
          simp only [ba_nat5Enc_length, natEnc_length_one, xInit]; omega
        dsimp only [xInit] at hInitL
        have hP1 := ba_pair_s (TM2Spec.const nat4Enc natEnc 1) baProj4_1 x hC1_s
          (s₂ := 500 * (E + L)) (le_trans hp4.2.1 (by omega)) (l := 24 * (E + L))
          (by simp only [natEnc_length_one, x]; omega)
        have hSnd_s : (TM2Spec.snd nat2Enc nat2Enc).spaceOf x ≤ 40 * (E + L) := by
          simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, x]; omega
        have hP2 := ba_pair_s baProj4_2 (TM2Spec.snd nat2Enc nat2Enc) x
          (s₁ := 500 * (E + L)) (le_trans hp4.2.2.2.1 (by omega)) hSnd_s (l := 32 * (E + L))
          (by simp only [pairBitEnc_length, ba_nat2Enc_length, x]; omega)
        have hInit_s := ba_pair_s _ _ x hP1 hP2 (l := 44 * (E + L))
          (by simp only [pairBitEnc_length, ba_nat2Enc_length, natEnc_length_one, x]; omega)
        have hLoop_s : (tmBarrettPowLoop mulSpec).spaceOf xInit ≤
            6 * mulSpecSpaceMax mulSpec (L + 2) + 480000 * (E + L) := by
          dsimp only [tmBarrettPowLoop]
          rw [tmLoopBounded_spaceOf]
          have hval : 1 ≤ xInit.2.2.1 ∧ xInit.1.1 < xInit.2.2.1 ∧ xInit.1.2 < xInit.2.2.1 ∧
              xInit.2.2.2 = barrettRecip xInit.2.2.1 := ⟨hn, hn2, ha, rfl⟩
          have hpm : powStepMulS mulSpec xInit =
              3 * mulSpecSpaceMax mulSpec (L + 2) + 90000 * (L + 1) := by
            dsimp only [powStepMulS]; simp only [hval, ↓reduceIte]; rfl
          rw [hpm]
          have hB_le : max (natEnc 1).length (max (natEnc a).length (max L (natEnc μ).length)) ≤ L + 2 := by
            rw [natEnc_length_one]; omega
          have hW_le : 4 * max (natEnc 1).length (max (natEnc a).length (max L (natEnc μ).length)) +
              (natEnc e).length + 1 ≤ 12 * (E + L) := by
            dsimp only [E, L]; omega
          have hFinL : (natEnc (barrettPowLoopFn 1 a e n μ)).length ≤ L := by
            rw [barrettPowLoopFn_eq hn hn2 ha]; exact natEnc_length_mod_le_right (by omega)
          dsimp only [xInit]; omega
        have hFinL' : (natEnc (barrettPowLoopFn 1 a e n μ)).length ≤ E + L := by
          rw [barrettPowLoopFn_eq hn hn2 ha]; exact le_trans (natEnc_length_mod_le_right (by omega)) hLn
        refine le_trans (ba_comp_s _ (tmBarrettPowLoop mulSpec) x hInit_s hLoop_s
          (l := 60 * (E + L)) (by dsimp only [x]; omega)) ?_
        omega
    · simp only [natEnc_length_one]; omega

attribute [irreducible] tmBarrettPowMod

/-! ## Section 7: 2-Adic Valuation & Odd Part `tmTwoAdicSplit` -/

private def twoAdicLoopFn (ν u : ℕ) : ℕ × ℕ :=
  if u = 0 then (ν, 0)
  else if u % 2 = 1 then (ν, u)
  else twoAdicLoopFn (ν + 1) (u / 2)
termination_by u
decreasing_by omega

private lemma twoAdicLoopFn_eq (ν m : ℕ) :
    twoAdicLoopFn ν m = (ν + m.factorization 2, m / 2 ^ (m.factorization 2)) := by
  induction m using Nat.strong_induction_on generalizing ν with
  | h m ih =>
    rw [twoAdicLoopFn]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte]
        rw [ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide))]
        have hm2 : m = 2 * (m / 2) := by omega
        have hhd : m / 2 ≠ 0 := by omega
        have hfac : m.factorization 2 = (m / 2).factorization 2 + 1 := by
          conv_lhs => rw [hm2]
          rw [Nat.factorization_mul (by decide) hhd, Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two]
          omega
        rw [hfac, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        exact Prod.ext (by omega) rfl
      · simp only [h1, ↓reduceIte]
        have hndiv : ¬ 2 ∣ m := by omega
        have hfac : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndiv
        simp [hfac]

private def twoAdicStepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if decide (p.2 = 0) then .inr p
  else if decide (p.2 % 2 = 1) then .inr p
  else .inl (p.1 + 1, p.2 / 2)

private noncomputable def tmTwoAdicStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc nat2Enc) twoAdicStepFn :=
  let mZ := TM2Spec.comp (TM2Spec.snd natEnc natEnc) baIsZero
  let mOdd := TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatMod2
  let mDone := tmInr nat2Enc nat2Enc
  let mNext := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst natEnc natEnc) baSucc)
      (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftR1))
    (tmInl nat2Enc nat2Enc)
  let mRaw := TM2Spec.cond mZ mDone (TM2Spec.cond mOdd mDone mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmTwoAdicStep_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmTwoAdicStep.timeOf p ≤ 35000 * L ∧ tmTwoAdicStep.spaceOf p ≤ 800 * L := by
  intro L
  have hS := ba_natEnc_length_succ_le p.1
  have hD := natEnc_length_div_le p.2 2
  have hInL : (nat2Enc p).length ≤ 3 * L := by simp only [ba_nat2Enc_length, L]; omega
  have hNextL : (nat2Enc (p.1 + 1, p.2 / 2)).length ≤ 5 * L := by
    simp only [ba_nat2Enc_length]; dsimp only [L] at hS hD ⊢; omega
  have hOutL : (sumBitEnc nat2Enc nat2Enc (if decide (p.2 = 0) then .inr p
      else if decide (p.2 % 2 = 1) then .inr p else .inl (p.1 + 1, p.2 / 2))).length ≤ 6 * L := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons] <;> omega
  have hOutL2 : (sumBitEnc nat2Enc nat2Enc (if decide (p.2 % 2 = 1) then .inr p
      else .inl (p.1 + 1, p.2 / 2))).length ≤ 6 * L := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons] <;> omega
  dsimp only [tmTwoAdicStep, TM2Spec.weaken]
  constructor
  · have hZ := ba_comp_t (TM2Spec.snd natEnc natEnc) baIsZero p le_rfl (t₂ := 500 * L)
      (le_trans (baIsZero_cost p.2).1 (by dsimp only [L]; omega))
      (l := 6 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hZ' : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) baIsZero).timeOf p ≤ 1200 * L := by
      simp only [tm2Spec_snd_timeOf] at hZ; dsimp only [L] at hZ ⊢; omega
    have hOdd := ba_comp_t (TM2Spec.snd natEnc natEnc) tmNatMod2 p le_rfl (tmNatMod2_timeOf_le p.2)
      (l := 6 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hOdd' : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatMod2).timeOf p ≤ 200 * L := by
      simp only [tm2Spec_snd_timeOf] at hOdd; dsimp only [L] at hOdd ⊢; omega
    have hDone : (tmInr nat2Enc nat2Enc).timeOf p ≤ 20 * L := by
      have := tmInr_timeOf_le nat2Enc nat2Enc p; omega
    have hInc := ba_comp_t (TM2Spec.fst natEnc natEnc) baSucc p le_rfl (t₂ := 650 * L)
      (le_trans (baSucc_cost p.1).1 (by dsimp only [L]; omega))
      (l := 6 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hInL hS ⊢; omega)
    have hInc' : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) baSucc).timeOf p ≤ 1500 * L := by
      simp only [tm2Spec_fst_timeOf] at hInc; dsimp only [L] at hInc ⊢; omega
    have hSh := ba_comp_t (TM2Spec.snd natEnc natEnc) tmNatShiftR1 p le_rfl (tmNatShiftR1_timeOf_le p.2)
      (l := 6 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hInL hD ⊢; omega)
    have hSh' : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftR1).timeOf p ≤ 200 * L := by
      simp only [tm2Spec_snd_timeOf] at hSh; dsimp only [L] at hSh ⊢; omega
    have hPair := ba_pair_t _ _ p hInc' hSh' (l := 6 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hInL hS hD ⊢; omega)
    have hNext := ba_comp_t _ (tmInl nat2Enc nat2Enc) p hPair (tmInl_timeOf_le nat2Enc nat2Enc _)
      (l := 16 * L) (by simp only [sumBitEnc, List.length_cons, pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hS hD ⊢; omega)
    have hInner := ba_cond_t _ (tmInr nat2Enc nat2Enc) _ p hOdd' (t1 := 7500 * L)
      (by split_ifs; exact le_trans hDone (by omega); exact le_trans hNext (by omega))
      (l := 10 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length] at hInL hOutL2 ⊢; omega)
    refine le_trans (ba_cond_t _ (tmInr nat2Enc nat2Enc) _ p hZ' (t1 := 16000 * L)
      (by split_ifs; exact le_trans hDone (by omega); exact le_trans hInner (by omega))
      (l := 10 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length] at hInL hOutL ⊢; omega)) ?_
    omega
  · have hZ := ba_comp_s (TM2Spec.snd natEnc natEnc) baIsZero p le_rfl (s₂ := 60 * L)
      (le_trans (baIsZero_cost p.2).2 (by dsimp only [L]; omega))
      (l := 6 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hZ' : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) baIsZero).spaceOf p ≤ 90 * L := by
      simp only [tm2Spec_snd_spaceOf] at hZ; dsimp only [L] at hZ ⊢; omega
    have hOdd := ba_comp_s (TM2Spec.snd natEnc natEnc) tmNatMod2 p le_rfl (tmNatMod2_spaceOf_le p.2)
      (l := 6 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hOdd' : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatMod2).spaceOf p ≤ 40 * L := by
      simp only [tm2Spec_snd_spaceOf] at hOdd; dsimp only [L] at hOdd ⊢; omega
    have hDone : (tmInr nat2Enc nat2Enc).spaceOf p ≤ 15 * L := by
      have := tmInr_spaceOf_le nat2Enc nat2Enc p; omega
    have hInc := ba_comp_s (TM2Spec.fst natEnc natEnc) baSucc p le_rfl (s₂ := 80 * L)
      (le_trans (baSucc_cost p.1).2 (by dsimp only [L]; omega))
      (l := 6 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hInL hS ⊢; omega)
    have hInc' : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) baSucc).spaceOf p ≤ 110 * L := by
      simp only [tm2Spec_fst_spaceOf] at hInc; dsimp only [L] at hInc ⊢; omega
    have hSh := ba_comp_s (TM2Spec.snd natEnc natEnc) tmNatShiftR1 p le_rfl (tmNatShiftR1_spaceOf_le p.2)
      (l := 6 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hInL hD ⊢; omega)
    have hSh' : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftR1).spaceOf p ≤ 40 * L := by
      simp only [tm2Spec_snd_spaceOf] at hSh; dsimp only [L] at hSh ⊢; omega
    have hPair := ba_pair_s _ _ p hInc' hSh' (l := 6 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hInL hS hD ⊢; omega)
    have hNext := ba_comp_s _ (tmInl nat2Enc nat2Enc) p hPair (tmInl_spaceOf_le nat2Enc nat2Enc _)
      (l := 16 * L) (by simp only [sumBitEnc, List.length_cons, pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hS hD ⊢; omega)
    have hInner := ba_cond_s _ (tmInr nat2Enc nat2Enc) _ p hOdd' (s1 := 300 * L)
      (by split_ifs; exact le_trans hDone (by omega); exact le_trans hNext (by omega))
      (l := 10 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length] at hInL hOutL2 ⊢; omega)
    refine le_trans (ba_cond_s _ (tmInr nat2Enc nat2Enc) _ p hZ' (s1 := 500 * L)
      (by split_ifs; exact le_trans hDone (by omega); exact le_trans hInner (by omega))
      (l := 10 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length] at hInL hOutL ⊢; omega)) ?_
    omega

private noncomputable def tmTwoAdicLoop :
    TM2Spec nat2Enc nat2Enc (fun p => twoAdicLoopFn p.1 p.2) :=
  let W : ℕ × ℕ → ℕ := fun p => p.1 + (natEnc p.2).length + 2
  tmLoopBounded (fun p => twoAdicLoopFn p.1 p.2) tmTwoAdicStep
    (fun p => ((natEnc p.2).length + 1) * (80000 * W p))
    (fun p => 900 * W p)
    (fun p0 => by
      set W0 := W p0
      let I : ℕ × ℕ → Prop := fun y =>
        y.1 + (natEnc y.2).length ≤ p0.1 + (natEnc p0.2).length
      let Φ : ℕ × ℕ → ℕ := fun y => (natEnc y.2).length
      refine loopTrace_of_measure I Φ (fun y => twoAdicLoopFn y.1 y.2)
        (80000 * W0) (900 * W0)
        (fun y hy => by
          have hy1L : (natEnc y.1).length ≤ y.1 := natEnc_length_le_self y.1
          have hyL : (natEnc y.1).length + (natEnc y.2).length + 1 ≤ W0 := by
            dsimp only [I, W0, W] at hy ⊢; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hst := tmTwoAdicStep_cost y; dsimp only at hst
          have hInL : (nat2Enc y).length ≤ 3 * W0 := by simp only [ba_nat2Enc_length]; omega
          have hOutL : (match twoAdicStepFn y with
              | .inl y' => (nat2Enc y').length | .inr b => (nat2Enc b).length) ≤ 6 * W0 := by
            dsimp only [twoAdicStepFn]
            by_cases hz : y.2 = 0
            · simp only [hz, decide_true, ↓reduceIte]; omega
            · by_cases hodd : y.2 % 2 = 1
              · simp only [hz, hodd, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [hz, hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
                change (nat2Enc _).length ≤ 6 * W0
                rw [ba_nat2Enc_length]; dsimp only
                have h1 := ba_natEnc_length_succ_le y.1
                have h2 := natEnc_length_div_le y.2 2
                omega
          refine ⟨?_, ?_, ?_⟩
          · cases hs : twoAdicStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · cases hs : twoAdicStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · dsimp only [twoAdicStepFn]
            by_cases hz : y.2 = 0
            · simp only [hz, decide_true, ↓reduceIte]; rw [twoAdicLoopFn]; simp only [hz, ↓reduceIte]; exact Prod.ext rfl hz
            · by_cases hodd : y.2 % 2 = 1
              · simp only [hz, hodd, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                rw [twoAdicLoopFn]; simp [hz, hodd]
              · simp only [hz, hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hdiv_lt : (natEnc (y.2 / 2)).length < (natEnc y.2).length := by
                  have hlen := congrArg List.length (natEnc_cons_div_mod hz)
                  simp only [List.length_cons] at hlen; omega
                refine ⟨by dsimp only [I] at hy ⊢; omega, ?_, hdiv_lt⟩
                conv_rhs => rw [twoAdicLoopFn]
                simp [hz, hodd])
        p0 le_rfl)

/-- Computes `n ↦ (twoAdicExponent n, oddPartPred n) = (v_2(n - 1), (n - 1) / 2^(v_2(n - 1)))`
in `O((|n| + 1)^2)` time and `O(|n| + 1)` space. -/
noncomputable def tmTwoAdicSplit :
    TM2Spec natEnc nat2Enc (fun n => (twoAdicExponent n, oddPartPred n)) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 0) baPred) tmTwoAdicLoop
  mRaw.weaken (fun n => by
    simp only [twoAdicLoopFn_eq, zero_add, twoAdicExponent, oddPartPred])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmTwoAdicSplit_timeOf_le (n : ℕ) :
    tmTwoAdicSplit.timeOf n ≤ 500000 * ((natEnc n).length + 1) ^ 2 := by
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hPredL : (natEnc (n - 1)).length ≤ (natEnc n).length := natEnc_length_sub_le n 1
  have hν_le : twoAdicExponent n ≤ (natEnc n).length := by
    unfold twoAdicExponent
    by_cases hm : n - 1 = 0
    · simp [hm]
    · have hdvd : 2 ^ ((n - 1).factorization 2) ∣ (n - 1) := Nat.ordProj_dvd (n - 1) 2
      have hle : 2 ^ ((n - 1).factorization 2) ≤ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
      have hlt : 2 ^ ((n - 1).factorization 2) < 2 ^ (natEnc n).length :=
        lt_of_le_of_lt (le_trans hle (Nat.sub_le n 1)) (lt_two_pow_natEnc_length n)
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
  have hνL : (natEnc (twoAdicExponent n)).length ≤ L :=
    le_trans (natEnc_length_le_self _) (by dsimp only [L]; omega)
  have huL : (natEnc (oddPartPred n)).length ≤ L :=
    le_trans (natEnc_length_div_le _ _) (by dsimp only [L] at hPredL ⊢; omega)
  have hOutL : (nat2Enc (twoAdicLoopFn 0 (n - 1))).length ≤ 5 * L := by
    rw [twoAdicLoopFn_eq, zero_add, ba_nat2Enc_length]
    change 2 * (natEnc (twoAdicExponent n)).length + 2 + (natEnc (oddPartPred n)).length ≤ 5 * L
    omega
  dsimp only [tmTwoAdicSplit, TM2Spec.weaken]
  have hp := ba_pair_t (TM2Spec.const natEnc natEnc 0) baPred n le_rfl (baPred_cost n).1
    (l := 3 * L) (by simp only [natEnc_length_zero, L] at hPredL ⊢; omega)
  have hp' : (TM2Spec.pair (TM2Spec.const natEnc natEnc 0) baPred).timeOf n ≤ 1400 * L := by
    simp only [tm2Spec_const_timeOf, L] at hp ⊢; omega
  have hLoop : tmTwoAdicLoop.timeOf (0, n - 1) ≤ 200000 * L ^ 2 := by
    dsimp only [tmTwoAdicLoop]; rw [tmLoopBounded_timeOf]
    have h1 : (natEnc (n - 1)).length + 1 ≤ L := by dsimp only [L]; omega
    have h2 : 0 + (natEnc (n - 1)).length + 2 ≤ 2 * L := by dsimp only [L]; omega
    have hmul : ((natEnc (n - 1)).length + 1) * (80000 * (0 + (natEnc (n - 1)).length + 2)) ≤ 160000 * L ^ 2 := by
      have ha := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 80000 h2)
      have hb : L * (80000 * (2 * L)) = 160000 * L ^ 2 := by ring
      omega
    have hInL : (nat2Enc (0, n - 1)).length ≤ 3 * L := by
      simp only [ba_nat2Enc_length, natEnc_length_zero, L]; omega
    linarith only [hmul, hInL, hOutL, hL1, hLsq]
  have hInL' : (nat2Enc (0, n - 1)).length ≤ 3 * L := by
    simp only [ba_nat2Enc_length, natEnc_length_zero, L]; omega
  refine le_trans (ba_comp_t _ tmTwoAdicLoop n hp' hLoop (l := 12 * L)
    (by dsimp only [L] at hInL' hOutL ⊢; omega)) ?_
  linarith only [hL1, hLsq]

theorem tmTwoAdicSplit_spaceOf_le (n : ℕ) :
    tmTwoAdicSplit.spaceOf n ≤ 3000 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  have hPredL : (natEnc (n - 1)).length ≤ (natEnc n).length := natEnc_length_sub_le n 1
  have hν_le : twoAdicExponent n ≤ (natEnc n).length := by
    unfold twoAdicExponent
    by_cases hm : n - 1 = 0
    · simp [hm]
    · have hdvd : 2 ^ ((n - 1).factorization 2) ∣ (n - 1) := Nat.ordProj_dvd (n - 1) 2
      have hle : 2 ^ ((n - 1).factorization 2) ≤ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
      have hlt : 2 ^ ((n - 1).factorization 2) < 2 ^ (natEnc n).length :=
        lt_of_le_of_lt (le_trans hle (Nat.sub_le n 1)) (lt_two_pow_natEnc_length n)
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
  have hνL : (natEnc (twoAdicExponent n)).length ≤ L :=
    le_trans (natEnc_length_le_self _) (by dsimp only [L]; omega)
  have huL : (natEnc (oddPartPred n)).length ≤ L :=
    le_trans (natEnc_length_div_le _ _) (by dsimp only [L] at hPredL ⊢; omega)
  have hOutL : (nat2Enc (twoAdicLoopFn 0 (n - 1))).length ≤ 5 * L := by
    rw [twoAdicLoopFn_eq, zero_add, ba_nat2Enc_length]
    change 2 * (natEnc (twoAdicExponent n)).length + 2 + (natEnc (oddPartPred n)).length ≤ 5 * L
    omega
  dsimp only [tmTwoAdicSplit, TM2Spec.weaken]
  have hp := ba_pair_s (TM2Spec.const natEnc natEnc 0) baPred n le_rfl (baPred_cost n).2
    (l := 3 * L) (by simp only [natEnc_length_zero, L] at hPredL ⊢; omega)
  have hp' : (TM2Spec.pair (TM2Spec.const natEnc natEnc 0) baPred).spaceOf n ≤ 120 * L := by
    simp only [tm2Spec_const_spaceOf, natEnc_length_zero, L] at hp ⊢; omega
  have hLoop : tmTwoAdicLoop.spaceOf (0, n - 1) ≤ 2000 * L := by
    dsimp only [tmTwoAdicLoop]; rw [tmLoopBounded_spaceOf]
    have hInL : (nat2Enc (0, n - 1)).length ≤ 3 * L := by
      simp only [ba_nat2Enc_length, natEnc_length_zero, L]; omega
    dsimp only [L] at hPredL hInL hOutL ⊢; omega
  have hInL' : (nat2Enc (0, n - 1)).length ≤ 3 * L := by
    simp only [ba_nat2Enc_length, natEnc_length_zero, L]; omega
  refine le_trans (ba_comp_s _ tmTwoAdicLoop n hp' hLoop (l := 12 * L)
    (by dsimp only [L] at hInL' hOutL ⊢; omega)) ?_
  omega

attribute [irreducible] tmTwoAdicSplit

/-! ## Section 8: Strong Probable Prime Machine `tmStrongProbablePrime` -/

/-- Pure repeated-squaring loop checking `∃ j < jRem, (x^(2^j) % n) = n - 1`. -/
def sppLoopFn (x jRem n μ : ℕ) : Bool :=
  if jRem = 0 then false
  else if x = n - 1 then true
  else sppLoopFn (barrettMulModFn x x n μ) (jRem - 1) n μ
termination_by jRem
decreasing_by omega

private lemma sppLoopFn_eq {x jRem n : ℕ} (hn : 2 ≤ n) (hx : x < n) :
    sppLoopFn x jRem n (barrettRecip n) = true ↔
      ∃ j < jRem, (x : ZMod n) ^ (2 ^ j) = -1 := by
  induction jRem generalizing x with
  | zero =>
    rw [sppLoopFn]; simp
  | succ k ih =>
    rw [sppLoopFn]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hneg1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
      have h1 : (((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n)) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ n), ZMod.natCast_self]
      rw [Nat.cast_one] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hxeq : x = n - 1 ↔ (x : ZMod n) = -1 := by
      rw [← hneg1, ZMod.natCast_eq_natCast_iff]
      constructor
      · rintro rfl; rfl
      · intro hmod
        have h1 : x % n = (n - 1) % n := hmod
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
    by_cases hhit : x = n - 1
    · simp only [hhit, ↓reduceIte, true_iff]
      refine ⟨0, Nat.succ_pos k, ?_⟩
      simpa [hhit] using hxeq.mp hhit
    · simp only [hhit, ↓reduceIte]
      have hsq : barrettMulModFn x x n (barrettRecip n) = (x * x) % n :=
        barrettMulModFn_eq (by omega) hx hx
      have hsq_lt : barrettMulModFn x x n (barrettRecip n) < n := barrettMulModFn_lt (by omega)
      rw [ih hsq_lt, hsq]
      constructor
      · rintro ⟨j, hj, hpow⟩
        refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.pow_succ', pow_mul]
        have hcast : (((x * x) % n : ℕ) : ZMod n) = (x : ZMod n) ^ 2 := by
          rw [ZMod.natCast_mod, Nat.cast_mul, sq]
        simpa [hcast] using hpow
      · rintro ⟨j, hj, hpow⟩
        cases j with
        | zero =>
          simp only [pow_zero, pow_one] at hpow
          exact absurd (hxeq.mpr hpow) hhit
        | succ j' =>
          refine ⟨j', by omega, ?_⟩
          have hcast : (((x * x) % n : ℕ) : ZMod n) = (x : ZMod n) ^ 2 := by
            rw [ZMod.natCast_mod, Nat.cast_mul, sq]
          rw [hcast, ← pow_mul, ← Nat.pow_succ']
          exact hpow

/-- Pure strong probable prime decision function on `((a, n), (μ, (ν, u)))`. -/
def sppFn (a n μ ν u : ℕ) : Bool :=
  let x := barrettPowModFn a u n μ
  if x = 1 then true else sppLoopFn x ν n μ

/-- Exact correctness theorem matching `Model.StrongProbablePrime n a` for `n > 2`, `a < n`. -/
theorem sppFn_eq_decide_strongProbablePrime {a n : ℕ} (hn : 2 < n) (ha : a < n) :
    sppFn a n (barrettRecip n) (twoAdicExponent n) (oddPartPred n) =
      decide (Model.StrongProbablePrime n a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold sppFn Model.StrongProbablePrime
  dsimp only
  rw [barrettPowModFn_eq (by omega) ha]
  set x := a ^ oddPartPred n % n
  have hx_lt : x < n := Nat.mod_lt _ (by omega)
  have hx_cast : (x : ZMod n) = (a : ZMod n) ^ oddPartPred n := by
    dsimp only [x]; rw [ZMod.natCast_mod, Nat.cast_pow]
  have h1_iff : x = 1 ↔ (a : ZMod n) ^ oddPartPred n = 1 := by
    rw [← hx_cast]
    have h1eq : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := by simp
    rw [h1eq, ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h; rw [h]
    · intro hmod
      have h1 : x % n = 1 % n := hmod
      rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
  by_cases h1 : x = 1
  · simp only [h1, ↓reduceIte, true_iff]
    exact Or.inl (h1_iff.mp h1)
  · simp only [h1, ↓reduceIte, sppLoopFn_eq (by omega) hx_lt]
    constructor
    · rintro ⟨j, hj, hpow⟩
      refine Or.inr ⟨j, hj, ?_⟩
      rw [hx_cast, ← pow_mul, mul_comm] at hpow
      exact hpow
    · rintro (hpow1 | ⟨j, hj, hpow⟩)
      · exact absurd (h1_iff.mpr hpow1) h1
      · refine ⟨j, hj, ?_⟩
        rw [hx_cast, ← pow_mul, mul_comm]
        exact hpow

private def sppStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ Bool :=
  if decide (x.1.2 = 0) then .inr false
  else if decide (x.1.1 = x.2.1 - 1) then .inr true
  else .inl ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))

private noncomputable def tmSppNext
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc boolBitEnc)
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => .inl ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))) :=
  let mSq := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair baProj4_1 baProj4_1) (TM2Spec.snd nat2Enc nat2Enc)) (tmBarrettMulMod mulSpec)
  let mDec := TM2Spec.comp baProj4_2 baPred
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mSq mDec) (TM2Spec.snd nat2Enc nat2Enc)) (tmInl nat4Enc boolBitEnc)

private lemma tmSppNext_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) {tM sM : ℕ}
    (ht : (tmBarrettMulMod mulSpec).timeOf ((x.1.1, x.1.1), (x.2.1, x.2.2)) ≤ tM)
    (hs : (tmBarrettMulMod mulSpec).spaceOf ((x.1.1, x.1.1), (x.2.1, x.2.2)) ≤ sM) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmSppNext mulSpec).timeOf x ≤ 16 * tM + 150000 * L ∧
    (tmSppNext mulSpec).spaceOf x ≤ sM + 2000 * L := by
  intro L
  have hp4 := baProj4_cost x; dsimp only at hp4
  have hInL : (nat4Enc x).length ≤ 10 * L := by simp only [ba_nat4Enc_length, L]; omega
  have hSqL : (natEnc (barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2)).length ≤ L :=
    le_trans (barrettMulModFn_length_le _ _ _ _) (by dsimp only [L]; omega)
  have hDecL : (natEnc (x.1.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; omega)
  dsimp only [tmSppNext]
  constructor
  · have hPairXX := ba_pair_t baProj4_1 baProj4_1 x hp4.1 hp4.1 (l := 14 * L) (by dsimp only [L] at hInL ⊢; omega)
    have hSnd_t : (TM2Spec.snd nat2Enc nat2Enc).timeOf x ≤ 60 * L := by
      simp only [tm2Spec_snd_timeOf, ba_nat2Enc_length, L]; omega
    have hPairSq := ba_pair_t _ (TM2Spec.snd nat2Enc nat2Enc) x hPairXX hSnd_t
      (l := 20 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL ⊢; omega)
    have hSq := ba_comp_t _ (tmBarrettMulMod mulSpec) x hPairSq ht
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat4Enc_length]; dsimp only [L] at hInL hSqL ⊢; omega)
    have hDec := ba_comp_t baProj4_2 baPred x hp4.2.2.1 (t₂ := 650 * L)
      (le_trans (baPred_cost x.1.2).1 (by dsimp only [L]; omega))
      (l := 14 * L) (by dsimp only [L] at hInL hDecL ⊢; omega)
    have hPairSD := ba_pair_t _ _ x hSq hDec (l := 16 * L) (by dsimp only [nat4Enc] at hInL; dsimp only [L] at hInL hSqL hDecL ⊢; omega)
    have hPairAll := ba_pair_t _ (TM2Spec.snd nat2Enc nat2Enc) x hPairSD hSnd_t
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hSqL hDecL ⊢; omega)
    refine le_trans (ba_comp_t _ (tmInl nat4Enc boolBitEnc) x hPairAll (tmInl_timeOf_le nat4Enc boolBitEnc _)
      (l := 60 * L) (by simp only [sumBitEnc, List.length_cons, pairBitEnc_length, ba_nat4Enc_length]; dsimp only [L] at hInL hSqL hDecL ⊢; omega)) ?_
    simp only [ba_nat4Enc_length]; dsimp only [L] at hSqL hDecL ⊢; omega
  · have hPairXX := ba_pair_s baProj4_1 baProj4_1 x hp4.2.1 hp4.2.1 (l := 14 * L) (by dsimp only [L] at hInL ⊢; omega)
    have hSnd_s : (TM2Spec.snd nat2Enc nat2Enc).spaceOf x ≤ 30 * L := by
      simp only [tm2Spec_snd_spaceOf, ba_nat2Enc_length, L]; omega
    have hPairSq := ba_pair_s _ (TM2Spec.snd nat2Enc nat2Enc) x hPairXX hSnd_s
      (l := 20 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL ⊢; omega)
    have hSq := ba_comp_s _ (tmBarrettMulMod mulSpec) x hPairSq hs
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat4Enc_length]; dsimp only [L] at hInL hSqL ⊢; omega)
    have hDec := ba_comp_s baProj4_2 baPred x hp4.2.2.2.1 (s₂ := 80 * L)
      (le_trans (baPred_cost x.1.2).2 (by dsimp only [L]; omega))
      (l := 14 * L) (by dsimp only [L] at hInL hDecL ⊢; omega)
    have hPairSD := ba_pair_s _ _ x hSq hDec (l := 16 * L) (by dsimp only [nat4Enc] at hInL; dsimp only [L] at hInL hSqL hDecL ⊢; omega)
    have hPairAll := ba_pair_s _ (TM2Spec.snd nat2Enc nat2Enc) x hPairSD hSnd_s
      (l := 30 * L) (by simp only [pairBitEnc_length, ba_nat2Enc_length]; dsimp only [L] at hInL hSqL hDecL ⊢; omega)
    refine le_trans (ba_comp_s _ (tmInl nat4Enc boolBitEnc) x hPairAll (tmInl_spaceOf_le nat4Enc boolBitEnc _)
      (l := 60 * L) (by simp only [sumBitEnc, List.length_cons, pairBitEnc_length, ba_nat4Enc_length]; dsimp only [L] at hInL hSqL hDecL ⊢; omega)) ?_
    simp only [ba_nat4Enc_length]; dsimp only [L] at hSqL hDecL ⊢; omega

attribute [irreducible] tmSppNext

private noncomputable def tmSppInner
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc boolBitEnc)
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        if decide (x.1.1 = x.2.1 - 1) then .inr true
        else .inl ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))) :=
  let mHit := TM2Spec.comp (TM2Spec.pair baProj4_1 (TM2Spec.comp baProj4_3 baPred)) tmNatEq
  let mTrue := TM2Spec.comp (TM2Spec.const nat4Enc boolBitEnc true) (tmInr nat4Enc boolBitEnc)
  TM2Spec.cond mHit mTrue (tmSppNext mulSpec)

private lemma tmSppInner_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) {tM sM : ℕ}
    (ht : (tmBarrettMulMod mulSpec).timeOf ((x.1.1, x.1.1), (x.2.1, x.2.2)) ≤ tM)
    (hs : (tmBarrettMulMod mulSpec).spaceOf ((x.1.1, x.1.1), (x.2.1, x.2.2)) ≤ sM) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmSppInner mulSpec).timeOf x ≤ 32 * tM + 330000 * L ∧
    (tmSppInner mulSpec).spaceOf x ≤ sM + 3500 * L := by
  intro L
  have hp4 := baProj4_cost x; dsimp only at hp4
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hInL : (nat4Enc x).length ≤ 10 * L := by simp only [ba_nat4Enc_length, L]; omega
  have hSqL : (natEnc (barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2)).length ≤ L :=
    le_trans (barrettMulModFn_length_le _ _ _ _) (by dsimp only [L]; omega)
  have hDecL : (natEnc (x.1.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; omega)
  have hPredNL : (natEnc (x.2.1 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; omega)
  have hNextL : (nat4Enc ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))).length ≤ 17 * L := by
    simp only [ba_nat4Enc_length]; dsimp only [L] at hSqL hDecL ⊢; omega
  have hOutL2 : (sumBitEnc nat4Enc boolBitEnc (if decide (x.1.1 = x.2.1 - 1) then .inr true
      else .inl ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2)))).length ≤ 18 * L := by
    by_cases hhit : x.1.1 = x.2.1 - 1
    · simp only [hhit, decide_true, ↓reduceIte]
      change (true :: [true]).length ≤ 18 * L; simp only [List.length_cons, List.length_nil]; omega
    · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
      change (false :: nat4Enc ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))).length ≤ 18 * L
      rw [List.length_cons]; exact le_trans (Nat.add_le_add_right hNextL 1) (by omega)
  have hNext := tmSppNext_cost mulSpec x ht hs; dsimp only at hNext
  dsimp only [tmSppInner]
  constructor
  · have hCT_t : (TM2Spec.const nat4Enc boolBitEnc true).timeOf x ≤ 30 * L := by
      simp only [tm2Spec_const_timeOf, boolBitEnc, List.length_singleton]; omega
    have hT := ba_comp_t (TM2Spec.const nat4Enc boolBitEnc true) (tmInr nat4Enc boolBitEnc) x hCT_t
      (tmInr_timeOf_le nat4Enc boolBitEnc true)
      (l := 16 * L) (by change (nat4Enc x).length + [true].length + (true :: [true]).length + 1 ≤ 16 * L; simp only [List.length_cons, List.length_nil]; omega)
    have hPredN := ba_comp_t baProj4_3 baPred x hp4.2.2.2.2.1 (t₂ := 650 * L)
      (le_trans (baPred_cost x.2.1).1 (by dsimp only [L]; omega))
      (l := 14 * L) (by dsimp only [L] at hInL hPredNL ⊢; omega)
    have hPairHit := ba_pair_t baProj4_1 _ x hp4.1 hPredN
      (l := 14 * L) (by dsimp only [L] at hInL hPredNL ⊢; omega)
    have hHit := ba_comp_t _ tmNatEq x hPairHit (tmNatEq_timeOf_le (x.1.1, x.2.1 - 1))
      (l := 16 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hInL hPredNL ⊢; omega)
    refine le_trans (ba_cond_t _ _ (tmSppNext mulSpec) x hHit (t1 := 16 * tM + 150000 * L)
      (by split_ifs
          · exact le_trans hT (by simp only [boolBitEnc, List.length_singleton]; omega)
          · exact hNext.1)
      (l := 30 * L) (by have h := Nat.add_le_add hInL hOutL2; dsimp only [L] at h ⊢; omega)) ?_
    dsimp only [L] at hHit ⊢; omega
  · have hCT_s : (TM2Spec.const nat4Enc boolBitEnc true).spaceOf x ≤ 15 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hT := ba_comp_s (TM2Spec.const nat4Enc boolBitEnc true) (tmInr nat4Enc boolBitEnc) x hCT_s
      (tmInr_spaceOf_le nat4Enc boolBitEnc true)
      (l := 16 * L) (by change (nat4Enc x).length + [true].length + (true :: [true]).length + 1 ≤ 16 * L; simp only [List.length_cons, List.length_nil]; omega)
    have hPredN := ba_comp_s baProj4_3 baPred x hp4.2.2.2.2.2.1 (s₂ := 80 * L)
      (le_trans (baPred_cost x.2.1).2 (by dsimp only [L]; omega))
      (l := 14 * L) (by dsimp only [L] at hInL hPredNL ⊢; omega)
    have hPairHit := ba_pair_s baProj4_1 _ x hp4.2.1 hPredN
      (l := 14 * L) (by dsimp only [L] at hInL hPredNL ⊢; omega)
    have hHit := ba_comp_s _ tmNatEq x hPairHit (tmNatEq_spaceOf_le (x.1.1, x.2.1 - 1))
      (l := 16 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hInL hPredNL ⊢; omega)
    refine le_trans (ba_cond_s _ _ (tmSppNext mulSpec) x hHit (s1 := sM + 2000 * L)
      (by split_ifs
          · exact le_trans hT (by simp only [boolBitEnc, List.length_singleton]; omega)
          · exact hNext.2)
      (l := 30 * L) (by have h := Nat.add_le_add hInL hOutL2; dsimp only [L] at h ⊢; omega)) ?_
    dsimp only [L] at hHit ⊢; omega

attribute [irreducible] tmSppInner

private noncomputable def tmSppStep
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc boolBitEnc) sppStepFn :=
  let mZ := TM2Spec.comp baProj4_2 baIsZero
  let mFalse := TM2Spec.comp (TM2Spec.const nat4Enc boolBitEnc false) (tmInr nat4Enc boolBitEnc)
  let mRaw := TM2Spec.cond mZ mFalse (tmSppInner mulSpec)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSppStep_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) {tM sM : ℕ}
    (ht : (tmBarrettMulMod mulSpec).timeOf ((x.1.1, x.1.1), (x.2.1, x.2.2)) ≤ tM)
    (hs : (tmBarrettMulMod mulSpec).spaceOf ((x.1.1, x.1.1), (x.2.1, x.2.2)) ≤ sM) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmSppStep mulSpec).timeOf x ≤ 64 * tM + 700000 * L ∧
    (tmSppStep mulSpec).spaceOf x ≤ sM + 5000 * L := by
  intro L
  have hp4 := baProj4_cost x; dsimp only at hp4
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hInL : (nat4Enc x).length ≤ 10 * L := by simp only [ba_nat4Enc_length, L]; omega
  have hSqL : (natEnc (barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2)).length ≤ L :=
    le_trans (barrettMulModFn_length_le _ _ _ _) (by dsimp only [L]; omega)
  have hDecL : (natEnc (x.1.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; omega)
  have hNextL : (nat4Enc ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))).length ≤ 17 * L := by
    simp only [ba_nat4Enc_length]; dsimp only [L] at hSqL hDecL ⊢; omega
  have hOutL : (sumBitEnc nat4Enc boolBitEnc (if decide (x.1.2 = 0) then .inr false
      else if decide (x.1.1 = x.2.1 - 1) then .inr true
      else .inl ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2)))).length ≤ 18 * L := by
    by_cases hz : x.1.2 = 0
    · simp only [hz, decide_true, ↓reduceIte]
      change (true :: [false]).length ≤ 18 * L; simp only [List.length_cons, List.length_nil]; omega
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hhit : x.1.1 = x.2.1 - 1
      · simp only [hhit, decide_true, ↓reduceIte]
        change (true :: [true]).length ≤ 18 * L; simp only [List.length_cons, List.length_nil]; omega
      · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
        change (false :: nat4Enc ((barrettMulModFn x.1.1 x.1.1 x.2.1 x.2.2, x.1.2 - 1), (x.2.1, x.2.2))).length ≤ 18 * L
        rw [List.length_cons]; exact le_trans (Nat.add_le_add_right hNextL 1) (by omega)
  have hInner := tmSppInner_cost mulSpec x ht hs; dsimp only at hInner
  dsimp only [tmSppStep, TM2Spec.weaken]
  constructor
  · have hZ := ba_comp_t baProj4_2 baIsZero x hp4.2.2.1 (t₂ := 500 * L)
      (le_trans (baIsZero_cost x.1.2).1 (by dsimp only [L]; omega))
      (l := 12 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hCF_t : (TM2Spec.const nat4Enc boolBitEnc false).timeOf x ≤ 30 * L := by
      simp only [tm2Spec_const_timeOf, boolBitEnc, List.length_singleton]; omega
    have hF := ba_comp_t (TM2Spec.const nat4Enc boolBitEnc false) (tmInr nat4Enc boolBitEnc) x hCF_t
      (tmInr_timeOf_le nat4Enc boolBitEnc false)
      (l := 16 * L) (by change (nat4Enc x).length + [false].length + (true :: [false]).length + 1 ≤ 16 * L; simp only [List.length_cons, List.length_nil]; omega)
    refine le_trans (ba_cond_t _ _ (tmSppInner mulSpec) x hZ (t1 := 32 * tM + 330000 * L)
      (by split_ifs
          · exact le_trans hF (by simp only [boolBitEnc, List.length_singleton]; omega)
          · exact hInner.1)
      (l := 30 * L) (by have h := Nat.add_le_add hInL hOutL; dsimp only [L] at h ⊢; omega)) ?_
    omega
  · have hZ := ba_comp_s baProj4_2 baIsZero x hp4.2.2.2.1 (s₂ := 60 * L)
      (le_trans (baIsZero_cost x.1.2).2 (by dsimp only [L]; omega))
      (l := 12 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hCF_s : (TM2Spec.const nat4Enc boolBitEnc false).spaceOf x ≤ 15 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hF := ba_comp_s (TM2Spec.const nat4Enc boolBitEnc false) (tmInr nat4Enc boolBitEnc) x hCF_s
      (tmInr_spaceOf_le nat4Enc boolBitEnc false)
      (l := 16 * L) (by change (nat4Enc x).length + [false].length + (true :: [false]).length + 1 ≤ 16 * L; simp only [List.length_cons, List.length_nil]; omega)
    refine le_trans (ba_cond_s _ _ (tmSppInner mulSpec) x hZ (s1 := sM + 3500 * L)
      (by split_ifs
          · exact le_trans hF (by simp only [boolBitEnc, List.length_singleton]; omega)
          · exact hInner.2)
      (l := 30 * L) (by have h := Nat.add_le_add hInL hOutL; dsimp only [L] at h ⊢; omega)) ?_
    omega

private noncomputable def sppStepMulT
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  let B := max (natEnc x.1.1).length (max (natEnc x.2.1).length (natEnc x.2.2).length)
  if 1 ≤ x.2.1 ∧ x.1.1 < x.2.1 ∧ x.2.2 = barrettRecip x.2.1 then
    220 * mulSpecTimeMax mulSpec ((natEnc x.2.1).length + 2) + 8 * 10 ^ 7 * ((natEnc x.2.1).length + 1)
  else
    220 * mulSpecTimeMax mulSpec (3 * B + 2) + 8 * 10 ^ 7 * (B + 1)

private noncomputable def sppStepMulS
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  let B := max (natEnc x.1.1).length (max (natEnc x.2.1).length (natEnc x.2.2).length)
  if 1 ≤ x.2.1 ∧ x.1.1 < x.2.1 ∧ x.2.2 = barrettRecip x.2.1 then
    3 * mulSpecSpaceMax mulSpec ((natEnc x.2.1).length + 2) + 90000 * ((natEnc x.2.1).length + 1)
  else
    3 * mulSpecSpaceMax mulSpec (3 * B + 2) + 90000 * (B + 1)

private noncomputable def tmSppLoop
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc boolBitEnc (fun x => sppLoopFn x.1.1 x.1.2 x.2.1 x.2.2) :=
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    max (natEnc x.1.1).length (max (natEnc x.2.1).length (natEnc x.2.2).length)
  let W : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x => 3 * B x + (natEnc x.1.2).length + 1
  tmLoopBounded (fun x => sppLoopFn x.1.1 x.1.2 x.2.1 x.2.2) (tmSppStep mulSpec)
    (fun x => (x.1.2 + 1) * (130 * sppStepMulT mulSpec x + 1500000 * W x))
    (fun x => sppStepMulS mulSpec x + 5500 * W x)
    (fun x0 => by
      set B0 := B x0
      set W0 := W x0
      let valid0 : Prop := 1 ≤ x0.2.1 ∧ x0.1.1 < x0.2.1 ∧ x0.2.2 = barrettRecip x0.2.1
      let I : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun y =>
        y.2.1 = x0.2.1 ∧ y.2.2 = x0.2.2 ∧
        (natEnc y.1.1).length ≤ B0 ∧ (natEnc y.1.2).length ≤ (natEnc x0.1.2).length ∧
        (valid0 → y.1.1 < y.2.1)
      let Φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun y => y.1.2
      refine loopTrace_of_measure I Φ (fun y => sppLoopFn y.1.1 y.1.2 y.2.1 y.2.2)
        (130 * sppStepMulT mulSpec x0 + 1500000 * W0)
        (sppStepMulS mulSpec x0 + 5500 * W0)
        (fun y hy => by
          rcases hy with ⟨hyn, hyμ, hy1, hyj, hyval⟩
          have hynL : (natEnc y.2.1).length ≤ B0 := by rw [hyn]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          have hyμL : (natEnc y.2.2).length ≤ B0 := by rw [hyμ]; exact le_trans (le_max_right _ _) (le_max_right _ _)
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ W0 := by
            dsimp only [W0, W, B0]; omega
          have hB0W : B0 ≤ W0 := by dsimp only [W0, W, B0]; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hmul_bds :
              (tmBarrettMulMod mulSpec).timeOf ((y.1.1, y.1.1), (y.2.1, y.2.2)) ≤ sppStepMulT mulSpec x0 ∧
              (tmBarrettMulMod mulSpec).spaceOf ((y.1.1, y.1.1), (y.2.1, y.2.2)) ≤ sppStepMulS mulSpec x0 := by
            by_cases hv : valid0
            · rcases hv with ⟨hn1, _, hμeq⟩
              have hylt := hyval ⟨hn1, ‹_›, hμeq⟩
              have h1 := tmBarrettMulMod_valid_cost mulSpec (a := y.1.1) (b := y.1.1) (n := x0.2.1) hn1 (hyn ▸ hylt) (hyn ▸ hylt)
              dsimp only [sppStepMulT, sppStepMulS]
              have hv' : 1 ≤ x0.2.1 ∧ x0.1.1 < x0.2.1 ∧ x0.2.2 = barrettRecip x0.2.1 := ⟨hn1, ‹_›, hμeq⟩
              simp only [hv', ↓reduceIte, hyn, hyμ, hμeq]
              exact h1
            · have h1 := tmBarrettMulMod_uncond_cost mulSpec (B := B0) hy1 hy1 hynL hyμL
              dsimp only [sppStepMulT, sppStepMulS]
              dsimp only [valid0] at hv
              simp only [hv, ↓reduceIte]
              exact h1
          have hst := tmSppStep_cost mulSpec y hmul_bds.1 hmul_bds.2
          dsimp only at hst
          have hInL : (nat4Enc y).length ≤ 10 * W0 := by simp only [ba_nat4Enc_length]; omega
          have hOutL : (match sppStepFn y with
              | .inl y' => (nat4Enc y').length | .inr b => (boolBitEnc b).length) ≤ 17 * W0 := by
            dsimp only [sppStepFn]
            by_cases hj : y.1.2 = 0
            · simp only [hj, decide_true, ↓reduceIte, boolBitEnc, List.length_singleton]; omega
            · by_cases hhit : y.1.1 = y.2.1 - 1
              · simp only [hj, hhit, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, boolBitEnc, List.length_singleton]; omega
              · simp only [hj, hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
                change (nat4Enc _).length ≤ 17 * W0
                rw [ba_nat4Enc_length]; dsimp only
                have h1 := le_trans (barrettMulModFn_length_le y.1.1 y.1.1 y.2.1 y.2.2) hynL
                have h2 := natEnc_length_sub_le y.1.2 1
                omega
          refine ⟨?_, ?_, ?_⟩
          · cases hs : sppStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · cases hs : sppStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · dsimp only [sppStepFn]
            by_cases hj : y.1.2 = 0
            · simp only [hj, decide_true, ↓reduceIte]; rw [sppLoopFn]; simp [hj]
            · by_cases hhit : y.1.1 = y.2.1 - 1
              · simp only [hj, hhit, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                rw [sppLoopFn]; simp [hj, hhit]
              · simp only [hj, hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨⟨hyn, hyμ, le_trans (barrettMulModFn_length_le _ _ _ _) hynL,
                  le_trans (natEnc_length_sub_le _ _) hyj, fun hv => barrettMulModFn_lt (hyn ▸ hv.1)⟩,
                  ?_, by dsimp only [Φ]; omega⟩
                conv_rhs => rw [sppLoopFn]
                simp [hj, hhit])
        x0 ⟨rfl, rfl, le_max_left _ _, le_rfl, fun hv => hv.2.1⟩)

/-- **Strong Probable Prime Machine `tmStrongProbablePrime (mulSpec)`**:
Given `((a, n), (μ, (ν, u)))` (encoded by `nat5Enc := pairBitEnc nat2Enc nat3Enc`), computes
`sppFn a n μ ν u` (`= decide (Model.StrongProbablePrime n a)` whenever `n > 2`, `a < n`,
`μ = barrettRecip n`, `ν = twoAdicExponent n`, `u = oddPartPred n`) in
`O(L * (mulTime(L + 2) + L))` steps and `O(mulSpace(L + 2) + L)` space! -/
noncomputable def tmStrongProbablePrime
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat5Enc boolBitEnc (fun x => sppFn x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let mPowInput : TM2Spec nat5Enc nat4Enc (fun x => ((x.1.1, x.2.2.2), (x.1.2, x.2.1))) :=
    TM2Spec.pair (TM2Spec.pair baProj5_1 baProj5_5) (TM2Spec.pair baProj5_2 baProj5_3)
  let mX := TM2Spec.comp mPowInput (tmBarrettPowMod mulSpec)
  -- Carry `(x, (ν, (n, μ)))` as `nat4Enc`: `((x, ν), (n, μ))`
  let mPrep : TM2Spec nat5Enc nat4Enc (fun y => ((barrettPowModFn y.1.1 y.2.2.2 y.1.2 y.2.1, y.2.2.1), (y.1.2, y.2.1))) :=
    TM2Spec.pair (TM2Spec.pair mX baProj5_4) (TM2Spec.pair baProj5_2 baProj5_3)
  let mIsOne : TM2Spec nat4Enc boolBitEnc (fun z => decide (z.1.1 = 1)) :=
    TM2Spec.comp (TM2Spec.pair baProj4_1 (TM2Spec.const nat4Enc natEnc 1)) tmNatEq
  let mDecide := TM2Spec.cond mIsOne (TM2Spec.const nat4Enc boolBitEnc true) (tmSppLoop mulSpec)
  let mRaw := TM2Spec.comp mPrep mDecide
  mRaw.weaken (fun x => by simp [sppFn]) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Tight time and space bounds for `tmStrongProbablePrime mulSpec` on valid inputs:
`O(L * (mulTime(L + 2) + L))` time and `O(mulSpace(L + 2) + L)` space! -/
theorem tmStrongProbablePrime_valid_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {a n : ℕ} (hn : 2 < n) (ha : a < n) :
    let L := (natEnc n).length
    let x := ((a, n), (barrettRecip n, (twoAdicExponent n, oddPartPred n)))
    (tmStrongProbablePrime mulSpec).timeOf x ≤
      6 * 10 ^ 6 * (L + 1) * mulSpecTimeMax mulSpec (L + 2) + 4 * 10 ^ 12 * (L + 1) ^ 2 ∧
    (tmStrongProbablePrime mulSpec).spaceOf x ≤
      20 * mulSpecSpaceMax mulSpec (L + 2) + 2 * 10 ^ 6 * (L + 1) := by
  intro L x
  set μ := barrettRecip n
  set ν := twoAdicExponent n
  set u := oddPartPred n
  set M := L + 1
  have hx_eq : x = ((a, n), (μ, (ν, u))) := rfl
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hMsq : M ≤ M ^ 2 := by nlinarith only [hM1]
  have haL : (natEnc a).length ≤ L := natEnc_length_mono (le_of_lt ha)
  have hμL : (natEnc μ).length ≤ L + 2 := barrettRecip_length_le n
  have hν_le : ν ≤ L := by
    dsimp only [ν, twoAdicExponent, L]
    have hm : n - 1 ≠ 0 := by omega
    have hdvd : 2 ^ ((n - 1).factorization 2) ∣ (n - 1) := Nat.ordProj_dvd (n - 1) 2
    have hle : 2 ^ ((n - 1).factorization 2) ≤ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    have hlt : 2 ^ ((n - 1).factorization 2) < 2 ^ (natEnc n).length :=
      lt_of_le_of_lt (le_trans hle (Nat.sub_le n 1)) (lt_two_pow_natEnc_length n)
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
  have hνL : (natEnc ν).length ≤ L := le_trans (natEnc_length_le_self ν) hν_le
  have huL : (natEnc u).length ≤ L := le_trans (natEnc_length_div_le _ _) (natEnc_length_sub_le n 1)
  have hXeq : barrettPowModFn a u n μ = a ^ u % n := barrettPowModFn_eq (by omega) ha
  set xv := barrettPowModFn a u n μ
  have hxv_lt : xv < n := by rw [hXeq]; exact Nat.mod_lt _ (by omega)
  have hxvL : (natEnc xv).length ≤ L := natEnc_length_mono (le_of_lt hxv_lt)
  have hLnM : (natEnc n).length ≤ M := by dsimp only [M, L]; omega
  have hLaM : (natEnc a).length ≤ M := le_trans haL hLnM
  have hLμM : (natEnc μ).length ≤ 3 * M := by dsimp only [M, L] at hμL ⊢; omega
  have hLνM : (natEnc ν).length ≤ M := le_trans hνL hLnM
  have hLuM : (natEnc u).length ≤ M := le_trans huL hLnM
  have hLxvM : (natEnc xv).length ≤ M := le_trans hxvL hLnM
  have hSum5 : (natEnc a).length + (natEnc n).length + (natEnc μ).length + (natEnc ν).length + (natEnc u).length + 1 ≤ 8 * M := by
    omega
  have hIn5L : (nat5Enc ((a, n), (μ, (ν, u)))).length ≤ 32 * M := by
    simp only [ba_nat5Enc_length]; omega
  have hp5 := baProj5_cost ((a, n), (μ, (ν, u))); dsimp only at hp5
  have hPow := tmBarrettPowMod_valid_cost mulSpec (a := a) (e := u) (n := n) (by omega) ha
  dsimp only at hPow
  set z : (ℕ × ℕ) × (ℕ × ℕ) := ((xv, ν), (n, μ))
  have hSum4 : (natEnc xv).length + (natEnc ν).length + (natEnc n).length + (natEnc μ).length + 1 ≤ 7 * M := by
    omega
  have hZ4L : (nat4Enc ((xv, ν), (n, μ))).length ≤ 20 * M := by
    simp only [ba_nat4Enc_length]; omega
  have hp4 := baProj4_cost ((xv, ν), (n, μ)); dsimp only at hp4
  rw [hx_eq]
  dsimp only [tmStrongProbablePrime, TM2Spec.weaken]
  constructor
  · have hP1 := ba_pair_t baProj5_1 baProj5_5 ((a, n), (μ, (ν, u)))
      (t₁ := 15000 * M) (t₂ := 15000 * M)
      (le_trans hp5.1 (by omega))
      (le_trans hp5.2.2.2.2.2.2.2.2.1 (by omega)) (l := 36 * M)
      (by dsimp only; omega)
    have hP2 := ba_pair_t baProj5_2 baProj5_3 ((a, n), (μ, (ν, u)))
      (t₁ := 15000 * M) (t₂ := 15000 * M)
      (le_trans hp5.2.2.1 (by omega))
      (le_trans hp5.2.2.2.2.1 (by omega)) (l := 38 * M)
      (by dsimp only; omega)
    have hPowIn := ba_pair_t _ _ ((a, n), (μ, (ν, u))) hP1 hP2 (l := 52 * M)
      (by simp only [pairBitEnc_length]; omega)
    have hPowT : (tmBarrettPowMod mulSpec).timeOf ((a, u), (n, μ)) ≤
        3 * 10 ^ 5 * M * mulSpecTimeMax mulSpec (L + 2) + 2 * 10 ^ 11 * M ^ 2 := by
      have hE : (natEnc u).length + 1 ≤ M := by dsimp only [M]; omega
      have hEL : (natEnc u).length + 1 + L ≤ 2 * M := by dsimp only [M]; omega
      have h1 : 3 * 10 ^ 5 * ((natEnc u).length + 1) * mulSpecTimeMax mulSpec (L + 2) ≤
          3 * 10 ^ 5 * M * mulSpecTimeMax mulSpec (L + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE)
      have h2 : 10 ^ 11 * ((natEnc u).length + 1) * (((natEnc u).length + 1) + L) ≤ 2 * 10 ^ 11 * M ^ 2 := by
        have ha' := Nat.mul_le_mul (Nat.mul_le_mul_left (10 ^ 11) hE) hEL
        have hb' : 10 ^ 11 * M * (2 * M) = 2 * 10 ^ 11 * M ^ 2 := by ring
        linarith only [ha', hb']
      have hpow1 := hPow.1
      dsimp only [μ] at h1 h2 ⊢
      linarith only [hpow1, h1, h2]
    have hX_t := ba_comp_t _ (tmBarrettPowMod mulSpec) ((a, n), (μ, (ν, u))) hPowIn hPowT (l := 60 * M)
      (by simp only [pairBitEnc_length]; dsimp only [xv] at hLxvM; omega)
    have hPXN := ba_pair_t _ baProj5_4 ((a, n), (μ, (ν, u))) hX_t
      (t₂ := 15000 * M) (le_trans hp5.2.2.2.2.2.2.1 (by omega))
      (l := 36 * M) (by dsimp only; dsimp only [xv] at hLxvM; omega)
    have hPrep_t := ba_pair_t _ _ ((a, n), (μ, (ν, u))) hPXN hP2 (l := 56 * M)
      (by simp only [pairBitEnc_length]; dsimp only [xv] at hLxvM; omega)
    have hC1_t : (TM2Spec.const nat4Enc natEnc 1).timeOf ((xv, ν), (n, μ)) ≤ 50 * M := by
      simp only [tm2Spec_const_timeOf, natEnc_length_one]; omega
    have hPairX1 := ba_pair_t baProj4_1 (TM2Spec.const nat4Enc natEnc 1) ((xv, ν), (n, μ))
      (t₁ := 3000 * M) (le_trans hp4.1 (by omega)) hC1_t (l := 24 * M)
      (by simp only [natEnc_length_one]; omega)
    have hIsOne_t := ba_comp_t _ tmNatEq ((xv, ν), (n, μ)) hPairX1 (tmNatEq_timeOf_le (xv, 1)) (l := 28 * M)
      (by simp only [pairBitEnc_length, natEnc_length_one, boolBitEnc, List.length_singleton]; omega)
    have hCT_t : (TM2Spec.const nat4Enc boolBitEnc true).timeOf ((xv, ν), (n, μ)) ≤ 50 * M := by
      simp only [tm2Spec_const_timeOf, boolBitEnc, List.length_singleton]; omega
    have hLoop_t : (tmSppLoop mulSpec).timeOf ((xv, ν), (n, μ)) ≤
        32000 * M * mulSpecTimeMax mulSpec (L + 2) + 12 * 10 ^ 9 * M ^ 2 := by
      dsimp only [tmSppLoop]; rw [tmLoopBounded_timeOf]
      have hval : 1 ≤ n ∧ xv < n ∧ μ = barrettRecip n := ⟨by omega, hxv_lt, rfl⟩
      have hsm : sppStepMulT mulSpec ((xv, ν), (n, μ)) = 220 * mulSpecTimeMax mulSpec (L + 2) + 8 * 10 ^ 7 * M := by
        dsimp only [sppStepMulT]; simp only [hval, ↓reduceIte]; rfl
      rw [hsm]
      have hB_le : max (natEnc xv).length (max L (natEnc μ).length) ≤ L + 2 := by omega
      have hW_le : 3 * max (natEnc xv).length (max L (natEnc μ).length) + (natEnc ν).length + 1 ≤ 8 * M := by
        dsimp only [M, L]; omega
      have hStep : 130 * (220 * mulSpecTimeMax mulSpec (L + 2) + 8 * 10 ^ 7 * M) +
          1500000 * (3 * max (natEnc xv).length (max L (natEnc μ).length) + (natEnc ν).length + 1) ≤
          30000 * mulSpecTimeMax mulSpec (L + 2) + 11 * 10 ^ 9 * M := by
        dsimp only [M, L] at hW_le ⊢; omega
      have hν1 : ν + 1 ≤ M := by dsimp only [M]; omega
      have hmul := Nat.mul_le_mul hν1 hStep
      have hring : M * (30000 * mulSpecTimeMax mulSpec (L + 2) + 11 * 10 ^ 9 * M) =
          30000 * M * mulSpecTimeMax mulSpec (L + 2) + 11 * 10 ^ 9 * M ^ 2 := by ring
      have hrest : 4 * (nat4Enc ((xv, ν), (n, μ))).length + 4 * (boolBitEnc (sppLoopFn xv ν n μ)).length + 14 ≤ 150 * M := by
        simp only [boolBitEnc, List.length_singleton]; omega
      have hnn : 0 ≤ M * mulSpecTimeMax mulSpec (L + 2) := Nat.zero_le _
      change 4 * (nat4Enc ((xv, ν), (n, μ))).length + (ν + 1) * _ + 4 * (boolBitEnc (sppLoopFn xv ν n μ)).length + 14 ≤ _
      nlinarith only [hmul, hring, hrest, hMsq, hnn]
    have hDecide_t := ba_cond_t _ (TM2Spec.const nat4Enc boolBitEnc true) (tmSppLoop mulSpec) ((xv, ν), (n, μ)) hIsOne_t
      (t1 := 32000 * M * mulSpecTimeMax mulSpec (L + 2) + 12 * 10 ^ 9 * M ^ 2)
      (by split_ifs
          · have hnn : 0 ≤ M * mulSpecTimeMax mulSpec (L + 2) := Nat.zero_le _
            nlinarith only [hCT_t, hMsq, hnn]
          · exact hLoop_t)
      (l := 24 * M) (by simp only [boolBitEnc, List.length_singleton]; omega)
    refine le_trans (ba_comp_t _ _ ((a, n), (μ, (ν, u))) hPrep_t hDecide_t (l := 60 * M)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [xv] at hZ4L; omega)) ?_
    have hnn : 0 ≤ M * mulSpecTimeMax mulSpec (L + 2) := Nat.zero_le _
    have hr1 : 6 * 10 ^ 6 * M * mulSpecTimeMax mulSpec (L + 2) = 6 * 10 ^ 6 * (M * mulSpecTimeMax mulSpec (L + 2)) := by ring
    have hr2 : 3 * 10 ^ 5 * M * mulSpecTimeMax mulSpec (L + 2) = 3 * 10 ^ 5 * (M * mulSpecTimeMax mulSpec (L + 2)) := by ring
    have hr3 : 32000 * M * mulSpecTimeMax mulSpec (L + 2) = 32000 * (M * mulSpecTimeMax mulSpec (L + 2)) := by ring
    simp only [natEnc_length_one]
    dsimp only [M] at hr1 hr2 hr3 hM1 hMsq hnn hLxvM ⊢
    nlinarith only [hLxvM, hM1, hMsq, hnn, hr1, hr2, hr3]
  · have hP1 := ba_pair_s baProj5_1 baProj5_5 ((a, n), (μ, (ν, u)))
      (s₁ := 2000 * M) (s₂ := 2000 * M)
      (le_trans hp5.2.1 (by omega))
      (le_trans hp5.2.2.2.2.2.2.2.2.2 (by omega)) (l := 36 * M)
      (by dsimp only; omega)
    have hP2 := ba_pair_s baProj5_2 baProj5_3 ((a, n), (μ, (ν, u)))
      (s₁ := 2000 * M) (s₂ := 2000 * M)
      (le_trans hp5.2.2.2.1 (by omega))
      (le_trans hp5.2.2.2.2.2.1 (by omega)) (l := 38 * M)
      (by dsimp only; omega)
    have hPowIn := ba_pair_s _ _ ((a, n), (μ, (ν, u))) hP1 hP2 (l := 52 * M)
      (by simp only [pairBitEnc_length]; omega)
    have hPowS : (tmBarrettPowMod mulSpec).spaceOf ((a, u), (n, μ)) ≤
        10 * mulSpecSpaceMax mulSpec (L + 2) + 1200000 * M := by
      have hEL : (natEnc u).length + 1 + L ≤ 2 * M := by dsimp only [M]; omega
      have hpow2 := hPow.2; dsimp only [μ, L, M] at hpow2 hEL ⊢; omega
    have hX_s := ba_comp_s _ (tmBarrettPowMod mulSpec) ((a, n), (μ, (ν, u))) hPowIn hPowS (l := 60 * M)
      (by simp only [pairBitEnc_length]; dsimp only [xv] at hLxvM; omega)
    have hPXN := ba_pair_s _ baProj5_4 ((a, n), (μ, (ν, u))) hX_s
      (s₂ := 2000 * M) (le_trans hp5.2.2.2.2.2.2.2.1 (by omega))
      (l := 36 * M) (by dsimp only; dsimp only [xv] at hLxvM; omega)
    have hPrep_s := ba_pair_s _ _ ((a, n), (μ, (ν, u))) hPXN hP2 (l := 56 * M)
      (by simp only [pairBitEnc_length]; dsimp only [xv] at hLxvM; omega)
    have hC1_s : (TM2Spec.const nat4Enc natEnc 1).spaceOf ((xv, ν), (n, μ)) ≤ 24 * M := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_one]; omega
    have hPairX1 := ba_pair_s baProj4_1 (TM2Spec.const nat4Enc natEnc 1) ((xv, ν), (n, μ))
      (s₁ := 600 * M) (le_trans hp4.2.1 (by omega)) hC1_s (l := 24 * M)
      (by simp only [natEnc_length_one]; omega)
    have hIsOne_s := ba_comp_s _ tmNatEq ((xv, ν), (n, μ)) hPairX1 (tmNatEq_spaceOf_le (xv, 1)) (l := 28 * M)
      (by simp only [pairBitEnc_length, natEnc_length_one, boolBitEnc, List.length_singleton]; omega)
    have hCT_s : (TM2Spec.const nat4Enc boolBitEnc true).spaceOf ((xv, ν), (n, μ)) ≤ 24 * M := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hLoop_s : (tmSppLoop mulSpec).spaceOf ((xv, ν), (n, μ)) ≤
        3 * mulSpecSpaceMax mulSpec (L + 2) + 160000 * M := by
      dsimp only [tmSppLoop]; rw [tmLoopBounded_spaceOf]
      have hval : 1 ≤ n ∧ xv < n ∧ μ = barrettRecip n := ⟨by omega, hxv_lt, rfl⟩
      have hsm : sppStepMulS mulSpec ((xv, ν), (n, μ)) = 3 * mulSpecSpaceMax mulSpec (L + 2) + 90000 * M := by
        dsimp only [sppStepMulS]; simp only [hval, ↓reduceIte]; rfl
      rw [hsm]
      have hB_le : max (natEnc xv).length (max L (natEnc μ).length) ≤ L + 2 := by omega
      have hW_le : 3 * max (natEnc xv).length (max L (natEnc μ).length) + (natEnc ν).length + 1 ≤ 8 * M := by
        dsimp only [M, L]; omega
      simp only [boolBitEnc, List.length_singleton]
      dsimp only [M, L] at hZ4L hW_le ⊢; omega
    have hDecide_s := ba_cond_s _ (TM2Spec.const nat4Enc boolBitEnc true) (tmSppLoop mulSpec) ((xv, ν), (n, μ)) hIsOne_s
      (s1 := 3 * mulSpecSpaceMax mulSpec (L + 2) + 160000 * M)
      (by split_ifs; omega; exact hLoop_s)
      (l := 24 * M) (by simp only [boolBitEnc, List.length_singleton]; omega)
    refine le_trans (ba_comp_s _ _ ((a, n), (μ, (ν, u))) hPrep_s hDecide_s (l := 60 * M)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [xv] at hZ4L; omega)) ?_
    simp only [natEnc_length_one]; omega

attribute [irreducible] tmStrongProbablePrime

end PrimeDirichletTM2.TM2.ArithSubroutines
