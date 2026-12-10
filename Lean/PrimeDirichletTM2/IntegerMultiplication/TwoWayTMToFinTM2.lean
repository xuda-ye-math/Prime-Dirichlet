import PrimeDirichletTM2.Model.MultiplicationInterface
import PrimeDirichletTM2.StackMachine.StackProgram
import PrimeDirichletTM2.StackMachine.StrictInputOutput
import PrimeDirichletTM2.IntegerMultiplication.NearSquareRootSpec

/-!
# Two-Way Multi-Tape TM to Mathlib `Turing.FinTM2` Simulation Bridge

Compiles any finite-alphabet bi-infinite multi-tape deterministic Turing machine satisfying
`PrimeDirichletTM2.NearSquareRoot.UniformMultiplicationSpec` into a single deterministic Mathlib
`Turing.FinTM2` satisfying `Model.TM2IODiscipline`, worst-case step count
`≤ C₁ * T (max 1 L) + C₂ * (L + 1)`, and worst-case working space `≤ C₃ * (L + 1)`
(where `L = (Model.pairEnc (a, b)).length`).
-/

open Turing Computability PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.NearSquareRoot

namespace PrimeDirichletTM2.IntegerMultiplication

/-! ## Section 1: Binary Encoding (`encodingNatBool` ↔ `bitValue`) -/

/-- Strip leading `false` bits from an MSB-first bit list. -/
def stripMSB : List Bool → List Bool
  | [] => [] | false :: xs => stripMSB xs | true :: xs => true :: xs

private lemma bitValue_cons_acc (s : List Bool) (v : ℕ) :
    s.foldl (fun acc b => 2 * acc + b.toNat) v = v * 2 ^ s.length + bitValue s := by
  induction s generalizing v with
  | nil => simp [bitValue]
  | cons b xs ih => simp only [List.foldl_cons, List.length_cons, bitValue]; rw [ih, ih (2 * 0 + b.toNat)]; ring

lemma bitValue_cons (b : Bool) (xs : List Bool) :
    bitValue (b :: xs) = b.toNat * 2 ^ xs.length + bitValue xs := by
  unfold bitValue; simpa [bitValue] using bitValue_cons_acc xs (2 * 0 + b.toNat)

lemma bitValue_append_singleton (xs : List Bool) (b : Bool) :
    bitValue (xs ++ [b]) = 2 * bitValue xs + b.toNat := by simp [bitValue]

lemma bitValue_replicate_false_append (m : ℕ) (xs : List Bool) :
    bitValue (List.replicate m false ++ xs) = bitValue xs := by
  induction m with | zero => simp | succ m ih => simp [List.replicate_succ, bitValue_cons, ih]

lemma bitValue_stripMSB (z : List Bool) : bitValue (stripMSB z) = bitValue z := by
  induction z with | nil => rfl | cons b xs ih => cases b <;> simp [stripMSB, bitValue_cons, ih]

lemma stripMSB_length_le (z : List Bool) : (stripMSB z).length ≤ z.length := by
  induction z with | nil => exact le_rfl | cons b xs ih => cases b with | false => simp [stripMSB]; omega | true => exact le_rfl

private lemma bitValue_encodePosNum_reverse (p : PosNum) : bitValue (encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih => change bitValue (false :: encodePosNum q).reverse = _; rw [List.reverse_cons, bitValue_append_singleton, ih, PosNum.cast_bit0]; simp; omega
  | bit1 q ih => change bitValue (true :: encodePosNum q).reverse = _; rw [List.reverse_cons, bitValue_append_singleton, ih, PosNum.cast_bit1]; simp; omega

lemma bitValue_encodeNat_reverse (n : ℕ) : bitValue (encodingNatBool.encode n).reverse = n := by
  change bitValue (encodeNum (n : Num)).reverse = n
  cases h : (n : Num) with
  | zero => have : n = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
            subst this; rfl
  | pos p => rw [show n = (p : ℕ) by simpa using congrArg (fun x : Num => (x : ℕ)) h]; exact bitValue_encodePosNum_reverse p

private lemma encodeNat_two_mul_add_bit (m : ℕ) (hm : 0 < m) (b : Bool) :
    encodingNatBool.encode (2 * m + b.toNat) = b :: encodingNatBool.encode m := by
  obtain ⟨p, hp⟩ : ∃ p : PosNum, (m : Num) = .pos p := by
    cases h : (m : Num) with | zero => have : m = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
                                       omega | pos p => exact ⟨p, rfl⟩
  have hmp : (p : ℕ) = m := by simpa using (congrArg (fun x : Num => (x : ℕ)) hp).symm
  cases b with
  | false => change encodeNum ((2 * m + 0 : ℕ) : Num) = false :: encodeNum (m : Num); rw [show (2 * m + 0 : ℕ) = (PosNum.bit0 p : ℕ) by rw [PosNum.cast_bit0, hmp]; omega, PosNum.of_to_nat, hp]; rfl
  | true => change encodeNum ((2 * m + 1 : ℕ) : Num) = true :: encodeNum (m : Num); rw [show (2 * m + 1 : ℕ) = (PosNum.bit1 p : ℕ) by rw [PosNum.cast_bit1, hmp]; omega, PosNum.of_to_nat, hp]; rfl

private lemma encodeNat_of_canonical (l : List Bool) (h : l = [] ∨ l.getLast? = some true) :
    l = encodingNatBool.encode (bitValue l.reverse) := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => cases h with | inl h0 => cases h0 | inr hl => simp at hl; subst hl; rfl
    | cons c cs =>
      have hl : (c :: cs).getLast? = some true := by cases h with | inl h0 => cases h0 | inr hl => simpa using hl
      have hxs := ih (.inr hl)
      have hpos : 0 < bitValue (c :: cs).reverse := by by_contra h0; rw [show bitValue (c :: cs).reverse = 0 by omega] at hxs; cases hxs
      rw [List.reverse_cons, bitValue_append_singleton, encodeNat_two_mul_add_bit _ hpos b, ← hxs]

lemma stripMSB_reverse_eq_encodeNat (z : List Bool) : (stripMSB z).reverse = encodingNatBool.encode (bitValue z) := by
  rw [← bitValue_stripMSB z]
  have hcan : (stripMSB z).reverse = [] ∨ (stripMSB z).reverse.getLast? = some true := by
    cases h : stripMSB z with
    | nil => exact .inl rfl
    | cons b ys =>
      have hb : b = true := by induction z with | nil => cases h | cons x xs ih => cases x with | false => exact ih h | true => simp [stripMSB] at h; exact h.1
      subst hb; exact .inr (by simp)
  simpa using encodeNat_of_canonical (stripMSB z).reverse hcan

private def padInput (a b : ℕ) : List Bool × List Bool :=
  if (Model.pairEnc (a, b)).length = 0 then ([false], [false])
  else (List.replicate (encodingNatBool.encode b).length false ++ (encodingNatBool.encode a).reverse,
        List.replicate (encodingNatBool.encode a).length false ++ (encodingNatBool.encode b).reverse)

private lemma padInput_props (a b : ℕ) :
    let L := (Model.pairEnc (a, b)).length
    (padInput a b).1.length = max 1 L ∧ (padInput a b).2.length = max 1 L ∧
    bitValue (padInput a b).1 = a ∧ bitValue (padInput a b).2 = b := by
  have hL : (Model.pairEnc (a, b)).length = (encodingNatBool.encode a).length + (encodingNatBool.encode b).length := by simp [Model.pairEnc, encodingProd]
  dsimp only [padInput]; split_ifs with h0
  · have ha : a = 0 := by have h1 := bitValue_encodeNat_reverse a; rw [show encodingNatBool.encode a = [] from List.eq_nil_of_length_eq_zero (by omega)] at h1; exact h1.symm
    have hb : b = 0 := by have h1 := bitValue_encodeNat_reverse b; rw [show encodingNatBool.encode b = [] from List.eq_nil_of_length_eq_zero (by omega)] at h1; exact h1.symm
    simp [ha, hb, bitValue, Model.pairEnc, encodingProd, encodingNatBool, encodeNat, encodeNum]
  · exact ⟨by simp; omega, by simp; omega, by simp [bitValue_replicate_false_append, bitValue_encodeNat_reverse], by simp [bitValue_replicate_false_append, bitValue_encodeNat_reverse]⟩

/-! ## Section 2: Normalized Multi-Tape Machine & Two-Stack Tape Invariant -/

/-- A deterministic finite-alphabet `k`-tape bi-infinite Turing machine with finite instances. -/
structure FinMultiTape (k : ℕ) where
  A : Type
  Q : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  bit : Bool → A
  sep : A
  blank : A
  inp : Fin k
  out : Fin k
  start : Q
  rule : TM.Rule A Q (Fin k)
  bit_inj : Function.Injective bit
  bit_ne_sep : ∀ b, bit b ≠ sep
  bit_ne_blank : ∀ b, bit b ≠ blank
  sep_ne_blank : sep ≠ blank

attribute [instance] FinMultiTape.finA FinMultiTape.decA FinMultiTape.finQ FinMultiTape.decQ

/-- Exact two-stack representation of a bi-infinite `TM.Tape A`. -/
def TapeRep {A : Type} (blank : A) (T : TM.Tape A) (L R : List A) : Prop :=
  (∀ j : ℕ, T.view (j : ℤ) = R[j]?.getD blank) ∧
  (∀ j : ℕ, T.view (Int.negSucc j) = L[j]?.getD blank)

lemma TapeRep.head_eq {A : Type} {blank : A} {T : TM.Tape A} {L R : List A}
    (h : TapeRep blank T L R) : T.view 0 = R.head?.getD blank := by
  have h0 := h.1 0; cases R <;> simpa using h0

lemma TapeRep.loaded {A : Type} (blank : A) (s : List A) :
    TapeRep blank (TM.Tape.loaded blank s) [] s := ⟨fun _ => rfl, fun _ => rfl⟩

/-- Pure two-stack update corresponding to `TM.Tape.apply`. -/
def stepStacks {A : Type} (blank : A) (op : A × TM.Move) (L R : List A) : List A × List A :=
  match op.2 with
  | .stay => (L, op.1 :: R.tail)
  | .right => (op.1 :: L, R.tail)
  | .left => (L.tail, L.head?.getD blank :: op.1 :: R.tail)

private lemma list_getElem?_tail {A : Type} (xs : List A) (j : ℕ) : xs.tail[j]? = xs[j + 1]? := by
  cases xs <;> simp

lemma TapeRep.apply {A : Type} {blank : A} {T : TM.Tape A} {L R : List A}
    (h : TapeRep blank T L R) (op : A × TM.Move) :
    TapeRep blank (T.apply op) (stepStacks blank op L R).1 (stepStacks blank op L R).2 := by
  rcases op with ⟨a, mv⟩; cases mv with
  | stay =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => simp [TM.Tape.apply, TM.Move.shift, stepStacks]
      | succ j =>
        change (if ((j + 1 : ℕ) : ℤ) + 0 = 0 then a else T.view (((j + 1 : ℕ) : ℤ) + 0)) = (a :: R.tail)[j + 1]?.getD blank
        rw [ite_eq_right (fun _ => by omega), add_zero, List.getElem?_cons_succ, list_getElem?_tail]; exact h.1 (j + 1)
    · change (if Int.negSucc j + 0 = 0 then a else T.view (Int.negSucc j + 0)) = L[j]?.getD blank
      rw [ite_eq_right (fun _ => by omega), add_zero]; exact h.2 j
  | right =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · change (if (j : ℤ) + 1 = 0 then a else T.view ((j : ℤ) + 1)) = R.tail[j]?.getD blank
      rw [ite_eq_right (fun _ => by omega), list_getElem?_tail, show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega]; exact h.1 (j + 1)
    · cases j with
      | zero => simp [TM.Tape.apply, TM.Move.shift, stepStacks]
      | succ j =>
        change (if Int.negSucc (j + 1) + 1 = 0 then a else T.view (Int.negSucc (j + 1) + 1)) = (a :: L)[j + 1]?.getD blank
        rw [ite_eq_right (fun _ => by omega), List.getElem?_cons_succ, show Int.negSucc (j + 1) + 1 = Int.negSucc j by omega]; exact h.2 j
  | left =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => have h0 := h.2 0; cases L <;> simpa [TM.Tape.apply, TM.Move.shift, stepStacks] using h0
      | succ j => cases j with
        | zero => simp [TM.Tape.apply, TM.Move.shift, stepStacks]
        | succ j =>
          change (if ((j + 2 : ℕ) : ℤ) + (-1) = 0 then a else T.view (((j + 2 : ℕ) : ℤ) + (-1))) = (L.head?.getD blank :: a :: R.tail)[j + 2]?.getD blank
          rw [ite_eq_right (fun _ => by omega), List.getElem?_cons_succ, List.getElem?_cons_succ, list_getElem?_tail, show ((j + 2 : ℕ) : ℤ) + (-1) = ((j + 1 : ℕ) : ℤ) by omega]; exact h.1 (j + 1)
    · change (if Int.negSucc j + (-1) = 0 then a else T.view (Int.negSucc j + (-1))) = L.tail[j]?.getD blank
      rw [ite_eq_right (fun _ => by omega), list_getElem?_tail, show Int.negSucc j + (-1) = Int.negSucc (j + 1) by omega]; exact h.2 (j + 1)

def TapeCellsIn {k : ℕ} {A : Type} (Allowed : Finset (Fin k × ℤ)) (i : Fin k) (pos : ℤ) (L R : List A) : Prop :=
  (∀ j < L.length, (i, pos - 1 - (j : ℤ)) ∈ Allowed) ∧ (∀ j < R.length, (i, pos + (j : ℤ)) ∈ Allowed)

lemma TapeCellsIn.apply {k : ℕ} {A : Type} {Allowed : Finset (Fin k × ℤ)} {i : Fin k}
    {blank : A} {pos : ℤ} {L R : List A} (op : A × TM.Move)
    (h : TapeCellsIn Allowed i pos L R) (hcur : (i, pos) ∈ Allowed) (hnxt : (i, pos + op.2.shift) ∈ Allowed) :
    TapeCellsIn Allowed i (pos + op.2.shift) (stepStacks blank op L R).1 (stepStacks blank op L R).2 := by
  rcases op with ⟨a, mv⟩; cases mv with
  | stay =>
    simp only [TM.Move.shift, add_zero, stepStacks]
    refine ⟨h.1, fun j hj => by cases j with | zero => simpa using hcur | succ j => exact h.2 (j + 1) (by simp only [List.length_cons, List.length_tail] at hj; omega)⟩
  | right =>
    simp only [TM.Move.shift, stepStacks]
    refine ⟨fun j hj => by cases j with
      | zero => simpa [show pos + 1 - 1 - (0 : ℤ) = pos by omega] using hcur
      | succ j => rw [show pos + 1 - 1 - ((j + 1 : ℕ) : ℤ) = pos - 1 - (j : ℤ) by omega]; exact h.1 j (by simp only [List.length_cons] at hj; omega),
      fun j hj => by rw [show pos + 1 + (j : ℤ) = pos + ((j + 1 : ℕ) : ℤ) by omega]; exact h.2 (j + 1) (by simp only [List.length_tail] at hj; omega)⟩
  | left =>
    simp only [TM.Move.shift, stepStacks] at hnxt ⊢
    refine ⟨fun j hj => by rw [show pos + -1 - 1 - (j : ℤ) = pos - 1 - ((j + 1 : ℕ) : ℤ) by omega]; exact h.1 (j + 1) (by simp only [List.length_tail] at hj; omega),
      fun j hj => by cases j with
        | zero => simpa using hnxt
        | succ j => cases j with
          | zero => simpa [show pos + -1 + ((1 : ℕ) : ℤ) = pos by omega] using hcur
          | succ j => rw [show pos + -1 + ((j + 2 : ℕ) : ℤ) = pos + ((j + 1 : ℕ) : ℤ) by omega]; exact h.2 (j + 1) (by simp only [List.length_cons, List.length_tail] at hj; omega)⟩

/-- Disjoint injection bound: total stored tape symbols is at most `Allowed.card`. -/
lemma sum_tape_lengths_le_card {k : ℕ} {A : Type} (Allowed : Finset (Fin k × ℤ))
    (pos : Fin k → ℤ) (L R : Fin k → List A) (h : ∀ i, TapeCellsIn Allowed i (pos i) (L i) (R i)) :
    ∑ i : Fin k, ((L i).length + (R i).length) ≤ Allowed.card := by
  let Dom := Σ i : Fin k, Fin (L i).length ⊕ Fin (R i).length
  let f : Dom → Fin k × ℤ := fun
    | ⟨i, .inl j⟩ => (i, pos i - 1 - (j.val : ℤ))
    | ⟨i, .inr j⟩ => (i, pos i + (j.val : ℤ))
  have hinj : Function.Injective f := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    have hi : i₁ = i₂ := by rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;> exact congrArg Prod.fst heq
    subst hi; have hz := congrArg Prod.snd heq
    rcases s₁ with j₁ | j₁ <;> rcases s₂ with j₂ | j₂ <;> simp only [f] at hz
    · exact congrArg (fun x => (⟨i₁, .inl x⟩ : Dom)) (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg (fun x => (⟨i₁, .inr x⟩ : Dom)) (Fin.ext (by omega))
  have hmem : ∀ x : Dom, f x ∈ Allowed := fun | ⟨i, .inl j⟩ => (h i).1 j.val j.isLt | ⟨i, .inr j⟩ => (h i).2 j.val j.isLt
  have hcard := Fintype.card_le_of_injective (fun x : Dom => (⟨f x, hmem x⟩ : Allowed))
    (fun _ _ hxy => hinj (congrArg Subtype.val hxy))
  simpa [Dom, Fintype.card_coe, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] using hcard

/-- Exact word recovery from a rewound output tape satisfying `TM.whole`. -/
lemma tape_rewind_eq_padded_word {A : Type} {blank : A} {T : TM.Tape A} {L R s : List A}
    (hrep : TapeRep blank T L R) (hwhole : TM.whole blank s T)
    (hne : ∀ a ∈ s, a ≠ blank) (hs_pos : 0 < s.length) :
    ∃ padL padR : ℕ, L.reverse ++ R = List.replicate padL blank ++ s ++ List.replicate padR blank := by
  let lo : ℤ := T.pos - (L.length : ℤ)
  let len : ℕ := L.length + R.length
  have habs : ∀ j < len, (L.reverse ++ R)[j]? = some (T.absolute (lo + (j : ℤ))) := by
    intro j hj; by_cases hjl : j < L.length
    · rw [List.getElem?_append_left (by simp [hjl]), List.getElem?_reverse (by omega)]
      simp only [TM.Tape.absolute, show lo + (j : ℤ) - T.pos = Int.negSucc (L.length - 1 - j) by dsimp [lo]; omega,
        hrep.2 _, List.getElem?_eq_getElem (by omega : L.length - 1 - j < L.length)]; rfl
    · rw [List.getElem?_append_right (by simp; omega), List.length_reverse]
      simp only [TM.Tape.absolute, show lo + (j : ℤ) - T.pos = ((j - L.length : ℕ) : ℤ) by dsimp [lo]; omega,
        hrep.1 _, List.getElem?_eq_getElem (by omega : j - L.length < R.length)]; rfl
  have hblank_lo : ∀ q : ℤ, q < lo → T.absolute q = blank := fun q hq => by
    unfold TM.Tape.absolute
    rw [show q - T.pos = Int.negSucc (T.pos - 1 - q).toNat by dsimp [lo] at hq; omega,
      hrep.2 _, List.getElem?_eq_none (by dsimp [lo] at hq; omega)]; rfl
  have hblank_hi : ∀ q : ℤ, lo + (len : ℤ) ≤ q → T.absolute q = blank := fun q hq => by
    unfold TM.Tape.absolute
    rw [show q - T.pos = ((q - T.pos).toNat : ℤ) by dsimp [lo, len] at hq; omega,
      hrep.1 _, List.getElem?_eq_none (by dsimp [lo, len] at hq; omega)]; rfl
  have hloaded : ∀ q : ℤ, T.absolute q = (TM.Tape.loaded blank s).view q := fun q => by
    simpa [TM.Tape.absolute, TM.Tape.loaded] using congrFun hwhole q
  have hlo_le : lo ≤ 0 := by
    by_contra hlt; have h2 := (hblank_lo 0 (lt_of_not_ge hlt)).symm.trans (hloaded 0)
    simp [TM.Tape.loaded, List.getElem?_eq_getElem hs_pos] at h2; exact hne s[0] (List.getElem_mem hs_pos) h2.symm
  have hhi_ge : (s.length : ℤ) ≤ lo + (len : ℤ) := by
    by_contra hlt; have hlt' := lt_of_not_ge hlt
    have h2 := (hblank_hi ((s.length - 1 : ℕ) : ℤ) (by omega)).symm.trans (hloaded ((s.length - 1 : ℕ) : ℤ))
    have hlt2 : s.length - 1 < s.length := by omega
    simp [TM.Tape.loaded, List.getElem?_eq_getElem hlt2] at h2; exact hne s[s.length - 1] (List.getElem_mem hlt2) h2.symm
  refine ⟨(-lo).toNat, (lo + (len : ℤ) - (s.length : ℤ)).toNat, List.ext_getElem? fun j => ?_⟩
  by_cases hj : j < len
  · rw [habs j hj, hloaded (lo + (j : ℤ))]
    by_cases h1 : j < (-lo).toNat
    · rw [show lo + (j : ℤ) = Int.negSucc (-1 - (lo + (j : ℤ))).toNat by omega,
        List.append_assoc, List.getElem?_append_left (by simp [h1]), List.getElem?_replicate]
      simp [TM.Tape.loaded, h1]
    · by_cases h2 : j < (-lo).toNat + s.length
      · rw [show lo + (j : ℤ) = Int.ofNat (j - (-lo).toNat) by change _ = ((_ : ℕ) : ℤ); omega,
          List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega), List.length_replicate]
        simp [TM.Tape.loaded, List.getElem?_eq_getElem (by omega : j - (-lo).toNat < s.length)]
      · rw [show lo + (j : ℤ) = Int.ofNat (j - (-lo).toNat) by change _ = ((_ : ℕ) : ℤ); omega,
          List.getElem?_append_right (by simp only [List.length_append, List.length_replicate]; omega),
          List.length_append, List.length_replicate, List.getElem?_replicate]
        simp [TM.Tape.loaded, List.getElem?_eq_none (by omega : s.length ≤ j - (-lo).toNat)]; omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by
      simp only [List.length_append, List.length_replicate]
      have : (-lo).toNat + s.length + (lo + (len : ℤ) - (s.length : ℤ)).toNat = len := by omega
      omega)]

/-! ## Section 3: Simulator Stack Machine (`SimK`, `SimΓ`, `Simσ`, `StackProg`) -/

inductive SimK (k : ℕ) where
  | kIn | kOut | kA | kB | kPad | kTapeL (i : Fin k) | kTapeR (i : Fin k)
  deriving DecidableEq

def SimK.equivFinSum (k : ℕ) : SimK k ≃ Fin 5 ⊕ (Fin k ⊕ Fin k) where
  toFun
    | .kIn => .inl 0 | .kOut => .inl 1 | .kA => .inl 2 | .kB => .inl 3 | .kPad => .inl 4
    | .kTapeL i => .inr (.inl i) | .kTapeR i => .inr (.inr i)
  invFun
    | .inl ⟨0, _⟩ => .kIn | .inl ⟨1, _⟩ => .kOut | .inl ⟨2, _⟩ => .kA | .inl ⟨3, _⟩ => .kB | .inl ⟨4, _⟩ => .kPad
    | .inr (.inl i) => .kTapeL i | .inr (.inr i) => .kTapeR i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | inl n => rcases n with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    | inr s => cases s <;> rfl

instance (k : ℕ) : Fintype (SimK k) := Fintype.ofEquiv _ (SimK.equivFinSum k).symm

@[reducible] def SimΓ {k : ℕ} (M : FinMultiTape k) : SimK k → Type
  | .kIn => Bool ⊕ Bool | .kOut | .kA | .kB | .kPad => Bool | .kTapeL _ | .kTapeR _ => M.A

@[ext] structure Simσ {k : ℕ} (M : FinMultiTape k) where
  optIn : Option (Bool ⊕ Bool)
  optBit : Option Bool
  optSym : Option M.A
  flag : Bool
  pc : M.Q
  readBuf : Fin k → M.A
  halted : Bool
  deriving DecidableEq

def Simσ.init {k : ℕ} (M : FinMultiTape k) : Simσ M := ⟨none, none, none, false, M.start, fun _ => M.blank, false⟩

def Simσ.equivTuple {k : ℕ} (M : FinMultiTape k) :
    Simσ M ≃ Option (Bool ⊕ Bool) × Option Bool × Option M.A × Bool × M.Q × (Fin k → M.A) × Bool where
  toFun v := (v.optIn, v.optBit, v.optSym, v.flag, v.pc, v.readBuf, v.halted)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

instance {k : ℕ} (M : FinMultiTape k) : Fintype (Simσ M) := Fintype.ofEquiv _ (Simσ.equivTuple M).symm

lemma storeWorkSpace_simK {k : ℕ} (M : FinMultiTape k) (s : Store (SimΓ M) (Simσ M)) :
    storeWorkSpace (.kIn : SimK k) .kOut s =
      (s.stk .kA).length + (s.stk .kB).length + (s.stk .kPad).length +
      ∑ i : Fin k, ((s.stk (.kTapeL i)).length + (s.stk (.kTapeR i)).length) := by
  unfold storeWorkSpace
  let Sf : Finset (SimK k) := {.kA, .kB, .kPad}
  let Sl : Finset (SimK k) := Finset.univ.map ⟨SimK.kTapeL, fun _ _ h => SimK.kTapeL.inj h⟩
  let Sr : Finset (SimK k) := Finset.univ.map ⟨SimK.kTapeR, fun _ _ h => SimK.kTapeR.inj h⟩
  have hp : Finset.univ.filter (fun j : SimK k => j ≠ .kIn ∧ j ≠ .kOut) = Sf ∪ (Sl ∪ Sr) := by
    ext j; cases j <;> simp [Sf, Sl, Sr]
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hd1 : Disjoint Sf (Sl ∪ Sr) := Finset.disjoint_left.mpr fun x hx hy => by
    simp only [Sf, Sl, Sr, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hd2 : Disjoint Sl Sr := Finset.disjoint_left.mpr fun x hx hy => by
    simp only [Sl, Sr, Finset.mem_map, Finset.mem_univ, true_and] at hx hy; rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, h⟩; cases h
  rw [hp, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
  change (s.stk .kA).length + ((s.stk .kB).length + (s.stk .kPad).length) + ∑ i : Fin k, ((s.stk (.kTapeL i)).length + (s.stk (.kTapeR i)).length) = _; omega

section SimProg

variable {k : ℕ} (M : FinMultiTape k)

def slBit : Slot (Simσ M) Bool := ⟨(·.optBit), fun v o => { v with optBit := o }, fun _ _ => rfl, fun _ _ _ => rfl⟩
def slSym : Slot (Simσ M) M.A := ⟨(·.optSym), fun v o => { v with optSym := o }, fun _ _ => rfl, fun _ _ _ => rfl⟩

private def splitStepAct : Action (SimΓ M) (Simσ M) :=
  .branch (fun v => match v.optIn with | some (.inl _) => true | _ => false)
    (.push .kA (fun v => match v.optIn with | some (.inl b) => b | _ => false) (.push .kPad (fun _ => false) (.pop .kIn (fun v o => { v with optIn := o }) .done)))
    (.push .kB (fun v => match v.optIn with | some (.inr b) => b | _ => false) (.push .kA (fun _ => false) (.pop .kIn (fun v o => { v with optIn := o }) .done)))

def splitInputProg : Prog Unit (SimΓ M) (Simσ M) :=
  .seq (.act (.pop .kIn (fun v o => { v with optIn := o }) .done))
    (.cond (fun v => v.optIn.isSome) (.loop (fun v => v.optIn.isSome) (.act (splitStepAct M))) (.act (.push .kA (fun _ => false) (.push .kB (fun _ => false) .done))))

def stage1Prog : Prog Unit (SimΓ M) (Simσ M) :=
  letI : Inhabited M.A := ⟨M.blank⟩
  .seq (splitInputProg M) (.seq (transferMapStackProg .kPad .kB _root_.id (slBit M)) (.seq (transferMapStackProg .kB .kPad _root_.id (slBit M))
  (.seq (transferMapStackProg .kPad (.kTapeR M.inp) M.bit (slBit M)) (.seq (.act (.push (.kTapeR M.inp) (fun _ => M.sep) .done))
  (.seq (transferMapStackProg .kA .kPad _root_.id (slBit M)) (transferMapStackProg .kPad (.kTapeR M.inp) M.bit (slBit M)))))))

def readTapesFrom : ℕ → Action (SimΓ M) (Simσ M) → Action (SimΓ M) (Simσ M)
  | 0, next => next
  | j + 1, next => if hj : j < k then .peek (.kTapeR ⟨j, hj⟩) (fun v o => { v with readBuf := Function.update v.readBuf ⟨j, hj⟩ (o.getD M.blank) }) (readTapesFrom j next) else readTapesFrom j next

def opOf (v : Simσ M) (i : Fin k) : M.A × TM.Move :=
  match M.rule v.pc v.readBuf with | some (_, ops) => ops i | none => (M.blank, .stay)

def applyOneTape (i : Fin k) (next : Action (SimΓ M) (Simσ M)) : Action (SimΓ M) (Simσ M) :=
  .pop (.kTapeR i) (fun v _ => v)
    (.branch (fun v => match (opOf M v i).2 with | .stay => true | _ => false) (.push (.kTapeR i) (fun v => (opOf M v i).1) next)
      (.branch (fun v => match (opOf M v i).2 with | .right => true | _ => false) (.push (.kTapeL i) (fun v => (opOf M v i).1) next)
        (.pop (.kTapeL i) (fun v o => { v with optSym := o }) (.push (.kTapeR i) (fun v => (opOf M v i).1)
          (.push (.kTapeR i) (fun v => v.optSym.getD M.blank) (.load (fun v => { v with optSym := none }) next))))))

def applyTapesFrom : ℕ → Action (SimΓ M) (Simσ M) → Action (SimΓ M) (Simσ M)
  | 0, next => next | j + 1, next => if hj : j < k then applyOneTape M ⟨j, hj⟩ (applyTapesFrom j next) else applyTapesFrom j next

def simStepAction : Action (SimΓ M) (Simσ M) :=
  readTapesFrom M k (.branch (fun v => (M.rule v.pc v.readBuf).isSome)
    (applyTapesFrom M k (.load (fun v => match M.rule v.pc v.readBuf with | some (q', _) => { v with pc := q' } | none => v) .done))
    (.load (fun v => { v with halted := true }) .done))

def stage2Prog : Prog Unit (SimΓ M) (Simσ M) := .loop (fun v => !v.halted) (.act (simStepAction M))

private def scanStepAct : Action (SimΓ M) (Simσ M) :=
  .branch (fun u => decide (u.optSym = some (M.bit true)))
    (.load (fun u => { u with flag := true }) (.push .kA (fun _ => true) (.pop (.kTapeR M.out) (fun u o => { u with optSym := o }) .done)))
    (.branch (fun u => decide (u.optSym = some (M.bit false)) && u.flag)
      (.push .kA (fun _ => false) (.pop (.kTapeR M.out) (fun u o => { u with optSym := o }) .done))
      (.pop (.kTapeR M.out) (fun u o => { u with optSym := o }) .done))

def scanOutProg : Prog Unit (SimΓ M) (Simσ M) :=
  .seq (.act (.load (fun v => { v with flag := false }) (.pop (.kTapeR M.out) (fun v o => { v with optSym := o }) .done)))
    (.loop (fun v => v.optSym.isSome) (.act (scanStepAct M)))

def clearAllTapesProg : (m : ℕ) → m ≤ k → Prog Unit (SimΓ M) (Simσ M)
  | 0, _ => .act .done
  | j + 1, hj => .seq (clearStackProg (.kTapeL ⟨j, by omega⟩) (slSym M)) (.seq (clearStackProg (.kTapeR ⟨j, by omega⟩) (slSym M)) (clearAllTapesProg j (by omega)))

def stage3Prog : Prog Unit (SimΓ M) (Simσ M) :=
  letI : Inhabited M.A := ⟨M.blank⟩
  .seq (transferMapStackProg (.kTapeL M.out) (.kTapeR M.out) _root_.id (slSym M)) (.seq (scanOutProg M)
  (.seq (transferMapStackProg .kA .kPad _root_.id (slBit M)) (.seq (transferMapStackProg .kPad .kOut _root_.id (slBit M))
  (.seq (clearAllTapesProg M k le_rfl) (.act (.load (fun _ => Simσ.init M) .done))))))

def fullMulProg : Prog Unit (SimΓ M) (Simσ M) := .seq (stage1Prog M) (.seq (stage2Prog M) (stage3Prog M))

private lemma readTapesFrom_io (m : ℕ) (next : Action (SimΓ M) (Simσ M)) (h : next.noPush .kIn ∧ Action.writeOnly .kOut next) :
    (readTapesFrom M m next).noPush .kIn ∧ Action.writeOnly .kOut (readTapesFrom M m next) := by
  induction m with | zero => exact h | succ j ih => unfold readTapesFrom; split_ifs <;> [exact ⟨ih.1, ⟨by simp, ih.2⟩⟩; exact ih]

private lemma applyTapesFrom_io (m : ℕ) (next : Action (SimΓ M) (Simσ M)) (h : next.noPush .kIn ∧ Action.writeOnly .kOut next) :
    (applyTapesFrom M m next).noPush .kIn ∧ Action.writeOnly .kOut (applyTapesFrom M m next) := by
  induction m with | zero => exact h | succ j ih => unfold applyTapesFrom; split_ifs <;> [exact ⟨⟨⟨by simp, ih.1⟩, ⟨⟨by simp, ih.1⟩, ⟨by simp, ⟨by simp, ih.1⟩⟩⟩⟩, ⟨by simp, ⟨ih.2, ⟨ih.2, ⟨by simp, ih.2⟩⟩⟩⟩⟩; exact ih]

private lemma clearAllTapesProg_io (m : ℕ) (hm : m ≤ k) :
    (clearAllTapesProg M m hm).noPush .kIn ∧ Prog.writeOnly .kOut (clearAllTapesProg M m hm) := by
  induction m with
  | zero => exact ⟨trivial, trivial⟩
  | succ j ih => have h := ih (by omega); exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, h.1⟩⟩, ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩, ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩, h.2⟩⟩⟩

lemma fullMulProg_io : (fullMulProg M).noPush .kIn ∧ Prog.writeOnly .kOut (fullMulProg M) := by
  let _ : Inhabited M.A := ⟨M.blank⟩
  let bodyLoad : Action (SimΓ M) (Simσ M) := .load (fun v => match M.rule v.pc v.readBuf with | some (q', _) => { v with pc := q' } | none => v) .done
  have ha := applyTapesFrom_io M k bodyLoad ⟨trivial, trivial⟩
  let stepBr : Action (SimΓ M) (Simσ M) := .branch (fun v => (M.rule v.pc v.readBuf).isSome) (applyTapesFrom M k bodyLoad) (.load (fun v => { v with halted := true }) .done)
  have hs2 := readTapesFrom_io M k stepBr ⟨⟨ha.1, trivial⟩, ⟨ha.2, trivial⟩⟩
  have hclr := clearAllTapesProg_io M k le_rfl
  refine ⟨⟨?_, hs2.1, ?_⟩, ⟨?_, hs2.2, ?_⟩⟩
  · exact ⟨⟨trivial, ⟨⟨⟨by simp, ⟨by simp, trivial⟩⟩, ⟨by simp, ⟨by simp, trivial⟩⟩⟩, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩,
      transferMapStackProg_noPush _ _ _ (by simp) _ _, transferMapStackProg_noPush _ _ _ (by simp) _ _, transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨by simp, trivial⟩, transferMapStackProg_noPush _ _ _ (by simp) _ _, transferMapStackProg_noPush _ _ _ (by simp) _ _⟩
  · exact ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _, ⟨trivial, ⟨⟨by simp, trivial⟩, ⟨⟨by simp, trivial⟩, trivial⟩⟩⟩,
      transferMapStackProg_noPush _ _ _ (by simp) _ _, transferMapStackProg_noPush _ _ _ (by simp) _ _, hclr.1, trivial⟩
  · exact ⟨⟨⟨by simp, trivial⟩, ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩, trivial⟩⟩,
      transferMapStackProg_writeOnly _ _ _ (by simp) _ _, transferMapStackProg_writeOnly _ _ _ (by simp) _ _, transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
      trivial, transferMapStackProg_writeOnly _ _ _ (by simp) _ _, transferMapStackProg_writeOnly _ _ _ (by simp) _ _⟩
  · exact ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _, ⟨⟨by simp, trivial⟩, ⟨⟨by simp, trivial⟩, ⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩⟩⟩,
      transferMapStackProg_writeOnly _ _ _ (by simp) _ _, transferMapStackProg_writeOnly _ _ _ (by simp) _ _, hclr.2, trivial⟩

end SimProg

/-! ## Section 4: `RunsWithin` Verification of Stages 1, 2, and 3 -/

section StageProofs

variable {k : ℕ} (M : FinMultiTape k)

private abbrev simBody : Unit → Prog Unit (SimΓ M) (Simσ M) := fun _ => fullMulProg M

private def mkStk (kIn : List (Bool ⊕ Bool)) (kOut kA kB kPad : List Bool)
    (L R : Fin k → List M.A) : ∀ j : SimK k, List (SimΓ M j)
  | .kIn => kIn | .kOut => kOut | .kA => kA | .kB => kB | .kPad => kPad
  | .kTapeL i => L i | .kTapeR i => R i

private lemma mkStk_ws (v : Simσ M) (kIn : List (Bool ⊕ Bool)) (kOut kA kB kPad : List Bool)
    (L R : Fin k → List M.A) :
    storeWorkSpace (.kIn : SimK k) .kOut ⟨v, mkStk M kIn kOut kA kB kPad L R⟩ =
      kA.length + kB.length + kPad.length + ∑ i : Fin k, ((L i).length + (R i).length) :=
  storeWorkSpace_simK M _

private lemma sum_single_tape (i₀ : Fin k) (l : List M.A) :
    ∑ i : Fin k, (([] : List M.A).length + (Function.update (fun _ : Fin k => ([] : List M.A)) i₀ l i).length) = l.length := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hz : ∑ i ∈ Finset.univ.erase i₀, (([] : List M.A).length + (Function.update (fun _ : Fin k => ([] : List M.A)) i₀ l i).length) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; rfl
  rw [hz, Function.update_self]; simp

private lemma ite_lt_succ_update {α : Type*} (f g : Fin k → α) (j : ℕ) (hj : j < k) (a : α)
    (ha : a = f ⟨j, hj⟩) :
    (fun i : Fin k => if i.val < j then f i else Function.update g ⟨j, hj⟩ a i) =
      fun i : Fin k => if i.val < j + 1 then f i else g i := by
  funext i; by_cases hij : i.val < j
  · simp [hij, show i.val < j + 1 by omega]
  · by_cases heq : i = ⟨j, hj⟩
    · subst heq; simp [ha]
    · have hne : i.val ≠ j := fun h => heq (Fin.ext h)
      simp [hij, show ¬ i.val < j + 1 by omega, Function.update_of_ne heq]

private lemma update_mkStk_kIn (kIn kIn' : List (Bool ⊕ Bool)) (kOut kA kB kPad : List Bool) (L R : Fin k → List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) .kIn kIn' = mkStk M kIn' kOut kA kB kPad L R :=
  funext fun j => by cases j <;> simp [Function.update, mkStk]
private lemma update_mkStk_kOut (kIn : List (Bool ⊕ Bool)) (kOut kOut' kA kB kPad : List Bool) (L R : Fin k → List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) .kOut kOut' = mkStk M kIn kOut' kA kB kPad L R :=
  funext fun j => by cases j <;> simp [Function.update, mkStk]
private lemma update_mkStk_kA (kIn : List (Bool ⊕ Bool)) (kOut kA kA' kB kPad : List Bool) (L R : Fin k → List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) .kA kA' = mkStk M kIn kOut kA' kB kPad L R :=
  funext fun j => by cases j <;> simp [Function.update, mkStk]
private lemma update_mkStk_kB (kIn : List (Bool ⊕ Bool)) (kOut kA kB kB' kPad : List Bool) (L R : Fin k → List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) .kB kB' = mkStk M kIn kOut kA kB' kPad L R :=
  funext fun j => by cases j <;> simp [Function.update, mkStk]
private lemma update_mkStk_kPad (kIn : List (Bool ⊕ Bool)) (kOut kA kB kPad kPad' : List Bool) (L R : Fin k → List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) .kPad kPad' = mkStk M kIn kOut kA kB kPad' L R :=
  funext fun j => by cases j <;> simp [Function.update, mkStk]
private lemma update_mkStk_kTapeL (kIn : List (Bool ⊕ Bool)) (kOut kA kB kPad : List Bool) (L R : Fin k → List M.A) (i : Fin k) (l' : List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) (.kTapeL i) l' = mkStk M kIn kOut kA kB kPad (Function.update L i l') R :=
  funext fun j => by cases j with
    | kTapeL j => by_cases h : j = i; · subst h; simp [Function.update, mkStk]
                  · simp [Function.update, mkStk, h, show (SimK.kTapeL j : SimK k) ≠ .kTapeL i from fun e => h (SimK.kTapeL.inj e)]
    | _ => simp [Function.update, mkStk]
private lemma update_mkStk_kTapeR (kIn : List (Bool ⊕ Bool)) (kOut kA kB kPad : List Bool) (L R : Fin k → List M.A) (i : Fin k) (r' : List M.A) :
    Function.update (mkStk M kIn kOut kA kB kPad L R) (.kTapeR i) r' = mkStk M kIn kOut kA kB kPad L (Function.update R i r') :=
  funext fun j => by cases j with
    | kTapeR j => by_cases h : j = i; · subst h; simp [Function.update, mkStk]
                  · simp [Function.update, mkStk, h, show (SimK.kTapeR j : SimK k) ≠ .kTapeR i from fun e => h (SimK.kTapeR.inj e)]
    | _ => simp [Function.update, mkStk]

private lemma transfer_work_spec (src dst : SimK k) [Inhabited (SimΓ M dst)]
    (hne : src ≠ dst) (hsrc : src ≠ .kIn ∧ src ≠ .kOut) (f : SimΓ M src → SimΓ M dst)
    (sl : Slot (Simσ M) (SimΓ M src)) (s u : Store (SimΓ M) (Simσ M)) {T S : ℕ}
    (hT : 2 * (s.stk src).length + 2 ≤ T) (hS : storeWorkSpace (.kIn : SimK k) .kOut s ≤ S)
    (hu : ⟨sl.set s.var none, Function.update (Function.update s.stk src []) dst (((s.stk src).map f).reverse ++ s.stk dst)⟩ = u) :
    RunsWithin (.kIn : SimK k) .kOut (simBody M) (transferMapStackProg src dst f sl) s T 0 S u := by
  have hr := transferMapStackProg_spec (k₀ := (.kIn : SimK k)) (k₁ := .kOut) (body := simBody M) src dst hne f sl s
  rw [hu] at hr
  have hcond : (src ≠ .kIn ∧ src ≠ .kOut) ∨ dst = .kIn ∨ dst = .kOut := .inl hsrc
  simpa [hcond] using hr.mono hT le_rfl (by simpa [hcond] using hS)

/-! ### Stage 1 Proof -/

private def accOf : List (Bool ⊕ Bool) → List Bool × List Bool × List Bool
  | [] => ([], [], [])
  | .inl b :: xs => let r := accOf xs; (b :: r.1, r.2.1, false :: r.2.2)
  | .inr b :: xs => let r := accOf xs; (false :: r.1, b :: r.2.1, r.2.2)

private lemma accOf_len (ps : List (Bool ⊕ Bool)) :
    (accOf ps).1.length + (accOf ps).2.1.length + (accOf ps).2.2.length = 2 * ps.length := by
  induction ps with | nil => rfl | cons e xs ih => cases e <;> simp [accOf] <;> omega

private lemma accOf_append (xs ys : List (Bool ⊕ Bool)) :
    accOf (xs ++ ys) = ((accOf xs).1 ++ (accOf ys).1, (accOf xs).2.1 ++ (accOf ys).2.1, (accOf xs).2.2 ++ (accOf ys).2.2) := by
  induction xs with | nil => rfl | cons e ts ih => cases e <;> simp [accOf, ih]

private lemma accOf_inl (as : List Bool) :
    accOf (as.map Sum.inl).reverse = (as.reverse, [], List.replicate as.length false) := by
  induction as with | nil => rfl | cons b bs ih => simp [List.reverse_cons, accOf_append, accOf, ih, List.replicate_succ']

private lemma accOf_inr (bs : List Bool) (xs : List (Bool ⊕ Bool)) :
    accOf ((bs.map Sum.inr).reverse ++ xs) =
      (List.replicate bs.length false ++ (accOf xs).1, bs.reverse ++ (accOf xs).2.1, (accOf xs).2.2) := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih => rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, ih]; simp [accOf, List.replicate_succ']

private lemma splitInputProg_spec (a b : ℕ) :
    let la := encodingNatBool.encode a; let lb := encodingNatBool.encode b
    let L := (Model.pairEnc (a, b)).length; let n := max 1 L
    RunsWithin (.kIn : SimK k) .kOut (simBody M) (splitInputProg M)
      (initStore .kIn (Simσ.init M) (Model.pairEnc (a, b))) (2 * n + 3) 0 (2 * n)
      ⟨Simσ.init M, mkStk M [] [] (padInput a b).1 (if L = 0 then [false] else lb.reverse)
        (if L = 0 then [] else List.replicate la.length false) (fun _ => []) (fun _ => [])⟩ := by
  intro la lb L n
  have hL : L = la.length + lb.length := by simp [L, Model.pairEnc, encodingProd, la, lb]
  let inp : List (Bool ⊕ Bool) := la.map Sum.inl ++ lb.map Sum.inr
  have hinit : initStore .kIn (Simσ.init M) (Model.pairEnc (a, b)) = ⟨Simσ.init M, mkStk M inp [] [] [] [] (fun _ => []) (fun _ => [])⟩ :=
    (Store.mk.injEq ..).mpr ⟨rfl, funext fun j => by cases j <;> simp [mkStk, inp, Model.pairEnc, encodingProd, la, lb]⟩
  rw [hinit]
  let popAct : Action (SimΓ M) (Simσ M) := .pop .kIn (fun v o => { v with optIn := o }) .done
  let s1 : Store (SimΓ M) (Simσ M) := ⟨{ Simσ.init M with optIn := inp.head? }, mkStk M inp.tail [] [] [] [] (fun _ => []) (fun _ => [])⟩
  have hpop : popAct.run ⟨Simσ.init M, mkStk M inp [] [] [] [] (fun _ => []) (fun _ => [])⟩ = s1 := by simp [popAct, Action.run, s1, mkStk, update_mkStk_kIn]
  have rPop : RunsWithin (.kIn : SimK k) .kOut (simBody M) (.act popAct) ⟨Simσ.init M, mkStk M inp [] [] [] [] (fun _ => []) (fun _ => [])⟩ 1 0 (2 * n) s1 :=
    hpop ▸ RunsWithin.act_le popAct _ (by rw [mkStk_ws]; simp) (by rw [hpop, mkStk_ws]; simp)
  by_cases hL0 : L = 0
  · have hinp0 : inp = [] := List.eq_nil_of_length_eq_zero (by simp only [inp, List.length_append, List.length_map]; omega)
    have hs1 : s1 = ⟨Simσ.init M, mkStk M [] [] [] [] [] (fun _ => []) (fun _ => [])⟩ := by simp [s1, hinp0, Simσ.init]
    have hn1 : n = 1 := by simp [n, hL0]
    let pushAct : Action (SimΓ M) (Simσ M) := .push .kA (fun _ => false) (.push .kB (fun _ => false) .done)
    let s2 : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] [false] [false] [] (fun _ => []) (fun _ => [])⟩
    have hpush : pushAct.run s1 = s2 := by rw [hs1]; simp [pushAct, Action.run, s2, mkStk, update_mkStk_kA, update_mkStk_kB]
    have rCond : RunsWithin (.kIn : SimK k) .kOut (simBody M)
        (.cond (fun v => v.optIn.isSome) (.loop (fun v => v.optIn.isSome) (.act (splitStepAct M))) (.act pushAct)) s1 2 0 (2 * n) s2 :=
      RunsWithin.cond_false (by simp [hs1, Simσ.init]) (hpush ▸ RunsWithin.act_le pushAct s1 (by rw [hs1, mkStk_ws]; simp) (by rw [hpush, mkStk_ws, hn1]; simp))
    have hseq : RunsWithin (.kIn : SimK k) .kOut (simBody M) (splitInputProg M) _ (2 * n + 3) 0 (2 * n) s2 := (rPop.seq rCond).mono (by omega) (by simp) (by simp)
    simpa [padInput, L, hL0, s2] using hseq
  · have hinp_ne : inp ≠ [] := fun h => by have hlen := congrArg List.length h; simp only [inp, List.length_append, List.length_map, List.length_nil] at hlen; omega
    have hs1_some : s1.var.optIn.isSome = true := by cases h : inp with | nil => exact absurd h hinp_ne | cons _ _ => simp [s1, h]
    let I : Store (SimΓ M) (Simσ M) → Prop := fun s =>
      ∃ (pref rem : List (Bool ⊕ Bool)) (opt : Option (Bool ⊕ Bool)),
        s = ⟨{ Simσ.init M with optIn := opt }, mkStk M rem [] (accOf pref).1 (accOf pref).2.1 (accOf pref).2.2 (fun _ => []) (fun _ => [])⟩ ∧
        pref.reverse ++ opt.toList ++ rem = inp ∧ (opt = none → rem = [])
    let Φ : Store (SimΓ M) (Simσ M) → ℕ := fun s => (s.stk .kIn).length + if s.var.optIn.isSome then 1 else 0
    have hI_ws : ∀ s, I s → storeWorkSpace (.kIn : SimK k) .kOut s ≤ 2 * n := by
      rintro s ⟨pref, rem, opt, rfl, heq, _⟩; rw [mkStk_ws]; have h1 := accOf_len pref
      have h2 := congrArg List.length heq; simp only [List.length_append, List.length_reverse, List.length_map, inp] at h2
      have hLn : L ≤ n := le_max_right _ _; simp only [List.length_nil, add_zero, Finset.sum_const_zero]; omega
    have hloop := RunsWithin.loop_uniform (k₀ := (.kIn : SimK k)) (k₁ := .kOut) (body := simBody M) (f := fun v => v.optIn.isSome) (p := .act (splitStepAct M)) I Φ 1 0 (2 * n)
      (fun s hs hf => by
        rcases hs with ⟨pref, rem, opt, rfl, heq, _⟩; cases opt with
        | none => simp at hf
        | some e =>
          let sCur : Store (SimΓ M) (Simσ M) := ⟨{ Simσ.init M with optIn := some e }, mkStk M rem [] (accOf pref).1 (accOf pref).2.1 (accOf pref).2.2 (fun _ => []) (fun _ => [])⟩
          let s' := (splitStepAct M).run sCur
          have hs'_eq : s' = ⟨{ Simσ.init M with optIn := rem.head? }, mkStk M rem.tail [] (accOf (e :: pref)).1 (accOf (e :: pref)).2.1 (accOf (e :: pref)).2.2 (fun _ => []) (fun _ => [])⟩ := by
            cases e <;> simp [s', sCur, splitStepAct, Action.run, accOf, mkStk, update_mkStk_kA, update_mkStk_kB, update_mkStk_kPad, update_mkStk_kIn]
          have hI' : I s' := ⟨e :: pref, rem.tail, rem.head?, hs'_eq, by cases rem <;> simpa [List.reverse_cons, List.append_assoc] using heq, fun h => by cases rem <;> simp at h ⊢⟩
          have hΦlt : Φ s' < Φ sCur := by rw [hs'_eq]; dsimp [Φ, sCur]; cases rem <;> simp [mkStk]
          exact ⟨s', hI', hΦlt, RunsWithin.act_le (splitStepAct M) sCur (hI_ws sCur ⟨pref, rem, some e, rfl, heq, by simp⟩) (hI_ws s' hI')⟩)
      (fun s hs _ => hI_ws s hs)
    rcases hloop s1 ⟨[], inp.tail, inp.head?, rfl, by cases inp <;> simp, fun h => by cases h' : inp <;> simp [h'] at h ⊢⟩ with ⟨u, ⟨pref, rem, opt, rfl, heq_u, hnone_u⟩, huf, rLoop⟩
    have hopt : opt = none := by cases opt <;> simp at huf ⊢
    subst hopt; have hrem : rem = [] := hnone_u rfl; subst hrem
    have hpref : pref = inp.reverse := by simp only [Option.toList_none, List.append_nil] at heq_u; rw [← List.reverse_reverse pref, heq_u]
    have hu_eq : (⟨{ Simσ.init M with optIn := none }, mkStk M [] [] (accOf pref).1 (accOf pref).2.1 (accOf pref).2.2 (fun _ => []) (fun _ => [])⟩ : Store (SimΓ M) (Simσ M)) =
        ⟨Simσ.init M, mkStk M [] [] (padInput a b).1 (if L = 0 then [false] else lb.reverse) (if L = 0 then [] else List.replicate la.length false) (fun _ => []) (fun _ => [])⟩ := by
      rw [hpref]; simp [inp, List.reverse_append, accOf_inr, accOf_inl, Simσ.init, padInput, L, hL0]; rfl
    rw [hu_eq] at rLoop
    have hΦs1 : Φ s1 = L := by
      dsimp [Φ, s1, mkStk]; cases h : inp with
      | nil => exact absurd h hinp_ne
      | cons e es => have hlen := congrArg List.length h; simp only [inp, List.length_append, List.length_map, List.length_cons] at hlen; simp; omega
    rw [hΦs1] at rLoop
    have rCond : RunsWithin (.kIn : SimK k) .kOut (simBody M) (.cond (fun v => v.optIn.isSome) (.loop (fun v => v.optIn.isSome) (.act (splitStepAct M)))
        (.act (.push .kA (fun _ => false) (.push .kB (fun _ => false) .done)))) s1 (2 * L + 2) 0 (2 * n) _ := (RunsWithin.cond_true hs1_some rLoop).mono (by omega) le_rfl le_rfl
    have hLn : L ≤ n := le_max_right _ _; exact (rPop.seq rCond).mono (by omega) (by simp) (by simp)

private lemma stage1Prog_spec (a b : ℕ) :
    let n := max 1 (Model.pairEnc (a, b)).length
    RunsWithin (.kIn : SimK k) .kOut (simBody M) (stage1Prog M) (initStore .kIn (Simσ.init M) (Model.pairEnc (a, b))) (12 * n + 17) 0 (2 * n + 1)
      ⟨Simσ.init M, mkStk M [] [] [] [] [] (fun _ => []) (Function.update (fun _ => []) M.inp ((padInput a b).1.map M.bit ++ [M.sep] ++ (padInput a b).2.map M.bit))⟩ := by
  intro n; let _ : Inhabited M.A := ⟨M.blank⟩
  set L := (Model.pairEnc (a, b)).length; set x := (padInput a b).1; set y := (padInput a b).2
  have hx_len : x.length = n := (padInput_props a b).1; have hy_len : y.length = n := (padInput_props a b).2.1
  have hL : L = (encodingNatBool.encode a).length + (encodingNatBool.encode b).length := by simp [L, Model.pairEnc, encodingProd]
  have hLn : L ≤ n := le_max_right _ _
  let s0 : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] x (if L = 0 then [false] else (encodingNatBool.encode b).reverse) (if L = 0 then [] else List.replicate (encodingNatBool.encode a).length false) (fun _ => []) (fun _ => [])⟩
  let sA : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] x y [] (fun _ => []) (fun _ => [])⟩
  let sB : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] x [] y.reverse (fun _ => []) (fun _ => [])⟩
  let sC : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] x [] [] (fun _ => []) (Function.update (fun _ => []) M.inp (y.map M.bit))⟩
  let sD : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] x [] [] (fun _ => []) (Function.update (fun _ => []) M.inp (M.sep :: y.map M.bit))⟩
  let sE : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] [] [] x.reverse (fun _ => []) (Function.update (fun _ => []) M.inp (M.sep :: y.map M.bit))⟩
  let sF : Store (SimΓ M) (Simσ M) := ⟨Simσ.init M, mkStk M [] [] [] [] [] (fun _ => []) (Function.update (fun _ => []) M.inp (x.map M.bit ++ [M.sep] ++ y.map M.bit))⟩
  have r0 := splitInputProg_spec M a b
  have r1 := transfer_work_spec M .kPad .kB (by simp) ⟨by simp, by simp⟩ _root_.id (slBit M) s0 sA (T := 2 * n + 2) (S := 2 * n)
    (by dsimp [s0, mkStk]; split_ifs; simp; simp; omega) r0.end_le_space (by dsimp [s0, sA, slBit, Simσ.init, y, padInput]; split_ifs <;> simp [mkStk, update_mkStk_kPad, update_mkStk_kB])
  have r2 := transfer_work_spec M .kB .kPad (by simp) ⟨by simp, by simp⟩ _root_.id (slBit M) sA sB (T := 2 * n + 2) (S := 2 * n)
    (by simp [sA, mkStk, hy_len]) r1.end_le_space (by simp [sA, sB, slBit, Simσ.init, mkStk, update_mkStk_kB, update_mkStk_kPad])
  have r3 := transfer_work_spec M .kPad (.kTapeR M.inp) (by simp) ⟨by simp, by simp⟩ M.bit (slBit M) sB sC (T := 2 * n + 2) (S := 2 * n)
    (by simp [sB, mkStk, hy_len]) r2.end_le_space (by simp [sB, sC, slBit, Simσ.init, mkStk, update_mkStk_kPad, update_mkStk_kTapeR, List.map_reverse])
  have hwsD : storeWorkSpace (.kIn : SimK k) .kOut sD = 2 * n + 1 := by rw [mkStk_ws, sum_single_tape]; simp [hx_len, hy_len]; omega
  have r4 : RunsWithin (.kIn : SimK k) .kOut (simBody M) (.act (.push (.kTapeR M.inp) (fun _ => M.sep) .done)) sC 1 0 (2 * n + 1) sD := by
    have hrun : (Action.push (.kTapeR M.inp) (fun _ => M.sep) .done).run sC = sD := by simp [sC, sD, Action.run, mkStk, update_mkStk_kTapeR]
    exact hrun ▸ RunsWithin.act_le _ sC (le_trans r3.end_le_space (by omega)) (by rw [hrun, hwsD])
  have r5 := transfer_work_spec M .kA .kPad (by simp) ⟨by simp, by simp⟩ _root_.id (slBit M) sD sE (T := 2 * n + 2) (S := 2 * n + 1)
    (by simp [sD, mkStk, hx_len]) r4.end_le_space (by simp [sD, sE, slBit, Simσ.init, mkStk, update_mkStk_kA, update_mkStk_kPad])
  have r6 := transfer_work_spec M .kPad (.kTapeR M.inp) (by simp) ⟨by simp, by simp⟩ M.bit (slBit M) sE sF (T := 2 * n + 2) (S := 2 * n + 1)
    (by simp [sE, mkStk, hx_len]) r5.end_le_space (by simp [sE, sF, slBit, Simσ.init, mkStk, update_mkStk_kPad, update_mkStk_kTapeR, List.map_reverse, List.append_assoc])
  exact (r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6)))))).mono (by omega) (by simp) (by omega)

/-! ### Stage 2 Proof -/

private lemma readTapesFrom_run (m : ℕ) (next : Action (SimΓ M) (Simσ M)) (s : Store (SimΓ M) (Simσ M)) :
    (readTapesFrom M m next).run s =
      next.run ⟨{ s.var with readBuf := fun i => if i.val < m then (s.stk (.kTapeR i)).head?.getD M.blank else s.var.readBuf i }, s.stk⟩ := by
  induction m generalizing s with
  | zero => simp [readTapesFrom]
  | succ j ih =>
    unfold readTapesFrom; split_ifs with hj
    · simp only [Action.run]; rw [ih]; congr 2; ext <;> try rfl
      exact congrFun (ite_lt_succ_update (fun i => (s.stk (.kTapeR i)).head?.getD M.blank) s.var.readBuf j hj _ rfl) _
    · rw [ih]; congr 2; ext <;> try rfl
      rename_i i; simp [show i.val < j ↔ i.val < j + 1 by have := i.isLt; omega]

private lemma applyOneTape_run (i : Fin k) (next : Action (SimΓ M) (Simσ M)) (v : Simσ M) (hv : v.optSym = none) (L R : Fin k → List M.A) :
    (applyOneTape M i next).run ⟨v, mkStk M [] [] [] [] [] L R⟩ =
      let res := stepStacks M.blank (opOf M v i) (L i) (R i)
      next.run ⟨v, mkStk M [] [] [] [] [] (Function.update L i res.1) (Function.update R i res.2)⟩ := by
  unfold applyOneTape; cases hop : (opOf M v i).2 with
  | stay => simp only [Action.run, mkStk, hop, ↓reduceIte, stepStacks, update_mkStk_kTapeR, Function.update_self, Function.update_idem]; congr 3; simp [Function.update_eq_self]
  | right => simp only [Action.run, mkStk, hop, ↓reduceIte, stepStacks, update_mkStk_kTapeR, update_mkStk_kTapeL, reduceCtorEq]
  | left =>
    have hop_eq : ∀ o, opOf M { v with optSym := o } i = opOf M v i := fun _ => rfl
    have hv' : ({ v with optSym := none } : Simσ M) = v := by ext <;> simp [hv]
    simp only [Action.run, mkStk, hop, ↓reduceIte, stepStacks, hop_eq, hv', update_mkStk_kTapeR, update_mkStk_kTapeL, Function.update_self, Function.update_idem, reduceCtorEq]

private lemma applyTapesFrom_run (m : ℕ) (next : Action (SimΓ M) (Simσ M)) (v : Simσ M) (hv : v.optSym = none) (L R : Fin k → List M.A) :
    (applyTapesFrom M m next).run ⟨v, mkStk M [] [] [] [] [] L R⟩ =
      next.run ⟨v, mkStk M [] [] [] [] []
        (fun i => if i.val < m then (stepStacks M.blank (opOf M v i) (L i) (R i)).1 else L i)
        (fun i => if i.val < m then (stepStacks M.blank (opOf M v i) (L i) (R i)).2 else R i)⟩ := by
  induction m generalizing L R with
  | zero => simp [applyTapesFrom]
  | succ j ih =>
    unfold applyTapesFrom; split_ifs with hj
    · rw [applyOneTape_run M ⟨j, hj⟩ _ v hv L R, ih]; congr 3 <;> funext i <;> by_cases hij : i.val < j
      · simp [hij, show i.val < j + 1 by omega, Function.update_of_ne (show i ≠ ⟨j, hj⟩ from fun h => by subst h; simp at hij)]
      · by_cases heq : i = ⟨j, hj⟩
        · subst heq; simp [Function.update]
        · simp [hij, show ¬ i.val < j + 1 by have : i.val ≠ j := fun h => heq (Fin.ext h); omega, Function.update_of_ne heq]
      · simp [hij, show i.val < j + 1 by omega, Function.update_of_ne (show i ≠ ⟨j, hj⟩ from fun h => by subst h; simp at hij)]
      · by_cases heq : i = ⟨j, hj⟩
        · subst heq; simp [Function.update]
        · simp [hij, show ¬ i.val < j + 1 by have : i.val ≠ j := fun h => heq (Fin.ext h); omega, Function.update_of_ne heq]
    · rw [ih]; congr 3 <;> funext i <;> simp [show i.val < j ↔ i.val < j + 1 by have := i.isLt; omega]

private lemma simStepAction_some {c c' : TM.Config M.A M.Q (Fin k)} (hstep : TM.advance M.rule c = some c')
    (v : Simσ M) (hv_pc : v.pc = c.pc) (hv_opt : v.optSym = none) (hv_halt : v.halted = false)
    (L R : Fin k → List M.A) (hrep : ∀ i, TapeRep M.blank (c.tape i) (L i) (R i)) :
    ∃ (L' R' : Fin k → List M.A) (v' : Simσ M),
      (simStepAction M).run ⟨v, mkStk M [] [] [] [] [] L R⟩ = ⟨v', mkStk M [] [] [] [] [] L' R'⟩ ∧
      v'.pc = c'.pc ∧ v'.optSym = none ∧ v'.halted = false ∧ (∀ i, TapeRep M.blank (c'.tape i) (L' i) (R' i)) ∧
      (∀ (Allowed : Finset (Fin k × ℤ)), (∀ i, TapeCellsIn Allowed i (c.tape i).pos (L i) (R i)) →
        (∀ i, (i, (c.tape i).pos) ∈ Allowed) → (∀ i, (i, (c'.tape i).pos) ∈ Allowed) →
        ∀ i, TapeCellsIn Allowed i (c'.tape i).pos (L' i) (R' i)) := by
  have hread : (fun i : Fin k => (R i).head?.getD M.blank) = fun i => (c.tape i).view 0 := funext fun i => (hrep i).head_eq.symm
  unfold TM.advance at hstep
  cases hm : M.rule c.pc (fun i => (c.tape i).view 0) with
  | none => simp [hm] at hstep
  | some qo =>
    rcases qo with ⟨q', ops⟩; simp only [hm, Option.map_some, Option.some.injEq] at hstep; subst hstep
    let v1 : Simσ M := { v with readBuf := fun i => (R i).head?.getD M.blank }
    have hv1_rule : M.rule v1.pc v1.readBuf = some (q', ops) := by simp [v1, hv_pc, hread, hm]
    have hrun : (simStepAction M).run ⟨v, mkStk M [] [] [] [] [] L R⟩ =
        ⟨{ v1 with pc := q' }, mkStk M [] [] [] [] []
          (fun i => (stepStacks M.blank (ops i) (L i) (R i)).1) (fun i => (stepStacks M.blank (ops i) (L i) (R i)).2)⟩ := by
      unfold simStepAction; rw [readTapesFrom_run]
      rw [show ({ v with readBuf := fun i => if i.val < k then ((mkStk M [] [] [] [] [] L R) (.kTapeR i)).head?.getD M.blank else v.readBuf i }) = v1 by ext <;> simp [v1, mkStk]]
      simp only [Action.run, hv1_rule, Option.isSome_some, ↓reduceIte]
      rw [applyTapesFrom_run M k _ v1 hv_opt L R]; simp only [Action.run, hv1_rule, opOf, Fin.isLt, ↓reduceIte]
    exact ⟨_, _, _, hrun, rfl, hv_opt, hv_halt, fun i => (hrep i).apply (ops i),
      fun _ hc hcur hnxt i => (hc i).apply (ops i) (hcur i) (hnxt i)⟩

private lemma simStepAction_none {c : TM.Config M.A M.Q (Fin k)} (hstep : TM.advance M.rule c = none)
    (v : Simσ M) (hv_pc : v.pc = c.pc) (L R : Fin k → List M.A) (hrep : ∀ i, TapeRep M.blank (c.tape i) (L i) (R i)) :
    ∃ v' : Simσ M, (simStepAction M).run ⟨v, mkStk M [] [] [] [] [] L R⟩ = ⟨v', mkStk M [] [] [] [] [] L R⟩ ∧ v'.halted = true := by
  have hread : (fun i : Fin k => (R i).head?.getD M.blank) = fun i => (c.tape i).view 0 := funext fun i => (hrep i).head_eq.symm
  unfold TM.advance at hstep
  cases hm : M.rule c.pc (fun i => (c.tape i).view 0) with
  | some _ => simp [hm] at hstep
  | none =>
    let v1 : Simσ M := { v with readBuf := fun i => (R i).head?.getD M.blank }
    have hv1_rule : M.rule v1.pc v1.readBuf = none := by simp [v1, hv_pc, hread, hm]
    refine ⟨{ v1 with halted := true }, ?_, rfl⟩
    unfold simStepAction; rw [readTapesFrom_run]
    rw [show ({ v with readBuf := fun i => if i.val < k then ((mkStk M [] [] [] [] [] L R) (.kTapeR i)).head?.getD M.blank else v.readBuf i }) = v1 by ext <;> simp [v1, mkStk]]
    simp [Action.run, hv1_rule]

private lemma stage2Prog_spec {init finish : TM.Config M.A M.Q (Fin k)} {t : ℕ}
    (htr : Trace (TM.advance M.rule) init t finish) (hhalt : TM.advance M.rule finish = none)
    (Allowed : Finset (Fin k × ℤ))
    (hvis : ∀ u ≤ t, ∀ c, Trace (TM.advance M.rule) init u c → ∀ i, (i, (c.tape i).pos) ∈ Allowed)
    (L₀ R₀ : Fin k → List M.A) (v₀ : Simσ M)
    (hv_pc : v₀.pc = init.pc) (hv_opt : v₀.optSym = none) (hv_halt : v₀.halted = false)
    (hrep₀ : ∀ i, TapeRep M.blank (init.tape i) (L₀ i) (R₀ i))
    (hcells₀ : ∀ i, TapeCellsIn Allowed i (init.tape i).pos (L₀ i) (R₀ i)) :
    ∃ (vF : Simσ M) (LF RF : Fin k → List M.A), (∀ i, TapeRep M.blank (finish.tape i) (LF i) (RF i)) ∧
      RunsWithin (.kIn : SimK k) .kOut (simBody M) (stage2Prog M)
        ⟨v₀, mkStk M [] [] [] [] [] L₀ R₀⟩ (2 * t + 3) 0 Allowed.card ⟨vF, mkStk M [] [] [] [] [] LF RF⟩ := by
  induction htr generalizing v₀ L₀ R₀ with
  | nil c =>
    rcases simStepAction_none M hhalt v₀ hv_pc L₀ R₀ hrep₀ with ⟨v1, hrun1, hhalt1⟩
    have hws : ∀ v, storeWorkSpace (.kIn : SimK k) .kOut ⟨v, mkStk M [] [] [] [] [] L₀ R₀⟩ ≤ Allowed.card :=
      fun _ => by rw [mkStk_ws]; simp [sum_tape_lengths_le_card Allowed (fun i => (c.tape i).pos) L₀ R₀ hcells₀]
    exact ⟨v1, L₀, R₀, hrep₀, (RunsWithin.loop_true (by simp [hv_halt])
      (hrun1 ▸ RunsWithin.act_le _ _ (hws v₀) (by rw [hrun1]; exact hws v1))
      ((RunsWithin.loop_false (by simp [hhalt1])).mono le_rfl le_rfl (hws v1))).mono (by omega) (by simp) (by simp)⟩
  | @cons c c₁ finish n hstep hrest ih =>
    rcases simStepAction_some M hstep v₀ hv_pc hv_opt hv_halt L₀ R₀ hrep₀ with
      ⟨L₁, R₁, v₁, hrun1, hpc1, hopt1, hhalt1, hrep1, hcells1_fn⟩
    have hcells1 := hcells1_fn Allowed hcells₀ (hvis 0 (Nat.zero_le _) c (.nil c)) (hvis 1 (by omega) c₁ (.single hstep))
    have hws0 : storeWorkSpace (.kIn : SimK k) .kOut ⟨v₀, mkStk M [] [] [] [] [] L₀ R₀⟩ ≤ Allowed.card := by
      rw [mkStk_ws]; simp [sum_tape_lengths_le_card Allowed (fun i => (c.tape i).pos) L₀ R₀ hcells₀]
    have hws1 : storeWorkSpace (.kIn : SimK k) .kOut ⟨v₁, mkStk M [] [] [] [] [] L₁ R₁⟩ ≤ Allowed.card := by
      rw [mkStk_ws]; simp [sum_tape_lengths_le_card Allowed (fun i => (c₁.tape i).pos) L₁ R₁ hcells1]
    rcases ih hhalt (fun u hu d hd i => hvis (1 + u) (by omega) d (.cons hstep hd) i)
      L₁ R₁ v₁ hpc1 hopt1 hhalt1 hrep1 hcells1 with ⟨vF, LF, RF, hrepF, rRest⟩
    exact ⟨vF, LF, RF, hrepF, (RunsWithin.loop_true (by simp [hv_halt])
      (hrun1 ▸ RunsWithin.act_le _ _ hws0 (by rw [hrun1]; exact hws1)) rRest).mono (by omega) (by simp) (by simp)⟩

/-! ### Stage 3 Proof -/

private def scanStep (M : FinMultiTape k) (st : Bool × List Bool) (a : M.A) : Bool × List Bool :=
  if a = M.bit true then (true, true :: st.2) else if a = M.bit false ∧ st.1 = true then (true, false :: st.2) else st

private lemma foldl_scanStep_replicate_blank (m : ℕ) (st : Bool × List Bool) :
    (List.replicate m M.blank).foldl (scanStep M) st = st := by
  induction m generalizing st with | zero => rfl | succ m ih => simp [List.replicate_succ, scanStep, (M.bit_ne_blank true).symm, (M.bit_ne_blank false).symm, ih]

private lemma foldl_scanStep_bits_true (zs acc : List Bool) :
    (zs.map M.bit).foldl (scanStep M) (true, acc) = (true, zs.reverse ++ acc) := by
  induction zs generalizing acc with
  | nil => simp
  | cons b bs ih => cases b with
    | true => simp [scanStep, ih, List.reverse_cons]
    | false => simp [scanStep, show M.bit false ≠ M.bit true from fun h => Bool.false_ne_true (M.bit_inj h), ih, List.reverse_cons]

private lemma foldl_scanStep_bits_false (zs : List Bool) :
    ((zs.map M.bit).foldl (scanStep M) (false, [])).2 = (stripMSB zs).reverse := by
  induction zs with
  | nil => rfl
  | cons b bs ih => cases b with
    | false => simp [scanStep, show M.bit false ≠ M.bit true from fun h => Bool.false_ne_true (M.bit_inj h), stripMSB, ih]
    | true => simp [scanStep, stripMSB, foldl_scanStep_bits_true]

private lemma scanOutProg_spec (v : Simσ M) (L R : Fin k → List M.A) :
    let w := R M.out; let final := w.foldl (scanStep M) (false, [])
    RunsWithin (.kIn : SimK k) .kOut (simBody M) (scanOutProg M) ⟨v, mkStk M [] [] [] [] [] L R⟩
      (2 * w.length + 2) 0 (storeWorkSpace (.kIn : SimK k) .kOut ⟨v, mkStk M [] [] [] [] [] L R⟩)
      ⟨{ v with flag := final.1, optSym := none }, mkStk M [] [] final.2 [] [] L (Function.update R M.out [])⟩ := by
  intro w final
  let s0 : Store (SimΓ M) (Simσ M) := ⟨v, mkStk M [] [] [] [] [] L R⟩
  let S := storeWorkSpace (.kIn : SimK k) .kOut s0
  let act0 : Action (SimΓ M) (Simσ M) := .load (fun u => { u with flag := false }) (.pop (.kTapeR M.out) (fun u o => { u with optSym := o }) .done)
  let s1 := act0.run s0
  have hs1 : s1 = ⟨{ v with flag := false, optSym := w.head? }, mkStk M [] [] [] [] [] L (Function.update R M.out w.tail)⟩ := by simp [s1, act0, s0, Action.run, w, mkStk, update_mkStk_kTapeR]
  have r0 : RunsWithin (.kIn : SimK k) .kOut (simBody M) (.act act0) s0 1 0 S s1 :=
    RunsWithin.act_le act0 s0 le_rfl (by change storeWorkSpace (.kIn : SimK k) .kOut s1 ≤ S; rw [hs1]
                                         simpa [s0, w, mkStk, update_mkStk_kTapeR, S] using storeWorkSpace_pop_le (k₀ := (.kIn : SimK k)) (k₁ := .kOut) s0 { v with flag := false, optSym := w.head? } (.kTapeR M.out))
  let I : Store (SimΓ M) (Simσ M) → Prop := fun s =>
    ∃ (pref rem : List M.A) (opt : Option M.A), let st := pref.foldl (scanStep M) (false, [])
      s = ⟨{ v with flag := st.1, optSym := opt }, mkStk M [] [] st.2 [] [] L (Function.update R M.out rem)⟩ ∧ pref ++ opt.toList ++ rem = w ∧ (opt = none → rem = [])
  let Φ : Store (SimΓ M) (Simσ M) → ℕ := fun s => (s.stk (.kTapeR M.out)).length + if s.var.optSym.isSome then 1 else 0
  have hst_len : ∀ ps : List M.A, (ps.foldl (scanStep M) (false, [])).2.length ≤ ps.length := fun ps => by
    suffices ∀ st : Bool × List Bool, (ps.foldl (scanStep M) st).2.length ≤ st.2.length + ps.length by simpa using this (false, [])
    induction ps with | nil => intro st; simp | cons a as ih => intro st; have := ih (scanStep M st a); have : (scanStep M st a).2.length ≤ st.2.length + 1 := by unfold scanStep; split_ifs <;> simp
                                                                simp only [List.foldl_cons, List.length_cons]; omega
  have hI_ws : ∀ s, I s → storeWorkSpace (.kIn : SimK k) .kOut s ≤ S := by
    rintro s ⟨pref, rem, opt, rfl, heq, _⟩
    have hlen : (pref.foldl (scanStep M) (false, [])).2.length + rem.length ≤ w.length := by have := hst_len pref; have h2 := congrArg List.length heq; simp only [List.length_append] at h2; omega
    rw [mkStk_ws]; dsimp [S, s0]; rw [mkStk_ws]
    have hsum : (∑ i : Fin k, ((L i).length + (Function.update R M.out rem i).length)) + w.length = (∑ i : Fin k, ((L i).length + (R i).length)) + rem.length := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.out), ← Finset.add_sum_erase _ _ (Finset.mem_univ M.out)]
      rw [Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)], Function.update_self]; dsimp [w]; omega
    simp only [List.length_nil, add_zero, zero_add]; omega
  have hloop := RunsWithin.loop_uniform (k₀ := (.kIn : SimK k)) (k₁ := .kOut) (body := simBody M) (f := fun u => u.optSym.isSome) (p := .act (scanStepAct M)) I Φ 1 0 S
    (fun s hs hf => by
      rcases hs with ⟨pref, rem, opt, rfl, heq, _⟩; cases opt with
      | none => simp at hf
      | some a =>
        let st := pref.foldl (scanStep M) (false, []); let st' := scanStep M st a
        let sCur : Store (SimΓ M) (Simσ M) := ⟨{ v with flag := st.1, optSym := some a }, mkStk M [] [] st.2 [] [] L (Function.update R M.out rem)⟩
        let s' := (scanStepAct M).run sCur
        have hstep : s' = ⟨{ v with flag := st'.1, optSym := rem.head? }, mkStk M [] [] st'.2 [] [] L (Function.update R M.out rem.tail)⟩ := by
          by_cases h1 : a = M.bit true
          · simp only [s', sCur, scanStepAct, Action.run, st', scanStep, h1, decide_true, ↓reduceIte, mkStk, update_mkStk_kA, update_mkStk_kTapeR, Function.update_self, Function.update_idem]
          · have h1' : decide (some a = some (M.bit true)) = false := by simp [h1]
            by_cases h2 : a = M.bit false ∧ st.1 = true
            · have hbf : M.bit false ≠ M.bit true := fun h => Bool.false_ne_true (M.bit_inj h)
              have hbf' : decide (some (M.bit false) = some (M.bit true)) = false := by simp [hbf]
              simp only [s', sCur, scanStepAct, Action.run, st', scanStep, h2.1, h2.2, hbf, hbf', decide_true, Bool.and_true, Bool.false_eq_true, and_self, ↓reduceIte, mkStk, update_mkStk_kA, update_mkStk_kTapeR, Function.update_self, Function.update_idem]
            · have hc : (decide (some a = some (M.bit false)) && st.1) = false := by cases hst1 : st.1 <;> simp_all
              have hst' : st' = st := by simp [st', scanStep, h1, h2]
              simp only [s', sCur, scanStepAct, Action.run, h1', hc, hst', Bool.false_eq_true, ↓reduceIte, mkStk, update_mkStk_kTapeR, Function.update_self, Function.update_idem]
        have hI' : I s' := ⟨pref ++ [a], rem.tail, rem.head?, by simpa [List.foldl_append, st', st] using hstep, by cases rem <;> simpa [List.append_assoc] using heq, fun h => by cases rem <;> simp at h ⊢⟩
        have hΦlt : Φ s' < Φ sCur := by rw [hstep]; dsimp [Φ, sCur]; cases rem <;> simp [mkStk, Function.update_self]
        exact ⟨s', hI', hΦlt, RunsWithin.act_le (scanStepAct M) sCur (hI_ws sCur ⟨pref, rem, some a, rfl, heq, by simp⟩) (hI_ws s' hI')⟩)
    (fun s hs _ => hI_ws s hs)
  rcases hloop s1 ⟨[], w.tail, w.head?, hs1, by cases w <;> simp, fun h => by cases h' : w <;> simp [h'] at h ⊢⟩ with ⟨u, ⟨pref, rem, opt, rfl, heq_u, hnone_u⟩, huf, rLoop⟩
  have hopt : opt = none := by cases opt <;> simp at huf ⊢
  subst hopt; have hrem : rem = [] := hnone_u rfl; subst hrem
  have hpref : pref = w := by simpa using heq_u
  subst hpref
  have hΦs1 : Φ s1 = w.length := by dsimp [Φ]; rw [hs1]; cases w <;> simp [mkStk, Function.update_self]
  rw [hΦs1] at rLoop; exact (r0.seq rLoop).mono (by omega) (by simp) (by simp [S, s0])

private lemma clearAllTapesProg_spec (m : ℕ) (hm : m ≤ k) (v : Simσ M) (outL : List Bool) (L R : Fin k → List M.A) :
    RunsWithin (.kIn : SimK k) .kOut (simBody M) (clearAllTapesProg M m hm) ⟨v, mkStk M [] outL [] [] [] L R⟩
      (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), ((L i).length + (R i).length)) + 4 * m + 1) 0
      (storeWorkSpace (.kIn : SimK k) .kOut ⟨v, mkStk M [] outL [] [] [] L R⟩)
      ⟨{ v with optSym := if m = 0 then v.optSym else none }, mkStk M [] outL [] [] [] (fun i => if i.val < m then [] else L i) (fun i => if i.val < m then [] else R i)⟩ := by
  induction m generalizing v L R with
  | zero =>
    rw [show (Finset.univ.filter (fun i : Fin k => i.val < 0)) = ∅ by ext i; simp]
    simp only [clearAllTapesProg, Finset.sum_empty, Nat.not_lt_zero, ↓reduceIte, mul_zero, zero_add]
    rw [show ({ v with optSym := v.optSym } : Simσ M) = v by cases v; rfl]
    exact RunsWithin.act_le (k₀ := (.kIn : SimK k)) (k₁ := .kOut) (body := simBody M) .done _ le_rfl le_rfl
  | succ j ih =>
    let idx : Fin k := ⟨j, by omega⟩
    let s0 : Store (SimΓ M) (Simσ M) := ⟨v, mkStk M [] outL [] [] [] L R⟩
    let s1 : Store (SimΓ M) (Simσ M) := ⟨{ v with optSym := none }, mkStk M [] outL [] [] [] (Function.update L idx []) R⟩
    let s2 : Store (SimΓ M) (Simσ M) := ⟨{ v with optSym := none }, mkStk M [] outL [] [] [] (Function.update L idx []) (Function.update R idx [])⟩
    have rL : RunsWithin (.kIn : SimK k) .kOut (simBody M) (clearStackProg (.kTapeL idx) (slSym M)) s0 (2 * (L idx).length + 2) 0 (storeWorkSpace (.kIn : SimK k) .kOut s0) s1 := by
      simpa [s0, s1, slSym, mkStk, update_mkStk_kTapeL] using clearStackProg_spec (k₀ := (.kIn : SimK k)) (k₁ := .kOut) (body := simBody M) (.kTapeL idx) (slSym M) s0
    have rR : RunsWithin (.kIn : SimK k) .kOut (simBody M) (clearStackProg (.kTapeR idx) (slSym M)) s1 (2 * (R idx).length + 2) 0 (storeWorkSpace (.kIn : SimK k) .kOut s0) s2 := by
      simpa [s1, s2, slSym, mkStk, update_mkStk_kTapeR] using (clearStackProg_spec (k₀ := (.kIn : SimK k)) (k₁ := .kOut) (body := simBody M) (.kTapeR idx) (slSym M) s1).mono le_rfl le_rfl rL.end_le_space
    have rRest := (ih (by omega) { v with optSym := none } (Function.update L idx []) (Function.update R idx [])).mono le_rfl le_rfl rR.end_le_space
    have hset : Finset.univ.filter (fun i : Fin k => i.val < j + 1) = insert idx (Finset.univ.filter (fun i : Fin k => i.val < j)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => if he : i.val = j then .inl (Fin.ext he) else .inr (by omega), fun h => by rcases h with rfl | h <;> [exact Nat.lt_succ_self j; omega]⟩
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), ((Function.update L idx [] i).length + (Function.update R idx [] i).length) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), ((L i).length + (R i).length) :=
      Finset.sum_congr rfl fun i hi => by have hne : i ≠ idx := fun h => by subst h; have := (Finset.mem_filter.mp hi).2; simp [idx] at this
                                          rw [Function.update_of_ne hne, Function.update_of_ne hne]
    have hend : (⟨{ { v with optSym := none } with optSym := if j = 0 then none else none },
        mkStk M [] outL [] [] [] (fun i => if i.val < j then [] else Function.update L idx [] i) (fun i => if i.val < j then [] else Function.update R idx [] i)⟩ : Store (SimΓ M) (Simσ M)) =
        ⟨{ v with optSym := none }, mkStk M [] outL [] [] [] (fun i => if i.val < j + 1 then [] else L i) (fun i => if i.val < j + 1 then [] else R i)⟩ :=
      (Store.mk.injEq ..).mpr ⟨by cases j <;> rfl, by
        congr 1
        · exact ite_lt_succ_update (fun _ => []) L j (by omega) [] rfl
        · exact ite_lt_succ_update (fun _ => []) R j (by omega) [] rfl⟩
    rw [hsum_eq, hend] at rRest
    have hsum_succ : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j + 1), ((L i).length + (R i).length) =
        (L idx).length + (R idx).length + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), ((L i).length + (R i).length) := by rw [hset, Finset.sum_insert (by simp [idx])]
    exact (rL.seq (rR.seq rRest)).mono (by rw [hsum_succ]; omega) (by simp) (by simp [s0])

private lemma stage3Prog_spec {finish : TM.Config M.A M.Q (Fin k)} {z : List Bool} {W : ℕ}
    (hwhole : TM.whole M.blank (z.map M.bit) (finish.tape M.out)) (hz_pos : 0 < z.length)
    (v : Simσ M) (L R : Fin k → List M.A) (hrep : TapeRep M.blank (finish.tape M.out) (L M.out) (R M.out))
    (hws : storeWorkSpace (.kIn : SimK k) .kOut ⟨v, mkStk M [] [] [] [] [] L R⟩ ≤ W) :
    RunsWithin (.kIn : SimK k) .kOut (simBody M) (stage3Prog M) ⟨v, mkStk M [] [] [] [] [] L R⟩ (6 * W + 4 * z.length + 4 * k + 10) 0 W
      (haltStore .kOut (Simσ.init M) (encodingNatBool.encode (bitValue z))) := by
  let _ : Inhabited M.A := ⟨M.blank⟩
  let s0 : Store (SimΓ M) (Simσ M) := ⟨v, mkStk M [] [] [] [] [] L R⟩
  have hsum_le : ∑ i : Fin k, ((L i).length + (R i).length) ≤ W := by rw [mkStk_ws] at hws; simpa using hws
  have hout_le : (L M.out).length + (R M.out).length ≤ W := le_trans (Finset.single_le_sum (f := fun i : Fin k => (L i).length + (R i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ M.out)) hsum_le
  let L1 : Fin k → List M.A := Function.update L M.out []
  let R1 : Fin k → List M.A := Function.update R M.out ((L M.out).reverse ++ R M.out)
  let s1 : Store (SimΓ M) (Simσ M) := ⟨{ v with optSym := none }, mkStk M [] [] [] [] [] L1 R1⟩
  have r1 := transfer_work_spec M (.kTapeL M.out) (.kTapeR M.out) (by simp) ⟨by simp, by simp⟩ _root_.id (slSym M) s0 s1
    (T := 2 * (L M.out).length + 2) (S := W) (by simp [s0, mkStk]) hws (by simp [s0, s1, slSym, L1, R1, mkStk, update_mkStk_kTapeL, update_mkStk_kTapeR])
  rcases tape_rewind_eq_padded_word hrep hwhole (fun a ha => by rcases List.mem_map.mp ha with ⟨b, _, rfl⟩; exact M.bit_ne_blank b) (by simpa using hz_pos) with ⟨padL, padR, hword⟩
  set enc := encodingNatBool.encode (bitValue z) with henc_def
  have hscan_eq : ((R1 M.out).foldl (scanStep M) (false, [])).2 = enc := by
    rw [show R1 M.out = List.replicate padL M.blank ++ z.map M.bit ++ List.replicate padR M.blank by simp [R1, hword],
      List.foldl_append, List.foldl_append, foldl_scanStep_replicate_blank, foldl_scanStep_replicate_blank, foldl_scanStep_bits_false, stripMSB_reverse_eq_encodeNat]
  have henc_len : enc.length ≤ z.length := by rw [henc_def, ← stripMSB_reverse_eq_encodeNat z, List.length_reverse]; exact stripMSB_length_le z
  let v2 : Simσ M := { { v with optSym := none } with flag := ((R1 M.out).foldl (scanStep M) (false, [])).1, optSym := none }
  let R2 : Fin k → List M.A := Function.update R1 M.out []
  let s2 : Store (SimΓ M) (Simσ M) := ⟨v2, mkStk M [] [] enc [] [] L1 R2⟩
  have r2 : RunsWithin (.kIn : SimK k) .kOut (simBody M) (scanOutProg M) s1 (2 * (R1 M.out).length + 2) 0 W s2 := by
    simpa [s1, s2, v2, R2, enc, hscan_eq] using (scanOutProg_spec M { v with optSym := none } L1 R1).mono le_rfl le_rfl r1.end_le_space
  let v3 : Simσ M := { v2 with optBit := none }
  let s3 : Store (SimΓ M) (Simσ M) := ⟨v3, mkStk M [] [] [] [] enc.reverse L1 R2⟩
  have r3 := transfer_work_spec M .kA .kPad (by simp) ⟨by simp, by simp⟩ _root_.id (slBit M) s2 s3
    (T := 2 * enc.length + 2) (S := W) (by simp [s2, mkStk]) r2.end_le_space (by simp [s2, s3, v3, slBit, mkStk, update_mkStk_kA, update_mkStk_kPad])
  let s4 : Store (SimΓ M) (Simσ M) := ⟨v3, mkStk M [] enc [] [] [] L1 R2⟩
  have r4 := transfer_work_spec M .kPad .kOut (by simp) ⟨by simp, by simp⟩ _root_.id (slBit M) s3 s4
    (T := 2 * enc.length + 2) (S := W) (by simp [s3, mkStk]) r3.end_le_space (by simp [s3, s4, v3, slBit, mkStk, update_mkStk_kPad, update_mkStk_kOut])
  let s5 : Store (SimΓ M) (Simσ M) := ⟨{ v3 with optSym := if k = 0 then v3.optSym else none }, mkStk M [] enc [] [] [] (fun _ => []) (fun _ => [])⟩
  have hsum4 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < k), ((L1 i).length + (R2 i).length) ≤ W := by
    rw [show Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ by ext i; simp]; have h := r4.end_le_space; rw [mkStk_ws] at h; simpa using h
  have r5 : RunsWithin (.kIn : SimK k) .kOut (simBody M) (clearAllTapesProg M k le_rfl) s4 (2 * W + 4 * k + 1) 0 W s5 := by
    have hr := clearAllTapesProg_spec M k le_rfl v3 enc L1 R2
    rw [show (⟨{ v3 with optSym := if k = 0 then v3.optSym else none }, mkStk M [] enc [] [] [] (fun i => if i.val < k then [] else L1 i) (fun i => if i.val < k then [] else R2 i)⟩ : Store (SimΓ M) (Simσ M)) = s5 by congr 2 <;> funext i <;> simp] at hr
    exact hr.mono (by omega) le_rfl r4.end_le_space
  have hhalt_eq : (⟨Simσ.init M, mkStk M [] enc [] [] [] (fun _ => []) (fun _ => [])⟩ : Store (SimΓ M) (Simσ M)) = haltStore .kOut (Simσ.init M) enc :=
    (Store.mk.injEq ..).mpr ⟨rfl, funext fun j => by cases j <;> simp [mkStk]⟩
  have r6 : RunsWithin (.kIn : SimK k) .kOut (simBody M) (.act (.load (fun _ => Simσ.init M) .done)) s5 1 0 W (haltStore .kOut (Simσ.init M) enc) := by
    have hrun : (Action.load (fun _ => Simσ.init M) .done).run s5 = haltStore .kOut (Simσ.init M) enc := by rw [← hhalt_eq]; rfl
    exact hrun ▸ RunsWithin.act_le _ s5 r5.end_le_space (by rw [hrun, ← hhalt_eq, mkStk_ws]; simp)
  have hr1_len : (R1 M.out).length = (L M.out).length + (R M.out).length := by simp [R1]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))).mono (by rw [hr1_len]; omega) (by simp) (by simp)

/-! ### Full End-to-End Compilation of a `FinMultiTape k` Machine -/

noncomputable def compileFinMultiTape (M : FinMultiTape k) (T : ℕ → ℕ) (S : ℕ)
    (hrun : ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig M.start M.inp M.bit M.sep M.blank x y
      ∃ (t : ℕ) (finish : TM.Config M.A M.Q (Fin k)) (z : List Bool),
        Trace (TM.advance M.rule) init t finish ∧ TM.advance M.rule finish = none ∧ TM.whole M.blank (z.map M.bit) (finish.tape M.out) ∧
        z.length = 2 * n ∧ bitValue z = bitValue x * bitValue y ∧ t ≤ T n ∧ VisitsAtMost M.rule init t (S * n)) :
    Σ M' : TM2ComputableInTimeSpace Model.pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2),
      PLift (Model.TM2IODiscipline M'.tm ∧ (∀ L, M'.time L ≤ 2 * T (max 1 L) + (6 * S + 4 * k + 76) * (L + 1)) ∧ (∀ L, M'.space L ≤ (S + 4) * (L + 1))) := by
  let timeFn : ℕ → ℕ := fun L => 2 * T (max 1 L) + (6 * S + 4 * k + 38) * (max 1 L) + 36
  let spaceFn : ℕ → ℕ := fun L => (S + 2) * (max 1 L) + 1
  let M' : TM2ComputableInTimeSpace Model.pairEnc encodingNatBool.encode (fun p => p.1 * p.2) :=
    toTM2ComputableInTimeSpace (K := SimK k) (Γ := SimΓ M) (σ := Simσ M) (P := Unit)
      Model.pairEnc encodingNatBool.encode (fun p => p.1 * p.2) .kIn .kOut (Simσ.init M) (Equiv.refl _) (Equiv.refl _) (simBody M) () timeFn 0 spaceFn (fun ⟨a, b⟩ => by
        simp only [Equiv.coe_refl, List.map_id]
        change RunsWithin (.kIn : SimK k) .kOut (simBody M) (fullMulProg M) (initStore .kIn (Simσ.init M) (Model.pairEnc (a, b)))
          (timeFn (Model.pairEnc (a, b)).length) 0 (spaceFn (Model.pairEnc (a, b)).length) (haltStore .kOut (Simσ.init M) (encodingNatBool.encode (a * b)))
        set n := max 1 (Model.pairEnc (a, b)).length; set x := (padInput a b).1; set y := (padInput a b).2
        have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
        have hx_len : x.length = n := (padInput_props a b).1; have hy_len : y.length = n := (padInput_props a b).2.1
        have hx_val : bitValue x = a := (padInput_props a b).2.2.1; have hy_val : bitValue y = b := (padInput_props a b).2.2.2
        rcases hrun n hn_pos x y hx_len hy_len with ⟨t, finish, z, htr, hhalt, hwhole, hz_len, hz_val, ht_le, visited, hvis_card, hvis⟩
        let fInit : ℕ → Fin k × ℤ := fun j => (M.inp, (j : ℤ))
        let initCells : Finset (Fin k × ℤ) := (Finset.range (2 * n + 1)).map ⟨fInit, fun _ _ h => Int.ofNat.inj (by simpa [fInit] using congrArg Prod.snd h)⟩
        let Allowed : Finset (Fin k × ℤ) := visited ∪ initCells
        have hAllowed_card : Allowed.card ≤ (S + 2) * n + 1 :=
          calc Allowed.card ≤ visited.card + initCells.card := Finset.card_union_le _ _
            _ ≤ S * n + (2 * n + 1) := by have : initCells.card = 2 * n + 1 := by simp [initCells]
                                          omega
            _ = (S + 2) * n + 1 := by ring
        have r1 := stage1Prog_spec M a b
        let L₀ : Fin k → List M.A := fun _ => []; let R₀ : Fin k → List M.A := Function.update (fun _ => []) M.inp (x.map M.bit ++ [M.sep] ++ y.map M.bit)
        let init := initialConfig M.start M.inp M.bit M.sep M.blank x y
        have hrep₀ : ∀ i, TapeRep M.blank (init.tape i) (L₀ i) (R₀ i) := fun i => by
          by_cases hi : i = M.inp
          · subst hi; simpa [init, initialConfig, L₀, R₀] using TapeRep.loaded M.blank (x.map M.bit ++ [M.sep] ++ y.map M.bit)
          · simpa [init, initialConfig, hi, L₀, R₀, Function.update_of_ne hi] using TapeRep.loaded M.blank ([] : List M.A)
        have hcells₀ : ∀ i, TapeCellsIn Allowed i (init.tape i).pos (L₀ i) (R₀ i) := fun i => by
          rw [show (init.tape i).pos = 0 by simp [init, initialConfig, TM.Tape.loaded]]
          refine ⟨fun j hj => by simp [L₀] at hj, fun j hj => ?_⟩
          by_cases hi : i = M.inp
          · subst hi; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr (by simp [R₀, hx_len, hy_len] at hj; omega), by simp [fInit]; rfl⟩)
          · simp [R₀, Function.update_of_ne hi] at hj
        rcases stage2Prog_spec M htr hhalt Allowed (fun u hu c hc i => Finset.mem_union_left _ (hvis u hu c hc i)) L₀ R₀ (Simσ.init M) rfl rfl rfl hrep₀ hcells₀ with ⟨vF, LF, RF, hrepF, r2⟩
        have r3 := stage3Prog_spec M hwhole (by omega) vF LF RF (hrepF M.out) (le_trans r2.end_le_space hAllowed_card)
        rw [show bitValue z = a * b by rw [hz_val, hx_val, hy_val]] at r3
        have r2' : RunsWithin (.kIn : SimK k) .kOut (simBody M) (stage2Prog M) ⟨Simσ.init M, mkStk M [] [] [] [] [] L₀ R₀⟩ (2 * T n + 3) 0 ((S + 2) * n + 1)
            ⟨vF, mkStk M [] [] [] [] [] LF RF⟩ := r2.mono (by omega) le_rfl hAllowed_card
        exact (r1.seq (r2'.seq r3)).mono
          (by change _ ≤ 2 * T n + (6 * S + 4 * k + 38) * n + 36; rw [hz_len]
              have : 6 * ((S + 2) * n + 1) = 6 * S * n + 12 * n + 6 := by ring
              have : (6 * S + 4 * k + 38) * n = 6 * S * n + 4 * k * n + 38 * n := by ring
              have : 4 * k ≤ 4 * k * n := Nat.le_mul_of_pos_right _ hn_pos; omega)
          (by simp) (by change max (2 * n + 1) (max ((S + 2) * n + 1) ((S + 2) * n + 1)) ≤ (S + 2) * n + 1
                        have : 2 * n ≤ (S + 2) * n := Nat.mul_le_mul_right n (by omega); omega))
  have hIO := fullMulProg_io M
  refine ⟨M', ⟨⟨toFinTM2_ioDiscipline (.kIn : SimK k) .kOut (Simσ.init M) (simBody M) () (by simp) (fun _ => hIO.1) (fun _ => hIO.2), fun L => ?_, fun L => ?_⟩⟩⟩
  · change 2 * T (max 1 L) + (6 * S + 4 * k + 38) * max 1 L + 36 + 2 ≤ _
    have := Nat.mul_le_mul_left (6 * S + 4 * k + 38) (show max 1 L ≤ L + 1 by omega)
    have : (6 * S + 4 * k + 38) * (L + 1) + 38 * (L + 1) = (6 * S + 4 * k + 76) * (L + 1) := by ring
    omega
  · change (S + 2) * max 1 L + 1 + 0 + 1 ≤ _
    have := Nat.mul_le_mul_left (S + 2) (show max 1 L ≤ L + 1 by omega)
    have : (S + 2) * (L + 1) + 2 * (L + 1) = (S + 4) * (L + 1) := by ring
    omega

end StageProofs

/-! ## Section 5: Reindexing `I ≃ Fin k` and Main Bridge Export -/

private lemma reindex_trace {A Q I J : Type} (e : I ≃ J) (m : TM.Rule A Q I) {c₁ c₂ : TM.Config A Q I} {t : ℕ} (h : Trace (TM.advance m) c₁ t c₂) :
    Trace (TM.advance (fun q r => (m q (r ∘ e)).map fun (q', ops) => (q', ops ∘ e.symm))) ⟨c₁.pc, c₁.tape ∘ e.symm⟩ t ⟨c₂.pc, c₂.tape ∘ e.symm⟩ := by
  induction h with
  | nil c => exact .nil _
  | @cons x y z n hstep _ ih =>
    refine .cons ?_ ih; unfold TM.advance at hstep ⊢
    have hread : ((fun j => (x.tape (e.symm j)).view 0) ∘ e) = fun i => (x.tape i).view 0 := funext fun i => by simp
    dsimp only [Function.comp_apply] at hread ⊢; rw [hread]
    cases hm : m x.pc (fun i => (x.tape i).view 0) with
    | none => simp [hm] at hstep
    | some qo => rcases qo with ⟨q', ops⟩; simp only [hm, Option.map_some, Option.some.injEq] at hstep ⊢; rw [← hstep]; rfl

private lemma reindex_trace_rev {A Q I J : Type} (e : I ≃ J) (m : TM.Rule A Q I) {c₁ : TM.Config A Q I} {d₂ : TM.Config A Q J} {t : ℕ}
    (h : Trace (TM.advance (fun q r => (m q (r ∘ e)).map fun (q', ops) => (q', ops ∘ e.symm))) ⟨c₁.pc, c₁.tape ∘ e.symm⟩ t d₂) :
    Trace (TM.advance m) c₁ t ⟨d₂.pc, d₂.tape ∘ e⟩ := by
  let m' : TM.Rule A Q J := fun q r => (m q (r ∘ e)).map fun (q', ops) => (q', ops ∘ e.symm)
  have h1 := reindex_trace e.symm m' h
  have hm_eq : (fun q r => (m' q (r ∘ e.symm)).map fun (q', ops) => (q', ops ∘ e)) = m := by
    funext q r; dsimp [m']; rw [show (r ∘ e.symm) ∘ e = r from funext fun i => by simp]
    cases m q r with | none => rfl | some qo => rcases qo with ⟨q', ops⟩; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]; funext i; simp
  have hc1_eq : (⟨c₁.pc, (c₁.tape ∘ e.symm) ∘ e⟩ : TM.Config A Q I) = c₁ := by cases c₁; simp only [TM.Config.mk.injEq, true_and]; funext i; simp
  simp only [Equiv.symm_symm] at h1; rw [hm_eq, hc1_eq] at h1; exact h1

/-- **Main Simulation Theorem (`simMulFinTM2_of_uniformMultiplication`)**:
Given any inhabitant of `NearSquareRoot.UniformMultiplicationSpec`, constructs a concrete
`Turing.FinTM2` integer multiplier (`TM2ComputableInTimeSpace Model.pairEnc encodingNatBool.encode`)
satisfying `Model.TM2IODiscipline`, worst-case time `≤ C₁ * T (max 1 L) + C₂ * (L + 1)`, and
worst-case linear working space `≤ C₃ * (L + 1)` (where `L = (Model.pairEnc (a, b)).length`),
together with `T`'s all-`ε` near-square-root logarithmic bound. -/
theorem simMulFinTM2_of_uniformMultiplication (h : UniformMultiplicationSpec) :
    ∃ (T : ℕ → ℕ) (C₁ C₂ C₃ : ℕ)
      (M' : TM2ComputableInTimeSpace Model.pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2)),
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) * (1 + Real.log n) ^ ((1 : ℝ) / 2 + ε)) ∧
      Model.TM2IODiscipline M'.tm ∧
      (∀ L : ℕ, M'.time L ≤ C₁ * T (max 1 L) + C₂ * (L + 1)) ∧
      (∀ L : ℕ, M'.space L ≤ C₃ * (L + 1)) := by
  classical
  rcases h with ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, T, S, hinj, hbit_ne, hsep_ne, hT, hrun⟩
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype Q := Fintype.ofFinite Q; let _ : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let m' : TM.Rule A Q (Fin (Fintype.card I)) := fun q r => (m q (r ∘ e)).map fun (q', ops) => (q', ops ∘ e.symm)
  let M : FinMultiTape (Fintype.card I) := {
    A := A, Q := Q, bit := bit, sep := sep, blank := blank, inp := e inp, out := e out, start := start, rule := m',
    bit_inj := hinj, bit_ne_sep := fun b => (hbit_ne b).1, bit_ne_blank := fun b => (hbit_ne b).2, sep_ne_blank := hsep_ne }
  have hrun' : ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig M.start M.inp M.bit M.sep M.blank x y
      ∃ (t : ℕ) (finish : TM.Config M.A M.Q (Fin (Fintype.card I))) (z : List Bool),
        Trace (TM.advance M.rule) init t finish ∧ TM.advance M.rule finish = none ∧ TM.whole M.blank (z.map M.bit) (finish.tape M.out) ∧
        z.length = 2 * n ∧ bitValue z = bitValue x * bitValue y ∧ t ≤ T n ∧ VisitsAtMost M.rule init t (S * n) := by
    intro n hn x y hx hy
    rcases hrun n hn x y hx hy with ⟨t, finish, z, htr, hhalt, hwhole, hz_len, hz_val, ht_le, visited, hvis_card, hvis⟩
    let initOrig := initialConfig start inp bit sep blank x y
    have hinit_eq : initialConfig M.start M.inp M.bit M.sep M.blank x y = ⟨initOrig.pc, initOrig.tape ∘ e.symm⟩ := by
      simp only [initialConfig, initOrig, M, TM.Config.mk.injEq, true_and]
      funext j; by_cases hj : j = e inp
      · subst hj; simp
      · simp [hj, show e.symm j ≠ inp from fun h => hj (by rw [← h, e.apply_symm_apply])]
    refine ⟨t, ⟨finish.pc, finish.tape ∘ e.symm⟩, z, by rw [hinit_eq]; exact reindex_trace e m htr, ?_, by simpa [M] using hwhole, hz_len, hz_val, ht_le, ?_⟩
    · unfold TM.advance at hhalt ⊢
      have hread : ((fun j => (finish.tape (e.symm j)).view 0) ∘ e) = fun i => (finish.tape i).view 0 := funext fun i => by simp
      dsimp only [M, m', Function.comp_apply] at hread ⊢; rw [hread]
      cases hm : m finish.pc (fun i => (finish.tape i).view 0) with | none => rfl | some _ => simp [hm] at hhalt
    · let fVis : I × ℤ → Fin (Fintype.card I) × ℤ := fun p => (e p.1, p.2)
      have hfVis : Function.Injective fVis := fun p q hpq =>
        Prod.ext (e.injective (by simpa [fVis] using congrArg Prod.fst hpq)) (by simpa [fVis] using congrArg Prod.snd hpq)
      refine ⟨visited.map ⟨fVis, hfVis⟩, by simpa using hvis_card, fun u hu d hd j => ?_⟩
      rw [hinit_eq] at hd
      exact Finset.mem_map.mpr ⟨(e.symm j, (d.tape j).pos), by simpa using hvis u hu ⟨d.pc, d.tape ∘ e⟩ (reindex_trace_rev e m hd) (e.symm j), by simp [fVis]⟩
  rcases compileFinMultiTape M T S hrun' with ⟨M', ⟨hIO, htime, hspace⟩⟩
  exact ⟨T, 2, 6 * S + 4 * Fintype.card I + 76, S + 4, M', hT, hIO, htime, hspace⟩

end PrimeDirichletTM2.IntegerMultiplication
