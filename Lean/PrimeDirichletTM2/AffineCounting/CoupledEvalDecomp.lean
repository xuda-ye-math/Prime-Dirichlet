import PrimeDirichletTM2.AffineCounting.CoupledEvalMath
import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxBridge
import PrimeDirichletTM2.QuadratureMath.F30AndMobius

/-!
# Dyadic-Box Indexing, Exact Decomposition & Integer Accumulators (`CoupledEvalDecomp`)

Second half of the mathematical core for Paper Lemma 11 (`lem:coupled-eval`):

1. **Recursive dyadic-box indexing**: `coupledBoxTotalCount`, `decodeBoxLists`,
   `coupledBoxOfFlatIdx`, `validBoxFinset`, and exact bijection `coupledBoxOfFlatIdx_bij`.
2. **Exact Lemma 11 complex decomposition**:
   `coupled_complex_eq_small_add_empty_add_subsets`.
3. **Exact integer accumulators**: `coupledTermInt`, `coupledBoxAccInt`,
   `coupledSubsetAccInt`, and `coupledTotalAccInt`.
-/

open scoped Classical BigOperators ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Recursive Dyadic-Box Indexing -/

/-- Total number of dyadic boxes for a subset `mask` at bit-width `M'`. -/
def coupledBoxTotalCount {r : ℕ} (mask : Fin r → Bool) (M' : ℕ) : ℕ :=
  (boxTotalCount M') ^ (maskCard mask)

/-- Recursive mixed-radix decoder from `bIdx < coupledBoxTotalCount mask M'` to
`(List.ofFn ℓd, List.ofFn ℓm, List.ofFn ℓy)` of length `k`. -/
def decodeBoxLists (mask : List Bool) (M' bIdx : ℕ) : ℕ → List ℕ × (List ℕ × List ℕ)
  | 0 => ([], ([], []))
  | k + 1 =>
    let B1 := boxTotalCount M'
    if mask.getD k false then
      let prev := decodeBoxLists mask M' (bIdx / B1) k
      let t := boxTriplesOfIdx M' (bIdx % B1)
      (prev.1 ++ [t.1], (prev.2.1 ++ [t.2.1], prev.2.2 ++ [t.2.2]))
    else
      let prev := decodeBoxLists mask M' bIdx k
      (prev.1 ++ [0], (prev.2.1 ++ [0], prev.2.2 ++ [0]))

lemma decodeBoxLists_lengths (mask : List Bool) (M' bIdx : ℕ) :
    ∀ k, (decodeBoxLists mask M' bIdx k).1.length = k ∧
         (decodeBoxLists mask M' bIdx k).2.1.length = k ∧
         (decodeBoxLists mask M' bIdx k).2.2.length = k
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => by
    simp only [decodeBoxLists]
    split_ifs
    · have ih := decodeBoxLists_lengths mask M' (bIdx / boxTotalCount M') k
      simp [ih.1, ih.2.1, ih.2.2]
    · have ih := decodeBoxLists_lengths mask M' bIdx k
      simp [ih.1, ih.2.1, ih.2.2]

private lemma decodeBoxLists_bounds {r : ℕ} (mask : Fin r → Bool) {M' : ℕ} (hM'3 : 3 ≤ M') (bIdx : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ r) (i : Fin r) (_hi : i.val < k),
      let res := decodeBoxLists (List.ofFn mask) M' bIdx k
      let ld := res.1.getD i.val 0
      let lm := res.2.1.getD i.val 0
      let ly := res.2.2.getD i.val 0
      (if mask i = true then
        1 ≤ ld ∧ ld < M' ∧ 1 ≤ lm ∧ lm < M' ∧ 2 ≤ ly ∧ ly < M'
      else ld = 0 ∧ lm = 0 ∧ ly = 0) := by
  intro k
  induction k generalizing bIdx with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro hk i hi
    simp only [decodeBoxLists]
    have hmk : (List.ofFn mask).getD k false = mask ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [hmk]
    set B1 := boxTotalCount M'
    have hs2 : 0 < M' - 2 := by omega
    have hs1 : 0 < (M' - 1) * (M' - 2) := Nat.mul_pos (by omega) hs2
    have hB1 : 0 < B1 := Nat.mul_pos (by omega) hs1
    by_cases hlast : i.val = k
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hlast
      subst hi_eq
      by_cases hm : mask ⟨k, hk⟩ = true
      · simp only [hm, ↓reduceIte]
        have hlen := decodeBoxLists_lengths (List.ofFn mask) M' (bIdx / B1) k
        have hget : ∀ (xs : List ℕ) (v : ℕ), xs.length = k → (xs ++ [v]).getD k 0 = v := fun xs v hl => by
          rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_append_right (by omega)]
          simp [hl]
        rw [hget _ _ hlen.1, hget _ _ hlen.2.1, hget _ _ hlen.2.2]
        unfold boxTriplesOfIdx; dsimp only
        have hmod : bIdx % B1 < B1 := Nat.mod_lt bIdx hB1
        have h1 : (bIdx % B1) / ((M' - 1) * (M' - 2)) < M' - 1 :=
          (Nat.div_lt_iff_lt_mul hs1).mpr (by simpa [B1, boxTotalCount] using hmod)
        have hrem : (bIdx % B1) % ((M' - 1) * (M' - 2)) < (M' - 1) * (M' - 2) := Nat.mod_lt _ hs1
        have h2 : ((bIdx % B1) % ((M' - 1) * (M' - 2))) / (M' - 2) < M' - 1 :=
          (Nat.div_lt_iff_lt_mul hs2).mpr hrem
        have h3 : ((bIdx % B1) % ((M' - 1) * (M' - 2))) % (M' - 2) < M' - 2 := Nat.mod_lt _ hs2
        exact ⟨Nat.le_add_left 1 _, by omega, Nat.le_add_left 1 _, by omega, Nat.le_add_left 2 _, by omega⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        have hlen := decodeBoxLists_lengths (List.ofFn mask) M' bIdx k
        have hget : ∀ (xs : List ℕ) (v : ℕ), xs.length = k → (xs ++ [v]).getD k 0 = v := fun xs v hl => by
          rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_append_right (by omega)]
          simp [hl]
        rw [hget _ _ hlen.1, hget _ _ hlen.2.1, hget _ _ hlen.2.2]; exact ⟨rfl, rfl, rfl⟩
    · have hik : i.val < k := by omega
      have hgetL : ∀ (xs : List ℕ) (v : ℕ), xs.length = k → (xs ++ [v]).getD i.val 0 = xs.getD i.val 0 :=
        fun xs v hl => by
          rw [List.getD_eq_getElem _ _ (by simp [hl]; omega),
              List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
      by_cases hm : mask ⟨k, hk⟩ = true
      · simp only [hm, ↓reduceIte]
        have hlen := decodeBoxLists_lengths (List.ofFn mask) M' (bIdx / B1) k
        rw [hgetL _ _ hlen.1, hgetL _ _ hlen.2.1, hgetL _ _ hlen.2.2]
        exact ih (bIdx / B1) (by omega) i hik
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        have hlen := decodeBoxLists_lengths (List.ofFn mask) M' bIdx k
        rw [hgetL _ _ hlen.1, hgetL _ _ hlen.2.1, hgetL _ _ hlen.2.2]
        exact ih bIdx (by omega) i hik

/-- Construct a `CoupledBoxInstance r M₀` from `(p, mask, bIdx)`. -/
def coupledBoxOfFlatIdx {r : ℕ} (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : CoupledEvalInput r)
    (mask : Fin r → Bool) (hMask : ∃ i, mask i = true)
    (bIdx : ℕ) : CoupledBoxInstance r M₀ :=
  let M' := coupledM' M₀ p.val.1
  have hM'3 : 3 ≤ M' := by unfold M' coupledM'; omega
  let res := decodeBoxLists (List.ofFn mask) M' bIdx r
  have hb := fun i : Fin r => decodeBoxLists_bounds mask hM'3 bIdx r le_rfl i i.isLt
  { x := p.val.1
    j := p.val.2
    M' := M'
    mask := mask
    ℓd := fun i => res.1.getD i.val 0
    ℓm := fun i => res.2.1.getD i.val 0
    ℓy := fun i => res.2.2.getD i.val 0
    hj := p.property
    hM'_x := by unfold M' coupledM'; omega
    hM' := by unfold M' coupledM'; omega
    hMaskNonempty := hMask
    hℓd_lt := fun i => by have h := hb i; dsimp only [res, M'] at h ⊢; split_ifs at h <;> omega
    hℓm_lt := fun i => by have h := hb i; dsimp only [res, M'] at h ⊢; split_ifs at h <;> omega
    hℓy_lt := fun i => by have h := hb i; dsimp only [res, M'] at h ⊢; split_ifs at h <;> omega
    hℓd := fun i hm => by have h := hb i; simp only [hm, ↓reduceIte] at h; exact h.1
    hℓm := fun i hm => by have h := hb i; simp only [hm, ↓reduceIte] at h; exact h.2.2.1
    hℓy := fun i hm => by have h := hb i; simp only [hm, ↓reduceIte] at h; exact h.2.2.2.2.1 }

lemma coupledBoxOfFlatIdx_lists {r : ℕ} (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : CoupledEvalInput r)
    (mask : Fin r → Bool) (hMask : ∃ i, mask i = true) (bIdx : ℕ) :
    let a := coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx
    let res := decodeBoxLists (List.ofFn mask) (coupledM' M₀ p.val.1) bIdx r
    List.ofFn a.ℓd = res.1 ∧ List.ofFn a.ℓm = res.2.1 ∧ List.ofFn a.ℓy = res.2.2 := by
  have hl := decodeBoxLists_lengths (List.ofFn mask) (coupledM' M₀ p.val.1) bIdx r
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply List.ext_getElem (by simp [hl.1, hl.2.1, hl.2.2]); intro i hi1 hi2;
     simp only [coupledBoxOfFlatIdx, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ hi2)

/-- Valid box-triple space for `mask` at bit-width `M'`: `(ℓd_i, ℓm_i, ℓy_i)` is in
`[1, M') × [1, M') × [2, M')` for active `i` and `(0, 0, 0)` for inactive `i`. -/
def validBoxFinset {r : ℕ} (mask : Fin r → Bool) (M' : ℕ) : Finset (Fin r → ℕ × ℕ × ℕ) :=
  Fintype.piFinset fun i : Fin r =>
    if mask i = true then
      Finset.Ico 1 M' ×ˢ Finset.Ico 1 M' ×ˢ Finset.Ico 2 M'
    else {(0, 0, 0)}

private lemma boxTriplesOfIdx_bij {M' : ℕ} (hM'3 : 3 ≤ M') :
    ∀ p : ℕ × ℕ × ℕ, p ∈ Finset.Ico 1 M' ×ˢ Finset.Ico 1 M' ×ˢ Finset.Ico 2 M' →
      ∃! idx : ℕ, idx < boxTotalCount M' ∧ boxTriplesOfIdx M' idx = p := by
  rintro ⟨ℓd, ℓm, ℓy⟩ hp
  simp only [Finset.mem_product, Finset.mem_Ico] at hp
  rcases hp with ⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩, ⟨hy1, hy2⟩⟩
  set s2 := M' - 2; set s1 := (M' - 1) * s2
  have hs2 : 0 < s2 := by omega
  have hs1 : 0 < s1 := Nat.mul_pos (by omega) hs2
  let idx := (ℓd - 1) * s1 + ((ℓm - 1) * s2 + (ℓy - 2))
  have hrem_lt : (ℓm - 1) * s2 + (ℓy - 2) < s1 := by
    have h1 : (ℓm - 1 + 1) * s2 ≤ (M' - 1) * s2 := Nat.mul_le_mul_right s2 (by omega)
    have h2 : (ℓm - 1 + 1) * s2 = (ℓm - 1) * s2 + s2 := by ring
    dsimp only [s1]; omega
  have hidx_lt : idx < boxTotalCount M' := by
    have h1 : (ℓd - 1 + 1) * s1 ≤ (M' - 1) * s1 := Nat.mul_le_mul_right s1 (by omega)
    have h2 : (ℓd - 1 + 1) * s1 = (ℓd - 1) * s1 + s1 := by ring
    unfold boxTotalCount; dsimp only [idx, s1, s2] at *; omega
  refine ⟨idx, ⟨hidx_lt, ?_⟩, fun idx' ⟨hidx'lt, heq⟩ => ?_⟩
  · simp only [boxTriplesOfIdx, idx]
    have hd_eq : ((ℓd - 1) * s1 + ((ℓm - 1) * s2 + (ℓy - 2))) / s1 = ℓd - 1 := by
      rw [Nat.mul_comm (ℓd - 1), Nat.mul_add_div hs1, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hrm_eq : ((ℓd - 1) * s1 + ((ℓm - 1) * s2 + (ℓy - 2))) % s1 = (ℓm - 1) * s2 + (ℓy - 2) := by
      rw [Nat.mul_comm (ℓd - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hm_eq : ((ℓm - 1) * s2 + (ℓy - 2)) / s2 = ℓm - 1 := by
      rw [Nat.mul_comm (ℓm - 1), Nat.mul_add_div hs2, Nat.div_eq_of_lt (by omega), add_zero]
    have hy_eq : ((ℓm - 1) * s2 + (ℓy - 2)) % s2 = ℓy - 2 := by
      rw [Nat.mul_comm (ℓm - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hd_eq, hrm_eq, hm_eq, hy_eq]; simp only [Prod.mk.injEq]; omega
  · simp only [boxTriplesOfIdx, Prod.mk.injEq] at heq
    rcases heq with ⟨h1, h2, h3⟩
    have hd' : idx' / s1 = ℓd - 1 := by dsimp only [s1, s2] at h1 ⊢; omega
    have hm' : (idx' % s1) / s2 = ℓm - 1 := by dsimp only [s1, s2] at h2 ⊢; omega
    have hy' : (idx' % s1) % s2 = ℓy - 2 := by dsimp only [s1, s2] at h3 ⊢; omega
    have hrem' : idx' % s1 = (ℓm - 1) * s2 + (ℓy - 2) := by
      have := Nat.div_add_mod (idx' % s1) s2; rw [hm', hy', mul_comm] at this; exact this.symm
    have := Nat.div_add_mod idx' s1; rw [hd', hrem', mul_comm] at this; exact this.symm

/-- Bijection between `bIdx : Fin (coupledBoxTotalCount mask M')` and `validBoxFinset mask M'`. -/
lemma coupledBoxOfFlatIdx_bij {r : ℕ} (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : CoupledEvalInput r)
    (mask : Fin r → Bool) (hMask : ∃ i, mask i = true) :
    let M' := coupledM' M₀ p.val.1
    ∀ f ∈ validBoxFinset mask M',
      ∃! bIdx : Fin (coupledBoxTotalCount mask M'),
        (fun i => ((coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val).ℓd i,
                   (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val).ℓm i,
                   (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val).ℓy i)) = f := by
  intro M'
  have hM'3 : 3 ≤ M' := by unfold M' coupledM'; omega
  have hB1pos : 0 < boxTotalCount M' := by
    unfold boxTotalCount; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hgen : ∀ (k : ℕ) (hk : k ≤ r)
      (f : Fin k → ℕ × ℕ × ℕ),
      (∀ i : Fin k, f i ∈ if mask ⟨i.val, by omega⟩ = true then
          Finset.Ico 1 M' ×ˢ Finset.Ico 1 M' ×ˢ Finset.Ico 2 M' else {(0, 0, 0)}) →
      ∃! bIdx : ℕ,
        bIdx < (boxTotalCount M') ^ ((Finset.univ : Finset (Fin k)).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card ∧
        ∀ i : Fin k,
          let res := decodeBoxLists (List.ofFn mask) M' bIdx k
          (res.1.getD i.val 0, res.2.1.getD i.val 0, res.2.2.getD i.val 0) = f i := by
    intro k
    induction k with
    | zero =>
      intro _ f _
      refine ⟨0, ⟨by simp, fun i => Fin.elim0 i⟩, fun b ⟨hb, _⟩ => by simp at hb; omega⟩
    | succ k ih =>
      intro hk f hf
      have hcnt :
          ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card =
          ((Finset.univ : Finset (Fin k)).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card +
            if mask ⟨k, hk⟩ = true then 1 else 0 := by
        simp only [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
      have hmk : (List.ofFn mask).getD k false = mask ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      obtain ⟨bPrev, ⟨hbPrev_lt, hbPrev_eq⟩, hbPrev_uniq⟩ :=
        ih (by omega) (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
      have hgetL : ∀ (xs : List ℕ) (v : ℕ) (i : Fin k), xs.length = k → (xs ++ [v]).getD i.val 0 = xs.getD i.val 0 :=
        fun xs v i hl => by
          rw [List.getD_eq_getElem _ _ (by simp [hl]),
              List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
      have hgetLast : ∀ (xs : List ℕ) (v : ℕ), xs.length = k → (xs ++ [v]).getD k 0 = v :=
        fun xs v hl => by
          rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_append_right (by omega)]; simp [hl]
      by_cases hm : mask ⟨k, hk⟩ = true
      · have hfk := hf ⟨k, Nat.lt_succ_self k⟩
        simp only [hm, ↓reduceIte] at hfk hcnt
        obtain ⟨bLast, ⟨hbLast_lt, hbLast_eq⟩, hbLast_uniq⟩ := boxTriplesOfIdx_bij hM'3 (f ⟨k, Nat.lt_succ_self k⟩) hfk
        let b := bPrev * boxTotalCount M' + bLast
        have hb_lt : b < (boxTotalCount M') ^ (((Finset.univ : Finset (Fin k)).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card + 1) := by
          rw [pow_succ]
          have h1 : (bPrev + 1) * boxTotalCount M' ≤
              (boxTotalCount M') ^ ((Finset.univ : Finset (Fin k)).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card * boxTotalCount M' :=
            Nat.mul_le_mul_right _ hbPrev_lt
          have h2 : (bPrev + 1) * boxTotalCount M' = bPrev * boxTotalCount M' + boxTotalCount M' := by ring
          dsimp only [b]; omega
        have hb_div : b / boxTotalCount M' = bPrev := by
          dsimp only [b]; rw [Nat.mul_comm, Nat.mul_add_div hB1pos, Nat.div_eq_of_lt hbLast_lt, add_zero]
        have hb_mod : b % boxTotalCount M' = bLast := by
          dsimp only [b]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbLast_lt]
        refine ⟨b, ⟨by rw [hcnt]; exact hb_lt, fun i => ?_⟩, fun b' ⟨hb'_lt, hb'_eq⟩ => ?_⟩
        · simp only [decodeBoxLists, hmk, hm, ↓reduceIte, hb_div, hb_mod]
          have hl := decodeBoxLists_lengths (List.ofFn mask) M' bPrev k
          by_cases hik : i.val < k
          · rw [hgetL _ _ ⟨i.val, hik⟩ hl.1, hgetL _ _ ⟨i.val, hik⟩ hl.2.1, hgetL _ _ ⟨i.val, hik⟩ hl.2.2]
            exact hbPrev_eq ⟨i.val, hik⟩
          · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
            subst hi_eq
            rw [hgetLast _ _ hl.1, hgetLast _ _ hl.2.1, hgetLast _ _ hl.2.2]
            exact hbLast_eq
        · rw [hcnt, pow_succ] at hb'_lt
          have hq_lt : b' / boxTotalCount M' < (boxTotalCount M') ^ ((Finset.univ : Finset (Fin k)).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card :=
            (Nat.div_lt_iff_lt_mul hB1pos).mpr hb'_lt
          have hq_eq : b' / boxTotalCount M' = bPrev := hbPrev_uniq (b' / boxTotalCount M') ⟨hq_lt, fun i => by
            have h := hb'_eq ⟨i.val, by omega⟩
            simp only [decodeBoxLists, hmk, hm, ↓reduceIte] at h
            have hl := decodeBoxLists_lengths (List.ofFn mask) M' (b' / boxTotalCount M') k
            rw [hgetL _ _ i hl.1, hgetL _ _ i hl.2.1, hgetL _ _ i hl.2.2] at h; exact h⟩
          have hr_eq : b' % boxTotalCount M' = bLast := hbLast_uniq (b' % boxTotalCount M') ⟨Nat.mod_lt b' hB1pos, by
            have h := hb'_eq ⟨k, Nat.lt_succ_self k⟩
            simp only [decodeBoxLists, hmk, hm, ↓reduceIte] at h
            have hl := decodeBoxLists_lengths (List.ofFn mask) M' (b' / boxTotalCount M') k
            rw [hgetLast _ _ hl.1, hgetLast _ _ hl.2.1, hgetLast _ _ hl.2.2] at h; exact h⟩
          have := Nat.div_add_mod b' (boxTotalCount M'); rw [hq_eq, hr_eq, mul_comm] at this; exact this.symm
      · have hfk := hf ⟨k, Nat.lt_succ_self k⟩
        simp only [hm, Bool.false_eq_true, ↓reduceIte, add_zero, Finset.mem_singleton] at hfk hcnt
        refine ⟨bPrev, ⟨by rw [hcnt]; exact hbPrev_lt, fun i => ?_⟩, fun b' ⟨hb'_lt, hb'_eq⟩ => ?_⟩
        · simp only [decodeBoxLists, hmk, hm, Bool.false_eq_true, ↓reduceIte]
          have hl := decodeBoxLists_lengths (List.ofFn mask) M' bPrev k
          by_cases hik : i.val < k
          · rw [hgetL _ _ ⟨i.val, hik⟩ hl.1, hgetL _ _ ⟨i.val, hik⟩ hl.2.1, hgetL _ _ ⟨i.val, hik⟩ hl.2.2]
            exact hbPrev_eq ⟨i.val, hik⟩
          · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
            subst hi_eq
            rw [hgetLast _ _ hl.1, hgetLast _ _ hl.2.1, hgetLast _ _ hl.2.2]
            exact hfk.symm
        · rw [hcnt] at hb'_lt
          exact hbPrev_uniq b' ⟨hb'_lt, fun i => by
            have h := hb'_eq ⟨i.val, by omega⟩
            simp only [decodeBoxLists, hmk, hm, Bool.false_eq_true, ↓reduceIte] at h
            have hl := decodeBoxLists_lengths (List.ofFn mask) M' b' k
            rw [hgetL _ _ i hl.1, hgetL _ _ i hl.2.1, hgetL _ _ i hl.2.2] at h; exact h⟩
  intro f hf
  obtain ⟨b, ⟨hb_lt, hb_eq⟩, hb_uniq⟩ := hgen r le_rfl f (fun i => by
    have := (Fintype.mem_piFinset.mp hf) i; exact this)
  have hlt : b < coupledBoxTotalCount mask M' := by
    simpa [coupledBoxTotalCount, maskCard] using hb_lt
  refine ⟨⟨b, hlt⟩, funext fun i => hb_eq i, fun ⟨b', hb'lt⟩ heq => Fin.ext ?_⟩
  exact hb_uniq b' ⟨by simpa [coupledBoxTotalCount, maskCard] using hb'lt, fun i => congrFun heq i⟩

/-! ## Section 2: Exact Lemma 11 Complex Decomposition -/

/-- **Exact Lemma 11 Complex Decomposition**:
`PiAffine_rat x j = PiAffine_S0_rat x j + |coupledEmptySet x j| + ∑_{1 ≤ m < 2^r} ∑_{box} ∑_{t ∈ witnesses} ∏_{i ∈ I_m} W_exact`. -/
theorem coupled_complex_eq_small_add_empty_add_subsets {r : ℕ} (hr : 1 ≤ r)
    (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : CoupledEvalInput r) :
    let x := p.val.1; let j := p.val.2; let M' := coupledM' M₀ x
    (PiAffine_rat x j : ℂ) =
      (PiAffine_S0_rat x j : ℂ) +
      ((coupledEmptySet x j).card : ℂ) +
      ∑ mIdx : Fin (2 ^ r - 1),
        let mask := maskOfNat r (mIdx.val + 1)
        let hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
          (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
        ∑ bIdx : Fin (coupledBoxTotalCount mask M'),
          ∑ t ∈ coupledBoxWitnesses (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val),
            ∏ i : { i : Fin r // mask i = true },
              W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1 := by
  intro x j M'
  have hM'_x : x.M + 1 ≤ M' := by unfold M' coupledM'; omega
  have hltM' : 2 ^ x.M < 2 ^ M' := Nat.pow_lt_pow_right (by decide) (by omega)
  have hNltM' : x.N < 2 ^ M' := lt_of_le_of_lt (affineSpec_N_le_two_pow hr x) hltM'
  -- Step 1: Split `Icc 1 x.N` into `affineSmallRootSet x j` and its complement.
  have hSplitS0 : PiAffine_rat x j = PiAffine_S0_rat x j +
      ∑ n ∈ coupledEmptySet x j, ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) (j i)) := by
    unfold PiAffine_rat PiAffine_S0_rat
    have hsub : affineSmallRootSet x j ⊆ Finset.Icc 1 x.N := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1
    rw [← Finset.sum_filter (p := fun n => ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ j i : ℕ) : ℤ))]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_sdiff, affineSmallRootSet, coupledEmptySet, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn1, hnN⟩, hnot⟩, hall⟩
      refine ⟨⟨hn1, hnN⟩, fun i => ?_⟩
      obtain ⟨y, hy2, hyz⟩ := hall i
      have hy4 : 4 ≤ y := by
        by_contra hlt; push Not at hlt
        have hy23 : y = 2 ∨ y = 3 := by omega
        rcases hy23 with rfl | rfl
        · exact hnot ⟨⟨hn1, hnN⟩, i, Or.inl hyz⟩
        · exact hnot ⟨⟨hn1, hnN⟩, i, Or.inr hyz⟩
      exact ⟨y, hy4, hyz⟩
    · rintro ⟨⟨hn1, hnN⟩, hall⟩
      refine ⟨⟨⟨hn1, hnN⟩, ?_⟩, fun i => ?_⟩
      · rintro ⟨_, i, h2 | h3⟩
        · obtain ⟨y, hy4, hyz⟩ := hall i
          have hp : y ^ j i = 2 ^ j i := by exact_mod_cast hyz.symm.trans h2
          have hji0 : j i ≠ 0 := by have := (p.property i).1; dsimp only [j]; omega
          have hlt2 : 2 ^ j i < y ^ j i := Nat.pow_lt_pow_left (by omega) hji0
          omega
        · obtain ⟨y, hy4, hyz⟩ := hall i
          have hp : y ^ j i = 3 ^ j i := by exact_mod_cast hyz.symm.trans h3
          have hji0 : j i ≠ 0 := by have := (p.property i).1; dsimp only [j]; omega
          have hlt3 : 3 ^ j i < y ^ j i := Nat.pow_lt_pow_left (by omega) hji0
          omega
      · obtain ⟨y, hy4, hyz⟩ := hall i
        exact ⟨y, by omega, hyz⟩
  rw [hSplitS0, Rat.cast_add, Rat.cast_sum]
  -- Step 2: Expand each `∏ i, (vonMangoldtDivLogRat (y_i) : ℂ)` via `1 + G(n, i)` and `Finset.prod_one_add`.
  let G : ℕ → Fin r → ℂ := fun n i =>
    let y := rootOf (x.eval i n) (j i)
    ∑ dm ∈ ((Finset.Icc 2 y) ×ˢ (Finset.Icc 2 y)).filter (fun q => q.1 * q.2 = y),
      ∑ w ∈ bezoutWitnesses dm.1, W_exact dm.1 w.1 dm.2 y
  have hExpand : ∀ n ∈ coupledEmptySet x j,
      ((∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) (j i)) : ℚ) : ℂ) =
      1 + ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))).filter Finset.Nonempty,
        ∏ i ∈ S, G n i := by
    intro n hn
    rw [Rat.cast_prod]
    have hcoord : ∀ i : Fin r, (vonMangoldtDivLogRat (rootOf (x.eval i n) (j i)) : ℂ) = 1 + G n i := by
      intro i
      obtain ⟨y, hy4, hyz⟩ := (Finset.mem_filter.mp hn).2 i
      have hrt : rootOf (x.eval i n) (j i) = y := rootOf_eq (p.property i).1 (by omega) hyz
      have hR := vonMangoldtDivLogRat_eq_one_add_sum (by omega : 2 ≤ y)
      have hC := congrArg Complex.ofReal hR
      simp only [Complex.ofReal_ratCast, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast] at hC
      dsimp only [G]; rw [hrt, hC]; congr 1
      refine Finset.sum_congr rfl fun dm hdm => ?_
      have hd2 : 2 ≤ dm.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hdm).1).1).1
      rw [moebius_eq_bezout_sum hd2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hm0 : 0 ≤ (dm.2 : ℝ) := Nat.cast_nonneg _
      have hy0 : 0 ≤ (y : ℝ) := Nat.cast_nonneg _
      rw [Complex.ofReal_log hm0, Complex.ofReal_log hy0]; rfl
    simp_rw [hcoord, Finset.prod_one_add]
    have hpow : (Finset.univ : Finset (Fin r)).powerset =
        insert ∅ ((Finset.univ : Finset (Finset (Fin r))).filter Finset.Nonempty) := by
      ext S; simp [Finset.nonempty_iff_ne_empty]; tauto
    rw [hpow, Finset.sum_insert (by simp)]
    simp
  rw [Finset.sum_congr rfl hExpand, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← add_assoc, Finset.sum_comm]
  congr 1
  -- Step 3: Reindex non-empty subsets `S` by bitmasks `mIdx : Fin (2^r - 1)`.
  symm
  refine Finset.sum_bij (fun (mIdx : Fin (2 ^ r - 1)) _ => activeFinset (maskOfNat r (mIdx.val + 1)))
    (fun mIdx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm1 : 1 ≤ mIdx.val + 1 := by omega
      have hm2 : mIdx.val + 1 < 2 ^ r := by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega
      rcases maskOfNat_nonempty hm1 hm2 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩)
    (fun m₁ _ m₂ _ heq => by
      have hm1_lt : m₁.val + 1 < 2 ^ r := by have := m₁.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega
      have hm2_lt : m₂.val + 1 < 2 ^ r := by have := m₂.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega
      have hne : (activeFinset (maskOfNat r (m₁.val + 1))).Nonempty := by
        rcases maskOfNat_nonempty (by omega) hm1_lt with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨m, _, huniq⟩ := activeFinset_maskOfNat_bij r (activeFinset (maskOfNat r (m₁.val + 1))) hne
      have h1 := huniq (m₁.val + 1) ⟨by omega, hm1_lt, rfl⟩
      have h2 := huniq (m₂.val + 1) ⟨by omega, hm2_lt, heq.symm⟩
      exact Fin.ext (by omega))
    (fun S hS => by
      obtain ⟨m, ⟨hm1, hm2, hact⟩, _⟩ := activeFinset_maskOfNat_bij r S (Finset.mem_filter.mp hS).2
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simpa [show m - 1 + 1 = m by omega] using hact⟩)
    (fun mIdx _ => ?_)
  -- Step 4: For fixed non-empty `mask`, biject `(bIdx, t ∈ coupledBoxWitnesses)` with `(n, witnessTuple)`.
  set mask := maskOfNat r (mIdx.val + 1)
  have hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
    (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
  let Active := { i : Fin r // mask i = true }
  let WitnessOfN (n : ℕ) (i : Active) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    let y := rootOf (x.eval i.val n) (j i.val)
    (((Finset.Icc 2 y) ×ˢ (Finset.Icc 2 y)).filter (fun q => q.1 * q.2 = y)).biUnion fun dm =>
      (bezoutWitnesses dm.1).image fun w => (dm.1, w.1, dm.2, w.2.1, w.2.2)
  have hG_eq : ∀ n ∈ coupledEmptySet x j, ∀ i : Active,
      G n i.val = ∑ q ∈ WitnessOfN n i, W_exact q.1 q.2.1 q.2.2.1 (rootOf (x.eval i.val n) (j i.val)) := by
    intro n _ i
    unfold G WitnessOfN
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun dm _ => ?_
      rw [Finset.sum_image]
      intro w₁ _ w₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2.1 (Prod.ext heq.2.2.2.1 heq.2.2.2.2)
    · intro dm₁ _ dm₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨w₂, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      exact hne (Prod.ext heq.1.symm heq.2.2.1.symm)
  have hRHS : ∑ n ∈ coupledEmptySet x j, ∏ i ∈ activeFinset mask, G n i =
      ∑ pnw ∈ (coupledEmptySet x j).sigma (fun n => Fintype.piFinset (fun i : Active => WitnessOfN n i)),
        ∏ i : Active, W_exact (pnw.2 i).1 (pnw.2 i).2.1 (pnw.2 i).2.2.1 (rootOf (x.eval i.val pnw.1) (j i.val)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hprod_sub : ∏ i ∈ activeFinset mask, G n i = ∏ i : Active, G n i.val := by
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩) (fun _ _ => rfl)
    rw [hprod_sub]
    have hcongr : ∏ i : Active, G n i.val =
        ∏ i : Active, ∑ q : WitnessOfN n i, W_exact q.val.1 q.val.2.1 q.val.2.2.1 (rootOf (x.eval i.val n) (j i.val)) :=
      Finset.prod_congr rfl fun i _ => by rw [hG_eq n hn i, ← Finset.sum_coe_sort (WitnessOfN n i)]
    rw [hcongr, Fintype.prod_sum]
    refine Finset.sum_bij (fun g _ => fun i => (g i).val)
      (fun g _ => Fintype.mem_piFinset.mpr fun i => (g i).property)
      (fun g₁ _ g₂ _ heq => funext fun i => Subtype.ext (congrFun heq i))
      (fun s hs => ⟨fun i => ⟨s i, Fintype.mem_piFinset.mp hs i⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hRHS, Finset.sum_sigma']
  have hM'3 : 3 ≤ M' := by unfold M' coupledM'; omega
  refine Finset.sum_bij (fun z hz =>
    ⟨z.2.1, fun i : Active => ((z.2.2 i.val).1, (z.2.2 i.val).2.1, (z.2.2 i.val).2.2.1,
      (z.2.2 i.val).2.2.2.2.1, (z.2.2 i.val).2.2.2.2.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨bIdx, ⟨n, c⟩⟩ hz
    have hW := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2
    dsimp only at hW
    rcases hW with ⟨hn1, hnN, hAll⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, fun i =>
      ⟨(c i).2.2.2.1, (hAll i).1, (hAll i).2.2.1⟩⟩, Fintype.mem_piFinset.mpr fun i => ?_⟩
    rcases hAll i.val with ⟨hy4, hyM, heval, hact⟩
    have hm_i : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val).mask i.val = true := i.property
    split_ifs at hact with hcond
    · rcases hact with ⟨hd2, _, _, _, hm2, _, _, _, _, _, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
      have hrt : rootOf (x.eval i.val n) (j i.val) = (c i.val).2.2.2.1 :=
        rootOf_eq (p.property i.val).1 (by omega) heval
      simp only [WitnessOfN, hrt, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_image]
      have hdle : (c i.val).1 ≤ (c i.val).2.2.2.1 := by
        rw [← hdm]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hmle : (c i.val).2.2.1 ≤ (c i.val).2.2.2.1 := by
        rw [← hdm]; exact Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨((c i.val).1, (c i.val).2.2.1), ⟨⟨⟨hd2, hdle⟩, ⟨hm2, hmle⟩⟩, hdm⟩,
        ((c i.val).2.1, (c i.val).2.2.2.2.1, (c i.val).2.2.2.2.2),
        mem_bezoutWitnesses.mpr ⟨hh1, hhd, hu1, hud, hvh, hbz⟩, rfl⟩
    · exact absurd hm_i hcond
  · rintro ⟨b₁, ⟨n₁, c₁⟩⟩ hz₁ ⟨b₂, ⟨n₂, c₂⟩⟩ hz₂ heq
    have hW₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz₁).2).2
    have hW₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz₂).2).2
    have hn_eq : n₁ = n₂ := congrArg Sigma.fst heq
    subst hn_eq
    have hq_eq : (fun i : Active => ((c₁ i.val).1, (c₁ i.val).2.1, (c₁ i.val).2.2.1,
        (c₁ i.val).2.2.2.2.1, (c₁ i.val).2.2.2.2.2)) =
        (fun i : Active => ((c₂ i.val).1, (c₂ i.val).2.1, (c₂ i.val).2.2.1,
        (c₂ i.val).2.2.2.2.1, (c₂ i.val).2.2.2.2.2)) := eq_of_heq (Sigma.mk.inj heq).2
    have hc_eq : c₁ = c₂ := by
      funext i
      have hy₁ := (hW₁.2.2 i).2.2.1
      have hy₂ := (hW₂.2.2 i).2.2.1
      have hy_eq : (c₁ i).2.2.2.1 = (c₂ i).2.2.2.1 := by
        have h1 := rootOf_eq (p.property i).1 (by have := (hW₁.2.2 i).1; omega) hy₁
        have h2 := rootOf_eq (p.property i).1 (by have := (hW₂.2.2 i).1; omega) hy₂
        exact h1.symm.trans h2
      by_cases hm : mask i = true
      · have hi := congrFun hq_eq ⟨i, hm⟩
        simp only [Prod.mk.injEq] at hi
        rcases hi with ⟨hd, hh, hm', hu, hv⟩
        exact Prod.ext hd (Prod.ext hh (Prod.ext hm' (Prod.ext hy_eq (Prod.ext hu hv))))
      · have h1 := (hW₁.2.2 i).2.2.2; have h2 := (hW₂.2.2 i).2.2.2
        have hm1 : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₁.val).mask i ≠ true := hm
        have hm2 : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₂.val).mask i ≠ true := hm
        split_ifs at h1 with hc1
        · exact absurd hc1 hm1
        split_ifs at h2 with hc2
        · exact absurd hc2 hm2
        dsimp only at h1 h2
        rcases h1 with ⟨a1, b1, c1, d1, e1⟩; rcases h2 with ⟨a2, b2, c2, d2, e2⟩
        exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext hy_eq (Prod.ext (by omega) (by omega)))))
    subst hc_eq
    have hlogEq : ∀ v ℓ, 2 ^ ℓ ≤ v → v < 2 ^ (ℓ + 1) → Nat.log 2 v = ℓ := fun v ℓ h1 h2 => by
      have ha := Nat.le_log_of_pow_le (by decide) h1
      have hb := Nat.log_lt_of_lt_pow (by have := Nat.one_le_pow ℓ 2 (by decide); omega) h2
      omega
    let f : Fin r → ℕ × ℕ × ℕ := fun i =>
      ((coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₁.val).ℓd i,
       (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₁.val).ℓm i,
       (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₁.val).ℓy i)
    have hf_mem : f ∈ validBoxFinset mask M' := by
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hb := decodeBoxLists_bounds mask hM'3 b₁.val r le_rfl i i.isLt
      dsimp only [f, coupledBoxOfFlatIdx] at hb ⊢
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceIte] at hb ⊢
        simp only [Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2.1⟩, ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        simp only [Finset.mem_singleton, Prod.mk.injEq]; exact hb
    have hb2_eq : (fun i => ((coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₂.val).ℓd i,
        (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₂.val).ℓm i,
        (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₂.val).ℓy i)) = f := by
      funext i
      by_cases hm : mask i = true
      · have h1 := (hW₁.2.2 i).2.2.2; have h2 := (hW₂.2.2 i).2.2.2
        have hm1 : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₁.val).mask i = true := hm
        have hm2 : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask b₂.val).mask i = true := hm
        split_ifs at h1 with hc1
        · split_ifs at h2 with hc2
          · rcases h1 with ⟨_, _, h1d1, h1d2, _, _, h1m1, h1m2, h1y1, h1y2, _⟩
            rcases h2 with ⟨_, _, h2d1, h2d2, _, _, h2m1, h2m2, h2y1, h2y2, _⟩
            exact Prod.ext ((hlogEq _ _ h2d1 h2d2).symm.trans (hlogEq _ _ h1d1 h1d2))
              (Prod.ext ((hlogEq _ _ h2m1 h2m2).symm.trans (hlogEq _ _ h1m1 h1m2))
                ((hlogEq _ _ h2y1 h2y2).symm.trans (hlogEq _ _ h1y1 h1y2)))
          · exact absurd hm2 hc2
        · exact absurd hm1 hc1
      · have hb1 := decodeBoxLists_bounds mask hM'3 b₁.val r le_rfl i i.isLt
        have hb2 := decodeBoxLists_bounds mask hM'3 b₂.val r le_rfl i i.isLt
        dsimp only [f, coupledBoxOfFlatIdx] at hb1 hb2 ⊢
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb1 hb2
        exact Prod.ext (hb2.1.trans hb1.1.symm) (Prod.ext (hb2.2.1.trans hb1.2.1.symm) (hb2.2.2.trans hb1.2.2.symm))
    obtain ⟨b, _, huniq⟩ := coupledBoxOfFlatIdx_bij M₀ hM₀ p mask hMask f hf_mem
    have hb_eq : b₁ = b₂ := (huniq b₁ rfl).trans (huniq b₂ hb2_eq).symm
    subst hb_eq; rfl
  · rintro ⟨n, q⟩ hnq
    rcases Finset.mem_sigma.mp hnq with ⟨hn, hq⟩
    have hn_mem := Finset.mem_filter.mp hn
    rcases Finset.mem_Icc.mp hn_mem.1 with ⟨hn1, hnN⟩
    have hy_prop : ∀ i : Fin r, 4 ≤ rootOf (x.eval i n) (j i) ∧
        rootOf (x.eval i n) (j i) ≤ 2 ^ x.M ∧
        x.eval i n = ((rootOf (x.eval i n) (j i) ^ j i : ℕ) : ℤ) := fun i => by
      obtain ⟨y, hy4, hyz⟩ := hn_mem.2 i
      have hrt := rootOf_eq (p.property i).1 (by omega) hyz
      rw [hrt]
      have hze : x.eval i n ≤ (2 ^ x.M : ℤ) := by
        have hbi := x.hbound i
        have hai : (x.a i : ℤ) * (n : ℤ) ≤ (x.a i * x.N : ℤ) := by exact_mod_cast Nat.mul_le_mul_left (x.a i) hnN
        unfold AffineSpec.eval; linarith [le_abs_self (x.b i)]
      have hyj : y ^ j i ≤ 2 ^ x.M := by exact_mod_cast (hyz ▸ hze)
      have hji0 : j i ≠ 0 := by have := (p.property i).1; dsimp only [j]; omega
      exact ⟨hy4, le_trans (Nat.le_self_pow hji0 y) hyj, hyz⟩
    have hq_prop : ∀ i : Active,
        let y := rootOf (x.eval i.val n) (j i.val)
        2 ≤ (q i).1 ∧ (q i).1 ≤ y ∧ 2 ≤ (q i).2.2.1 ∧ (q i).2.2.1 ≤ y ∧
        (q i).1 * (q i).2.2.1 = y ∧
        1 ≤ (q i).2.1 ∧ (q i).2.1 < (q i).1 ∧
        1 ≤ (q i).2.2.2.1 ∧ (q i).2.2.2.1 < (q i).1 ∧
        (q i).2.2.2.2 < (q i).2.1 ∧ (q i).2.2.2.1 * (q i).2.1 = (q i).2.2.2.2 * (q i).1 + 1 := fun i => by
      have hmi := (Fintype.mem_piFinset.mp hq) i
      simp only [WitnessOfN, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_image] at hmi
      rcases hmi with ⟨⟨d, m⟩, ⟨⟨⟨hd2, hdy⟩, ⟨hm2, hmy⟩⟩, hdm⟩, ⟨h, u, v⟩, hbw, hqeq⟩
      rcases mem_bezoutWitnesses.mp hbw with ⟨hh1, hhd, hu1, hud, hvh, hbz⟩
      rw [← hqeq]; exact ⟨hd2, hdy, hm2, hmy, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
    let f : Fin r → ℕ × ℕ × ℕ := fun i =>
      if h : mask i = true then
        (Nat.log 2 (q ⟨i, h⟩).1, Nat.log 2 (q ⟨i, h⟩).2.2.1, Nat.log 2 (rootOf (x.eval i n) (j i)))
      else (0, 0, 0)
    have hf_mem : f ∈ validBoxFinset mask M' := by
      refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [f]
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, ↓reduceIte, Finset.mem_product, Finset.mem_Ico]
        rcases hy_prop i with ⟨hy4, hyM, _⟩
        rcases hq_prop ⟨i, hm⟩ with ⟨hd2, hdy, hm2, hmy, _⟩
        have hylt : rootOf (x.eval i n) (j i) < 2 ^ M' := lt_of_le_of_lt hyM hltM'
        exact ⟨⟨Nat.le_log_of_pow_le (by decide) (by simpa using hd2), Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hdy hylt)⟩,
          ⟨Nat.le_log_of_pow_le (by decide) (by simpa using hm2), Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hmy hylt)⟩,
          ⟨Nat.le_log_of_pow_le (by decide) (by simpa using hy4), Nat.log_lt_of_lt_pow (by omega) hylt⟩⟩
      · simp [hm]
    obtain ⟨bIdx, hbEq, _⟩ := coupledBoxOfFlatIdx_bij M₀ hM₀ p mask hMask f hf_mem
    let c : Fin r → CoordTuple := fun i =>
      if h : mask i = true then
        ((q ⟨i, h⟩).1, (q ⟨i, h⟩).2.1, (q ⟨i, h⟩).2.2.1, rootOf (x.eval i n) (j i),
         (q ⟨i, h⟩).2.2.2.1, (q ⟨i, h⟩).2.2.2.2)
      else (0, 0, 0, rootOf (x.eval i n) (j i), 0, 0)
    refine ⟨⟨bIdx, (n, c)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨lt_of_le_of_lt hnN hNltM', fun i => ?_⟩
      rcases hy_prop i with ⟨_, hyM, _⟩
      have hylt : rootOf (x.eval i n) (j i) < 2 ^ M' := lt_of_le_of_lt hyM hltM'
      dsimp only [c]
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte]
        rcases hq_prop ⟨i, hm⟩ with ⟨_, hdy, _, hmy, _, _, hhd, _, hud, hvh, _⟩
        have hdlt : (q ⟨i, hm⟩).1 < 2 ^ M' := lt_of_le_of_lt hdy hylt
        exact ⟨hdlt, lt_trans hhd hdlt, lt_of_le_of_lt hmy hylt, hylt, lt_trans hud hdlt, lt_trans hvh (lt_trans hhd hdlt)⟩
      · simp only [hm]
        exact ⟨Nat.two_pow_pos M', Nat.two_pow_pos M', Nat.two_pow_pos M', hylt, Nat.two_pow_pos M', Nat.two_pow_pos M'⟩
    · refine ⟨hn1, hnN, fun i => ?_⟩
      rcases hy_prop i with ⟨hy4, hyM, heval⟩
      dsimp only [c]
      by_cases hm : mask i = true
      · have hf_i := congrFun hbEq i
        simp only [f, hm, ↓reduceDIte, Prod.mk.injEq] at hf_i
        refine ⟨by simp [hm]; exact hy4, by simp [hm]; exact hyM, by simp [hm]; exact heval, ?_⟩
        have hm_b : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val).mask i = true := hm
        split_ifs with hcond
        · rcases hq_prop ⟨i, hm⟩ with ⟨hd2, hdy, hm2, hmy, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
          refine ⟨hd2, le_trans hdy hyM, ?_, ?_, hm2, le_trans hmy hyM, ?_, ?_, ?_, ?_, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
          · rw [hf_i.1]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [hf_i.1]; exact Nat.lt_pow_succ_log_self (by decide) _
          · rw [hf_i.2.1]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [hf_i.2.1]; exact Nat.lt_pow_succ_log_self (by decide) _
          · rw [hf_i.2.2]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [hf_i.2.2]; exact Nat.lt_pow_succ_log_self (by decide) _
        · exact absurd hm_b hcond
      · refine ⟨by simp [hm]; exact hy4, by simp [hm]; exact hyM, by simp [hm]; exact heval, ?_⟩
        have hm_b : (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val).mask i ≠ true := hm
        split_ifs with hcond
        · exact absurd hcond hm_b
        · simp
    · refine Sigma.ext rfl (heq_of_eq ?_)
      funext ⟨i, hi⟩; simp [c, hi]
  · rintro ⟨bIdx, ⟨n, c⟩⟩ hz
    have hW := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hW.2.2 i.val with ⟨hy4, _, heval, _⟩
    dsimp only [coupledBoxOfFlatIdx] at hy4 heval
    have hrt : rootOf (x.eval i.val n) (j i.val) = (c i.val).2.2.2.1 :=
      rootOf_eq (p.property i.val).1 (by omega) heval
    dsimp only
    rw [hrt]

/-! ## Section 3: Exact Integer Accumulators -/

/-- Exact signed integer real-part contribution for a single `(box, qIdx)` pair,
at binary scale `coupledShiftE r (maskCard a.mask) a.M'`. -/
noncomputable def coupledTermInt {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) (qIdx : ℕ) : ℤ :=
  let Pq := coupledPquad r a.M'
  let k := maskCard a.mask
  let P₀ := coupledP0 r k a.M'
  let P_fac := coupledPfac r a.M'
  let uvs := coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) a.M' Pq P₀ qIdx r
  let Z₀ := matrixChainZ0 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs
  let Z₁ := matrixChainZ1 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs
  let sc := coupledQuadScalarAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) Pq P_fac qIdx r
  sc.1 * Z₀ - sc.2 * Z₁

/-- Exact integer accumulator over all quadrature tuples for one dyadic box `a`. -/
noncomputable def coupledBoxAccInt {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) : ℤ :=
  ∑ qIdx : Fin (coupledQuadTotalCard a.mask a.ℓd (coupledPquad r a.M')), coupledTermInt a qIdx.val

/-- Exact integer accumulator over all dyadic boxes for one non-empty subset `mask`. -/
noncomputable def coupledSubsetAccInt {r : ℕ} (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : CoupledEvalInput r)
    (mask : Fin r → Bool) (hMask : ∃ i, mask i = true) : ℤ :=
  ∑ bIdx : Fin (coupledBoxTotalCount mask (coupledM' M₀ p.val.1)),
    coupledBoxAccInt (coupledBoxOfFlatIdx M₀ hM₀ p mask hMask bIdx.val)

/-- Exact integer accumulator over all `2^r - 1` non-empty subsets, aligned onto the single common
binary denominator `2^(coupledShiftEMax r (coupledM' M₀ p.val.1))`. -/
noncomputable def coupledTotalAccInt {r : ℕ} (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : CoupledEvalInput r) : ℤ :=
  let M' := coupledM' M₀ p.val.1
  let E_max := coupledShiftEMax r M'
  ∑ mIdx : Fin (2 ^ r - 1),
    let mask := maskOfNat r (mIdx.val + 1)
    let hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
      (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
    let E_I := coupledShiftE r (maskCard mask) M'
    coupledSubsetAccInt M₀ hM₀ p mask hMask * ((2 ^ (E_max - E_I) : ℕ) : ℤ)

end PrimeDirichletTM2.TM2.AffineCounting
