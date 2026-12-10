import PrimeDirichletTM2.AffineCounting.SmallRootGoldbachTM2
import PrimeDirichletTM2.AffineCounting.CoupledEvalCoreTM2

/-!
# Deterministic `FinTM2` Small-Root Peeling (`S_0`) for Lemma 11 and Goldbach (`SmallRootPeelTM2`)

Re-exports Goldbach `S_0` peeling (`tmSmallRootPeelGoldbach`, `smallRootPeelGoldbach_cast_rat`,
`tmSmallRootPeelGoldbach_poly`) from `SmallRootGoldbachTM2` and implements the exact deterministic
`FinTM2` affine small-root peeling subroutine (`S_0`) for Lemma 11 / Theorem 3:

- Enumerates the `≤ 2 r` candidates `n ∈ [1, N]` with `a_i n + b_i ∈ {2^(j i), 3^(j i)}`,
  deduplicates via `tmListMemNat`, evaluates `∏ i, smallRootCoordFactor (L_M M) (j i) (a_i n + b_i)`
  (checking `x_i ≥ 2` first, extracting primitive base & maximal exponent via `tmPrimBaseExp`,
  testing primality via `tmAksIsPrimeUncond`, and checking `j_i ∣ ν_i`), and returns the exact
  `(L_M x.M)^r`-scaled integer numerator in `poly(x.M)` bit time and working space.
- Exports `affineSmallRootSet`, `PiAffine_S0_rat`, `smallRootPeelAffine`,
  `smallRootPeelAffine_cast_rat`, `tmSmallRootPeelAffine` (`[irreducible]`), and
  `tmSmallRootPeelAffine_poly`.
-/

open scoped Classical
open Finset BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Affine Small-Root Peeling (`S_0` for Lemma 11 / Theorem 3) -/

/-- Exact set of small-root indices `n ∈ [1, N]` for `AffineSpec r` where some `a_i n + b_i ∈ {2^(j i), 3^(j i)}`. -/
def affineSmallRootSet {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) : Finset ℕ :=
  (Finset.Icc 1 x.N).filter (fun n =>
    ∃ i : Fin r, x.eval i n = ((2 ^ j i : ℕ) : ℤ) ∨ x.eval i n = ((3 ^ j i : ℕ) : ℤ))

/-- Exact rational small-root contribution `S_0` to `PiAffine_rat x j`. -/
noncomputable def PiAffine_S0_rat {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) : ℚ :=
  ∑ n ∈ affineSmallRootSet x j,
    if ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ j i : ℕ) : ℤ) then
      ∏ i : Fin r, vonMangoldtDivLogRat (rootOf (x.eval i n) (j i))
    else 0

/-- Decode the `k`-th affine block `(a_k, b_k)` directly from `bits = encodeAffineSpec x` and `w = x.M + 1`. -/
def affineDecodeBlock (k w : ℕ) (bits : List Bool) : ℕ × ℤ :=
  let off := w + k * (2 * w + 1)
  let ak := bitsToNatList ((bits.drop off).take w)
  let neg := (bits.drop (off + w)).headD false
  let bkAbs := bitsToNatList ((bits.drop (off + w + 1)).take w)
  (ak, if neg then -(bkAbs : ℤ) else (bkAbs : ℤ))

/-- Candidate `n ∈ [1, N]` solving `a_k * n + b_k = y ^ j_k` (returns `0` if none exists). -/
def affineCand (k y N w : ℕ) (bits : List Bool) (js : List ℕ) : ℕ :=
  let ab := affineDecodeBlock k w bits
  let ak := ab.1
  let bk := ab.2
  let jk := js.getD k 0
  let cap := ak * N + bk.natAbs
  let t := min (y ^ jk) (cap + 1)
  if decide (t ≤ cap) then
    let diff : ℤ := (t : ℤ) - bk
    if decide (¬ diff < 0) && decide (diff.natAbs ≠ 0) && decide (ak ≠ 0) &&
       decide (diff.natAbs % ak = 0) then
      let n := diff.natAbs / ak
      if decide (1 ≤ n) && decide (n ≤ N) then n else 0
    else 0
  else 0

/-- List of `2 * k` small-root candidates from forms `0, ..., k - 1` with `y ∈ {2, 3}`. -/
def affineCandList : ℕ → ℕ → ℕ → List Bool → List ℕ → List ℕ
  | 0, _, _, _, _ => []
  | k + 1, N, w, bits, js =>
    affineCand k 2 N w bits js :: affineCand k 3 N w bits js :: affineCandList k N w bits js

/-- Product of `L`-scaled coordinate factors `∏_{i < k} smallRootCoordFactor L (js[i]) (a_i n + b_i)`. -/
def affineProdFactor : ℕ → ℕ → ℕ → List Bool → List ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 1
  | k + 1, L, w, bits, js, n =>
    let ab := affineDecodeBlock k w bits
    affineProdFactor k L w bits js n *
      smallRootCoordFactor L (js.getD k 0) ((ab.1 : ℤ) * (n : ℤ) + ab.2)

/-- Exact `L^r`-scaled integer numerator of the affine small-root peeling sum `S_0`. -/
def smallRootPeelAffine (r L : ℕ) (bits : List Bool) (js : List ℕ) : ℕ :=
  let w := (bits.length - r) / (2 * r + 1)
  let N := bitsToNatList (bits.take w)
  sumDedupPos (affineProdFactor r L w bits js) (affineCandList r N w bits js) []

private lemma flatMap_drop_take_block {r w : ℕ} (blk : Fin r → List Bool)
    (hlen : ∀ i, (blk i).length = 2 * w + 1) (i : Fin r) :
    (((List.finRange r).flatMap blk).drop (i.val * (2 * w + 1))).take (2 * w + 1) = blk i := by
  have hsplit : List.finRange r = (List.finRange r).take i.val ++ [i] ++ (List.finRange r).drop (i.val + 1) := by
    have hlt : i.val < (List.finRange r).length := by simp
    have hget : (List.finRange r)[i.val] = i := by simp
    calc List.finRange r
        = (List.finRange r).take i.val ++ (List.finRange r).drop i.val := (List.take_append_drop i.val _).symm
      _ = (List.finRange r).take i.val ++ ((List.finRange r)[i.val] :: (List.finRange r).drop (i.val + 1)) := by
            rw [List.drop_eq_getElem_cons hlt]
      _ = (List.finRange r).take i.val ++ [i] ++ (List.finRange r).drop (i.val + 1) := by
            rw [hget]; simp [List.append_assoc]
  have hpreLen : (((List.finRange r).take i.val).flatMap blk).length = i.val * (2 * w + 1) := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange r).take i.val).map (fun j => (blk j).length)) =
        List.replicate i.val (2 * w + 1) := by
      refine List.ext_getElem (by simp) fun m hm1 hm2 => ?_
      simp [hlen]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  rw [← hpreLen, List.drop_left, List.take_left' (hlen i)]

private lemma affineSpec_decode_N {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) :
    let w := ((encodeAffineSpec x).length - r) / (2 * r + 1)
    w = x.M + 1 ∧ bitsToNatList ((encodeAffineSpec x).take w) = x.N := by
  have hw : ((encodeAffineSpec x).length - r) / (2 * r + 1) = x.M + 1 := by
    rw [encodeAffineSpec_length, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < 2 * r + 1)]
  refine ⟨hw, ?_⟩
  rw [hw]
  unfold encodeAffineSpec
  rw [List.take_left' (fixedWidthBits_length (x.M + 1) x.N)]
  have hN : x.N < 2 ^ (x.M + 1) := by
    have := affineSpec_N_le_two_pow hr x
    have hpos : 1 ≤ 2 ^ x.M := one_le_pow₀ (by decide)
    rw [pow_succ]; omega
  exact bitsToNatList_fixedWidthBits hN

private lemma affineSpec_decode_block {r : ℕ} (x : AffineSpec r) (i : Fin r) :
    affineDecodeBlock i.val (x.M + 1) (encodeAffineSpec x) = (x.a i, x.b i) := by
  set w := x.M + 1
  let blk : Fin r → List Bool := fun k =>
    fixedWidthBits w (x.a k) ++ [decide (x.b k < 0)] ++ fixedWidthBits w (x.b k).natAbs
  have hblen : ∀ k, (blk k).length = 2 * w + 1 := fun k => by
    simp only [blk, List.length_append, List.length_singleton, fixedWidthBits_length]; omega
  have hNlen : (fixedWidthBits w x.N).length = w := fixedWidthBits_length w x.N
  have hblock : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1) = blk i := by
    unfold encodeAffineSpec
    rw [← List.drop_drop, List.drop_left' hNlen]
    exact flatMap_drop_take_block blk hblen i
  have ha_slice : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take w = fixedWidthBits w (x.a i) := by
    have h1 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).take w =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take w := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← h1, hblock]; dsimp only [blk]
    rw [List.append_assoc, List.take_left' (fixedWidthBits_length w (x.a i))]
  have hneg_slice : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).headD false = decide (x.b i < 0) := by
    have h1 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop w =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).take (w + 1) := by
      rw [List.drop_take, List.drop_drop, show w + i.val * (2 * w + 1) + w = w + (w + i.val * (2 * w + 1)) by omega]
      congr 1; omega
    have h2 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop w =
        decide (x.b i < 0) :: fixedWidthBits w (x.b i).natAbs := by
      rw [hblock]; dsimp only [blk]
      rw [List.append_assoc, List.drop_left' (fixedWidthBits_length w (x.a i))]
      rfl
    have h3 := congrArg (fun l => l.headD false) (h1.symm.trans h2)
    have hhead : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).take (w + 1)).headD false =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).headD false := by
      cases ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)) <;> simp
    rw [hhead] at h3; exact h3
  have hb_slice : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w + 1)).take w =
      fixedWidthBits w (x.b i).natAbs := by
    have h1 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop (w + 1) =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w + 1)).take w := by
      rw [List.drop_take, List.drop_drop, ← Nat.add_assoc, show 2 * w + 1 - (w + 1) = w by omega]
    have h2 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop (w + 1) =
        fixedWidthBits w (x.b i).natAbs := by
      rw [hblock]; dsimp only [blk]
      have hlen1 : (fixedWidthBits w (x.a i) ++ [decide (x.b i < 0)]).length = w + 1 := by
        simp [fixedWidthBits_length]
      rw [List.drop_left' hlen1]
    exact h1.symm.trans h2
  have ha_lt : x.a i < 2 ^ w := by
    have hbi := x.hbound i
    have hN1 : 1 ≤ x.N := x.hN_pos
    have haN : x.a i ≤ x.a i * x.N := Nat.le_mul_of_pos_right _ hN1
    have h1 : (x.a i : ℤ) ≤ (2 ^ x.M : ℤ) := by
      have : (x.a i : ℤ) ≤ (x.a i * x.N : ℤ) := by exact_mod_cast haN
      linarith [abs_nonneg (x.b i)]
    have h2 : x.a i ≤ 2 ^ x.M := by exact_mod_cast h1
    have hpos : 1 ≤ 2 ^ x.M := one_le_pow₀ (by decide)
    dsimp only [w]; rw [pow_succ]; omega
  have hb_lt : (x.b i).natAbs < 2 ^ w := by
    have hbi := x.hbound i
    have h1 : |x.b i| ≤ (2 ^ x.M : ℤ) := by
      have : (0 : ℤ) ≤ (x.a i * x.N : ℤ) := by positivity
      linarith
    have h2 : (x.b i).natAbs ≤ 2 ^ x.M := by
      exact_mod_cast (show ((x.b i).natAbs : ℤ) ≤ (2 ^ x.M : ℤ) by rw [← Int.abs_eq_natAbs]; exact h1)
    have hpos : 1 ≤ 2 ^ x.M := one_le_pow₀ (by decide)
    dsimp only [w]; rw [pow_succ]; omega
  unfold affineDecodeBlock
  dsimp only
  rw [ha_slice, hneg_slice, hb_slice, bitsToNatList_fixedWidthBits ha_lt, bitsToNatList_fixedWidthBits hb_lt]
  refine Prod.ext rfl ?_
  by_cases hneg : x.b i < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    rw [← Int.abs_eq_natAbs, abs_of_neg hneg, neg_neg]
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
    rw [← Int.abs_eq_natAbs, abs_of_nonneg (by omega)]

private lemma affineCand_spec {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ)
    (i : Fin r) (y : ℕ) :
    let c := affineCand i.val y x.N (x.M + 1) (encodeAffineSpec x) (List.ofFn j)
    (c ≠ 0 → 1 ≤ c ∧ c ≤ x.N ∧ x.eval i c = ((y ^ j i : ℕ) : ℤ)) ∧
    (∀ n, 1 ≤ n → n ≤ x.N → x.eval i n = ((y ^ j i : ℕ) : ℤ) → c = n) := by
  dsimp only [affineCand]
  rw [affineSpec_decode_block x i]
  have hget : (List.ofFn j).getD i.val 0 = j i := by simp
  rw [hget]
  set ak := x.a i; set bk := x.b i; set jk := j i
  set cap := ak * x.N + bk.natAbs
  set t := min (y ^ jk) (cap + 1)
  have hak_pos : 0 < ak := x.ha_pos i
  constructor
  · intro hc0
    dsimp only at hc0 ⊢
    split_ifs at hc0 ⊢ with h1 h2 h3
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
      have ht_eq : t = y ^ jk := by dsimp only [t] at h1 ⊢; omega
      have hdvd : ak ∣ ((t : ℤ) - bk).natAbs := Nat.dvd_of_mod_eq_zero h2.2
      have hdiff_eq : ((t : ℤ) - bk) = ((((t : ℤ) - bk).natAbs : ℕ) : ℤ) := by omega
      have hmul : ak * (((t : ℤ) - bk).natAbs / ak) = ((t : ℤ) - bk).natAbs := Nat.mul_div_cancel' hdvd
      refine ⟨h3.1, h3.2, ?_⟩
      unfold AffineSpec.eval
      have hmulz : (ak : ℤ) * ((((t : ℤ) - bk).natAbs / ak : ℕ) : ℤ) = (t : ℤ) - bk := by
        rw [hdiff_eq]; exact_mod_cast hmul
      have ht_z : (t : ℤ) = ((y ^ jk : ℕ) : ℤ) := by exact_mod_cast ht_eq
      dsimp only [ak, bk] at hmulz; linarith only [hmulz, ht_z]
    all_goals exact absurd rfl hc0
  · intro n hn1 hnN heval
    have hev : (ak : ℤ) * (n : ℤ) + bk = ((y ^ jk : ℕ) : ℤ) := heval
    have hle_cap : y ^ jk ≤ cap := by
      have han : ak * n ≤ ak * x.N := Nat.mul_le_mul_left ak hnN
      have : ((y ^ jk : ℕ) : ℤ) ≤ (cap : ℤ) := by
        have h1 : (ak : ℤ) * (n : ℤ) ≤ (ak : ℤ) * (x.N : ℤ) := by exact_mod_cast han
        have h2 : bk ≤ (bk.natAbs : ℤ) := by omega
        dsimp only [cap]; rw [Nat.cast_add, Nat.cast_mul]; linarith only [h1, h2, hev]
      exact_mod_cast this
    have ht_eq : t = y ^ jk := Nat.min_eq_left (by omega)
    have h1 : decide (t ≤ cap) = true := by simp [ht_eq, hle_cap]
    have hdiff : (t : ℤ) - bk = ((ak * n : ℕ) : ℤ) := by
      have ht_z : (t : ℤ) = ((y ^ jk : ℕ) : ℤ) := by exact_mod_cast ht_eq
      rw [ht_z, Nat.cast_mul]; linarith only [hev]
    have habs : ((t : ℤ) - bk).natAbs = ak * n := by rw [hdiff]; exact Int.natAbs_natCast _
    have hdiv : ((t : ℤ) - bk).natAbs / ak = n := by rw [habs]; exact Nat.mul_div_cancel_left n hak_pos
    have h2 : (decide (¬ ((t : ℤ) - bk) < 0) && decide (((t : ℤ) - bk).natAbs ≠ 0) &&
        decide (ak ≠ 0) && decide (((t : ℤ) - bk).natAbs % ak = 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, habs, Nat.mul_mod_right, and_true]
      refine ⟨⟨by rw [hdiff]; omega, by nlinarith⟩, by omega⟩
    have h3 : (decide (1 ≤ ((t : ℤ) - bk).natAbs / ak) &&
        decide (((t : ℤ) - bk).natAbs / ak ≤ x.N)) = true := by
      simp [hdiv, hn1, hnN]
    rw [h1, h2, h3]; simp only [↓reduceIte, hdiv]

private lemma affineCandList_mem_iff {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ)
    (k : ℕ) (hk : k ≤ r) (n : ℕ) (hn0 : n ≠ 0) :
    n ∈ affineCandList k x.N (x.M + 1) (encodeAffineSpec x) (List.ofFn j) ↔
      1 ≤ n ∧ n ≤ x.N ∧
      ∃ i : Fin r, i.val < k ∧ (x.eval i n = ((2 ^ j i : ℕ) : ℤ) ∨ x.eval i n = ((3 ^ j i : ℕ) : ℤ)) := by
  induction k with
  | zero => simp [affineCandList]
  | succ k ih =>
    simp only [affineCandList, List.mem_cons]
    let ik : Fin r := ⟨k, by omega⟩
    have h2 := affineCand_spec x j ik 2
    have h3 := affineCand_spec x j ik 3
    constructor
    · rintro (rfl | rfl | htail)
      · rcases h2.1 hn0 with ⟨h1, hN, hev⟩
        exact ⟨h1, hN, ik, Nat.lt_succ_self k, Or.inl hev⟩
      · rcases h3.1 hn0 with ⟨h1, hN, hev⟩
        exact ⟨h1, hN, ik, Nat.lt_succ_self k, Or.inr hev⟩
      · rcases (ih (by omega)).mp htail with ⟨h1, hN, i, hi, hev⟩
        exact ⟨h1, hN, i, by omega, hev⟩
    · rintro ⟨h1, hN, i, hi, hev⟩
      by_cases hik : i.val = k
      · have hieq : i = ik := Fin.ext hik
        subst hieq
        rcases hev with h2e | h3e
        · exact Or.inl (h2.2 n h1 hN h2e).symm
        · exact Or.inr (Or.inl (h3.2 n h1 hN h3e).symm)
      · exact Or.inr (Or.inr ((ih (by omega)).mpr ⟨h1, hN, i, by omega, hev⟩))

private lemma affineProdFactor_eq_prod {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ)
    (L n : ℕ) (k : ℕ) (hk : k ≤ r) :
    affineProdFactor k L (x.M + 1) (encodeAffineSpec x) (List.ofFn j) n =
      ∏ i : Fin k, smallRootCoordFactor L (j ⟨i.val, by omega⟩) (x.eval ⟨i.val, by omega⟩ n) := by
  induction k with
  | zero => simp [affineProdFactor]
  | succ k ih =>
    dsimp only [affineProdFactor]
    rw [ih (by omega), Fin.prod_univ_castSucc]
    congr 1
    let ik : Fin r := ⟨k, by omega⟩
    rw [affineSpec_decode_block x ik]
    have hget : (List.ofFn j).getD k 0 = j ik := by simp [ik, show k < r by omega]
    rw [hget]; rfl

/-- **Exact rational identity for affine small-root peeling (`S_0` of Lemma 11)**:
`(smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j) : ℚ) = (L_M x.M : ℚ) ^ r * PiAffine_S0_rat x j`. -/
theorem smallRootPeelAffine_cast_rat {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) (j : Fin r → ℕ)
    (hj : ∀ i, 1 ≤ j i) :
    (smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j) : ℚ) =
      ((L_M x.M : ℚ) ^ r) * PiAffine_S0_rat x j := by
  unfold smallRootPeelAffine PiAffine_S0_rat
  rcases affineSpec_decode_N hr x with ⟨hw, hN⟩
  dsimp only
  rw [hN, hw, sumDedupPos_nil]
  have hset : (affineCandList r x.N (x.M + 1) (encodeAffineSpec x) (List.ofFn j)).toFinset.filter (· ≠ 0) =
      affineSmallRootSet x j := by
    ext n
    simp only [mem_filter, List.mem_toFinset, affineSmallRootSet, mem_Icc]
    constructor
    · rintro ⟨hm, hn0⟩
      rcases (affineCandList_mem_iff x j r le_rfl n hn0).mp hm with ⟨h1, hNle, i, _, hev⟩
      exact ⟨⟨h1, hNle⟩, i, hev⟩
    · rintro ⟨⟨h1, hNle⟩, i, hev⟩
      exact ⟨(affineCandList_mem_iff x j r le_rfl n (by omega)).mpr ⟨h1, hNle, i, i.isLt, hev⟩, by omega⟩
  rw [hset, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ x.N := (mem_Icc.mp (mem_filter.mp hn).1).2
  rw [affineProdFactor_eq_prod x j (L_M x.M) n r le_rfl, Nat.cast_prod]
  have hcoord : ∀ i : Fin r,
      (smallRootCoordFactor (L_M x.M) (j i) (x.eval i n) : ℚ) =
        if ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ j i : ℕ) : ℤ) then
          (L_M x.M : ℚ) * vonMangoldtDivLogRat (rootOf (x.eval i n) (j i))
        else 0 := by
    intro i
    have hze : x.eval i n ≤ (2 ^ x.M : ℤ) := by
      have hbi := x.hbound i
      have hai : (x.a i : ℤ) * (n : ℤ) ≤ (x.a i * x.N : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left (x.a i) hn_le
      unfold AffineSpec.eval
      linarith [le_abs_self (x.b i)]
    exact smallRootCoordFactor_cast_rat (hj i) hze
  simp_rw [hcoord]
  by_cases hall : ∀ i : Fin r, ∃ y : ℕ, 2 ≤ y ∧ x.eval i n = ((y ^ j i : ℕ) : ℤ)
  · simp only [hall, implies_true, ↓reduceIte]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hall, ↓reduceIte, mul_zero]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
    have hno : ¬ ∃ y : ℕ, 2 ≤ y ∧ x.eval i₀ n = ((y ^ j i₀ : ℕ) : ℤ) :=
      fun ⟨y, hy2, hyz⟩ => hi₀ y hy2 hyz
    simp only [hno, ↓reduceIte]

private abbrev AffBaseEnc := pairBitEnc natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc)
private abbrev AffCtxEnc := pairBitEnc nat2Enc AffBaseEnc

private noncomputable def ptmAffineDecodeBlock (k : ℕ) :
    PTM2 (pairBitEnc natEnc boolListBitEnc) (pairBitEnc natEnc intBitEnc)
      (fun p => affineDecodeBlock k p.1 p.2) :=
  let pe := pairBitEnc natEnc boolListBitEnc
  let mW := PTM2.fst natEnc boolListBitEnc
  let mBits := PTM2.snd natEnc boolListBitEnc
  let mBlock := ((PTM2.const pe natEnc 2).pair mW).comp PTM2.natMul |>.comp (PTM2.addConst 1)
  let mOff := (mW.pair (((PTM2.const pe natEnc k).pair mBlock).comp PTM2.natMul)).comp PTM2.natAdd
  let mDrop0 := (mBits.pair mOff).comp ptmBoolListDrop
  let mAk := ((mDrop0.pair mW).comp ptmBoolListTake).comp ptmBitsToNatList
  let mOffW := (mOff.pair mW).comp PTM2.natAdd
  let mNeg := ((mBits.pair mOffW).comp ptmBoolListDrop).comp (PTM2.listHeadD boolBitEnc false)
  let mOffW1 := mOffW.comp (PTM2.addConst 1)
  let mBkAbs := (((mBits.pair mOffW1).comp ptmBoolListDrop).pair mW).comp ptmBoolListTake |>.comp ptmBitsToNatList
  let mBk := mNeg.cond (mBkAbs.comp ptmNegNatToInt) (mBkAbs.comp ptmNatToInt)
  (mAk.pair mBk).weaken (fun _ => rfl)

private noncomputable def ptmAffineCand (k y : ℕ) :
    PTM2 AffCtxEnc natEnc (fun c => affineCand k y c.1.1 c.1.2 c.2.2.1 c.2.2.2) :=
  let mN := (PTM2.fst nat2Enc AffBaseEnc).comp (PTM2.fst natEnc natEnc)
  let mW := (PTM2.fst nat2Enc AffBaseEnc).comp (PTM2.snd natEnc natEnc)
  let mBase := PTM2.snd nat2Enc AffBaseEnc
  let mBits := (mBase.comp (PTM2.snd natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc))).comp
    (PTM2.fst boolListBitEnc BTNEngine.natListBitEnc)
  let mJs := (mBase.comp (PTM2.snd natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc))).comp
    (PTM2.snd boolListBitEnc BTNEngine.natListBitEnc)
  let mAB := (mW.pair mBits).comp (ptmAffineDecodeBlock k)
  let mAk := mAB.comp (PTM2.fst natEnc intBitEnc)
  let mBk := mAB.comp (PTM2.snd natEnc intBitEnc)
  let mJk := (mJs.pair (PTM2.const AffCtxEnc natEnc k)).comp (PTM2.listGetD natEnc 0)
  let mCap := (((mAk.pair mN).comp PTM2.natMul).pair (mBk.comp ptmIntNatAbs)).comp PTM2.natAdd
  let mT := ((PTM2.const AffCtxEnc natEnc y).pair (mJk.pair mCap)).comp ptmNatPowCapped
  let mTle := (mT.pair mCap).comp PTM2.natLe
  let mDiff := ((mT.comp ptmNatToInt).pair mBk).comp ptmIntSub
  let mDiffAbs := mDiff.comp ptmIntNatAbs
  let mC1 := (mDiff.comp ptmIntIsNeg).comp PTM2.boolNot
  let mC2 := (mDiffAbs.comp PTM2.isZero).comp PTM2.boolNot
  let mC3 := (mAk.comp PTM2.isZero).comp PTM2.boolNot
  let mC4 := ((mDiffAbs.pair mAk).comp PTM2.natMod).comp PTM2.isZero
  let mCond2 := ((((mC1.pair mC2).comp PTM2.boolAnd).pair mC3).comp PTM2.boolAnd |>.pair mC4).comp PTM2.boolAnd
  let mCand := (mDiffAbs.pair mAk).comp PTM2.natDiv
  let mCond3 := (((PTM2.const AffCtxEnc natEnc 1).pair mCand).comp PTM2.natLe |>.pair
    ((mCand.pair mN).comp PTM2.natLe)).comp PTM2.boolAnd
  let mInner := mCond2.cond (mCond3.cond mCand (PTM2.const AffCtxEnc natEnc 0)) (PTM2.const AffCtxEnc natEnc 0)
  (mTle.cond mInner (PTM2.const AffCtxEnc natEnc 0)).weaken (fun c => by
    unfold affineCand
    dsimp only
    have h1 : ∀ z : ℤ, (!decide (z < 0)) = decide (¬ z < 0) := fun z => by by_cases h : z < 0 <;> simp [h]
    have h2 : ∀ a : ℕ, (!decide (a = 0)) = decide (a ≠ 0) := fun a => by by_cases h : a = 0 <;> simp [h]
    simp only [h1, h2])

private noncomputable def ptmAffineProdFactor :
    (k : ℕ) → PTM2 (pairBitEnc AffCtxEnc natEnc) natEnc
      (fun q => affineProdFactor k q.1.2.1 q.1.1.2 q.1.2.2.1 q.1.2.2.2 q.2)
  | 0 => PTM2.const (pairBitEnc AffCtxEnc natEnc) natEnc 1
  | k + 1 =>
    let pe := pairBitEnc AffCtxEnc natEnc
    let mCtx := PTM2.fst AffCtxEnc natEnc
    let mN := PTM2.snd AffCtxEnc natEnc
    let mW := (mCtx.comp (PTM2.fst nat2Enc AffBaseEnc)).comp (PTM2.snd natEnc natEnc)
    let mBase := mCtx.comp (PTM2.snd nat2Enc AffBaseEnc)
    let mL := mBase.comp (PTM2.fst natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc))
    let mBits := (mBase.comp (PTM2.snd natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc))).comp
      (PTM2.fst boolListBitEnc BTNEngine.natListBitEnc)
    let mJs := (mBase.comp (PTM2.snd natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc))).comp
      (PTM2.snd boolListBitEnc BTNEngine.natListBitEnc)
    let mAB := (mW.pair mBits).comp (ptmAffineDecodeBlock k)
    let mAk := mAB.comp (PTM2.fst natEnc intBitEnc)
    let mBk := mAB.comp (PTM2.snd natEnc intBitEnc)
    let mJk := (mJs.pair (PTM2.const pe natEnc k)).comp (PTM2.listGetD natEnc 0)
    let mEval := (((mAk.comp ptmNatToInt).pair (mN.comp ptmNatToInt)).comp ptmIntMul |>.pair mBk).comp ptmIntAdd
    let mFac := ((mL.pair mJk).pair mEval).comp ptmSmallRootCoordFactor
    ((ptmAffineProdFactor k).pair mFac).comp PTM2.natMul

private def affAccum (_r : ℕ) (f : ℕ → ℕ) (c : ℕ) (acc : ℕ × List ℕ) : ℕ × List ℕ :=
  if decide (c ≠ 0) && !listMemNat c acc.2 then (acc.1 + f c, c :: acc.2) else acc

private def affFold (r : ℕ) (ctx : (ℕ × ℕ) × (ℕ × (List Bool × List ℕ))) : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | k + 1 =>
    let f := affineProdFactor r ctx.2.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2
    let a1 := affFold r ctx k
    let a2 := affAccum r f (affineCand k 2 ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2) a1
    affAccum r f (affineCand k 3 ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2) a2

private lemma affFold_eq_sumDedupPos (r : ℕ) (ctx : (ℕ × ℕ) × (ℕ × (List Bool × List ℕ)))
    (k : ℕ) :
    (affFold r ctx k).1 =
      sumDedupPos (affineProdFactor r ctx.2.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2)
        (affineCandList k ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2) [] := by
  set f := affineProdFactor r ctx.2.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2
  have hinv : ∀ k, (affFold r ctx k).1 =
      ∑ n ∈ (affineCandList k ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2).toFinset.filter (· ≠ 0), f n ∧
      (∀ n, n ∈ (affFold r ctx k).2 ↔
        n ≠ 0 ∧ n ∈ affineCandList k ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2) := by
    intro k; induction k with
    | zero => simp [affFold, affineCandList]
    | succ k ih =>
      rcases ih with ⟨hsum, hseen⟩
      have hstep : ∀ (v : ℕ) (acc : ℕ × List ℕ) (S : Finset ℕ),
          acc.1 = ∑ n ∈ S, f n → (∀ n, n ∈ acc.2 ↔ n ∈ S) →
          (affAccum r f v acc).1 = ∑ n ∈ (if v ≠ 0 then insert v S else S), f n ∧
          (∀ n, n ∈ (affAccum r f v acc).2 ↔ n ∈ (if v ≠ 0 then insert v S else S)) := by
        intro v acc S h1 h2
        dsimp only [affAccum]
        by_cases hv0 : v = 0
        · simp only [hv0, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨h1, h2⟩
        · have hv : v ≠ 0 := hv0
          simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte]
          by_cases hmem : v ∈ acc.2
          · have hm : listMemNat v acc.2 = true := (listMemNat_eq_true_iff v acc.2).mpr hmem
            have hvS : v ∈ S := (h2 v).mp hmem
            simp only [decide_true, hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.insert_eq_of_mem hvS]; exact ⟨h1, h2⟩
          · have hm : listMemNat v acc.2 = false := by
              cases h : listMemNat v acc.2
              · rfl
              · exact absurd ((listMemNat_eq_true_iff v acc.2).mp h) hmem
            have hvS : v ∉ S := fun h => hmem ((h2 v).mpr h)
            simp only [decide_true, hm, Bool.not_false, Bool.and_true, ↓reduceIte]
            rw [Finset.sum_insert hvS, h1, Nat.add_comm]
            exact ⟨rfl, fun n => by simp [h2]⟩
      set S0 := (affineCandList k ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2).toFinset.filter (· ≠ 0)
      set c2 := affineCand k 2 ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2
      set c3 := affineCand k 3 ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2
      have hseen' : ∀ n, n ∈ (affFold r ctx k).2 ↔ n ∈ S0 := fun n => by
        rw [hseen n]; simp [S0, and_comm]
      have hs1 := hstep c2 (affFold r ctx k) S0 hsum hseen'
      have hs2 := hstep c3 (affAccum r f c2 (affFold r ctx k))
        (if c2 ≠ 0 then insert c2 S0 else S0) hs1.1 hs1.2
      have hset : (if c3 ≠ 0 then insert c3 (if c2 ≠ 0 then insert c2 S0 else S0)
          else if c2 ≠ 0 then insert c2 S0 else S0) =
          (affineCandList (k + 1) ctx.1.1 ctx.1.2 ctx.2.2.1 ctx.2.2.2).toFinset.filter (· ≠ 0) := by
        ext n
        by_cases h3 : c3 = 0 <;> by_cases h2 : c2 = 0
        · simp only [h3, h2, ne_eq, not_true_eq_false, ↓reduceIte, affineCandList,
            mem_filter, List.mem_toFinset, List.mem_cons, S0]
          dsimp only [c2, c3] at h2 h3; rw [h2, h3]; tauto
        · simp only [h3, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            affineCandList, mem_filter, mem_insert, List.mem_toFinset, List.mem_cons, S0]
          dsimp only [c2, c3] at h2 h3; rw [h3]
          constructor
          · rintro (rfl | ⟨hm, hn0⟩)
            · exact ⟨Or.inl rfl, h2⟩
            · exact ⟨Or.inr (Or.inr hm), hn0⟩
          · rintro ⟨rfl | rfl | hm, hn0⟩
            · exact Or.inl rfl
            · exact absurd rfl hn0
            · exact Or.inr ⟨hm, hn0⟩
        · simp only [h3, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            affineCandList, mem_filter, mem_insert, List.mem_toFinset, List.mem_cons, S0]
          dsimp only [c2, c3] at h2 h3; rw [h2]
          constructor
          · rintro (rfl | ⟨hm, hn0⟩)
            · exact ⟨Or.inr (Or.inl rfl), h3⟩
            · exact ⟨Or.inr (Or.inr hm), hn0⟩
          · rintro ⟨rfl | rfl | hm, hn0⟩
            · exact absurd rfl hn0
            · exact Or.inl rfl
            · exact Or.inr ⟨hm, hn0⟩
        · simp only [h3, h2, ne_eq, not_false_eq_true, ↓reduceIte,
            affineCandList, mem_filter, mem_insert, List.mem_toFinset, List.mem_cons, S0]
          dsimp only [c2, c3] at h2 h3
          constructor
          · rintro (rfl | rfl | ⟨hm, hn0⟩)
            · exact ⟨Or.inr (Or.inl rfl), h3⟩
            · exact ⟨Or.inl rfl, h2⟩
            · exact ⟨Or.inr (Or.inr hm), hn0⟩
          · rintro ⟨rfl | rfl | hm, hn0⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hm, hn0⟩)
      dsimp only [affFold]
      refine ⟨by rw [hs2.1, hset], fun n => ?_⟩
      rw [hs2.2 n, hset]; simp [and_comm]
  rw [(hinv k).1, sumDedupPos_nil]

private abbrev AffAccEnc := pairBitEnc natEnc BTNEngine.natListBitEnc
private abbrev AffStepInEnc := pairBitEnc AffCtxEnc (pairBitEnc natEnc AffAccEnc)

private noncomputable def ptmAffAccumStep (r : ℕ) :
    PTM2 AffStepInEnc AffAccEnc
      (fun q => affAccum r (affineProdFactor r q.1.2.1 q.1.1.2 q.1.2.2.1 q.1.2.2.2) q.2.1 q.2.2) :=
  let mCtx := PTM2.fst AffCtxEnc (pairBitEnc natEnc AffAccEnc)
  let mR := PTM2.snd AffCtxEnc (pairBitEnc natEnc AffAccEnc)
  let mCand := mR.comp (PTM2.fst natEnc AffAccEnc)
  let mAcc := mR.comp (PTM2.snd natEnc AffAccEnc)
  let mSum := mAcc.comp (PTM2.fst natEnc BTNEngine.natListBitEnc)
  let mSeen := mAcc.comp (PTM2.snd natEnc BTNEngine.natListBitEnc)
  let mNz := (mCand.comp PTM2.isZero).comp PTM2.boolNot
  let mFresh := ((mCand.pair mSeen).comp ptmListMemNat).comp PTM2.boolNot
  let mTake := (mNz.pair mFresh).comp PTM2.boolAnd
  let mNewSum := (mSum.pair ((mCtx.pair mCand).comp (ptmAffineProdFactor r))).comp PTM2.natAdd
  let mNewSeen := (mCand.pair mSeen).comp (PTM2.listCons natEnc)
  (mTake.cond (mNewSum.pair mNewSeen) mAcc).weaken (fun q => by
    unfold affAccum
    have hnz : (!decide (q.2.1 = 0)) = decide (q.2.1 ≠ 0) := by by_cases h0 : q.2.1 = 0 <;> simp [h0]
    simp only [hnz])

private noncomputable def tmAffAccumStep (r : ℕ) :
    TM2Spec AffStepInEnc AffAccEnc
      (fun q => affAccum r (affineProdFactor r q.1.2.1 q.1.1.2 q.1.2.2.1 q.1.2.2.2) q.2.1 q.2.2) :=
  (ptmAffAccumStep r).spec
private lemma polyTM2_affAccumStep (r : ℕ) : PolyTM2 (tmAffAccumStep r) := (ptmAffAccumStep r).poly
attribute [irreducible] tmAffAccumStep

private noncomputable def ptmAffFold (r : ℕ) :
    (k : ℕ) → PTM2 AffCtxEnc AffAccEnc (fun ctx => affFold r ctx k)
  | 0 => (PTM2.const AffCtxEnc natEnc 0).pair (PTM2.listNil AffCtxEnc natEnc)
  | k + 1 =>
    let mStep : PTM2 AffStepInEnc AffAccEnc _ := ⟨tmAffAccumStep r, polyTM2_affAccumStep r⟩
    let m1 := ptmAffFold r k
    let m2 := ((PTM2.id AffCtxEnc).pair ((ptmAffineCand k 2).pair m1)).comp mStep
    ((PTM2.id AffCtxEnc).pair ((ptmAffineCand k 3).pair m2)).comp mStep

private noncomputable def ptmAffPeelCore (r : ℕ) :
    PTM2 AffBaseEnc natEnc (fun b => smallRootPeelAffine r b.1 b.2.1 b.2.2) :=
  let mBits := (PTM2.snd natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc)).comp
    (PTM2.fst boolListBitEnc BTNEngine.natListBitEnc)
  let mLen := mBits.comp (PTM2.listLength boolBitEnc false)
  let mW := ((mLen.comp (PTM2.subConst r)).pair (PTM2.const AffBaseEnc natEnc (2 * r + 1))).comp PTM2.natDiv
  let mN := ((mBits.pair mW).comp ptmBoolListTake).comp ptmBitsToNatList
  let mCtx := (mN.pair mW).pair (PTM2.id AffBaseEnc)
  ((mCtx.comp (ptmAffFold r r)).comp (PTM2.fst natEnc BTNEngine.natListBitEnc)).weaken (fun b => by
    dsimp only [smallRootPeelAffine, _root_.id]
    exact affFold_eq_sumDedupPos r ((bitsToNatList (b.2.1.take ((b.2.1.length - r) / (2 * r + 1))),
      (b.2.1.length - r) / (2 * r + 1)), b) r)

private noncomputable def tmAffPeelCore (r : ℕ) :
    TM2Spec AffBaseEnc natEnc (fun b => smallRootPeelAffine r b.1 b.2.1 b.2.2) :=
  (ptmAffPeelCore r).spec
private lemma polyTM2_affPeelCore (r : ℕ) : PolyTM2 (tmAffPeelCore r) := (ptmAffPeelCore r).poly
attribute [irreducible] tmAffPeelCore

private noncomputable def tmAffRawToBoolPair :
    TM2Spec (pairBitEnc _root_.id BTNEngine.natListBitEnc)
      (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) _root_.id :=
  let mRaw : PTM2 (fun l : List Bool => l) boolListBitEnc _root_.id :=
    ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
  (((PTM2.fst _root_.id BTNEngine.natListBitEnc).comp mRaw).pair
    (PTM2.snd _root_.id BTNEngine.natListBitEnc)).spec
private lemma polyTM2_affRawToBoolPair : PolyTM2 tmAffRawToBoolPair :=
  let mRaw : PTM2 (fun l : List Bool => l) boolListBitEnc _root_.id :=
    ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
  (((PTM2.fst _root_.id BTNEngine.natListBitEnc).comp mRaw).pair
    (PTM2.snd _root_.id BTNEngine.natListBitEnc)).poly
attribute [irreducible] tmAffRawToBoolPair

private noncomputable def tmAffGetM (r : ℕ) :
    TM2Spec (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) natEnc
      (fun q => (q.1.length - r) / (2 * r + 1) - 1) :=
  let pe := pairBitEnc boolListBitEnc BTNEngine.natListBitEnc
  let mLen := (PTM2.fst boolListBitEnc BTNEngine.natListBitEnc).comp (PTM2.listLength boolBitEnc false)
  let mW := ((mLen.comp (PTM2.subConst r)).pair (PTM2.const pe natEnc (2 * r + 1))).comp PTM2.natDiv
  (mW.comp (PTM2.subConst 1)).spec
private lemma polyTM2_affGetM (r : ℕ) : PolyTM2 (tmAffGetM r) :=
  let pe := pairBitEnc boolListBitEnc BTNEngine.natListBitEnc
  let mLen := (PTM2.fst boolListBitEnc BTNEngine.natListBitEnc).comp (PTM2.listLength boolBitEnc false)
  let mW := ((mLen.comp (PTM2.subConst r)).pair (PTM2.const pe natEnc (2 * r + 1))).comp PTM2.natDiv
  (mW.comp (PTM2.subConst 1)).poly
attribute [irreducible] tmAffGetM

private noncomputable def tmAffPeelRaw (r : ℕ) :
    TM2Spec (pairBitEnc _root_.id BTNEngine.natListBitEnc) natEnc
      (fun q => smallRootPeelAffine r (lcmRange ((q.1.length - r) / (2 * r + 1) - 1)) q.1 q.2) :=
  TM2Spec.comp tmAffRawToBoolPair
    (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp (tmAffGetM r) tmLcmRange)
        (TM2Spec.id (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc)))
      (tmAffPeelCore r))

/-- **Deterministic `FinTM2` affine small-root peeling (`S_0` of Lemma 11)**:
on `encodeCoupledEvalInput p`, computes the exact `(L_M x.M)^r`-scaled integer numerator
`smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j)` in `poly(x.M)` bit time
and working space. -/
noncomputable def tmSmallRootPeelAffine (r : ℕ) (_hr : 1 ≤ r) :
    TM2Spec (encodeCoupledEvalInput (r := r)) natEnc
      (fun p => smallRootPeelAffine r (L_M p.val.1.M) (encodeAffineSpec p.val.1) (List.ofFn p.val.2)) :=
  (tmAffPeelRaw r).pullback (fun p => (encodeAffineSpec p.val.1, List.ofFn p.val.2))
    (fun _ => rfl)
    (fun p => by
      have hM : ((encodeAffineSpec p.val.1).length - r) / (2 * r + 1) - 1 = p.val.1.M :=
        affineLenToM_eq r p.val.1
      simp only [hM]; rfl)

theorem tmSmallRootPeelAffine_poly (r : ℕ) (hr : 1 ≤ r) :
    ∃ C d : ℕ, ∀ p : CoupledEvalInput r,
      (tmSmallRootPeelAffine r hr).timeOf p ≤ C * p.val.1.M ^ d ∧
      (tmSmallRootPeelAffine r hr).spaceOf p ≤ C * p.val.1.M ^ d := by
  rcases polyTM2_affRawToBoolPair with ⟨Cr, dr, hCr⟩
  rcases polyTM2_affGetM r with ⟨Cm, dm, hCm⟩
  rcases polyTM2_affPeelCore r with ⟨Cc, dc, hCc⟩
  set B := 40 * r + 40
  set D := max (max dr (max dm dc)) 4
  set K := 400 * (Cr + 1) * B ^ D + 400 * (Cm + 1) * B ^ D + 400 * (Cc + 1) * B ^ D + 10 ^ 21
  refine ⟨K, D, fun p => ?_⟩
  set x := p.val.1
  set M := x.M
  set q := (encodeAffineSpec x, List.ofFn p.val.2)
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hD4 : 4 ≤ D := le_max_right _ _
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ D)
  have hM4 : M ^ 4 ≤ M ^ D := Nat.pow_le_pow_right hM1 hD4
  have hM_eq : (q.1.length - r) / (2 * r + 1) - 1 = M := affineLenToM_eq r x
  have hRawL : (pairBitEnc _root_.id BTNEngine.natListBitEnc q).length ≤ (6 * r + 4) * M + 8 * r + 4 :=
    encodeCoupledEvalInput_length_le p
  have hRawL' : (pairBitEnc _root_.id BTNEngine.natListBitEnc q).length + 1 ≤ B * M := by
    dsimp only [B]; nlinarith only [hRawL, hM3]
  have hBitsLen : (boolListBitEnc (encodeAffineSpec x)).length = 4 * ((2 * r + 1) * (M + 1) + r) := by
    rw [boolListBitEnc_length_eq, encodeAffineSpec_length]
  have hJsLen : (BTNEngine.natListBitEnc (List.ofFn p.val.2)).length ≤ (2 * r + 2) * M + 2 * r + 2 := by
    have h1 := encodeCoupledEvalInput_length_le p
    have h2 : (encodeCoupledEvalInput p).length = 2 * (encodeAffineSpec x).length + 2 +
        (BTNEngine.natListBitEnc (List.ofFn p.val.2)).length := pairBitEnc_length _ _ _
    have h3 := encodeAffineSpec_length x
    nlinarith only [h1, h2, h3]
  have hBoolL : (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc q).length ≤ (18 * r + 10) * M + 26 * r + 12 := by
    rw [pairBitEnc_length]; dsimp only [q]; nlinarith only [hBitsLen, hJsLen]
  have hBoolL' : (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc q).length + 1 ≤ B * M := by
    dsimp only [B]; nlinarith only [hBoolL, hM3]
  have hLL : (natEnc (lcmRange M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hMidL : (AffBaseEnc (lcmRange M, q)).length ≤ (18 * r + 14) * M + 26 * r + 16 := by
    change (pairBitEnc natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) (lcmRange M, q)).length ≤ _
    rw [pairBitEnc_length]; dsimp only; nlinarith only [hBoolL, hLL]
  have hMidL' : (AffBaseEnc (lcmRange M, q)).length + 1 ≤ B * M := by
    dsimp only [B]; nlinarith only [hMidL, hM3]
  have hBM1 : 1 ≤ B * M := by dsimp only [B]; nlinarith only [hM3]
  have hPowR : ((pairBitEnc _root_.id BTNEngine.natListBitEnc q).length + 1) ^ dr ≤ B ^ D * M ^ D := by
    calc _ ≤ (B * M) ^ dr := Nat.pow_le_pow_left hRawL' dr
      _ ≤ (B * M) ^ D := Nat.pow_le_pow_right hBM1 (by dsimp only [D]; omega)
      _ = B ^ D * M ^ D := Nat.mul_pow B M D
  have hPowM : ((pairBitEnc boolListBitEnc BTNEngine.natListBitEnc q).length + 1) ^ dm ≤ B ^ D * M ^ D := by
    calc _ ≤ (B * M) ^ dm := Nat.pow_le_pow_left hBoolL' dm
      _ ≤ (B * M) ^ D := Nat.pow_le_pow_right hBM1 (by dsimp only [D]; omega)
      _ = B ^ D * M ^ D := Nat.mul_pow B M D
  have hPowC : ((AffBaseEnc (lcmRange M, q)).length + 1) ^ dc ≤ B ^ D * M ^ D := by
    calc _ ≤ (B * M) ^ dc := Nat.pow_le_pow_left hMidL' dc
      _ ≤ (B * M) ^ D := Nat.pow_le_pow_right hBM1 (by dsimp only [D]; omega)
      _ = B ^ D * M ^ D := Nat.mul_pow B M D
  have hRaw_t : tmAffRawToBoolPair.timeOf q ≤ Cr * (B ^ D * M ^ D) :=
    le_trans (hCr q).1 (Nat.mul_le_mul_left Cr hPowR)
  have hRaw_s : tmAffRawToBoolPair.spaceOf q ≤ Cr * (B ^ D * M ^ D) :=
    le_trans (hCr q).2 (Nat.mul_le_mul_left Cr hPowR)
  have hGetM_t : (tmAffGetM r).timeOf q ≤ Cm * (B ^ D * M ^ D) :=
    le_trans (hCm q).1 (Nat.mul_le_mul_left Cm hPowM)
  have hGetM_s : (tmAffGetM r).spaceOf q ≤ Cm * (B ^ D * M ^ D) :=
    le_trans (hCm q).2 (Nat.mul_le_mul_left Cm hPowM)
  have hCore_t : (tmAffPeelCore r).timeOf (lcmRange M, q) ≤ Cc * (B ^ D * M ^ D) :=
    le_trans (hCc (lcmRange M, q)).1 (Nat.mul_le_mul_left Cc hPowC)
  have hCore_s : (tmAffPeelCore r).spaceOf (lcmRange M, q) ≤ Cc * (B ^ D * M ^ D) :=
    le_trans (hCc (lcmRange M, q)).2 (Nat.mul_le_mul_left Cc hPowC)
  have hOutS : (natEnc (smallRootPeelAffine r (lcmRange M) q.1 q.2)).length ≤
      (tmAffPeelCore r).spaceOf (lcmRange M, q) :=
    tm2Spec_output_length_le_spaceOf (tmAffPeelCore r) (lcmRange M, q)
  have hLcm := tmLcmRange_cost M
  have hM1p4 : (M + 1) ^ 4 ≤ 16 * M ^ D := by
    calc (M + 1) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * M ^ 4 := by ring
      _ ≤ 16 * M ^ D := Nat.mul_le_mul_left 16 hM4
  have hLcm_t : tmLcmRange.timeOf M ≤ 4 * 10 ^ 19 * M ^ D := by
    have h1 : 1 ≤ M ^ D := one_le_pow₀ hM1
    nlinarith only [hLcm.1, hM1p4, h1]
  have hLcm_s : tmLcmRange.spaceOf M ≤ 2 * 10 ^ 8 * M ^ D := by
    have h1 : 1 ≤ M ^ D := one_le_pow₀ hM1
    nlinarith only [hLcm.2, hMD, h1]
  have hBM : B * M ≤ B ^ D * M ^ D := by
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hBD : B ≤ B ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hB1 (by omega : 1 ≤ D)
    exact Nat.mul_le_mul hBD hMD
  have hMLen : (natEnc M).length ≤ B * M := by
    have := natEnc_length_le_self M; dsimp only [B]; nlinarith only [this, hM3]
  have hLLBM : (natEnc (lcmRange M)).length ≤ B * M := by
    dsimp only [B]; nlinarith only [hLL, hM3]
  have hMidBM : (pairBitEnc natEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) (lcmRange M, q)).length + 1 ≤
      B * M := hMidL'
  let mLcm := TM2Spec.comp (tmAffGetM r) tmLcmRange
  let mPair := TM2Spec.pair mLcm (TM2Spec.id (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc))
  let mMid := TM2Spec.comp mPair (tmAffPeelCore r)
  have hLcmComp_t : mLcm.timeOf q ≤ 2 * (Cm * (B ^ D * M ^ D)) + 8 * 10 ^ 19 * M ^ D + 20 * (B ^ D * M ^ D) := by
    have ht := tm2Spec_comp_timeOf (tmAffGetM r) tmLcmRange q
    rw [hM_eq] at ht; exact le_trans (le_of_eq ht) (by omega)
  have hLcmComp_s : mLcm.spaceOf q ≤ Cm * (B ^ D * M ^ D) + 2 * 10 ^ 8 * M ^ D + 10 * (B ^ D * M ^ D) := by
    have hs := tm2Spec_comp_spaceOf_le (tmAffGetM r) tmLcmRange q
    rw [hM_eq] at hs; exact le_trans hs (by omega)
  have hPair_t : mPair.timeOf q ≤ 4 * (Cm * (B ^ D * M ^ D)) + 16 * 10 ^ 19 * M ^ D + 100 * (B ^ D * M ^ D) := by
    have ht := tm2Spec_pair_timeOf mLcm (TM2Spec.id (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc)) q
    rw [tm2Spec_id_timeOf, hM_eq] at ht; exact le_trans (le_of_eq ht) (by omega)
  have hPair_s : mPair.spaceOf q ≤ Cm * (B ^ D * M ^ D) + 2 * 10 ^ 8 * M ^ D + 30 * (B ^ D * M ^ D) := by
    have hs := tm2Spec_pair_spaceOf_le mLcm (TM2Spec.id (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc)) q
    rw [tm2Spec_id_spaceOf, hM_eq] at hs; exact le_trans hs (by omega)
  have hMid_t : mMid.timeOf q ≤ 8 * (Cm * (B ^ D * M ^ D)) + 6 * (Cc * (B ^ D * M ^ D)) +
      32 * 10 ^ 19 * M ^ D + 250 * (B ^ D * M ^ D) := by
    have ht := tm2Spec_comp_timeOf mPair (tmAffPeelCore r) q
    dsimp only [_root_.id] at ht; rw [hM_eq] at ht; exact le_trans (le_of_eq ht) (by omega)
  have hMid_s : mMid.spaceOf q ≤ Cm * (B ^ D * M ^ D) + 3 * (Cc * (B ^ D * M ^ D)) +
      2 * 10 ^ 8 * M ^ D + 50 * (B ^ D * M ^ D) := by
    have hs := tm2Spec_comp_spaceOf_le mPair (tmAffPeelCore r) q
    dsimp only [_root_.id] at hs; rw [hM_eq] at hs; exact le_trans hs (by omega)
  have hKeq : K * M ^ D = 400 * (Cr * (B ^ D * M ^ D)) + 400 * (Cm * (B ^ D * M ^ D)) +
      400 * (Cc * (B ^ D * M ^ D)) + 1200 * (B ^ D * M ^ D) + 10 ^ 21 * M ^ D := by dsimp only [K]; ring
  change (TM2Spec.comp tmAffRawToBoolPair mMid).timeOf q ≤ K * M ^ D ∧
    (TM2Spec.comp tmAffRawToBoolPair mMid).spaceOf q ≤ K * M ^ D
  constructor
  · have ht := tm2Spec_comp_timeOf tmAffRawToBoolPair mMid q
    dsimp only [_root_.id] at ht; rw [hM_eq] at ht; exact le_trans (le_of_eq ht) (by omega)
  · have hs := tm2Spec_comp_spaceOf_le tmAffRawToBoolPair mMid q
    dsimp only [_root_.id] at hs; rw [hM_eq] at hs; exact le_trans hs (by omega)

attribute [irreducible] tmSmallRootPeelAffine

end PrimeDirichletTM2.TM2.AffineCounting
