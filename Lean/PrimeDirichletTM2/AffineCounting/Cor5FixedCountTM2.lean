import PrimeDirichletTM2.AffineCounting.Cor4PiAPTM2

/-!
# Fixed-Form Affine Counter & Reusable Binary Search Lemmas (`Cor5FixedCountTM2`)

Provides:
1. Reusable monotonic prefix binary search lemmas (`binSearchMeas`, `binSearchMeas_left_lt`,
   `binSearchMeas_right_lt`, `card_filter_Icc_eq_iff`, `binSearch_natFind_eq`) shared by
   Corollaries 5 and 6.
2. `FixedQuery`, `mkFixedAffineSpec`, and the subexponential `TM2Spec` counter `tmFixedCount`
   evaluating `piAffineFixed a b n` for any `1 ≤ n ≤ 2 * x.N`.
3. **Corollary 5, Conjunct 1 (`corollary5_count_of_theorem3`)**: `FinTM2` with `TM2IODiscipline`
   computing `piAffineFixed a b x.N` on `encodeNatGe2`.
-/

open Turing Computability StateTransition BigOperators Finset
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Reusable Monotonic Prefix Binary Search Lemmas -/

/-- Logarithmic binary search termination measure `0` when `hi ≤ lo`, else `⌊log₂(hi - lo)⌋ + 1`. -/
def binSearchMeas (lo hi : ℕ) : ℕ :=
  if hi ≤ lo then 0 else Nat.log 2 (hi - lo) + 1

lemma binSearchMeas_le_of_lt_two_pow {lo hi M : ℕ} (h : hi - lo < 2 ^ M) :
    binSearchMeas lo hi ≤ M := by
  unfold binSearchMeas
  split_ifs with hle
  · omega
  · have hpos : 0 < hi - lo := by omega
    have hlog : Nat.log 2 (hi - lo) < M := (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').mpr h
    omega

lemma binSearchMeas_left_lt {lo hi : ℕ} (h : lo < hi) :
    binSearchMeas lo ((lo + hi) / 2) < binSearchMeas lo hi := by
  have h1 : ¬ (hi ≤ lo) := by omega
  unfold binSearchMeas
  simp only [h1, ↓reduceIte]
  split_ifs with hle
  · omega
  · have hd : 2 ≤ hi - lo := by omega
    have hdiv : (lo + hi) / 2 - lo = (hi - lo) / 2 := by omega
    rw [hdiv, Nat.log_div_base]
    have hlg : 1 ≤ Nat.log 2 (hi - lo) := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega : hi - lo ≠ 0)]
      simpa using hd
    omega

lemma binSearchMeas_right_lt {lo hi : ℕ} (h : lo < hi) :
    binSearchMeas ((lo + hi) / 2 + 1) hi < binSearchMeas lo hi := by
  have h1 : ¬ (hi ≤ lo) := by omega
  unfold binSearchMeas
  simp only [h1, ↓reduceIte]
  split_ifs with hle
  · omega
  · have hd : 2 ≤ hi - lo := by omega
    have hle_div : hi - ((lo + hi) / 2 + 1) ≤ (hi - lo) / 2 := by omega
    have hmono := Nat.log_mono_right (b := 2) hle_div
    rw [Nat.log_div_base] at hmono
    have hlg : 1 ≤ Nat.log 2 (hi - lo) := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega : hi - lo ≠ 0)]
      simpa using hd
    omega

lemma card_filter_Icc_eq_iff {lo0 a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (ha : lo0 ≤ a + 1) (hab : a ≤ b) :
    ((Finset.Icc lo0 a).filter P).card = ((Finset.Icc lo0 b).filter P).card ↔
      ∀ n, a < n → n ≤ b → ¬ P n := by
  have hdisj : (Finset.Icc lo0 b).filter P =
      (Finset.Icc lo0 a).filter P ∪ (Finset.Icc (a + 1) b).filter P := by
    ext n; simp only [mem_filter, mem_union, mem_Icc]
    by_cases hP : P n
    · simp only [hP, and_true]; omega
    · simp only [hP, and_false, or_self]
  have hd : Disjoint ((Finset.Icc lo0 a).filter P) ((Finset.Icc (a + 1) b).filter P) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [mem_filter, mem_Icc] at h1 h2; omega
  rw [hdisj, Finset.card_union_of_disjoint hd]
  constructor
  · intro heq n hn1 hn2 hPn
    have h0 : ((Finset.Icc (a + 1) b).filter P).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (x := n) (mem_Icc.mpr ⟨by omega, hn2⟩) hPn
  · intro hnone
    have h0 : ((Finset.Icc (a + 1) b).filter P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn; exact hnone n (by have := (mem_Icc.mp hn).1; omega) (mem_Icc.mp hn).2
    omega

lemma binSearch_natFind_eq {lo0 A B p : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hlo0 : lo0 ≤ A) (hA1 : 1 ≤ A) (hpA : A ≤ p) (hpB : p ≤ B)
    (heq : ((Finset.Icc lo0 (A - 1)).filter P).card = ((Finset.Icc lo0 (p - 1)).filter P).card)
    (hlt : ((Finset.Icc lo0 (p - 1)).filter P).card < ((Finset.Icc lo0 p).filter P).card)
    (hex : ∃ n, A ≤ n ∧ n ≤ B ∧ P n) :
    p = Nat.find hex := by
  symm
  rw [Nat.find_eq_iff]
  have hPp : P p := by
    by_contra hnot
    have heq' := (card_filter_Icc_eq_iff (lo0 := lo0) (a := p - 1) (b := p) P (by omega) (by omega)).mpr
      (fun n hn1 hn2 => by
        have hnp : n = p := by omega
        rw [hnp]; exact hnot)
    omega
  refine ⟨⟨hpA, hpB, hPp⟩, fun m hm ⟨hmA, _, hmP⟩ => ?_⟩
  have hnone := (card_filter_Icc_eq_iff (lo0 := lo0) (a := A - 1) (b := p - 1) P (by omega) (by omega)).mp heq
  exact hnone m (by omega) (by omega) hmP

/-! ## Section 2: Fixed-Form `AffineSpec` Embedding & Subexponential Counter -/

/-- Constant bit-length shift ensuring `a_i n + |b_i| ≤ 2^(x.M + fixedShift a b)` for all
`1 ≤ n ≤ 2 * x.N`. -/
def fixedShift {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) : ℕ :=
  (Finset.univ.sup fun i => bitLen (a i + (b i).natAbs + 1)) + 3

/-- Valid fixed-form query `(x, n)` with `1 ≤ n ≤ 2 * x.N`. -/
abbrev FixedQuery := { p : NatGe2 × ℕ // 1 ≤ p.2 ∧ p.2 ≤ 2 * p.1.N }

/-- Encoding of `FixedQuery` over `Bool`. -/
def fixedQueryEnc (q : FixedQuery) : List Bool :=
  pairBitEnc boolListBitEnc natEnc (encodeNatGe2 q.val.1, q.val.2)

lemma natGe2_N_lt_two_pow (x : NatGe2) : x.N < 2 ^ x.M :=
  lt_of_lt_of_le (lt_two_pow_bitLen x.N) (Nat.pow_le_pow_right (by decide) (le_max_right 3 _))

lemma fixedQueryEnc_length_le (q : FixedQuery) :
    (fixedQueryEnc q).length ≤ 10 * q.val.1.M + 10 := by
  have hN := natGe2_N_lt_two_pow q.val.1
  have hn : q.val.2 ≤ 2 ^ (q.val.1.M + 1) := by
    have h2 : 2 * q.val.1.N ≤ 2 ^ (q.val.1.M + 1) := by rw [pow_succ']; omega
    exact le_trans q.property.2 h2
  have hnL := natEnc_length_le_of_le_two_pow hn
  have hrw : (encodeNatGe2 q.val.1).length = q.val.1.M := by simp [encodeNatGe2, fixedWidthBits]
  simp only [fixedQueryEnc, pairBitEnc_length, boolListBitEnc_length_eq, hrw]
  omega

/-- Embed `(x, n)` into `AffineSpec r` at bit-length `x.M + fixedShift a b`. -/
def mkFixedAffineSpec {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ)
    (q : FixedQuery) : AffineSpec r where
  a := a
  ha_pos := ha
  b := b
  N := q.val.2
  hN_pos := q.property.1
  M := q.val.1.M + fixedShift a b
  hM_ge := by have : 3 ≤ q.val.1.M := le_max_left 3 _; omega
  hbound := by
    intro i
    have hN := natGe2_N_lt_two_pow q.val.1
    have hn : q.val.2 ≤ 2 ^ (q.val.1.M + 1) := by
      have h2 : 2 * q.val.1.N ≤ 2 ^ (q.val.1.M + 1) := by rw [pow_succ']; omega
      exact le_trans q.property.2 h2
    have hbi : a i + (b i).natAbs + 1 < 2 ^ (fixedShift a b - 3) := by
      have h1 : a i + (b i).natAbs + 1 < 2 ^ bitLen (a i + (b i).natAbs + 1) := lt_two_pow_bitLen _
      have h2 : bitLen (a i + (b i).natAbs + 1) ≤ fixedShift a b - 3 := by
        unfold fixedShift
        have hsup : bitLen (a i + (b i).natAbs + 1) ≤
            Finset.univ.sup (fun j => bitLen (a j + (b j).natAbs + 1)) :=
          Finset.le_sup (f := fun j => bitLen (a j + (b j).natAbs + 1)) (Finset.mem_univ i)
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    have hnat : a i * q.val.2 + (b i).natAbs ≤ 2 ^ (q.val.1.M + fixedShift a b) := by
      have h1 : a i * q.val.2 + (b i).natAbs ≤ (a i + (b i).natAbs + 1) * 2 ^ (q.val.1.M + 1) := by
        have h2 : a i * q.val.2 ≤ a i * 2 ^ (q.val.1.M + 1) := Nat.mul_le_mul_left _ hn
        have h3 : 1 ≤ 2 ^ (q.val.1.M + 1) := Nat.one_le_two_pow
        have h4 : (b i).natAbs ≤ (b i).natAbs * 2 ^ (q.val.1.M + 1) := Nat.le_mul_of_pos_right _ h3
        have hr : (a i + (b i).natAbs + 1) * 2 ^ (q.val.1.M + 1) =
            a i * 2 ^ (q.val.1.M + 1) + (b i).natAbs * 2 ^ (q.val.1.M + 1) + 2 ^ (q.val.1.M + 1) := by ring
        omega
      have h5 : (a i + (b i).natAbs + 1) * 2 ^ (q.val.1.M + 1) ≤
          2 ^ (fixedShift a b - 3) * 2 ^ (q.val.1.M + 1) :=
        Nat.mul_le_mul_right _ (le_of_lt hbi)
      have h6 : 2 ^ (fixedShift a b - 3) * 2 ^ (q.val.1.M + 1) ≤ 2 ^ (q.val.1.M + fixedShift a b) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold fixedShift; omega)
      exact le_trans h1 (le_trans h5 h6)
    have habs : |b i| = ((b i).natAbs : ℤ) := Int.abs_eq_natAbs (b i)
    rw [habs]
    exact_mod_cast hnat

lemma piAffine_mkFixedAffineSpec {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ) (q : FixedQuery) :
    piAffine (mkFixedAffineSpec a ha b q) = piAffineFixed a b q.val.2 := rfl

lemma piAffineFixed_le_n {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (n : ℕ) :
    piAffineFixed a b n ≤ n := by
  unfold piAffineFixed
  calc (Finset.filter _ (Finset.Icc 1 n)).card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

private noncomputable def ptmEncodeFormsList {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :
    (l : List (Fin r)) → PTM2 boolListBitEnc boolListBitEnc
      (fun w => l.flatMap fun i =>
        fixedWidthBits w.length (a i) ++ [decide (b i < 0)] ++ fixedWidthBits w.length (b i).natAbs)
  | [] => (PTM2.listNil boolListBitEnc boolBitEnc).weaken (fun _ => rfl)
  | i :: rest =>
    let mId := PTM2.id boolListBitEnc
    let mA := (mId.pair (PTM2.const boolListBitEnc natEnc (a i))).comp ptmFixedWidthBitsLen
    let mSgn := PTM2.const boolListBitEnc boolBitEnc (decide (b i < 0))
    let mB := (mId.pair (PTM2.const boolListBitEnc natEnc (b i).natAbs)).comp ptmFixedWidthBitsLen
    let mHead := (mA.pair ((mSgn.pair mB).comp (PTM2.listCons boolBitEnc))).comp (PTM2.listAppend boolBitEnc false)
    ((mHead.pair (ptmEncodeFormsList a b rest)).comp (PTM2.listAppend boolBitEnc false)).weaken
      (fun w => by simp [List.append_assoc])

private noncomputable def ptmFixedToAffBits {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :
    PTM2 (pairBitEnc boolListBitEnc natEnc) (fun l : List Bool => l)
      (fun p =>
        let w := (List.replicate (fixedShift a b + 1) false ++ p.1).length
        fixedWidthBits w p.2 ++
          (List.finRange r).flatMap fun i =>
            fixedWidthBits w (a i) ++ [decide (b i < 0)] ++ fixedWidthBits w (b i).natAbs) :=
  let mW := (PTM2.fst boolListBitEnc natEnc).comp (ptmPrependFalses (fixedShift a b + 1))
  let mN := PTM2.snd boolListBitEnc natEnc
  let mBitsN := (mW.pair mN).comp ptmFixedWidthBitsLen
  let mForms := mW.comp (ptmEncodeFormsList a b (List.finRange r))
  (((mBitsN.pair mForms).comp (PTM2.listAppend boolBitEnc false)).comp ptmBoolListToRaw).weaken
    (fun _ => rfl)

private noncomputable def tmFixedToAffBitsRaw {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :=
  (ptmFixedToAffBits a b).spec
private lemma polyTM2_fixedToAffBitsRaw {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :
    PolyTM2 (tmFixedToAffBitsRaw a b) := (ptmFixedToAffBits a b).poly
attribute [irreducible] tmFixedToAffBitsRaw

private noncomputable def tmFixedToAffSpec {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ) :
    TM2Spec fixedQueryEnc (encodeAffineSpec (r := r)) (mkFixedAffineSpec a ha b) :=
  (tmFixedToAffBitsRaw a b).pullback (fun q : FixedQuery => (encodeNatGe2 q.val.1, q.val.2))
    (fun _ => rfl)
    (fun q => by
      have hw : (List.replicate (fixedShift a b + 1) false ++ encodeNatGe2 q.val.1).length =
          (mkFixedAffineSpec a ha b q).M + 1 := by
        simp [encodeNatGe2, fixedWidthBits, mkFixedAffineSpec]; omega
      unfold encodeAffineSpec
      dsimp only [mkFixedAffineSpec] at hw ⊢
      rw [hw]; rfl)

private lemma tmFixedToAffSpec_poly {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ) :
    ∃ C d : ℕ, ∀ q : FixedQuery,
      (tmFixedToAffSpec a ha b).timeOf q ≤ C * q.val.1.M ^ d ∧
      (tmFixedToAffSpec a ha b).spaceOf q ≤ C * q.val.1.M ^ d := by
  rcases polyTM2_fixedToAffBitsRaw a b with ⟨C0, d0, hC0⟩
  set D := max d0 1
  refine ⟨(C0 + 1) * 20 ^ D, D, fun q => ?_⟩
  have hM3 : 3 ≤ q.val.1.M := le_max_left 3 _
  have hL : (pairBitEnc boolListBitEnc natEnc (encodeNatGe2 q.val.1, q.val.2)).length + 1 ≤ 20 * q.val.1.M := by
    have h := fixedQueryEnc_length_le q; unfold fixedQueryEnc at h; omega
  have hp : ((pairBitEnc boolListBitEnc natEnc (encodeNatGe2 q.val.1, q.val.2)).length + 1) ^ d0 ≤
      20 ^ D * q.val.1.M ^ D := by
    calc _ ≤ (20 * q.val.1.M) ^ d0 := Nat.pow_le_pow_left hL d0
      _ ≤ (20 * q.val.1.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 20 ^ D * q.val.1.M ^ D := Nat.mul_pow 20 _ D
  have hc : C0 * (20 ^ D * q.val.1.M ^ D) ≤ (C0 + 1) * 20 ^ D * q.val.1.M ^ D := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact ⟨le_trans (hC0 _).1 (le_trans (Nat.mul_le_mul_left _ hp) hc),
         le_trans (hC0 _).2 (le_trans (Nat.mul_le_mul_left _ hp) hc)⟩

attribute [irreducible] tmFixedToAffSpec

/-- Subexponential `TM2Spec` computing `piAffineFixed a b q.val.2` on `FixedQuery`. -/
noncomputable def tmFixedCount {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm) :
    TM2Spec fixedQueryEnc natEnc (fun q : FixedQuery => piAffineFixed a b q.val.2) :=
  (TM2Spec.comp (tmFixedToAffSpec a ha b) (tmPiAffineFromThm3 M₁ hIO)).weaken
    (piAffine_mkFixedAffineSpec a ha b) _ _ (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmFixedCount_bounds {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    let c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
    ∃ A_t d_t A_s d_s' : ℕ, ∀ q : FixedQuery,
      ((tmFixedCount a ha b M₁ hIO).timeOf q : ℝ) ≤ (A_t : ℝ) * (q.val.1.M : ℝ) ^ d_t *
        (2 : ℝ) ^ (c' * (q.val.1.M : ℝ) / Real.sqrt (Real.log (q.val.1.M : ℝ))) ∧
      (tmFixedCount a ha b M₁ hIO).spaceOf q ≤ A_s * q.val.1.M ^ d_s' := by
  intro c'
  obtain ⟨As1, ds1, _, hAffB⟩ := tmPiAffineFromThm3_bounds hr M₁ hIO hCt hCs hB
  obtain ⟨Ce, de, hCe⟩ := tmFixedToAffSpec_poly a ha b
  set sh := fixedShift a b
  set D := max (max de ds1) 1
  set KaffS := As1 * (sh + 1) ^ D
  set K := 10 * (Ce + KaffS + 5 * r * (sh + 2) + 100)
  refine ⟨K, D, K, D, fun q => ?_⟩
  set M := q.val.1.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have h1D : 1 ≤ M ^ D := one_le_pow₀ hM1
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max de ds1) 1)
  have hshM : M + sh ≤ (sh + 1) * M := by nlinarith only [hM1]
  have hInL : (fixedQueryEnc q).length ≤ 10 * M + 10 := fixedQueryEnc_length_le q
  have hAffL : (encodeAffineSpec (mkFixedAffineSpec a ha b q)).length ≤ (5 * r + 4) * (sh + 1) * M := by
    have h1 := encodeAffineSpec_length (mkFixedAffineSpec a ha b q)
    change (encodeAffineSpec (mkFixedAffineSpec a ha b q)).length = (2 * r + 1) * (M + sh + 1) + r at h1
    have h2 : M + sh + 1 ≤ 2 * (sh + 1) * M := by
      have : 2 * (sh + 1) * M = (sh + 1) * M + sh * M + M := by ring
      omega
    have h3 : (2 * r + 1) * (M + sh + 1) ≤ (2 * r + 1) * (2 * (sh + 1) * M) := Nat.mul_le_mul_left _ h2
    have h4 : (5 * r + 4) * (sh + 1) * M =
        (2 * r + 1) * (2 * (sh + 1) * M) + r * ((sh + 1) * M) + 2 * (sh + 1) * M := by ring
    have h5 : r ≤ r * ((sh + 1) * M) := Nat.le_mul_of_pos_right r (Nat.mul_pos (Nat.succ_pos _) hM1)
    omega
  have hOutL : (natEnc (piAffineFixed a b q.val.2)).length ≤ M + 2 := by
    have hN : q.val.1.N < 2 ^ M := natGe2_N_lt_two_pow q.val.1
    have h1 : piAffineFixed a b q.val.2 ≤ 2 ^ (M + 1) := by
      have h2 := piAffineFixed_le_n a b q.val.2
      have h3 : 2 * q.val.1.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
      exact le_trans h2 (le_trans q.property.2 h3)
    exact natEnc_length_le_of_le_two_pow h1
  have hCe' : (tmFixedToAffSpec a ha b).timeOf q ≤ Ce * M ^ D ∧
      (tmFixedToAffSpec a ha b).spaceOf q ≤ Ce * M ^ D :=
    ⟨le_trans (hCe q).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _)))),
     le_trans (hCe q).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))⟩
  have hAff := hAffB (mkFixedAffineSpec a ha b q)
  have hAffT : ((tmPiAffineFromThm3 M₁ hIO).timeOf (mkFixedAffineSpec a ha b q) : ℝ) ≤
      (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    le_trans hAff.1 (subexp_shift_le hCt sh hM2)
  have hAffS : (tmPiAffineFromThm3 M₁ hIO).spaceOf (mkFixedAffineSpec a ha b q) ≤ KaffS * M ^ D := by
    have hp : (M + sh) ^ ds1 ≤ (sh + 1) ^ D * M ^ D := by
      calc _ ≤ ((sh + 1) * M) ^ ds1 := Nat.pow_le_pow_left hshM ds1
        _ ≤ ((sh + 1) * M) ^ D := Nat.pow_le_pow_right (by nlinarith only [hM1]) (le_trans (le_max_right _ _) (le_max_left _ _))
        _ = (sh + 1) ^ D * M ^ D := Nat.mul_pow _ M D
    calc _ ≤ As1 * ((sh + 1) ^ D * M ^ D) := le_trans hAff.2 (Nat.mul_le_mul_left _ hp)
      _ = KaffS * M ^ D := by dsimp only [KaffS]; ring
  have hEqT : (tmFixedCount a ha b M₁ hIO).timeOf q =
      (TM2Spec.comp (tmFixedToAffSpec a ha b) (tmPiAffineFromThm3 M₁ hIO)).timeOf q := rfl
  have hEqS : (tmFixedCount a ha b M₁ hIO).spaceOf q =
      (TM2Spec.comp (tmFixedToAffSpec a ha b) (tmPiAffineFromThm3 M₁ hIO)).spaceOf q := rfl
  rw [hEqT, hEqS]
  have hLinN : 4 * (fixedQueryEnc q).length + 4 * (encodeAffineSpec (mkFixedAffineSpec a ha b q)).length +
      4 * (natEnc (piAffineFixed a b q.val.2)).length + 18 ≤ (50 * r * (sh + 2) + 200) * M ^ D := by
    have h1 : 4 * (10 * M + 10) + 4 * ((5 * r + 4) * (sh + 1) * M) + 4 * (M + 2) + 18 ≤
        (50 * r * (sh + 2) + 200) * M := by
      have hrm : 16 * (sh + 1) * M ≤ 16 * r * (sh + 1) * M := by
        have : 16 * (sh + 1) ≤ 16 * r * (sh + 1) := by nlinarith only [hr]
        exact Nat.mul_le_mul_right M this
      have hring1 : 4 * ((5 * r + 4) * (sh + 1) * M) = 20 * r * (sh + 1) * M + 16 * (sh + 1) * M := by ring
      have hring2 : (50 * r * (sh + 2) + 200) * M =
          20 * r * (sh + 1) * M + 16 * r * (sh + 1) * M + 14 * r * (sh + 1) * M + 50 * r * M + 200 * M := by ring
      omega
    exact le_trans (by omega) (Nat.mul_le_mul_left _ hMD)
  constructor
  · rw [tm2Spec_comp_timeOf, piAffine_mkFixedAffineSpec]
    set E := (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hc'pos : 0 < c' := mul_pos (by positivity) hCt
    have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp hc'pos hM2
    have h1Dr : (1 : ℝ) ≤ (M : ℝ) ^ D := by exact_mod_cast h1D
    have hCeR : ((tmFixedToAffSpec a ha b).timeOf q : ℝ) ≤ (Ce : ℝ) * (M : ℝ) ^ D * E :=
      le_trans (by exact_mod_cast hCe'.1) (le_mul_of_one_le_right (by positivity) hE1)
    have hAffR : ((tmPiAffineFromThm3 M₁ hIO).timeOf (mkFixedAffineSpec a ha b q) : ℝ) ≤ (M : ℝ) ^ D * E :=
      le_trans hAffT (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ E) h1Dr)
    have hLinR : (4 * (fixedQueryEnc q).length + 4 * (encodeAffineSpec (mkFixedAffineSpec a ha b q)).length +
        4 * (natEnc (piAffineFixed a b q.val.2)).length + 18 : ℝ) ≤
        ((50 * r * (sh + 2) + 200 : ℕ) : ℝ) * ((M : ℝ) ^ D * E) := by
      have h1 : (4 * (fixedQueryEnc q).length + 4 * (encodeAffineSpec (mkFixedAffineSpec a ha b q)).length +
          4 * (natEnc (piAffineFixed a b q.val.2)).length + 18 : ℝ) ≤
          ((50 * r * (sh + 2) + 200 : ℕ) : ℝ) * (M : ℝ) ^ D := by exact_mod_cast hLinN
      exact le_trans h1 (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hE1)
    have hKeq : (K : ℝ) * (M : ℝ) ^ D * E =
        10 * ((Ce : ℝ) * (M : ℝ) ^ D * E) + 10 * ((KaffS : ℝ) * (M : ℝ) ^ D * E) +
        ((50 * r * (sh + 2) + 1000 : ℕ) : ℝ) * ((M : ℝ) ^ D * E) := by
      dsimp only [K]; push_cast; ring
    have hP1 : (0 : ℝ) ≤ (Ce : ℝ) * (M : ℝ) ^ D * E := by positivity
    have hP2 : (0 : ℝ) ≤ (KaffS : ℝ) * (M : ℝ) ^ D * E := by positivity
    have hPM : (0 : ℝ) ≤ (M : ℝ) ^ D * E := by positivity
    have h800 : ((50 * r * (sh + 2) + 200 : ℕ) : ℝ) + 2 ≤ ((50 * r * (sh + 2) + 1000 : ℕ) : ℝ) := by
      push_cast; linarith
    have h2 : ((50 * r * (sh + 2) + 200 : ℕ) : ℝ) * ((M : ℝ) ^ D * E) + 2 * ((M : ℝ) ^ D * E) ≤
        ((50 * r * (sh + 2) + 1000 : ℕ) : ℝ) * ((M : ℝ) ^ D * E) := by
      nlinarith only [h800, hPM]
    push_cast; rw [hKeq]; linarith only [hCeR, hAffR, hLinR, hP1, hP2, hPM, h2]
  · have hSp := tm2Spec_comp_spaceOf_le (tmFixedToAffSpec a ha b) (tmPiAffineFromThm3 M₁ hIO) q
    rw [piAffine_mkFixedAffineSpec] at hSp
    have hKeq : K * M ^ D = 10 * (Ce * M ^ D) + 10 * (KaffS * M ^ D) + (50 * r * (sh + 2) + 1000) * M ^ D := by
      dsimp only [K]; ring
    have h800 : (50 * r * (sh + 2) + 200) * M ^ D ≤ (50 * r * (sh + 2) + 1000) * M ^ D :=
      Nat.mul_le_mul_right _ (by omega)
    omega

attribute [irreducible] tmFixedCount

/-! ## Section 3: `NatGe2` Key Adapter & Corollary 5, Conjunct 1 (`piAffineFixed a b x.N`) -/

def natGe2KeyEnc (x : NatGe2) : List Bool :=
  boolListBitEnc (encodeNatGe2 x)

noncomputable def tmNatGe2ToKey : TM2Spec encodeNatGe2 natGe2KeyEnc _root_.id :=
  tmRawBitsToBoolListBit.pullback encodeNatGe2 (fun _ => rfl) (fun _ => rfl)

lemma tmNatGe2ToKey_poly :
    ∃ C d : ℕ, ∀ x : NatGe2,
      tmNatGe2ToKey.timeOf x ≤ C * x.M ^ d ∧ tmNatGe2ToKey.spaceOf x ≤ C * x.M ^ d := by
  rcases polyTM2_rawBitsToBoolListBit with ⟨C0, d0, hC0⟩
  set D := max d0 1
  refine ⟨(C0 + 1) * 2 ^ D, D, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := le_max_left 3 _
  have hlen : (encodeNatGe2 x).length = x.M := by simp [encodeNatGe2, fixedWidthBits]
  have hp : ((encodeNatGe2 x).length + 1) ^ d0 ≤ 2 ^ D * x.M ^ D := by
    rw [hlen]
    calc (x.M + 1) ^ d0 ≤ (2 * x.M) ^ d0 := Nat.pow_le_pow_left (by omega) d0
      _ ≤ (2 * x.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 2 ^ D * x.M ^ D := Nat.mul_pow 2 _ D
  have hc : C0 * (2 ^ D * x.M ^ D) ≤ (C0 + 1) * 2 ^ D * x.M ^ D := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact ⟨le_trans (hC0 _).1 (le_trans (Nat.mul_le_mul_left _ hp) hc),
         le_trans (hC0 _).2 (le_trans (Nat.mul_le_mul_left _ hp) hc)⟩
attribute [irreducible] tmNatGe2ToKey

def natGe2SelfQuery (x : NatGe2) : FixedQuery :=
  ⟨(x, x.N), by have := x.hN; dsimp only; omega, by dsimp only; omega⟩

private noncomputable def ptmSelfPair : PTM2 boolListBitEnc (pairBitEnc boolListBitEnc natEnc) (fun l => (l, bitsToNatList l)) :=
  (PTM2.id boolListBitEnc).pair ptmBitsToNatList
private noncomputable def tmSelfPairRaw := ptmSelfPair.spec
private lemma polyTM2_selfPairRaw : PolyTM2 tmSelfPairRaw := ptmSelfPair.poly
attribute [irreducible] tmSelfPairRaw

private noncomputable def tmNatGe2ToSelfQuery :
    TM2Spec encodeNatGe2 fixedQueryEnc natGe2SelfQuery :=
  let mS : TM2Spec natGe2KeyEnc (pairBitEnc boolListBitEnc natEnc)
      (fun x : NatGe2 => (encodeNatGe2 x, bitsToNatList (encodeNatGe2 x))) :=
    tmSelfPairRaw.pullback encodeNatGe2 (fun _ => rfl) (fun _ => rfl)
  (TM2Spec.comp tmNatGe2ToKey mS).pullback _root_.id (fun _ => rfl) (fun x => by
    have hN := natGe2_N_lt_two_pow x
    change fixedQueryEnc (natGe2SelfQuery x) = pairBitEnc boolListBitEnc natEnc (encodeNatGe2 x, bitsToNatList (encodeNatGe2 x))
    unfold fixedQueryEnc natGe2SelfQuery encodeNatGe2
    rw [bitsToNatList_fixedWidthBits hN])

private lemma tmNatGe2ToSelfQuery_poly :
    ∃ C d : ℕ, ∀ x : NatGe2,
      tmNatGe2ToSelfQuery.timeOf x ≤ C * x.M ^ d ∧ tmNatGe2ToSelfQuery.spaceOf x ≤ C * x.M ^ d := by
  obtain ⟨C0, d0, hC0⟩ := tmNatGe2ToKey_poly
  rcases polyTM2_selfPairRaw with ⟨C1, d1, hC1⟩
  set D := max (max d0 d1) 1
  set K := 10 * (C0 + (C1 + 1) * 10 ^ D + 200)
  refine ⟨K, D, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := le_max_left 3 _
  have hM1 : 1 ≤ x.M := by omega
  have hMD : x.M ≤ x.M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max d0 d1) 1)
  have hInL : (encodeNatGe2 x).length = x.M := by simp [encodeNatGe2, fixedWidthBits]
  have hMidL : (natGe2KeyEnc x).length = 4 * x.M := by
    unfold natGe2KeyEnc; rw [boolListBitEnc_length_eq, hInL]
  have hOutL : (pairBitEnc boolListBitEnc natEnc (encodeNatGe2 x, bitsToNatList (encodeNatGe2 x))).length ≤ 10 * x.M + 10 := by
    rw [show bitsToNatList (encodeNatGe2 x) = x.N from bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)]
    exact fixedQueryEnc_length_le (natGe2SelfQuery x)
  have h0' : tmNatGe2ToKey.timeOf x ≤ C0 * x.M ^ D ∧ tmNatGe2ToKey.spaceOf x ≤ C0 * x.M ^ D :=
    ⟨le_trans (hC0 x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _)))),
     le_trans (hC0 x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))⟩
  have h1 := hC1 (encodeNatGe2 x)
  have h1' : tmSelfPairRaw.timeOf (encodeNatGe2 x) ≤ (C1 + 1) * 10 ^ D * x.M ^ D ∧
      tmSelfPairRaw.spaceOf (encodeNatGe2 x) ≤ (C1 + 1) * 10 ^ D * x.M ^ D := by
    have ha : (boolListBitEnc (encodeNatGe2 x)).length + 1 ≤ 10 * x.M := by
      rw [boolListBitEnc_length_eq, hInL]; omega
    have hb : ((boolListBitEnc (encodeNatGe2 x)).length + 1) ^ d1 ≤ 10 ^ D * x.M ^ D := by
      calc _ ≤ (10 * x.M) ^ d1 := Nat.pow_le_pow_left ha d1
        _ ≤ (10 * x.M) ^ D := Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
        _ = 10 ^ D * x.M ^ D := Nat.mul_pow 10 _ D
    have hc : C1 * (10 ^ D * x.M ^ D) ≤ (C1 + 1) * 10 ^ D * x.M ^ D := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h1.1 (le_trans (Nat.mul_le_mul_left _ hb) hc),
           le_trans h1.2 (le_trans (Nat.mul_le_mul_left _ hb) hc)⟩
  let mS : TM2Spec natGe2KeyEnc (pairBitEnc boolListBitEnc natEnc)
      (fun x : NatGe2 => (encodeNatGe2 x, bitsToNatList (encodeNatGe2 x))) :=
    tmSelfPairRaw.pullback encodeNatGe2 (fun _ => rfl) (fun _ => rfl)
  have hSp := tm2Spec_comp_spaceOf_le tmNatGe2ToKey mS x
  change (TM2Spec.comp tmNatGe2ToKey mS).timeOf x ≤ _ ∧ (TM2Spec.comp tmNatGe2ToKey mS).spaceOf x ≤ _
  rw [tm2Spec_comp_timeOf, hInL]; simp only [id_eq]; rw [hMidL]
  rw [hInL] at hSp; simp only [id_eq] at hSp; rw [hMidL] at hSp
  have hS_t : mS.timeOf x = tmSelfPairRaw.timeOf (encodeNatGe2 x) := rfl
  have hS_s : mS.spaceOf x = tmSelfPairRaw.spaceOf (encodeNatGe2 x) := rfl
  rw [hS_t]; rw [hS_s] at hSp
  have hKeq : K * x.M ^ D = 10 * (C0 * x.M ^ D) + 10 * ((C1 + 1) * 10 ^ D * x.M ^ D) + 2000 * x.M ^ D := by dsimp only [K]; ring
  have h200 : 200 * x.M ≤ 200 * x.M ^ D := Nat.mul_le_mul_left 200 hMD
  omega

attribute [irreducible] tmNatGe2ToSelfQuery

theorem corollary5_count_of_theorem3 {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    ∃ M : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => piAffineFixed a b x.N),
      TM2IODiscipline M.tm ∧
      ∃ C_t' C_s' : ℝ, ∃ d_s' : ℕ, 0 < C_t' ∧ 0 < C_s' ∧
        ∀ x : NatGe2,
          (M.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t' * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M.space (encodeNatGe2 x).length : ℝ) ≤ C_s' * (x.M : ℝ) ^ d_s' := by
  let mCnt := TM2Spec.comp tmNatGe2ToSelfQuery (tmFixedCount a ha b M₁ hIO)
  obtain ⟨Cq, dq, hCq⟩ := tmNatGe2ToSelfQuery_poly
  obtain ⟨At, dt, As, ds, hF⟩ := tmFixedCount_bounds hr a ha b M₁ hIO hCt hCs hB
  set c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
  have hc'pos : 0 < c' := mul_pos (by positivity) hCt
  set Dt := max (max dq dt) 1
  set Ds := max (max dq ds) 1
  refine strictIO_of_tm2Spec_subexp mCnt (fun x => x.M)
    (fun x => by change 2 ≤ max 3 _; omega)
    _root_.id (fun x => by simp [encodeNatGe2, fixedWidthBits]) 1
    (fun x => by simp [encodeNatGe2, fixedWidthBits])
    hc'pos (10 * (Cq + At + 100)) Dt (10 * (Cq + As + 100)) Ds (fun x => ?_) (fun x => ?_)
  · set M := x.M
    have hM3 : 3 ≤ M := le_max_left 3 _
    have hM1 : 1 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have hMD : M ≤ M ^ Dt := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max dq dt) 1)
    set E := (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp hc'pos hM2
    have hInL : (encodeNatGe2 x).length = M := by simp [encodeNatGe2, fixedWidthBits, M]
    have hMidL : (fixedQueryEnc (natGe2SelfQuery x)).length ≤ 10 * M + 10 :=
      fixedQueryEnc_length_le _
    have hOutL : (natEnc (piAffineFixed a b x.N)).length ≤ M + 1 :=
      natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b x.N) (le_of_lt (natGe2_N_lt_two_pow x)))
    change ((TM2Spec.comp tmNatGe2ToSelfQuery (tmFixedCount a ha b M₁ hIO)).timeOf x : ℝ) ≤ _
    rw [tm2Spec_comp_timeOf, hInL]
    have hQ : (tmNatGe2ToSelfQuery.timeOf x : ℝ) ≤ (Cq : ℝ) * (M : ℝ) ^ Dt * E := by
      have h1 : tmNatGe2ToSelfQuery.timeOf x ≤ Cq * M ^ Dt :=
        le_trans (hCq x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
      exact le_trans (by exact_mod_cast h1) (le_mul_of_one_le_right (by positivity) hE1)
    have hC : ((tmFixedCount a ha b M₁ hIO).timeOf (natGe2SelfQuery x) : ℝ) ≤
        (At : ℝ) * (M : ℝ) ^ Dt * E :=
      le_trans (hF _).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hM1) (le_trans (le_max_right _ _) (le_max_left _ _))) (by positivity))
        (by positivity))
    have hLin : (4 * M + 4 * (fixedQueryEnc (natGe2SelfQuery x)).length +
        4 * (natEnc (piAffineFixed a b x.N)).length + 18 : ℝ) ≤ 100 * ((M : ℝ) ^ Dt * E) := by
      have hn : 4 * M + 4 * (fixedQueryEnc (natGe2SelfQuery x)).length +
          4 * (natEnc (piAffineFixed a b x.N)).length + 18 ≤ 100 * M ^ Dt :=
        le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
      have hr : (4 * M + 4 * (fixedQueryEnc (natGe2SelfQuery x)).length +
          4 * (natEnc (piAffineFixed a b x.N)).length + 18 : ℝ) ≤ 100 * (M : ℝ) ^ Dt := by exact_mod_cast hn
      have h2 : 100 * (M : ℝ) ^ Dt ≤ 100 * ((M : ℝ) ^ Dt * E) := by
        rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hE1
      linarith only [hr, h2]
    have hKeq : ((10 * (Cq + At + 100) : ℕ) : ℝ) * (M : ℝ) ^ Dt * E =
        10 * ((Cq : ℝ) * (M : ℝ) ^ Dt * E) + 10 * ((At : ℝ) * (M : ℝ) ^ Dt * E) + 1000 * ((M : ℝ) ^ Dt * E) := by
      push_cast; ring
    have hP1 : (0 : ℝ) ≤ (Cq : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hP2 : (0 : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hPM : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := by positivity
    rw [hKeq]; push_cast
    change _ ≤ _
    have hEqN : (natGe2SelfQuery x).val.2 = x.N := rfl
    rw [hEqN]; linarith only [hQ, hC, hLin, hP1, hP2, hPM]
  · set M := x.M
    have hM3 : 3 ≤ M := le_max_left 3 _
    have hM1 : 1 ≤ M := by omega
    have hMD : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (max dq ds) 1)
    have hInL : (encodeNatGe2 x).length = M := by simp [encodeNatGe2, fixedWidthBits, M]
    have hMidL : (fixedQueryEnc (natGe2SelfQuery x)).length ≤ 10 * M + 10 :=
      fixedQueryEnc_length_le _
    have hOutL : (natEnc (piAffineFixed a b x.N)).length ≤ M + 1 :=
      natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b x.N) (le_of_lt (natGe2_N_lt_two_pow x)))
    have hSp := tm2Spec_comp_spaceOf_le tmNatGe2ToSelfQuery (tmFixedCount a ha b M₁ hIO) x
    rw [hInL] at hSp
    have hQ : tmNatGe2ToSelfQuery.spaceOf x ≤ Cq * M ^ Ds :=
      le_trans (hCq x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
    have hC : (tmFixedCount a ha b M₁ hIO).spaceOf (natGe2SelfQuery x) ≤ As * M ^ Ds :=
      le_trans (hF _).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hLin : 2 * M + (fixedQueryEnc (natGe2SelfQuery x)).length +
        2 * (natEnc (piAffineFixed a b x.N)).length + 1 ≤ 100 * M ^ Ds :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    have hKeq : 10 * (Cq + As + 100) * M ^ Ds = 10 * (Cq * M ^ Ds) + 10 * (As * M ^ Ds) + 1000 * M ^ Ds := by ring
    have hEqN : (natGe2SelfQuery x).val.2 = x.N := rfl
    rw [hEqN] at hSp
    change (TM2Spec.comp tmNatGe2ToSelfQuery (tmFixedCount a ha b M₁ hIO)).spaceOf x ≤ _
    omega

end PrimeDirichletTM2.TM2.AffineCounting
