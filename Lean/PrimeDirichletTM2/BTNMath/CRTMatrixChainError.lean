import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-!
# Lemma 6 (`lem:matrix-chain`) — Signed CRT Recovery & Rounding/Telescoping Error Bounds

Split from `CRTMatrixChain.lean` for modular low-memory compilation:
1. Signed Chinese Remainder Theorem uniqueness & constructive recovery (`signedCRT_unique`,
   `signedCRTRecover_eq`, `prod_ge_two_pow_of_length`).
2. Deterministic half-upward rounding (`roundHalfUp`, `complex_roundHalfUp_error`),
   telescoping product error (`matrix_chain_telescoping_error`), signed numerator magnitude
   bound `|Z_β| < 2^{P - 2}`, and total sum error `≤ 2^{-P_1}` (`matrix_chain_total_error`).
-/

namespace PrimeDirichletTM2.BTNMath

open scoped BigOperators

/-! ## Section 5: Signed Chinese Remainder Theorem Recovery -/

/-- Centered signed lift of `r ∈ [0, Q)` into `[-Q/2, Q/2)`. -/
def centerLift (Q r : ℕ) : ℤ :=
  if 2 * r < Q then (r : ℤ) else (r : ℤ) - (Q : ℤ)

/-- If `qs` is pairwise coprime and `a ≡ b [ZMOD q]` for every `q ∈ qs`, then `a ≡ b [ZMOD qs.prod]`. -/
lemma int_modEq_list_prod {a b : ℤ} {qs : List ℕ} (hcop : qs.Pairwise Nat.Coprime)
    (hmod : ∀ q ∈ qs, a ≡ b [ZMOD (q : ℤ)]) :
    a ≡ b [ZMOD (qs.prod : ℤ)] := by
  induction qs with
  | nil => simp [Int.ModEq]
  | cons q rest ih =>
    rw [List.pairwise_cons] at hcop
    have hq : a ≡ b [ZMOD (q : ℤ)] := hmod q (List.mem_cons_self ..)
    have hrest : a ≡ b [ZMOD (rest.prod : ℤ)] :=
      ih hcop.2 (fun r hr => hmod r (List.mem_cons_of_mem _ hr))
    have hcop_prod : Nat.Coprime q rest.prod := Nat.coprime_list_prod_right_iff.mpr hcop.1
    rw [List.prod_cons, Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hcop_prod)).mp ⟨hq, hrest⟩

/-- **Signed CRT Uniqueness**: if `Z, Z' ∈ (-2^{P - 1}, 2^{P - 1})` agree modulo every `q ∈ qs`,
where `qs` is pairwise coprime with `2 ^ P ≤ qs.prod`, then `Z = Z'`. -/
theorem signedCRT_unique {P : ℕ} (hP : 1 ≤ P) {qs : List ℕ}
    (hcop : qs.Pairwise Nat.Coprime) (hQ : 2 ^ P ≤ qs.prod)
    {Z Z' : ℤ} (hZ : |Z| < (2 ^ (P - 1) : ℤ)) (hZ' : |Z'| < (2 ^ (P - 1) : ℤ))
    (hmod : ∀ q ∈ qs, Z ≡ Z' [ZMOD (q : ℤ)]) :
    Z = Z' := by
  have hprod : Z ≡ Z' [ZMOD (qs.prod : ℤ)] := int_modEq_list_prod hcop hmod
  have hdvd : (qs.prod : ℤ) ∣ Z - Z' := Int.modEq_iff_dvd.mp hprod.symm
  have h2P : (2 ^ P : ℤ) = 2 * (2 ^ (P - 1) : ℤ) := by
    have : P = (P - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hQ_int : (2 ^ P : ℤ) ≤ (qs.prod : ℤ) := by exact_mod_cast hQ
  have habs : |Z - Z'| < (qs.prod : ℤ) := by
    have h1 := abs_lt.mp hZ
    have h2 := abs_lt.mp hZ'
    rw [abs_lt]; constructor <;> linarith
  by_contra hne
  rcases hdvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; exact hne (sub_eq_zero.mp hk)
  have h1 : (qs.prod : ℤ) ≤ |Z - Z'| := by
    rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have : 1 ≤ |k| := Int.one_le_abs hk_ne
    nlinarith [Nat.cast_nonneg (α := ℤ) qs.prod]
  omega

/-- Constructive nonnegative CRT recombination for a pairwise coprime list `qs` and residue oracle `rem`. -/
def crtList (rem : ℕ → ℕ) : (qs : List ℕ) → qs.Pairwise Nat.Coprime →
    { r : ℕ // ∀ q ∈ qs, r ≡ rem q [MOD q] }
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | q :: rest, hcop =>
    let hpair := List.pairwise_cons.mp hcop
    let sub := crtList rem rest hpair.2
    let hcop_prod : Nat.Coprime q rest.prod := Nat.coprime_list_prod_right_iff.mpr hpair.1
    let c := Nat.chineseRemainder hcop_prod (rem q) sub.1
    ⟨c.1 % (q * rest.prod), by
      intro p hp
      rw [List.mem_cons] at hp
      rcases hp with hpeq | hmem
      · subst hpeq
        exact (Nat.ModEq.of_mul_right rest.prod (Nat.mod_modEq c.1 (p * rest.prod))).trans c.2.1
      · have h1 : c.1 % (q * rest.prod) ≡ c.1 [MOD rest.prod] :=
          Nat.ModEq.of_mul_left q (Nat.mod_modEq c.1 (q * rest.prod))
        have h2 : c.1 ≡ sub.1 [MOD rest.prod] := c.2.2
        have h3 : c.1 % (q * rest.prod) ≡ sub.1 [MOD p] :=
          Nat.ModEq.of_dvd (List.dvd_prod hmem) (h1.trans h2)
        exact h3.trans (sub.2 p hmem)⟩

/-- **Constructive Signed CRT Recovery**: given `Z ∈ (-2^{P - 1}, 2^{P - 1})` and pairwise coprime
moduli `qs` with `2 ^ P ≤ qs.prod`, `centerLift qs.prod (crtList (fun q => (Z % q).toNat) qs hcop)`
recovers `Z` identically. -/
theorem signedCRTRecover_eq {P : ℕ} (hP : 1 ≤ P) {qs : List ℕ}
    (hcop : qs.Pairwise Nat.Coprime) (hpos : ∀ q ∈ qs, 0 < q) (hQ : 2 ^ P ≤ qs.prod)
    (Z : ℤ) (hZ : |Z| < (2 ^ (P - 1) : ℤ)) :
    centerLift qs.prod ((crtList (fun q => (Z % (q : ℤ)).toNat) qs hcop).1 % qs.prod) = Z := by
  set r := (crtList (fun q => (Z % (q : ℤ)).toNat) qs hcop).1 % qs.prod
  have hQpos : 0 < qs.prod := lt_of_lt_of_le (Nat.two_pow_pos P) hQ
  have hr_lt : r < qs.prod := Nat.mod_lt _ hQpos
  have h2P : (2 ^ P : ℤ) = 2 * (2 ^ (P - 1) : ℤ) := by
    have : P = (P - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hQ_int : (2 ^ P : ℤ) ≤ (qs.prod : ℤ) := by exact_mod_cast hQ
  have hmod_r : ∀ q ∈ qs, (r : ℤ) ≡ Z [ZMOD (q : ℤ)] := by
    intro q hq
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hpos q hq
    have h1 : r ≡ (crtList (fun q => (Z % (q : ℤ)).toNat) qs hcop).1 [MOD q] :=
      Nat.ModEq.of_dvd (List.dvd_prod hq) (Nat.mod_modEq _ _)
    have h2 : r ≡ (Z % (q : ℤ)).toNat [MOD q] :=
      h1.trans ((crtList (fun q => (Z % (q : ℤ)).toNat) qs hcop).2 q hq)
    have h2z : (r : ℤ) ≡ ((Z % (q : ℤ)).toNat : ℤ) [ZMOD (q : ℤ)] :=
      Int.natCast_modEq_iff.mpr h2
    have hnn : 0 ≤ Z % (q : ℤ) := Int.emod_nonneg Z (ne_of_gt hq_pos)
    rw [Int.toNat_of_nonneg hnn] at h2z
    exact h2z.trans (Int.mod_modEq Z (q : ℤ))
  have hmodQ : (r : ℤ) ≡ Z [ZMOD (qs.prod : ℤ)] := int_modEq_list_prod hcop hmod_r
  have hlift_mod : centerLift qs.prod r ≡ Z [ZMOD (qs.prod : ℤ)] := by
    unfold centerLift
    split_ifs
    · exact hmodQ
    · have hsub : (r : ℤ) - (qs.prod : ℤ) ≡ (r : ℤ) [ZMOD (qs.prod : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩
      exact hsub.trans hmodQ
  have hdvd : (qs.prod : ℤ) ∣ centerLift qs.prod r - Z := Int.modEq_iff_dvd.mp hlift_mod.symm
  have hZ_b := abs_lt.mp hZ
  have hdiff_lt : |centerLift qs.prod r - Z| < (qs.prod : ℤ) := by
    unfold centerLift
    split_ifs with hlt
    · rw [abs_lt]; constructor <;> omega
    · rw [abs_lt]; constructor <;> omega
  by_contra hne
  rcases hdvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; exact hne (sub_eq_zero.mp hk)
  have hle : (qs.prod : ℤ) ≤ |centerLift qs.prod r - Z| := by
    rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have : 1 ≤ |k| := Int.one_le_abs hk_ne
    nlinarith [Nat.cast_nonneg (α := ℤ) qs.prod]
  omega

/-- Any list of `P + 1` integers all `≥ 2` (in particular, the first `P + 1` primes) has product
strictly exceeding `2 ^ P`. -/
theorem prod_ge_two_pow_of_length {qs : List ℕ} {P : ℕ}
    (hlen : qs.length = P + 1) (hge : ∀ q ∈ qs, 2 ≤ q) :
    2 ^ P < qs.prod := by
  have hpow : 2 ^ qs.length ≤ qs.prod := by
    clear hlen
    induction qs with
    | nil => simp
    | cons q rest ih =>
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hge q (List.mem_cons_self ..))
        (ih (fun r hr => hge r (List.mem_cons_of_mem _ hr)))
  rw [hlen] at hpow
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self P)) hpow

/-! ## Section 6: Half-Upward Rounding, Telescoping Product Error, and Total Error Bound -/

/-- Deterministic half-upward rounding to nearest integer: `⌊x + 1/2⌋`. -/
noncomputable def roundHalfUp (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

lemma roundHalfUp_sub_abs_le (x : ℝ) : |(roundHalfUp x : ℝ) - x| ≤ 1 / 2 := by
  unfold roundHalfUp
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 6, part (a) (Deterministic Half-Upward Rounding Error)**:
given `‖wTilde - w‖ ≤ 2^{-(P₀ + 3)}`, setting `u := roundHalfUp (2^{P₀} Re(wTilde))`,
`v := roundHalfUp (2^{P₀} Im(wTilde))`, `wHat := (u + i v) / 2^{P₀}` satisfies:
- `|u - 2^{P₀} Re(w)| ≤ 5/8`,
- `|v - 2^{P₀} Im(w)| ≤ 5/8`,
- `‖wHat - w‖ ≤ (5 √2 / 8) · 2^{-P₀} < 2^{-P₀}`. -/
theorem complex_roundHalfUp_error (P₀ : ℕ) (w wTilde : ℂ)
    (happrox : ‖wTilde - w‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ) - 3)) :
    let u : ℤ := roundHalfUp ((2 : ℝ) ^ P₀ * wTilde.re)
    let v : ℤ := roundHalfUp ((2 : ℝ) ^ P₀ * wTilde.im)
    let wHat : ℂ := ((u : ℝ) + (v : ℝ) * Complex.I) / ((2 : ℝ) ^ P₀ : ℂ)
    |(u : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧
    |(v : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 ∧
    ‖wHat - w‖ ≤ (5 * Real.sqrt 2 / 8) * (2 : ℝ) ^ (-(P₀ : ℤ)) ∧
    ‖wHat - w‖ < (2 : ℝ) ^ (-(P₀ : ℤ)) := by
  intro u v wHat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ P₀ := by positivity
  have hpow_eq : (2 : ℝ) ^ (-(P₀ : ℤ) - 3) = ((2 : ℝ) ^ P₀)⁻¹ * (1 / 8) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
    norm_num
  have hre_diff : |wTilde.re - w.re| ≤ ((2 : ℝ) ^ P₀)⁻¹ * (1 / 8) := by
    have h := Complex.abs_re_le_norm (wTilde - w)
    rw [Complex.sub_re] at h
    exact le_trans h (hpow_eq ▸ happrox)
  have him_diff : |wTilde.im - w.im| ≤ ((2 : ℝ) ^ P₀)⁻¹ * (1 / 8) := by
    have h := Complex.abs_im_le_norm (wTilde - w)
    rw [Complex.sub_im] at h
    exact le_trans h (hpow_eq ▸ happrox)
  have hscaled_re : |(2 : ℝ) ^ P₀ * wTilde.re - (2 : ℝ) ^ P₀ * w.re| ≤ 1 / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos h2pos]
    calc (2 : ℝ) ^ P₀ * |wTilde.re - w.re|
        ≤ (2 : ℝ) ^ P₀ * (((2 : ℝ) ^ P₀)⁻¹ * (1 / 8)) := mul_le_mul_of_nonneg_left hre_diff (le_of_lt h2pos)
      _ = 1 / 8 := by field_simp
  have hscaled_im : |(2 : ℝ) ^ P₀ * wTilde.im - (2 : ℝ) ^ P₀ * w.im| ≤ 1 / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos h2pos]
    calc (2 : ℝ) ^ P₀ * |wTilde.im - w.im|
        ≤ (2 : ℝ) ^ P₀ * (((2 : ℝ) ^ P₀)⁻¹ * (1 / 8)) := mul_le_mul_of_nonneg_left him_diff (le_of_lt h2pos)
      _ = 1 / 8 := by field_simp
  have hu : |(u : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 := by
    calc |(u : ℝ) - (2 : ℝ) ^ P₀ * w.re|
        = |((u : ℝ) - (2 : ℝ) ^ P₀ * wTilde.re) + ((2 : ℝ) ^ P₀ * wTilde.re - (2 : ℝ) ^ P₀ * w.re)| := by ring_nf
      _ ≤ |(u : ℝ) - (2 : ℝ) ^ P₀ * wTilde.re| + |(2 : ℝ) ^ P₀ * wTilde.re - (2 : ℝ) ^ P₀ * w.re| :=
          abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 8 := add_le_add (roundHalfUp_sub_abs_le _) hscaled_re
      _ = 5 / 8 := by norm_num
  have hv : |(v : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 := by
    calc |(v : ℝ) - (2 : ℝ) ^ P₀ * w.im|
        = |((v : ℝ) - (2 : ℝ) ^ P₀ * wTilde.im) + ((2 : ℝ) ^ P₀ * wTilde.im - (2 : ℝ) ^ P₀ * w.im)| := by ring_nf
      _ ≤ |(v : ℝ) - (2 : ℝ) ^ P₀ * wTilde.im| + |(2 : ℝ) ^ P₀ * wTilde.im - (2 : ℝ) ^ P₀ * w.im| :=
          abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 8 := add_le_add (roundHalfUp_sub_abs_le _) hscaled_im
      _ = 5 / 8 := by norm_num
  have hnorm_sq : ‖wHat - w‖ ^ 2 ≤ ((5 * Real.sqrt 2 / 8) * (2 : ℝ) ^ (-(P₀ : ℤ))) ^ 2 := by
    have hre_err : (wHat - w).re = ((u : ℝ) - (2 : ℝ) ^ P₀ * w.re) / (2 : ℝ) ^ P₀ := by
      have hne : ((2 : ℝ) ^ P₀ : ℝ) ≠ 0 := ne_of_gt h2pos
      simp only [wHat, Complex.sub_re]
      rw [show ((2 : ℝ) ^ P₀ : ℂ) = (((2 : ℝ) ^ P₀ : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
      simp [Complex.add_re, Complex.mul_re]
      field_simp
    have him_err : (wHat - w).im = ((v : ℝ) - (2 : ℝ) ^ P₀ * w.im) / (2 : ℝ) ^ P₀ := by
      have hne : ((2 : ℝ) ^ P₀ : ℝ) ≠ 0 := ne_of_gt h2pos
      simp only [wHat, Complex.sub_im]
      rw [show ((2 : ℝ) ^ P₀ : ℂ) = (((2 : ℝ) ^ P₀ : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simp [Complex.add_im, Complex.mul_im]
      field_simp
    have hns : ‖wHat - w‖ ^ 2 = (wHat - w).re ^ 2 + (wHat - w).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns, hre_err, him_err]
    have hu2 : ((u : ℝ) - (2 : ℝ) ^ P₀ * w.re) ^ 2 ≤ (5 / 8) ^ 2 := by
      nlinarith [abs_le.mp hu]
    have hv2 : ((v : ℝ) - (2 : ℝ) ^ P₀ * w.im) ^ 2 ≤ (5 / 8) ^ 2 := by
      nlinarith [abs_le.mp hv]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ P₀) ^ 2 := by positivity
    rw [div_pow, div_pow, ← add_div, mul_pow, zpow_neg, zpow_natCast, inv_pow, div_eq_mul_inv]
    have hnum : ((u : ℝ) - (2 : ℝ) ^ P₀ * w.re) ^ 2 + ((v : ℝ) - (2 : ℝ) ^ P₀ * w.im) ^ 2 ≤
        (5 * Real.sqrt 2 / 8) ^ 2 := by
      have : (5 * Real.sqrt 2 / 8) ^ 2 = (5 / 8) ^ 2 + (5 / 8) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]; norm_num
      linarith
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  have hnorm_le : ‖wHat - w‖ ≤ (5 * Real.sqrt 2 / 8) * (2 : ℝ) ^ (-(P₀ : ℤ)) := by
    have hrhs : 0 ≤ (5 * Real.sqrt 2 / 8) * (2 : ℝ) ^ (-(P₀ : ℤ)) := by positivity
    nlinarith [norm_nonneg (wHat - w)]
  have h5s2 : 5 * Real.sqrt 2 / 8 < 1 := by
    have hs2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hnorm_lt : ‖wHat - w‖ < (2 : ℝ) ^ (-(P₀ : ℤ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(P₀ : ℤ)) := by positivity
    exact lt_of_le_of_lt hnorm_le (by nlinarith)
  exact ⟨hu, hv, hnorm_le, hnorm_lt⟩

/-- Telescoping difference bound for finite complex products indexed by `Fin K`. -/
lemma norm_prod_sub_prod_le {K : ℕ} (a b : Fin K → ℂ) :
    ‖(∏ t : Fin K, a t) - (∏ t : Fin K, b t)‖ ≤
      ∑ j : Fin K,
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), ‖a t‖) *
        ‖a j - b j‖ *
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), ‖b t‖) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hdecomp :
        a 0 * (∏ i : Fin n, a i.succ) - b 0 * (∏ i : Fin n, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin n, b i.succ) +
        a 0 * ((∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ)) := by ring
    rw [hdecomp]
    calc ‖(a 0 - b 0) * (∏ i : Fin n, b i.succ) +
            a 0 * ((∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ))‖
        ≤ ‖(a 0 - b 0) * (∏ i : Fin n, b i.succ)‖ +
            ‖a 0 * ((∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ))‖ := norm_add_le _ _
      _ = ‖a 0 - b 0‖ * (∏ i : Fin n, ‖b i.succ‖) +
            ‖a 0‖ * ‖(∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ)‖ := by
          rw [norm_mul, norm_mul, norm_prod]
      _ ≤ ‖a 0 - b 0‖ * (∏ i : Fin n, ‖b i.succ‖) +
            ‖a 0‖ * ∑ j : Fin n,
              (∏ t ∈ Finset.univ.filter (fun t : Fin n => t < j), ‖a t.succ‖) *
              ‖a j.succ - b j.succ‖ *
              (∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), ‖b t.succ‖) := by
          gcongr; exact ih (fun i => a i.succ) (fun i => b i.succ)
      _ = ∑ j : Fin (n + 1),
            (∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => t < j), ‖a t‖) *
            ‖a j - b j‖ *
            (∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => j < t), ‖b t‖) := by
          rw [Fin.sum_univ_succ, Finset.mul_sum]
          congr 1
          · have hlt0 : Finset.univ.filter (fun t : Fin (n + 1) => t < 0) = ∅ := by
              ext t; simp
            have hgt0 : (∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => (0 : Fin (n + 1)) < t), ‖b t‖) =
                ∏ i : Fin n, ‖b i.succ‖ := by
              refine Finset.prod_bij (fun t _ => t.pred (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; exact Fin.pos_iff_ne_zero.mp ‹_›))
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro t₁ h1 t₂ h2 h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                have := congrArg Fin.succ h
                simpa [Fin.succ_pred] using this
              · intro i _
                exact ⟨i.succ, by simp [Fin.succ_pos], by simp⟩
              · intro t h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
                simp [Fin.succ_pred]
            rw [hlt0, Finset.prod_empty, one_mul, hgt0]
          · apply Finset.sum_congr rfl; intro j _
            have hlt :
                (∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => t < j.succ), ‖a t‖) =
                ‖a 0‖ * ∏ t ∈ Finset.univ.filter (fun t : Fin n => t < j), ‖a t.succ‖ := by
              have hmem0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun t : Fin (n + 1) => t < j.succ) := by
                simp [Fin.succ_pos]
              rw [← Finset.mul_prod_erase _ _ hmem0]
              congr 1
              refine Finset.prod_bij (fun t ht => t.pred (by
                  simp only [Finset.mem_erase] at ht; exact ht.1)) ?_ ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                have htv : t.val ≠ 0 := Fin.val_ne_of_ne ht.1
                have hltv : t.val < j.val + 1 := Fin.lt_def.mp ht.2
                exact Fin.lt_def.mpr (by simp; omega)
              · intro t₁ h1 t₂ h2 h
                simp only [Finset.mem_erase] at h1 h2
                have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨i.succ, by simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff.mpr hi], by simp⟩
              · intro t ht
                simp only [Finset.mem_erase] at ht; simp [Fin.succ_pred]
            have hgt :
                (∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => j.succ < t), ‖b t‖) =
                ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), ‖b t.succ‖ := by
              refine Finset.prod_bij (fun t ht => t.pred (by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                  exact Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos j) ht))) ?_ ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                have hgtv : j.val + 1 < t.val := Fin.lt_def.mp ht
                exact Fin.lt_def.mpr (by simp; omega)
              · intro t₁ h1 t₂ h2 h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨i.succ, by simp [Fin.succ_lt_succ_iff.mpr hi], by simp⟩
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                simp [Fin.succ_pred]
            rw [hlt, hgt]; ring

/-- Helper: `Real.exp (1 / 2) < 2`. -/
lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self ..))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi)))
      (le_trans (h0 a (Finset.mem_insert_self ..)) (hle a (Finset.mem_insert_self ..)))

private lemma real_prod_le_prod_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hge1 : ∀ u : Finset ι, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := by
    intro u hu
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : 1 ≤ f a := hu a (Finset.mem_insert_self ..)
      have hu1 : 1 ≤ ∏ i ∈ u, f i := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
      nlinarith
  have h1' : 1 ≤ ∏ i ∈ t \ s, f i := hge1 (t \ s) (fun i hi => h1 i (Finset.sdiff_subset hi))
  have hnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => le_trans zero_le_one (h1 i (hst hi)))
  nlinarith

/-- Product growth bound for rounded weights `ŵ_t`:
if `‖ŵ_t - w_t‖ < 2^{-P₀}`, `∏ max(1, ‖w_t‖) ≤ B`, and `K · 2^{-P₀} ≤ 1/2`, then
`∏ max(1, ‖ŵ_t‖) < 2 · B`. -/
theorem rounded_weight_prod_le {K P₀ : ℕ} {B : ℝ} (hB : 0 < B)
    (w wHat : Fin K → ℂ)
    (herr : ∀ t, ‖wHat t - w t‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)))
    (hprod : ∏ t : Fin K, max 1 ‖w t‖ ≤ B)
    (hsmall : (K : ℝ) * (2 : ℝ) ^ (-(P₀ : ℤ)) ≤ 1 / 2) :
    ∏ t : Fin K, max 1 ‖wHat t‖ < 2 * B := by
  have hfactor : ∀ t : Fin K, max 1 ‖wHat t‖ ≤ max 1 ‖w t‖ * (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) := by
    intro t
    have h1 : ‖wHat t‖ ≤ ‖w t‖ + (2 : ℝ) ^ (-(P₀ : ℤ)) := by
      have := norm_sub_le (wHat t) (w t)
      have htri : ‖wHat t‖ ≤ ‖wHat t - w t‖ + ‖w t‖ := by
        simpa [sub_add_cancel] using norm_add_le (wHat t - w t) (w t)
      linarith [herr t]
    have hm1 : 1 ≤ max 1 ‖w t‖ := le_max_left _ _
    have hm2 : ‖w t‖ ≤ max 1 ‖w t‖ := le_max_right _ _
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by positivity
    apply max_le
    · nlinarith
    · nlinarith
  have hstep : ∏ t : Fin K, max 1 ‖wHat t‖ ≤ (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K * B := by
    calc ∏ t : Fin K, max 1 ‖wHat t‖
        ≤ ∏ t : Fin K, (max 1 ‖w t‖ * (1 + (2 : ℝ) ^ (-(P₀ : ℤ)))) :=
          real_prod_le_prod Finset.univ _ _ (fun _ _ => by positivity) (fun t _ => hfactor t)
      _ = (∏ t : Fin K, max 1 ‖w t‖) * (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ B * (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K * B := mul_comm _ _
  have hexp : (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K ≤ Real.exp (1 / 2) := by
    have h1 : 1 + (2 : ℝ) ^ (-(P₀ : ℤ)) ≤ Real.exp ((2 : ℝ) ^ (-(P₀ : ℤ))) := by
      linarith [Real.add_one_le_exp ((2 : ℝ) ^ (-(P₀ : ℤ)))]
    calc (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K
        ≤ (Real.exp ((2 : ℝ) ^ (-(P₀ : ℤ)))) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = Real.exp ((K : ℝ) * (2 : ℝ) ^ (-(P₀ : ℤ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hsmall
  calc ∏ t : Fin K, max 1 ‖wHat t‖
      ≤ (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K * B := hstep
    _ ≤ Real.exp (1 / 2) * B := mul_le_mul_of_nonneg_right hexp (le_of_lt hB)
    _ < 2 * B := mul_lt_mul_of_pos_right exp_half_lt_two hB

/-- **Lemma 6, part (c) (Per-Configuration Telescoping Error Bound)**:
for any bit assignment `x : Fin K → Bool`,
`‖∏ wHat_t^{x_t} - ∏ w_t^{x_t}‖ ≤ 2 K · B · 2^{-P₀}` (matching Paper eq. line 834). -/
theorem matrix_chain_telescoping_error {K P₀ : ℕ} {B : ℝ} (hB : 0 < B)
    (w wHat : Fin K → ℂ) (x : Fin K → Bool)
    (herr : ∀ t, ‖wHat t - w t‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)))
    (hprod : ∏ t : Fin K, max 1 ‖w t‖ ≤ B)
    (hsmall : (K : ℝ) * (2 : ℝ) ^ (-(P₀ : ℤ)) ≤ 1 / 2) :
    ‖(∏ t : Fin K, if x t then wHat t else 1) - (∏ t : Fin K, if x t then w t else 1)‖ ≤
      2 * (K : ℝ) * B * (2 : ℝ) ^ (-(P₀ : ℤ)) := by
  have hwHat_prod : ∏ t : Fin K, max 1 ‖wHat t‖ ≤ 2 * B :=
    le_of_lt (rounded_weight_prod_le hB w wHat herr hprod hsmall)
  have htele := norm_prod_sub_prod_le
    (fun t : Fin K => if x t then wHat t else 1)
    (fun t : Fin K => if x t then w t else 1)
  refine le_trans htele ?_
  have hterm : ∀ j : Fin K,
      (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), ‖if x t then wHat t else 1‖) *
      ‖(if x j then wHat j else 1) - (if x j then w j else 1)‖ *
      (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), ‖if x t then w t else 1‖) ≤
      2 * B * (2 : ℝ) ^ (-(P₀ : ℤ)) := by
    intro j
    have hdiff : ‖(if x j then wHat j else 1) - (if x j then w j else 1)‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by
      cases x j
      · simp
      · simpa using herr j
    -- Combine disjoint prefix `t < j` and suffix `j < t` via `max 1 ‖wHat t‖` and `max 1 ‖w t‖`.
    have hle_left :
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), ‖if x t then wHat t else 1‖) ≤
        ∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖wHat t‖ := by
      apply real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _)
      intro t _; cases x t <;> simp
    have hle_right :
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), ‖if x t then w t else 1‖) ≤
        ∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖ := by
      apply real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _)
      intro t _; cases x t <;> simp
    have hleft_all :
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖wHat t‖) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖) ≤ 2 * B := by
      have hsub1 : (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖wHat t‖) ≤
          (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ (Finset.univ.filter (fun t : Fin K => t < j)).card *
          (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖w t‖) := by
        have hfac : ∀ t : Fin K, max 1 ‖wHat t‖ ≤ (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) * max 1 ‖w t‖ := by
          intro t
          have htri : ‖wHat t‖ ≤ ‖w t‖ + (2 : ℝ) ^ (-(P₀ : ℤ)) := by
            have := norm_add_le (wHat t - w t) (w t)
            rw [sub_add_cancel] at this; linarith [herr t]
          have hm1 : 1 ≤ max 1 ‖w t‖ := le_max_left _ _
          have hm2 : ‖w t‖ ≤ max 1 ‖w t‖ := le_max_right _ _
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by positivity
          apply max_le <;> nlinarith
        calc ∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖wHat t‖
            ≤ ∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j),
                ((1 + (2 : ℝ) ^ (-(P₀ : ℤ))) * max 1 ‖w t‖) :=
              real_prod_le_prod _ _ _ (fun _ _ => by positivity) (fun t _ => hfac t)
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard_le : (Finset.univ.filter (fun t : Fin K => t < j)).card ≤ K := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin K => t < j))
      have hpow_le : (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ (Finset.univ.filter (fun t : Fin K => t < j)).card ≤ 2 := by
        have h1 : 1 ≤ 1 + (2 : ℝ) ^ (-(P₀ : ℤ)) := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) by positivity]
        have h2 : (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ (Finset.univ.filter (fun t : Fin K => t < j)).card ≤
            (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K := pow_le_pow_right₀ h1 hcard_le
        have h3 : (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K ≤ Real.exp (1 / 2) := by
          have ha : 1 + (2 : ℝ) ^ (-(P₀ : ℤ)) ≤ Real.exp ((2 : ℝ) ^ (-(P₀ : ℤ))) := by
            linarith [Real.add_one_le_exp ((2 : ℝ) ^ (-(P₀ : ℤ)))]
          calc (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ K
              ≤ (Real.exp ((2 : ℝ) ^ (-(P₀ : ℤ)))) ^ K := pow_le_pow_left₀ (by positivity) ha K
            _ = Real.exp ((K : ℝ) * (2 : ℝ) ^ (-(P₀ : ℤ))) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hsmall
        linarith [exp_half_lt_two]
      have hdisj : Disjoint (Finset.univ.filter (fun t : Fin K => t < j))
          (Finset.univ.filter (fun t : Fin K => j < t)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      have hcomb_w :
          (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖w t‖) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖) ≤ B := by
        rw [← Finset.prod_union hdisj]
        refine le_trans ?_ hprod
        exact real_prod_le_prod_subset (Finset.subset_univ _) _ (fun t _ => le_max_left _ _)
      calc (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖wHat t‖) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖)
          ≤ ((1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ (Finset.univ.filter (fun t : Fin K => t < j)).card *
              (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖w t‖)) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖) :=
            mul_le_mul_of_nonneg_right hsub1 (Finset.prod_nonneg (fun _ _ => by positivity))
        _ = (1 + (2 : ℝ) ^ (-(P₀ : ℤ))) ^ (Finset.univ.filter (fun t : Fin K => t < j)).card *
            ((∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖w t‖) *
              (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖)) := by ring
        _ ≤ 2 * B := mul_le_mul hpow_le hcomb_w
            (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
              (Finset.prod_nonneg (fun _ _ => by positivity))) (by norm_num)
    calc (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), ‖if x t then wHat t else 1‖) *
          ‖(if x j then wHat j else 1) - (if x j then w j else 1)‖ *
          (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), ‖if x t then w t else 1‖)
        = ((∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), ‖if x t then wHat t else 1‖) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), ‖if x t then w t else 1‖)) *
          ‖(if x j then wHat j else 1) - (if x j then w j else 1)‖ := by ring
      _ ≤ ((∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), max 1 ‖wHat t‖) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), max 1 ‖w t‖)) *
          (2 : ℝ) ^ (-(P₀ : ℤ)) :=
          mul_le_mul (mul_le_mul hle_left hle_right (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
              (Finset.prod_nonneg (fun _ _ => by positivity))) hdiff (norm_nonneg _)
            (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
              (Finset.prod_nonneg (fun _ _ => by positivity)))
      _ ≤ (2 * B) * (2 : ℝ) ^ (-(P₀ : ℤ)) :=
          mul_le_mul_of_nonneg_right hleft_all (by positivity)
  calc ∑ j : Fin K,
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => t < j), ‖if x t then wHat t else 1‖) *
        ‖(if x j then wHat j else 1) - (if x j then w j else 1)‖ *
        (∏ t ∈ Finset.univ.filter (fun t : Fin K => j < t), ‖if x t then w t else 1‖)
      ≤ ∑ _j : Fin K, (2 * B * (2 : ℝ) ^ (-(P₀ : ℤ))) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = 2 * (K : ℝ) * B * (2 : ℝ) ^ (-(P₀ : ℤ)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **Lemma 6, eq. \eqref{eq:chain-err} & signed numerator magnitude bound**:
under the parameter choice `P₀ = P₁ + (C₁ + 2 C₂ + 10) r² M + ⌈log₂(2K)⌉` and
`P = K P₀ + (C₁ + 2 C₂ + 10) r² M` (with `1 ≤ r`, `16 ≤ M`, `1 ≤ C₁`, `1 ≤ C₂`, `1 ≤ K ≤ 8 r M`),
for any support set `S` of cardinality `|S| ≤ 2^{C₁ r M}` and bit selectors `x : S → Fin K → Bool`:
1. The total rounded sum error satisfies `‖∑_{s ∈ S} ∏ ŵ_t^{x_t} - ∑_{s ∈ S} ∏ w_t^{x_t}‖ ≤ 2^{-P₁}`.
2. The scaled signed integer numerators satisfy `2^{K P₀} · ‖∑_{s ∈ S} ∏ ŵ_t^{x_t}‖ < 2^{P - 2}`. -/
theorem matrix_chain_total_error {ι : Type*} (S : Finset ι)
    {r M C₁ C₂ K P₁ : ℕ} (hr : 1 ≤ r) (hM : 16 ≤ M) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hK : 1 ≤ K) (hcard : S.card ≤ 2 ^ (C₁ * r * M))
    (w wHat : Fin K → ℂ) (x : ι → Fin K → Bool)
    (hprod : ∏ t : Fin K, max 1 ‖w t‖ ≤ (2 : ℝ) ^ (C₂ * r ^ 2 * M))
    (herr : ∀ t, ‖wHat t - w t‖ ≤ (2 : ℝ) ^ (-((P₁ + (C₁ + 2 * C₂ + 10) * r ^ 2 * M + Nat.clog 2 (2 * K)) : ℕ) : ℤ)) :
    let P₀ := P₁ + (C₁ + 2 * C₂ + 10) * r ^ 2 * M + Nat.clog 2 (2 * K)
    let P := K * P₀ + (C₁ + 2 * C₂ + 10) * r ^ 2 * M
    ‖(∑ s ∈ S, ∏ t : Fin K, if x s t then wHat t else 1) -
      (∑ s ∈ S, ∏ t : Fin K, if x s t then w t else 1)‖ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) ∧
    (2 : ℝ) ^ (K * P₀) * ‖∑ s ∈ S, ∏ t : Fin K, if x s t then wHat t else 1‖ < (2 : ℝ) ^ (P - 2) := by
  intro P₀ P
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hCrM : C₁ * r * M ≤ C₁ * r ^ 2 * M := by
    have := Nat.mul_le_mul_left C₁ hr2
    exact Nat.mul_le_mul_right M this
  have h2K_le : 2 * K ≤ 2 ^ Nat.clog 2 (2 * K) := Nat.le_pow_clog (by decide) (2 * K)
  have hK_small : (K : ℝ) * (2 : ℝ) ^ (-(P₀ : ℤ)) ≤ 1 / 2 := by
    have hP0_ge : Nat.clog 2 (2 * K) + 2 ≤ P₀ := by
      have hr2_pos : 1 ≤ r ^ 2 := by nlinarith
      have hterm_ge : 2 ≤ (C₁ + 2 * C₂ + 10) * r ^ 2 * M := by
        calc 2 ≤ 10 * 1 * 16 := by norm_num
          _ ≤ (C₁ + 2 * C₂ + 10) * r ^ 2 * M :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) hr2_pos) hM
      omega
    have hpow : (2 * K : ℝ) * 2 ≤ (2 : ℝ) ^ P₀ := by
      have hnat : 2 * K * 2 ≤ 2 ^ P₀ := by
        calc 2 * K * 2 ≤ 2 ^ Nat.clog 2 (2 * K) * 2 ^ 2 :=
              Nat.mul_le_mul h2K_le (by decide)
          _ = 2 ^ (Nat.clog 2 (2 * K) + 2) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ P₀ := Nat.pow_le_pow_right (by decide) hP0_ge
      exact_mod_cast hnat
    rw [zpow_neg, zpow_natCast]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ P₀ := by positivity
    rw [mul_inv_le_iff₀ h2pos]
    linarith
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ (C₂ * r ^ 2 * M) := by positivity
  constructor
  · rw [← Finset.sum_sub_distrib]
    calc ‖∑ s ∈ S, ((∏ t : Fin K, if x s t then wHat t else 1) -
            (∏ t : Fin K, if x s t then w t else 1))‖
        ≤ ∑ s ∈ S, ‖(∏ t : Fin K, if x s t then wHat t else 1) -
            (∏ t : Fin K, if x s t then w t else 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ S, (2 * (K : ℝ) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ))) :=
          Finset.sum_le_sum (fun s _ =>
            matrix_chain_telescoping_error hBpos w wHat (x s) herr hprod hK_small)
      _ = (S.card : ℝ) * (2 * (K : ℝ) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ))) := by
          simp
      _ ≤ (2 : ℝ) ^ (C₁ * r * M) * ((2 : ℝ) ^ Nat.clog 2 (2 * K) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ))) := by
          have hc : (S.card : ℝ) ≤ (2 : ℝ) ^ (C₁ * r * M) := by exact_mod_cast hcard
          have hk : (2 * (K : ℝ)) ≤ (2 : ℝ) ^ Nat.clog 2 (2 * K) := by exact_mod_cast h2K_le
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ)) := by positivity
          calc (S.card : ℝ) * (2 * (K : ℝ) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ)))
              ≤ (2 : ℝ) ^ (C₁ * r * M) * (2 * (K : ℝ) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ))) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = (2 : ℝ) ^ (C₁ * r * M) * ((2 * (K : ℝ)) * ((2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ)))) := by ring
            _ ≤ (2 : ℝ) ^ (C₁ * r * M) * ((2 : ℝ) ^ Nat.clog 2 (2 * K) * ((2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ (-(P₀ : ℤ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hnn) (by positivity)
            _ = _ := by ring
      _ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := by
          have hexp : C₁ * r * M + Nat.clog 2 (2 * K) + C₂ * r ^ 2 * M + P₁ ≤ P₀ := by
            have : (C₁ + 2 * C₂ + 10) * r ^ 2 * M = C₁ * r ^ 2 * M + 2 * (C₂ * r ^ 2 * M) + 10 * r ^ 2 * M := by ring
            omega
          have hnat : 2 ^ (C₁ * r * M + Nat.clog 2 (2 * K) + C₂ * r ^ 2 * M + P₁) ≤ 2 ^ P₀ :=
            Nat.pow_le_pow_right (by decide) hexp
          have hreal : (2 : ℝ) ^ (C₁ * r * M) * (2 : ℝ) ^ Nat.clog 2 (2 * K) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * (2 : ℝ) ^ P₁ ≤ (2 : ℝ) ^ P₀ := by
            have : (2 : ℝ) ^ (C₁ * r * M + Nat.clog 2 (2 * K) + C₂ * r ^ 2 * M + P₁) ≤ (2 : ℝ) ^ P₀ := by exact_mod_cast hnat
            simpa [pow_add, mul_assoc] using this
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
          have hP0pos : (0 : ℝ) < (2 : ℝ) ^ P₀ := by positivity
          have hP1pos : (0 : ℝ) < (2 : ℝ) ^ P₁ := by positivity
          rw [show (2 : ℝ) ^ (C₁ * r * M) * ((2 : ℝ) ^ Nat.clog 2 (2 * K) * (2 : ℝ) ^ (C₂ * r ^ 2 * M) * ((2 : ℝ) ^ P₀)⁻¹) =
              ((2 : ℝ) ^ (C₁ * r * M) * (2 : ℝ) ^ Nat.clog 2 (2 * K) * (2 : ℝ) ^ (C₂ * r ^ 2 * M)) / (2 : ℝ) ^ P₀ by ring]
          rw [inv_eq_one_div, div_le_div_iff₀ hP0pos hP1pos]
          linarith
  · have hwHat_lt : ∏ t : Fin K, max 1 ‖wHat t‖ < 2 * (2 : ℝ) ^ (C₂ * r ^ 2 * M) :=
      rounded_weight_prod_le hBpos w wHat herr hprod hK_small
    have hsum_le : ‖∑ s ∈ S, ∏ t : Fin K, if x s t then wHat t else 1‖ ≤
        (S.card : ℝ) * (∏ t : Fin K, max 1 ‖wHat t‖) := by
      calc ‖∑ s ∈ S, ∏ t : Fin K, if x s t then wHat t else 1‖
          ≤ ∑ s ∈ S, ‖∏ t : Fin K, if x s t then wHat t else 1‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ S, (∏ t : Fin K, max 1 ‖wHat t‖) := by
            apply Finset.sum_le_sum; intro s _
            rw [norm_prod]
            apply real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _)
            intro t _; cases x s t <;> simp
        _ = (S.card : ℝ) * (∏ t : Fin K, max 1 ‖wHat t‖) := by simp
    have hcard_r : (S.card : ℝ) ≤ (2 : ℝ) ^ (C₁ * r * M) := by exact_mod_cast hcard
    have hP_ge : K * P₀ + C₁ * r * M + C₂ * r ^ 2 * M + 1 ≤ P - 2 := by
      have : (C₁ + 2 * C₂ + 10) * r ^ 2 * M = C₁ * r ^ 2 * M + 2 * (C₂ * r ^ 2 * M) + 10 * r ^ 2 * M := by ring
      have hr2_pos : 1 ≤ r ^ 2 := by nlinarith
      have h10 : 160 ≤ 10 * r ^ 2 * M := by
        calc 160 = 10 * 1 * 16 := by norm_num
          _ ≤ 10 * r ^ 2 * M := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hr2_pos) hM
      omega
    calc (2 : ℝ) ^ (K * P₀) * ‖∑ s ∈ S, ∏ t : Fin K, if x s t then wHat t else 1‖
        ≤ (2 : ℝ) ^ (K * P₀) * ((S.card : ℝ) * (∏ t : Fin K, max 1 ‖wHat t‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (2 : ℝ) ^ (K * P₀) * ((2 : ℝ) ^ (C₁ * r * M) * (∏ t : Fin K, max 1 ‖wHat t‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_r (Finset.prod_nonneg (fun _ _ => by positivity))) (by positivity)
      _ < (2 : ℝ) ^ (K * P₀) * ((2 : ℝ) ^ (C₁ * r * M) * (2 * (2 : ℝ) ^ (C₂ * r ^ 2 * M))) := by
          have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (K * P₀) := by positivity
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (C₁ * r * M) := by positivity
          exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hwHat_lt hpos2) hpos1
      _ = (2 : ℝ) ^ (K * P₀ + C₁ * r * M + C₂ * r ^ 2 * M + 1) := by
          simp only [pow_add, pow_one]; ring
      _ ≤ (2 : ℝ) ^ (P - 2) := by
          have hnat : 2 ^ (K * P₀ + C₁ * r * M + C₂ * r ^ 2 * M + 1) ≤ 2 ^ (P - 2) :=
            Nat.pow_le_pow_right (by decide) hP_ge
          exact_mod_cast hnat

end PrimeDirichletTM2.BTNMath
