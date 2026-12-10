import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic
import PrimeDirichletTM2.Model.Oracles
import PrimeDirichletTM2.NumberTheory.BasicArith
import PrimeDirichletTM2.NumberTheory.GRHArithmetic

/-!
# Unconditional CRT Root Counting and Lemma 10 (`lem:ap-skip`)

Formalizes Lemma 10 (`lem:ap-skip`) from Section 6 of `Paper/main.tex`:

1. **CRT root-counting bound (`card_pow_modEq_le`)**:
   - `card_pow_eq_le_of_isCyclic`: in any finite cyclic commutative group `G`, `x ^ ν = c`
     (`ν ≥ 1`) has at most `ν` solutions.
   - `card_pow_eq_units_two_pow_le`: in `(ZMod (2 ^ f))ˣ`, `x ^ ν = c` has at most `2 * ν`
     solutions.
   - `card_pow_modEq_le`: for `N ≥ 1`, `Nat.Coprime k N`, and `ν ≥ 1`, the congruence
     `x ^ ν ≡ k [MOD N]` has at most `2 * ν ^ ω(N)` solutions in `ZMod N`.
2. **Distinct prime-factor count bound (`omega_le_bound`)**:
   - For all `N ≥ 16`, `ω(N) = N.primeFactors.card ≤ 8 * M / log M` where `M = bitLen N`.
3. **Unconditional high prime-power skip count (`lemma_10_ap_skip` / `ap_skip_count_bound`)**:
   - For any `A ≥ 1`, there exists `C_skip > 0` such that for all `N ≥ 16`, coprime `1 ≤ k < N`,
     and `T ≤ A * N ^ 5`, the number of proper prime powers `p ^ ν ≤ T` with `p ^ ν ≡ k [MOD N]`
     and `ν ≥ 7` is at most `2 ^ (C_skip * M * log(log M) / log M)`.
-/

open PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.NumberTheory

/-! ## Elementary Real-Logarithm Helpers -/

/-- Elementary bound `Real.log x ≤ 2 * Real.sqrt x` for all `x > 0`. -/
private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`. -/
private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-! ## Section 1: Group-Theoretic CRT Root Counting Modulo `N` -/

/-- In any finite cyclic commutative group `G`, the equation `x ^ ν = c` (`ν ≥ 1`) has at most `ν`
solutions. -/
theorem card_pow_eq_le_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (c : G) {ν : ℕ} (hν : 1 ≤ ν) :
    (Finset.univ.filter (fun x : G => x ^ ν = c)).card ≤ ν := by
  have hker : (Finset.univ.filter (fun y : G => y ^ ν = 1)).card ≤ ν := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    set n := orderOf g
    have hn_pos : 0 < n := orderOf_pos g
    set d := Nat.gcd n ν
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n (by omega)
    set q := n / d
    set s := ν / d
    have hqd : q * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n ν)
    have hsd : s * d = ν := Nat.div_mul_cancel (Nat.gcd_dvd_right n ν)
    have hcop_qs : Nat.Coprime q s := Nat.coprime_div_gcd_div_gcd hd_pos
    have hsub : Finset.univ.filter (fun y : G => y ^ ν = 1) ⊆
        (Finset.range d).image (fun t => g ^ (q * t)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      set r : ℕ := (k % (n : ℤ)).toNat
      have hr_cast : (r : ℤ) = k % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      have hr_lt : r < n := by
        have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
        omega
      have hgk : g ^ k = g ^ r := by
        rw [← zpow_mod_orderOf g k, ← hr_cast, zpow_natCast]
      rw [hgk] at hy ⊢
      have hpow1 : g ^ (r * ν) = 1 := by rwa [pow_mul]
      have hdvd_n : n ∣ r * ν := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      have hdvd_mul : q * d ∣ (r * s) * d := by
        rw [hqd, mul_assoc, hsd]
        exact hdvd_n
      have hdvd_rs : q ∣ r * s := Nat.dvd_of_mul_dvd_mul_right hd_pos hdvd_mul
      have hdvd_r : q ∣ r := hcop_qs.dvd_of_dvd_mul_right hdvd_rs
      obtain ⟨t, ht⟩ := hdvd_r
      have ht_lt : t < d := by
        have : q * t < q * d := by rw [← ht, hqd]; exact hr_lt
        exact Nat.lt_of_mul_lt_mul_left this
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, by rw [← ht]⟩
    calc (Finset.univ.filter (fun y : G => y ^ ν = 1)).card
        ≤ ((Finset.range d).image (fun t => g ^ (q * t))).card := Finset.card_le_card hsub
      _ ≤ (Finset.range d).card := Finset.card_image_le
      _ = d := Finset.card_range d
      _ ≤ ν := Nat.gcd_le_right n (by omega)
  by_cases hne : (Finset.univ.filter (fun x : G => x ^ ν = c)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
    have hcard_eq :
        (Finset.univ.filter (fun x : G => x ^ ν = c)).card ≤
          (Finset.univ.filter (fun y : G => y ^ ν = 1)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x * x₀⁻¹)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [mul_pow, inv_pow, hx, hx₀, mul_inv_cancel]
      · intro x₁ _ x₂ _ hEq
        exact mul_right_cancel hEq
    exact le_trans hcard_eq hker
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le ν

/-- In `(ZMod (2 ^ f))ˣ`, the equation `x ^ ν = c` (`ν ≥ 1`) has at most `2 * ν` solutions. -/
theorem card_pow_eq_units_two_pow_le (f : ℕ) (c : (ZMod (2 ^ f))ˣ) {ν : ℕ} (hν : 1 ≤ ν) :
    (Finset.univ.filter (fun x : (ZMod (2 ^ f))ˣ => x ^ ν = c)).card ≤ 2 * ν := by
  by_cases hf : f ≤ 2
  · have : IsCyclic (ZMod (2 ^ f))ˣ := (ZMod.isCyclic_units_two_pow_iff f).mpr hf
    have h1 := card_pow_eq_le_of_isCyclic c hν
    omega
  · push Not at hf
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, f = m + 2 := ⟨f - 2, by omega⟩
    have hcop5 : Nat.Coprime 5 (2 ^ (m + 2)) := by
      apply Nat.Coprime.pow_right
      decide
    let u5 : (ZMod (2 ^ (m + 2)))ˣ := ZMod.unitOfCoprime 5 hcop5
    let H : Subgroup (ZMod (2 ^ (m + 2)))ˣ := Subgroup.zpowers u5
    have : IsCyclic H := ⟨⟨⟨u5, Subgroup.mem_zpowers u5⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨k, ?_⟩
      apply Subtype.ext
      simpa using hk⟩⟩
    have hord5 : orderOf u5 = 2 ^ m := by
      rw [← orderOf_injective _ Units.coeHom_injective u5, Units.coeHom_apply]
      have hval : (u5 : ZMod (2 ^ (m + 2))) = (5 : ZMod (2 ^ (m + 2))) := by
        simp [u5]
      rw [hval]
      exact ZMod.orderOf_five m
    have hcardH : Fintype.card H = 2 ^ m := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord5]
    have h4dvd : 4 ∣ 2 ^ (m + 2) := by
      rw [pow_add]
      exact dvd_mul_left (2 ^ 2) (2 ^ m)
    have hneg1_not_H : (-1 : (ZMod (2 ^ (m + 2)))ˣ) ∉ H := by
      intro hmem
      let φ : (ZMod (2 ^ (m + 2)))ˣ →* (ZMod 4)ˣ := ZMod.unitsMap h4dvd
      have hφ5 : φ u5 = 1 := by
        apply Units.ext
        rw [ZMod.unitsMap_val]
        have hval : (u5 : ZMod (2 ^ (m + 2))) = (5 : ZMod (2 ^ (m + 2))) := by
          simp [u5]
        rw [hval]
        have hcast : ((5 : ZMod (2 ^ (m + 2))).cast : ZMod 4) = (5 : ZMod 4) := by
          change (((5 : ℕ) : ZMod (2 ^ (m + 2))).cast : ZMod 4) = ((5 : ℕ) : ZMod 4)
          exact ZMod.cast_natCast h4dvd 5
        rw [hcast]
        decide
      have hφ_all : ∀ x ∈ H, φ x = 1 := by
        intro x hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        rw [map_zpow, hφ5, one_zpow]
      have hφ_neg : φ (-1) = 1 := hφ_all (-1) hmem
      have hneg_ne : φ (-1) ≠ 1 := by
        intro heq
        have hval := congrArg Units.val heq
        rw [ZMod.unitsMap_val] at hval
        have h1 : ((-1 : (ZMod (2 ^ (m + 2)))ˣ) : ZMod (2 ^ (m + 2))) = (-1 : ZMod (2 ^ (m + 2))) := rfl
        rw [h1] at hval
        have hcast : ((-1 : ZMod (2 ^ (m + 2))).cast : ZMod 4) = (-1 : ZMod 4) := by
          have := map_neg (ZMod.castHom h4dvd (ZMod 4)) 1
          rw [map_one] at this
          simpa [ZMod.castHom_apply] using this
        rw [hcast] at hval
        exact absurd hval (by decide)
      exact hneg_ne hφ_neg
    let S_pos : Finset (ZMod (2 ^ (m + 2)))ˣ := Finset.univ.filter (fun x => x ∈ H)
    let S_neg : Finset (ZMod (2 ^ (m + 2)))ˣ := S_pos.image (fun x => -x)
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hy₁ hy₂
      obtain ⟨x, hxH, hxy⟩ := hy₂
      have hneg1 : (-1 : (ZMod (2 ^ (m + 2)))ˣ) = y * x⁻¹ := by
        rw [← hxy]
        simp [neg_mul]
      rw [hneg1] at hneg1_not_H
      exact hneg1_not_H (H.mul_mem hy₁ (H.inv_mem hxH))
    have hcard_pos : S_pos.card = 2 ^ m := by
      simpa [S_pos, Fintype.card_subtype] using hcardH
    have hcard_neg : S_neg.card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ neg_injective, hcard_pos]
    have hcard_univ : Fintype.card (ZMod (2 ^ (m + 2)))ˣ = 2 ^ (m + 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [pow_succ]
    have hunion : S_pos ∪ S_neg = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard_univ, Finset.card_union_of_disjoint hdisj, hcard_pos, hcard_neg,
        pow_succ, mul_two]
    have hcover : ∀ x : (ZMod (2 ^ (m + 2)))ˣ, x ∈ H ∨ -x ∈ H := by
      intro x
      have hx : x ∈ S_pos ∪ S_neg := by rw [hunion]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx with h1 | h2
      · left; exact (Finset.mem_filter.mp h1).2
      · right
        rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
        rw [neg_neg]
        exact (Finset.mem_filter.mp hy).2
    have hboundH : ∀ d : (ZMod (2 ^ (m + 2)))ˣ,
        (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ∈ H ∧ x ^ ν = d)).card ≤ ν := by
      intro d
      by_cases hne : (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ∈ H ∧ x ^ ν = d)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
        have hdH : d ∈ H := by rw [← hx₀.2]; exact H.pow_mem hx₀.1 ν
        have hle :
            (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ∈ H ∧ x ^ ν = d)).card ≤
              (Finset.univ.filter (fun y : H => y ^ ν = ⟨d, hdH⟩)).card := by
          apply Finset.card_le_card_of_injOn (fun x => if hx : x ∈ H then ⟨x, hx⟩ else 1)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [dite_eq_left hx.1]
            apply Subtype.ext
            simpa using hx.2
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            dsimp only at heq
            rw [dite_eq_left hx₁.1, dite_eq_left hx₂.1] at heq
            exact congrArg Subtype.val heq
        exact le_trans hle (card_pow_eq_le_of_isCyclic (⟨d, hdH⟩ : H) hν)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]
        exact Nat.zero_le ν
    have hsplit :
        Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ^ ν = c) ⊆
          Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ∈ H ∧ x ^ ν = c) ∪
          Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => -x ∈ H ∧ x ^ ν = c) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      rcases hcover x with h1 | h2
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨h2, hx⟩
    have hneg_card :
        (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => -x ∈ H ∧ x ^ ν = c)).card ≤
          (Finset.univ.filter (fun y : (ZMod (2 ^ (m + 2)))ˣ =>
            y ∈ H ∧ y ^ ν = (-1) ^ ν * c)).card := by
      apply Finset.card_le_card_of_injOn (fun x => -x)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨hx.1, ?_⟩
        rw [show -x = (-1) * x by simp, mul_pow, hx.2]
      · intro x₁ _ x₂ _ heq
        exact neg_injective heq
    calc (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ^ ν = c)).card
        ≤ (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ∈ H ∧ x ^ ν = c) ∪
            Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => -x ∈ H ∧ x ^ ν = c)).card :=
          Finset.card_le_card hsplit
      _ ≤ (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => x ∈ H ∧ x ^ ν = c)).card +
            (Finset.univ.filter (fun x : (ZMod (2 ^ (m + 2)))ˣ => -x ∈ H ∧ x ^ ν = c)).card :=
          Finset.card_union_le _ _
      _ ≤ ν + ν := add_le_add (hboundH c) (le_trans hneg_card (hboundH ((-1) ^ ν * c)))
      _ = 2 * ν := by ring

/-- Multiplicativity of `ν`-th root counts in `(ZMod N)ˣ` across coprime factors via CRT. -/
private theorem card_pow_eq_units_mul_of_coprime {a b ν : ℕ} [NeZero a] [NeZero b]
    (hcop : Nat.Coprime a b) (c : (ZMod (a * b))ˣ) :
    (Finset.univ.filter (fun x : (ZMod (a * b))ˣ => x ^ ν = c)).card =
      (Finset.univ.filter (fun x : (ZMod a)ˣ =>
        x ^ ν = (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv c)).1)).card *
      (Finset.univ.filter (fun x : (ZMod b)ˣ =>
        x ^ ν = (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv c)).2)).card := by
  let e : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  let S_ab := Finset.univ.filter (fun x : (ZMod (a * b))ˣ => x ^ ν = c)
  let S_a := Finset.univ.filter (fun x : (ZMod a)ˣ => x ^ ν = (e c).1)
  let S_b := Finset.univ.filter (fun x : (ZMod b)ˣ => x ^ ν = (e c).2)
  change S_ab.card = S_a.card * S_b.card
  rw [← Finset.card_product]
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simp only [S_ab, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_product, S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and]
    have he : (e x) ^ ν = e c := by rw [← map_pow, hx]
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro x₁ _ x₂ _ hEq
    exact e.injective hEq
  · intro p hp
    simp only [Finset.mem_product, S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [S_ab, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, e.apply_symm_apply]
    exact Prod.ext hp.1 hp.2

/-- For odd `N ≥ 1`, `x ^ ν = c` in `(ZMod N)ˣ` has at most `ν ^ ω(N)` solutions. -/
private theorem card_pow_eq_units_odd_le :
    ∀ (r : ℕ) (N : ℕ) [NeZero N], 1 ≤ N → Odd N → N.primeFactors.card = r →
      ∀ (c : (ZMod N)ˣ) {ν : ℕ}, 1 ≤ ν →
        (Finset.univ.filter (fun x : (ZMod N)ˣ => x ^ ν = c)).card ≤ ν ^ r := by
  intro r
  induction r with
  | zero =>
    intro N _ hN _ hcard c ν _
    have hN1 : N = 1 := by
      by_contra hne
      have hmin : N.minFac ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd N, by omega⟩
      have hpos : 0 < N.primeFactors.card := Finset.card_pos.mpr ⟨_, hmin⟩
      omega
    subst hN1
    have hcard1 : Fintype.card (ZMod 1)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient]; norm_num
    calc (Finset.univ.filter (fun x : (ZMod 1)ˣ => x ^ ν = c)).card
        ≤ (Finset.univ : Finset (ZMod 1)ˣ).card := Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, hcard1]
      _ = ν ^ 0 := by simp
  | succ r ih =>
    intro N _ hN hodd hcard c ν hν
    have hN_ne1 : N ≠ 1 := by
      rintro rfl
      simp at hcard
    set q := N.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hN_ne1
    have hq_dvd : q ∣ N := Nat.minFac_dvd N
    have hq_ne2 : q ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ N := h2 ▸ hq_dvd
      obtain ⟨k, hk⟩ := hodd
      omega
    set f := N.factorization q
    have hf_pos : 1 ≤ f := hq_prime.factorization_pos_of_dvd (by omega) hq_dvd
    have hqf_dvd : q ^ f ∣ N := Nat.ordProj_dvd N q
    set M := N / q ^ f
    have hNM : q ^ f * M = N := Nat.mul_div_cancel' hqf_dvd
    have hqf_pos : 0 < q ^ f := pow_pos hq_prime.pos f
    have hM_pos : 1 ≤ M := Nat.div_pos (Nat.le_of_dvd (by omega) hqf_dvd) hqf_pos
    have : NeZero (q ^ f) := ⟨Nat.ne_of_gt hqf_pos⟩
    have : NeZero M := ⟨by omega⟩
    have : NeZero (q ^ f * M) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt hqf_pos) (by omega)⟩
    have hcop_qM : Nat.Coprime (q ^ f) M := by
      have hcop1 : Nat.Coprime q M := by
        rw [hq_prime.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hq_prime (by omega)
      exact hcop1.pow_left f
    have hM_odd : Odd M := by
      rw [Nat.odd_iff]
      by_contra hne
      have h2M : 2 ∣ M := by omega
      have h2N : 2 ∣ N := hNM ▸ dvd_mul_of_dvd_right h2M (q ^ f)
      obtain ⟨k, hk⟩ := hodd
      omega
    have hpf_eq : N.primeFactors = insert q M.primeFactors := by
      rw [← hNM, Nat.primeFactors_mul (Nat.ne_of_gt hqf_pos) (by omega),
        Nat.primeFactors_pow q (by omega), hq_prime.primeFactors]
      simp
    have hq_not_M : q ∉ M.primeFactors := by
      intro hmem
      exact Nat.not_dvd_ordCompl hq_prime (by omega) (Nat.dvd_of_mem_primeFactors hmem)
    have hcard_M : M.primeFactors.card = r := by
      rw [hpf_eq, Finset.card_insert_of_notMem hq_not_M] at hcard
      omega
    have hrew :
        (Finset.univ.filter (fun x : (ZMod N)ˣ => x ^ ν = c)).card =
          (Finset.univ.filter (fun x : (ZMod (q ^ f * M))ˣ =>
            x ^ ν = (Units.mapEquiv (ZMod.ringEquivCongr hNM.symm).toMulEquiv) c)).card := by
      let eN := Units.mapEquiv (ZMod.ringEquivCongr hNM.symm).toMulEquiv
      apply Finset.card_bij (fun x _ => eN x)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← map_pow, hx]
      · intro x₁ _ x₂ _ hEq
        exact eN.injective hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨eN.symm y, ?_, eN.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply eN.injective
        rw [map_pow, eN.apply_symm_apply, hy]
    rw [hrew, card_pow_eq_units_mul_of_coprime hcop_qM]
    have : IsCyclic (ZMod (q ^ f))ˣ := ZMod.isCyclic_units_of_prime_pow q hq_prime hq_ne2 f
    have h1 := card_pow_eq_le_of_isCyclic
      (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop_qM).toMulEquiv
        ((Units.mapEquiv (ZMod.ringEquivCongr hNM.symm).toMulEquiv) c))).1 hν
    have h2 := ih M hM_pos hM_odd hcard_M
      (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop_qM).toMulEquiv
        ((Units.mapEquiv (ZMod.ringEquivCongr hNM.symm).toMulEquiv) c))).2 hν
    calc _ ≤ ν * ν ^ r := Nat.mul_le_mul h1 h2
      _ = ν ^ (r + 1) := by rw [pow_succ, mul_comm]

/-- **Lemma 10 (Group-theoretic CRT root-count lemma)**:
For `N ≥ 1`, `Nat.Coprime k N`, and `ν ≥ 1`, the number of `x ∈ ZMod N` with `x ^ ν = k` is at
most `2 * ν ^ ω(N)`. -/
theorem card_pow_modEq_le {N k ν : ℕ} [NeZero N] (hN : 1 ≤ N) (hcop : Nat.Coprime k N)
    (hν : 1 ≤ ν) :
    (Finset.univ.filter (fun x : ZMod N => x ^ ν = (k : ZMod N))).card ≤
      2 * ν ^ N.primeFactors.card := by
  classical
  let uk : (ZMod N)ˣ := ZMod.unitOfCoprime k hcop
  have htoUnits :
      (Finset.univ.filter (fun x : ZMod N => x ^ ν = (k : ZMod N))).card ≤
        (Finset.univ.filter (fun x : (ZMod N)ˣ => x ^ ν = uk)).card := by
    have hunit : ∀ x : ZMod N, x ^ ν = (k : ZMod N) → IsUnit x := by
      intro x hx
      have hpow_unit : IsUnit (x ^ ν) := by
        rw [hx]
        exact (ZMod.isUnit_iff_coprime k N).mpr hcop
      exact (isUnit_pow_iff (by omega : ν ≠ 0)).mp hpow_unit
    apply Finset.card_le_card_of_injOn (fun x => if hx : IsUnit x then hx.unit else 1)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hu := hunit x hx
      rw [dite_eq_left hu]
      apply Units.ext
      simpa [uk, ZMod.coe_unitOfCoprime] using hx
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hu₁ := hunit x₁ hx₁
      have hu₂ := hunit x₂ hx₂
      dsimp only at heq
      rw [dite_eq_left hu₁, dite_eq_left hu₂] at heq
      have hval := congrArg Units.val heq
      simpa using hval
  set a := N.factorization 2
  set N_odd := N / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ N := Nat.ordProj_dvd N 2
  have hN_eq : 2 ^ a * N_odd = N := Nat.mul_div_cancel' h2a_dvd
  have hN_odd_pos : 1 ≤ N_odd := Nat.div_pos (Nat.le_of_dvd hN h2a_dvd) (Nat.two_pow_pos a)
  have : NeZero N_odd := ⟨by omega⟩
  have : NeZero (2 ^ a * N_odd) := ⟨by positivity⟩
  have hN_odd_not2 : ¬ (2 ∣ N_odd) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hN_odd_odd : Odd N_odd := by
    rw [Nat.odd_iff]
    omega
  have hcop2 : Nat.Coprime (2 ^ a) N_odd :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hN_odd_not2).pow_left a
  have hrew :
      (Finset.univ.filter (fun x : (ZMod N)ˣ => x ^ ν = uk)).card =
        (Finset.univ.filter (fun x : (ZMod (2 ^ a * N_odd))ˣ =>
          x ^ ν = (Units.mapEquiv (ZMod.ringEquivCongr hN_eq.symm).toMulEquiv) uk)).card := by
    let eN := Units.mapEquiv (ZMod.ringEquivCongr hN_eq.symm).toMulEquiv
    apply Finset.card_bij (fun x _ => eN x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_pow, hx]
    · intro x₁ _ x₂ _ hEq
      exact eN.injective hEq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨eN.symm y, ?_, eN.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply eN.injective
      rw [map_pow, eN.apply_symm_apply, hy]
  refine le_trans htoUnits ?_
  rw [hrew, card_pow_eq_units_mul_of_coprime hcop2]
  have hodd_bound := card_pow_eq_units_odd_le N_odd.primeFactors.card N_odd hN_odd_pos hN_odd_odd rfl
    (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop2).toMulEquiv
      ((Units.mapEquiv (ZMod.ringEquivCongr hN_eq.symm).toMulEquiv) uk))).2 hν
  by_cases ha : a = 0
  · have hN_eq_odd : N_odd = N := by rw [← hN_eq, ha]; simp
    have h20 : (Finset.univ.filter (fun x : (ZMod (2 ^ a))ˣ =>
        x ^ ν = (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop2).toMulEquiv
          ((Units.mapEquiv (ZMod.ringEquivCongr hN_eq.symm).toMulEquiv) uk))).1)).card ≤ 1 := by
      have hcard1 : Fintype.card (ZMod (2 ^ a))ˣ = 1 := by rw [ha]; decide
      calc _ ≤ (Finset.univ : Finset (ZMod (2 ^ a))ˣ).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, hcard1]
    have hpf_eq : N_odd.primeFactors = N.primeFactors := congrArg Nat.primeFactors hN_eq_odd
    rw [hpf_eq] at hodd_bound
    calc _ ≤ 1 * ν ^ N.primeFactors.card := Nat.mul_le_mul h20 hodd_bound
      _ ≤ 2 * ν ^ N.primeFactors.card := Nat.mul_le_mul_right _ (by decide)
  · have h2bound := card_pow_eq_units_two_pow_le a
      (MulEquiv.prodUnits (Units.mapEquiv (ZMod.chineseRemainder hcop2).toMulEquiv
        ((Units.mapEquiv (ZMod.ringEquivCongr hN_eq.symm).toMulEquiv) uk))).1 hν
    have hpf_eq : N.primeFactors = insert 2 N_odd.primeFactors := by
      rw [← hN_eq, Nat.primeFactors_mul (by positivity) (by omega),
        Nat.primeFactors_pow 2 ha, Nat.prime_two.primeFactors]
      simp
    have h2_not : 2 ∉ N_odd.primeFactors := by
      intro hmem
      exact hN_odd_not2 (Nat.dvd_of_mem_primeFactors hmem)
    have hcard_eq : N.primeFactors.card = N_odd.primeFactors.card + 1 := by
      rw [hpf_eq, Finset.card_insert_of_notMem h2_not]
    calc _ ≤ (2 * ν) * ν ^ N_odd.primeFactors.card := Nat.mul_le_mul h2bound hodd_bound
      _ = 2 * (ν * ν ^ N_odd.primeFactors.card) := by ring
      _ = 2 * ν ^ (N_odd.primeFactors.card + 1) := by rw [pow_succ, mul_comm (ν ^ _)]
      _ = 2 * ν ^ N.primeFactors.card := by rw [hcard_eq]

/-! ## Section 2: `ω(N) = O(M / log M)` Bound and Lemma 10 (`lem:ap-skip`) -/

/-- Elementary upper bound on the distinct prime-factor count `ω(N)`:
for all `N ≥ 16`, `(N.primeFactors.card : ℝ) ≤ 8 * (bitLen N : ℝ) / Real.log (bitLen N : ℝ)`. -/
theorem omega_le_bound {N : ℕ} (hN : 16 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 8 * (bitLen N : ℝ) / Real.log (bitLen N : ℝ) := by
  set M := bitLen N
  set ω := N.primeFactors.card
  have hM5 : 5 ≤ M := by
    dsimp [M, bitLen]
    have : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  by_cases hsmall : (ω : ℝ) ≤ 4 * Real.sqrt (M : ℝ)
  · have hlog_le : Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := log_le_two_mul_sqrt hM_pos
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
      rw [le_div_iff₀ hlogM_pos]
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      nlinarith
    calc (ω : ℝ) ≤ 4 * Real.sqrt (M : ℝ) := hsmall
      _ ≤ 4 * (2 * (M : ℝ) / Real.log (M : ℝ)) := by linarith
      _ = 8 * (M : ℝ) / Real.log (M : ℝ) := by ring
  · push Not at hsmall
    set t := ω / 2
    have hω_ge9 : 9 ≤ ω := by
      have hsq : (2 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        have h4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
        calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h4
      have : (8 : ℝ) < (ω : ℝ) := by linarith
      have : 8 < ω := by exact_mod_cast this
      omega
    have ht_ge4 : 4 ≤ t := by omega
    have hω_le_3t : ω ≤ 3 * t := by omega
    have hprod_le_N : ∏ p ∈ N.primeFactors, p ≤ N :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
    let S_hi := N.primeFactors.filter (fun p => t ≤ p)
    let S_lo := N.primeFactors.filter (fun p => ¬ (t ≤ p))
    have hlo_sub : S_lo ⊆ Finset.range t := by
      intro p hp
      simp only [S_lo, Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    have hlo_card : S_lo.card ≤ t := by
      calc S_lo.card ≤ (Finset.range t).card := Finset.card_le_card hlo_sub
        _ = t := Finset.card_range t
    have hsum_card : S_hi.card + S_lo.card = ω := Finset.card_filter_add_card_filter_not _
    have hhi_card : t ≤ S_hi.card := by omega
    have htt_le_N : t ^ t ≤ N := by
      calc t ^ t ≤ t ^ S_hi.card := Nat.pow_le_pow_right (by omega) hhi_card
        _ = ∏ _p ∈ S_hi, t := by simp
        _ ≤ ∏ p ∈ S_hi, p :=
            Finset.prod_le_prod (fun p hp => (Finset.mem_filter.mp hp).2)
        _ ≤ ∏ p ∈ N.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
        _ ≤ N := hprod_le_N
    have htt_lt_2M : (t : ℝ) ^ t ≤ (2 : ℝ) ^ M := by
      have h1 : t ^ t ≤ 2 ^ M := le_trans htt_le_N (le_of_lt (lt_two_pow_bitLen N))
      exact_mod_cast h1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht_ge_sqrt : Real.sqrt (M : ℝ) ≤ (t : ℝ) := by
      have h2t : (ω : ℝ) ≤ 2 * (t : ℝ) + 1 := by
        have : ω ≤ 2 * t + 1 := by omega
        exact_mod_cast this
      have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        have h4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
        calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h4
      linarith
    have hlogt_ge : Real.log (M : ℝ) / 2 ≤ Real.log (t : ℝ) := by
      rw [← Real.log_sqrt hM_pos.le]
      exact Real.log_le_log (Real.sqrt_pos.mpr hM_pos) ht_ge_sqrt
    have hlog_ineq : (t : ℝ) * Real.log (t : ℝ) ≤ (M : ℝ) := by
      have h1 : Real.log ((t : ℝ) ^ t) ≤ Real.log ((2 : ℝ) ^ M) :=
        Real.log_le_log (by positivity) htt_lt_2M
      rw [Real.log_pow, Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      nlinarith
    have ht_le : (t : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
      rw [le_div_iff₀ hlogM_pos]
      nlinarith [mul_le_mul_of_nonneg_left hlogt_ge ht_pos.le]
    have hω_le_r : (ω : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hω_le_3t
    calc (ω : ℝ) ≤ 3 * (t : ℝ) := hω_le_r
      _ ≤ 3 * (2 * (M : ℝ) / Real.log (M : ℝ)) := by linarith
      _ = 6 * ((M : ℝ) / Real.log (M : ℝ)) := by ring
      _ ≤ 8 * ((M : ℝ) / Real.log (M : ℝ)) := by
          have : 0 ≤ (M : ℝ) / Real.log (M : ℝ) := by positivity
          linarith
      _ = 8 * (M : ℝ) / Real.log (M : ℝ) := by ring

/-- Helper: for `M ≥ 5`, `3 / 2 ≤ Real.log M` and `1 / 3 ≤ Real.log (Real.log M)`. -/
theorem log_log_ge_one_third {M : ℕ} (hM : 5 ≤ M) :
    (3 / 2 : ℝ) ≤ Real.log (M : ℝ) ∧ (1 / 3 : ℝ) ≤ Real.log (Real.log (M : ℝ)) := by
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hexp32 : Real.exp (3 / 2 : ℝ) ≤ (5 : ℝ) := by
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h3 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = 3 := by norm_num
      rw [h3]
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he3]
      have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 3
        _ ≤ (5 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlogM : (3 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
    calc (3 / 2 : ℝ) = Real.log (Real.exp (3 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans hexp32 hM5)
  have hloglog : (1 / 3 : ℝ) ≤ Real.log (Real.log (M : ℝ)) := by
    have h1 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    exact le_trans h1 (Real.log_le_log (by norm_num) hlogM)
  exact ⟨hlogM, hloglog⟩

/-- The finite set of surviving proper prime powers `p^ν ≤ T` with `p^ν ≡ k [MOD N]` and `ν ≥ 7`. -/
noncomputable def highPrimePowers (T N k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 T).filter (fun m =>
    m ≡ k [MOD N] ∧ ∃ p ν : ℕ, p.Prime ∧ 7 ≤ ν ∧ m = p ^ ν)

/-- **Lemma 10 (`lem:ap-skip`) — Unconditional Count of High Prime Powers in a Progression**:
For any constant `A ≥ 1`, there exists a uniform constant `C_skip > 0` (depending only on `A`)
such that for all `N ≥ 16`, coprime `1 ≤ k < N`, and `T : ℕ` with `(T : ℝ) ≤ A * N ^ 5`,
`|(highPrimePowers T N k)| ≤ 2 ^ (C_skip * M * log(log M) / log M)` where `M = bitLen N`. -/
theorem lemma_10_ap_skip {A : ℝ} (hA : 1 ≤ A) :
    ∃ C_skip : ℝ, 0 < C_skip ∧
      ∀ (N k T : ℕ), 16 ≤ N → 1 ≤ k → k < N → Nat.Coprime k N →
        (T : ℝ) ≤ A * (N : ℝ) ^ 5 →
        ((highPrimePowers T N k).card : ℝ) ≤
          (2 : ℝ) ^ (C_skip * (bitLen N : ℝ) * Real.log (Real.log (bitLen N : ℝ)) /
            Real.log (bitLen N : ℝ)) := by
  set qA : ℕ := ⌈A⌉₊
  have hqA_ge1 : 1 ≤ qA := by
    have : (1 : ℝ) ≤ (qA : ℝ) := le_trans hA (Nat.le_ceil A)
    exact_mod_cast this
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA
  set C₁ : ℝ := 2 * (3 * Real.log (2 * (qA : ℝ)) + 50)
  set C₂ : ℝ := 2 * (3 * Real.log ((qA : ℝ) + 5) + 3 * (Real.log A + 5) + 12)
  set C_skip : ℝ := max C₁ C₂ + 3
  have hC_skip_pos : 0 < C_skip := by
    have hq2 : (1 : ℝ) ≤ 2 * (qA : ℝ) := by
      have : (1 : ℝ) ≤ (qA : ℝ) := by exact_mod_cast hqA_ge1
      linarith
    have h1 : 0 ≤ Real.log (2 * (qA : ℝ)) := Real.log_nonneg hq2
    have hC1 : 0 < C₁ := by dsimp [C₁]; linarith
    dsimp [C_skip]
    linarith [le_max_left C₁ C₂]
  refine ⟨C_skip, hC_skip_pos, fun N k T hN hk1 hkN hcop hT_le => ?_⟩
  classical
  have : NeZero N := ⟨by omega⟩
  set M := bitLen N
  have hM5 : 5 ≤ M := by
    dsimp [M, bitLen]
    have : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hll := log_log_ge_one_third hM5
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith [hll.1]
  have hloglogM_pos : 0 < Real.log (Real.log (M : ℝ)) := by linarith [hll.2]
  set E : ℝ := (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ)
  have hM_div_log_ge1 : (1 : ℝ) ≤ (M : ℝ) / Real.log (M : ℝ) := by
    rw [le_div_iff₀ hlogM_pos, one_mul]
    have := Real.log_le_sub_one_of_pos hM_pos
    linarith
  have hE_ge : (1 / 3 : ℝ) ≤ E := by
    dsimp only [E]
    rw [mul_div_right_comm]
    have h1 : (1 : ℝ) * (1 / 3 : ℝ) ≤ ((M : ℝ) / Real.log (M : ℝ)) * Real.log (Real.log (M : ℝ)) :=
      mul_le_mul hM_div_log_ge1 hll.2 (by norm_num) (by positivity)
    linarith
  by_cases hT2 : T < 2
  · have hempty : highPrimePowers T N k = ∅ := by
      ext m
      simp only [highPrimePowers, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hT2
    set ν_max := Nat.log 2 T
    set ν₀ := ⌈(Real.log (M : ℝ)) ^ 2⌉₊
    have hν₀_ge2 : 2 ≤ ν₀ := by
      have h1 : (2 : ℝ) ≤ (Real.log (M : ℝ)) ^ 2 := by nlinarith [hll.1]
      have h2 : (2 : ℝ) ≤ (ν₀ : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    have hν₀_le : (ν₀ : ℝ) ≤ 2 * (Real.log (M : ℝ)) ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (Real.log (M : ℝ)) ^ 2)
      nlinarith [hll.1]
    have hν_max_le : ν_max ≤ (qA + 5) * M := by
      have hT_lt : T < 2 ^ ((qA + 5) * M) := by
        have hN_lt : (N : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast lt_two_pow_bitLen N
        have hA_le_pow : A ≤ (2 : ℝ) ^ (qA * M) := by
          have h1 : A ≤ (qA : ℝ) := Nat.le_ceil A
          have h2 : qA < 2 ^ qA := Nat.lt_two_pow_self
          have h3 : (qA : ℝ) < (2 : ℝ) ^ qA := by exact_mod_cast h2
          have h4 : (2 : ℝ) ^ qA ≤ (2 : ℝ) ^ (qA * M) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right qA (by omega))
          linarith
        have hT_r : (T : ℝ) < (2 : ℝ) ^ ((qA + 5) * M) := by
          calc (T : ℝ) ≤ A * (N : ℝ) ^ 5 := hT_le
            _ < A * ((2 : ℝ) ^ M) ^ 5 := by
                apply mul_lt_mul_of_pos_left _ (by linarith)
                exact pow_lt_pow_left₀ hN_lt (Nat.cast_nonneg N) (by norm_num)
            _ ≤ (2 : ℝ) ^ (qA * M) * ((2 : ℝ) ^ M) ^ 5 := by gcongr
            _ = (2 : ℝ) ^ ((qA + 5) * M) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        exact_mod_cast hT_r
      exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) hT_lt)
    let S_mod := (highPrimePowers T N k).filter (fun m => m.factorization m.minFac ≤ ν₀)
    let S_big := (highPrimePowers T N k).filter (fun m => ν₀ < m.factorization m.minFac)
    have hsplit_card : (highPrimePowers T N k).card = S_mod.card + S_big.card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := highPrimePowers T N k) (p := fun m => m.factorization m.minFac ≤ ν₀)
      simpa [S_mod, S_big, not_le] using h.symm
    -- Part 1: Moderate exponents `7 ≤ ν ≤ ν₀`.
    have hmod_nat : S_mod.card ≤ 2 * qA * ν₀ * ν₀ ^ N.primeFactors.card := by
      let fiber : ℕ → Finset ℕ := fun ν =>
        ((Finset.Icc 1 (qA * N)).filter (fun p => p ^ ν ≡ k [MOD N])).image (fun p => p ^ ν)
      have hsub : S_mod ⊆ (Finset.Icc 7 ν₀).biUnion fiber := by
        intro m hm
        simp only [S_mod, highPrimePowers, Finset.mem_filter] at hm
        rcases hm with ⟨⟨hmIcc, hmod, p, ν, hp, hν7, rfl⟩, hle_ν₀⟩
        have hmT : p ^ ν ≤ T := (Finset.mem_Icc.mp hmIcc).2
        rw [hp.pow_minFac (by omega), hp.factorization_pow, Finsupp.single_eq_same] at hle_ν₀
        refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_Icc.mpr ⟨hν7, hle_ν₀⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp.one_le, ?_⟩, hmod⟩
        have hp7 : (p : ℝ) ^ 7 ≤ ((qA * N : ℕ) : ℝ) ^ 7 := by
          have h1 : (p : ℝ) ^ 7 ≤ (p : ℝ) ^ ν :=
            pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hν7
          have h2 : (p : ℝ) ^ ν ≤ (T : ℝ) := by exact_mod_cast hmT
          have hA_le : A ≤ (qA : ℝ) := Nat.le_ceil A
          have hqA1 : (1 : ℝ) ≤ (qA : ℝ) := by exact_mod_cast hqA_ge1
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          have hqA7 : (qA : ℝ) ≤ (qA : ℝ) ^ 7 := le_self_pow₀ hqA1 (by norm_num)
          have hN7 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
          calc (p : ℝ) ^ 7 ≤ (T : ℝ) := le_trans h1 h2
            _ ≤ A * (N : ℝ) ^ 5 := hT_le
            _ ≤ (qA : ℝ) * (N : ℝ) ^ 5 := by gcongr
            _ ≤ (qA : ℝ) ^ 7 * (N : ℝ) ^ 7 := by gcongr
            _ = ((qA * N : ℕ) : ℝ) ^ 7 := by push_cast; ring
        have hp_r : (p : ℝ) ≤ ((qA * N : ℕ) : ℝ) := by
          by_contra hgt
          push Not at hgt
          have : ((qA * N : ℕ) : ℝ) ^ 7 < (p : ℝ) ^ 7 :=
            pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
          linarith
        exact_mod_cast hp_r
      have hfiber_card : ∀ ν ∈ Finset.Icc 7 ν₀, (fiber ν).card ≤ 2 * qA * ν₀ ^ N.primeFactors.card := by
        intro ν hν
        simp only [Finset.mem_Icc] at hν
        have hν1 : 1 ≤ ν := by omega
        let roots := Finset.univ.filter (fun x : ZMod N => x ^ ν = (k : ZMod N))
        have hroot_le : roots.card ≤ 2 * ν ^ N.primeFactors.card :=
          card_pow_modEq_le (by omega) hcop hν1
        have hfilt_le :
            ((Finset.Icc 1 (qA * N)).filter (fun p => p ^ ν ≡ k [MOD N])).card ≤ qA * roots.card := by
          rw [← Finset.card_range qA, ← Finset.card_product]
          apply Finset.card_le_card_of_injOn (fun p => (p / N, (p : ZMod N)))
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, roots,
              Finset.mem_filter, Finset.mem_univ, true_and]
            have hz : ((p : ZMod N)) ^ ν = (k : ZMod N) := by
              rw [← Nat.cast_pow]
              exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp.2
            have hp_mod_ne0 : p % N ≠ 0 := by
              intro h0
              have hdiv : N ∣ p := Nat.dvd_of_mod_eq_zero h0
              have hdiv_pow : N ∣ p ^ ν := dvd_trans hdiv (dvd_pow_self p (by omega))
              have h1 : p ^ ν % N = k % N := hp.2
              rw [Nat.mod_eq_zero_of_dvd hdiv_pow, Nat.mod_eq_of_lt hkN] at h1
              omega
            have hdiv_lt : p / N < qA := by
              have hdm := Nat.div_add_mod p N
              have hp_le : p ≤ qA * N := by simpa using hp.1.2
              by_contra hge
              push Not at hge
              have hmul : qA * N ≤ (p / N) * N := Nat.mul_le_mul_right N hge
              have hpos : 0 < p % N := Nat.pos_of_ne_zero hp_mod_ne0
              rw [mul_comm N (p / N)] at hdm
              omega
            exact ⟨hdiv_lt, hz⟩
          · intro p₁ _ p₂ _ heq
            simp only [Prod.mk.injEq] at heq
            have hmod : p₁ % N = p₂ % N := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq.2
            have h1 := Nat.div_add_mod p₁ N
            have h2 := Nat.div_add_mod p₂ N
            rw [heq.1, hmod] at h1
            omega
        calc (fiber ν).card
            ≤ ((Finset.Icc 1 (qA * N)).filter (fun p => p ^ ν ≡ k [MOD N])).card := Finset.card_image_le
          _ ≤ qA * roots.card := hfilt_le
          _ ≤ qA * (2 * ν ^ N.primeFactors.card) := Nat.mul_le_mul_left qA hroot_le
          _ ≤ qA * (2 * ν₀ ^ N.primeFactors.card) := by
              apply Nat.mul_le_mul_left
              apply Nat.mul_le_mul_left
              exact Nat.pow_le_pow_left hν.2 _
          _ = 2 * qA * ν₀ ^ N.primeFactors.card := by ring
      calc S_mod.card
          ≤ ((Finset.Icc 7 ν₀).biUnion fiber).card := Finset.card_le_card hsub
        _ ≤ ∑ ν ∈ Finset.Icc 7 ν₀, (fiber ν).card := Finset.card_biUnion_le
        _ ≤ ∑ _ν ∈ Finset.Icc 7 ν₀, (2 * qA * ν₀ ^ N.primeFactors.card) :=
            Finset.sum_le_sum hfiber_card
        _ = (Finset.Icc 7 ν₀).card * (2 * qA * ν₀ ^ N.primeFactors.card) := by simp
        _ ≤ ν₀ * (2 * qA * ν₀ ^ N.primeFactors.card) := by
            apply Nat.mul_le_mul_right
            rw [Nat.card_Icc]; omega
        _ = 2 * qA * ν₀ * ν₀ ^ N.primeFactors.card := by ring
    have hmod_bound : (S_mod.card : ℝ) ≤ (2 : ℝ) ^ (C₁ * E) := by
      have hlog2 := half_le_log_two
      have hlog_ν₀ : Real.log (ν₀ : ℝ) ≤ 5 * Real.log (Real.log (M : ℝ)) := by
        have h1 : Real.log (ν₀ : ℝ) ≤ Real.log (2 * (Real.log (M : ℝ)) ^ 2) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < ν₀)) hν₀_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        push_cast at h1
        have hlog2_lt : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith [hll.2]
      have hω := omega_le_bound hN
      have hprod_pos : (0 : ℝ) < 2 * (qA : ℝ) * (ν₀ : ℝ) * (ν₀ : ℝ) ^ N.primeFactors.card := by
        have : (0 : ℝ) < (ν₀ : ℝ) := by exact_mod_cast (by omega : 0 < ν₀)
        have : (0 : ℝ) < (qA : ℝ) := by exact_mod_cast (by omega : 0 < qA)
        positivity
      have hlog_prod :
          Real.log (2 * (qA : ℝ) * (ν₀ : ℝ) * (ν₀ : ℝ) ^ N.primeFactors.card) ≤
            (3 * Real.log (2 * (qA : ℝ)) + 50) * E := by
        have hqA_pos : (0 : ℝ) < 2 * (qA : ℝ) := by
          have : (0 : ℝ) < (qA : ℝ) := by exact_mod_cast (by omega : 0 < qA)
          linarith
        have hν₀_pos : (0 : ℝ) < (ν₀ : ℝ) := by exact_mod_cast (by omega : 0 < ν₀)
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hν₀_pos.ne', Real.log_pow]
        have hterm1 : Real.log (2 * (qA : ℝ)) ≤ 3 * Real.log (2 * (qA : ℝ)) * E := by
          have hnn : 0 ≤ Real.log (2 * (qA : ℝ)) := by
            apply Real.log_nonneg
            have : (1 : ℝ) ≤ (qA : ℝ) := by exact_mod_cast hqA_ge1
            linarith
          nlinarith [hE_ge]
        have hterm2 : Real.log (ν₀ : ℝ) ≤ 5 * E := by
          have : Real.log (Real.log (M : ℝ)) ≤ E := by
            dsimp only [E]
            rw [mul_div_right_comm]
            have h1 := mul_le_mul_of_nonneg_right hM_div_log_ge1 hloglogM_pos.le
            linarith
          linarith [hlog_ν₀]
        have hterm3 : (N.primeFactors.card : ℝ) * Real.log (ν₀ : ℝ) ≤ 40 * E := by
          have h1 : (N.primeFactors.card : ℝ) * Real.log (ν₀ : ℝ) ≤
              (8 * (M : ℝ) / Real.log (M : ℝ)) * (5 * Real.log (Real.log (M : ℝ))) :=
            mul_le_mul hω hlog_ν₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ν₀)))
              (by positivity)
          have h2 : (8 * (M : ℝ) / Real.log (M : ℝ)) * (5 * Real.log (Real.log (M : ℝ))) = 40 * E := by
            dsimp only [E]; ring
          linarith
        linarith
      calc (S_mod.card : ℝ)
          ≤ 2 * (qA : ℝ) * (ν₀ : ℝ) * (ν₀ : ℝ) ^ N.primeFactors.card := by exact_mod_cast hmod_nat
        _ = Real.exp (Real.log (2 * (qA : ℝ) * (ν₀ : ℝ) * (ν₀ : ℝ) ^ N.primeFactors.card)) :=
            (Real.exp_log hprod_pos).symm
        _ ≤ Real.exp ((3 * Real.log (2 * (qA : ℝ)) + 50) * E) := Real.exp_le_exp.mpr hlog_prod
        _ ≤ Real.exp (Real.log 2 * (C₁ * E)) := by
            apply Real.exp_le_exp.mpr
            have hq2 : (1 : ℝ) ≤ 2 * (qA : ℝ) := by
              have : (1 : ℝ) ≤ (qA : ℝ) := by exact_mod_cast hqA_ge1
              linarith
            have hnn : 0 ≤ 3 * Real.log (2 * (qA : ℝ)) + 50 := by
              have := Real.log_nonneg hq2; linarith
            have : Real.log 2 * (C₁ * E) ≥ (1 / 2 : ℝ) * (C₁ * E) :=
              mul_le_mul_of_nonneg_right hlog2 (by dsimp [C₁]; positivity)
            dsimp only [C₁] at this ⊢
            linarith
        _ = (2 : ℝ) ^ (C₁ * E) := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
    -- Part 2: Large exponents `ν₀ < ν ≤ ν_max`.
    set B_big : ℝ := Real.exp ((Real.log A + 5) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2)
    have hbig_nat : (S_big.card : ℝ) ≤ ((qA + 5) * M : ℝ) * B_big := by
      let P_bound : ℕ := Nat.floor B_big
      let fiber : ℕ → Finset ℕ := fun ν => (Finset.Icc 2 P_bound).image (fun p => p ^ ν)
      have hsub : S_big ⊆ (Finset.Icc (ν₀ + 1) ν_max).biUnion fiber := by
        intro m hm
        simp only [S_big, highPrimePowers, Finset.mem_filter] at hm
        rcases hm with ⟨⟨hmIcc, _, p, ν, hp, _, rfl⟩, hgt_ν₀⟩
        have hmT : p ^ ν ≤ T := (Finset.mem_Icc.mp hmIcc).2
        rw [hp.pow_minFac (by omega), hp.factorization_pow, Finsupp.single_eq_same] at hgt_ν₀
        have hν_le_max : ν ≤ ν_max := by
          have h2ν : 2 ^ ν ≤ T := le_trans (Nat.pow_le_pow_left hp.two_le ν) hmT
          exact Nat.le_log_of_pow_le (by norm_num) h2ν
        refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_Icc.mpr ⟨by omega, hν_le_max⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, rfl⟩
        rw [Nat.le_floor_iff (Real.exp_pos _).le]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hlogp : Real.log (p : ℝ) ≤ (Real.log A + 5) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
          have h1 : (p : ℝ) ^ ν ≤ A * ((2 : ℝ) ^ M) ^ 5 := by
            have hT_r : (p : ℝ) ^ ν ≤ (T : ℝ) := by exact_mod_cast hmT
            have hN_lt : (N : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast le_of_lt (lt_two_pow_bitLen N)
            calc (p : ℝ) ^ ν ≤ (T : ℝ) := hT_r
              _ ≤ A * (N : ℝ) ^ 5 := hT_le
              _ ≤ A * ((2 : ℝ) ^ M) ^ 5 := by gcongr
          have hlog_ineq : (ν : ℝ) * Real.log (p : ℝ) ≤ (Real.log A + 5) * (M : ℝ) := by
            have h2 := Real.log_le_log (by positivity) h1
            rw [Real.log_pow, Real.log_mul (by linarith) (by positivity),
              Real.log_pow, Real.log_pow] at h2
            push_cast at h2
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
            nlinarith
          have hν_ge_sq : (Real.log (M : ℝ)) ^ 2 ≤ (ν : ℝ) := by
            have h1 : (Real.log (M : ℝ)) ^ 2 ≤ (ν₀ : ℝ) := Nat.le_ceil _
            have h2 : (ν₀ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast le_of_lt hgt_ν₀
            linarith
          rw [le_div_iff₀ (by positivity)]
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
          nlinarith [mul_le_mul_of_nonneg_right hν_ge_sq hlogp_nn]
        calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
          _ ≤ B_big := Real.exp_le_exp.mpr hlogp
      have hcard_nat : S_big.card ≤ ν_max * P_bound := by
        calc S_big.card
            ≤ ((Finset.Icc (ν₀ + 1) ν_max).biUnion fiber).card := Finset.card_le_card hsub
          _ ≤ ∑ ν ∈ Finset.Icc (ν₀ + 1) ν_max, (fiber ν).card := Finset.card_biUnion_le
          _ ≤ ∑ _ν ∈ Finset.Icc (ν₀ + 1) ν_max, P_bound := by
              apply Finset.sum_le_sum; intro ν _
              calc (fiber ν).card ≤ (Finset.Icc 2 P_bound).card := Finset.card_image_le
                _ = P_bound + 1 - 2 := Nat.card_Icc 2 P_bound
                _ ≤ P_bound := by omega
          _ = (Finset.Icc (ν₀ + 1) ν_max).card * P_bound := by simp
          _ ≤ ν_max * P_bound := by
              apply Nat.mul_le_mul_right
              rw [Nat.card_Icc]; omega
      calc (S_big.card : ℝ) ≤ (ν_max : ℝ) * (P_bound : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ (((qA + 5) * M : ℕ) : ℝ) * B_big :=
            mul_le_mul (by exact_mod_cast hν_max_le) (Nat.floor_le (Real.exp_pos _).le)
              (Nat.cast_nonneg _) (by positivity)
        _ = ((qA + 5 : ℝ) * (M : ℝ)) * B_big := by push_cast; ring
    have hbig_bound : (S_big.card : ℝ) ≤ (2 : ℝ) ^ (C₂ * E) := by
      have hlog2 := half_le_log_two
      have hq5_ge1 : (1 : ℝ) ≤ (qA : ℝ) + 5 := by
        have : (1 : ℝ) ≤ (qA : ℝ) := by exact_mod_cast hqA_ge1
        linarith
      have hlog_q5_nn : 0 ≤ Real.log ((qA : ℝ) + 5) := Real.log_nonneg hq5_ge1
      have hlog_M_le_E : Real.log (M : ℝ) ≤ 12 * E := by
        have hsq : (Real.log (M : ℝ)) ^ 2 ≤ 4 * (M : ℝ) := by
          have h2s := log_le_two_mul_sqrt hM_pos
          have h := sq_le_sq' (by linarith [hlogM_pos]) h2s
          rwa [mul_pow, Real.sq_sqrt hM_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
        dsimp only [E]
        rw [mul_div_assoc', le_div_iff₀ hlogM_pos]
        nlinarith [hll.2]
      have hbig_exp_le : (Real.log A + 5) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 ≤
          3 * (Real.log A + 5) * E := by
        have h1 : 1 / Real.log (M : ℝ) ≤ 3 * Real.log (Real.log (M : ℝ)) := by
          have hinv : 1 / Real.log (M : ℝ) ≤ 1 := (div_le_one hlogM_pos).mpr (by linarith [hll.1])
          linarith [hll.2]
        have hrew : (Real.log A + 5) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 =
            ((Real.log A + 5) * ((M : ℝ) / Real.log (M : ℝ))) * (1 / Real.log (M : ℝ)) := by
          field_simp [hlogM_pos.ne']
        have hrew2 : 3 * (Real.log A + 5) * E =
            ((Real.log A + 5) * ((M : ℝ) / Real.log (M : ℝ))) * (3 * Real.log (Real.log (M : ℝ))) := by
          dsimp only [E]; ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hqM_eq : ((qA : ℝ) + 5) * (M : ℝ) = Real.exp (Real.log ((qA : ℝ) + 5) + Real.log (M : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log hM_pos]
      calc (S_big.card : ℝ)
          ≤ ((qA + 5 : ℝ) * (M : ℝ)) * B_big := hbig_nat
        _ = Real.exp (Real.log ((qA : ℝ) + 5) + Real.log (M : ℝ) +
              (Real.log A + 5) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2) := by
            rw [hqM_eq, ← Real.exp_add]
        _ ≤ Real.exp ((3 * Real.log ((qA : ℝ) + 5) + 3 * (Real.log A + 5) + 12) * E) := by
            apply Real.exp_le_exp.mpr
            have h1 : Real.log ((qA : ℝ) + 5) ≤ 3 * Real.log ((qA : ℝ) + 5) * E := by
              calc Real.log ((qA : ℝ) + 5)
                  = Real.log ((qA : ℝ) + 5) * 1 := (mul_one _).symm
                _ ≤ Real.log ((qA : ℝ) + 5) * (3 * E) :=
                    mul_le_mul_of_nonneg_left (by linarith [hE_ge]) hlog_q5_nn
                _ = 3 * Real.log ((qA : ℝ) + 5) * E := by ring
            linarith [h1, hlog_M_le_E, hbig_exp_le]
        _ ≤ Real.exp (Real.log 2 * (C₂ * E)) := by
            apply Real.exp_le_exp.mpr
            have hnn : 0 ≤ C₂ * E := by
              have hC2_nn : 0 ≤ C₂ := by dsimp [C₂]; linarith
              exact mul_nonneg hC2_nn (by linarith [hE_ge])
            have hle_mul : (1 / 2 : ℝ) * (C₂ * E) ≤ Real.log 2 * (C₂ * E) :=
              mul_le_mul_of_nonneg_right hlog2 hnn
            have heq : (1 / 2 : ℝ) * (C₂ * E) =
                (3 * Real.log ((qA : ℝ) + 5) + 3 * (Real.log A + 5) + 12) * E := by
              dsimp only [C₂]; ring
            linarith
        _ = (2 : ℝ) ^ (C₂ * E) := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
    have hE_nn : 0 ≤ E := by linarith [hE_ge]
    have h1 : (2 : ℝ) ^ (C₁ * E) ≤ (2 : ℝ) ^ (max C₁ C₂ * E) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn)
    have h2 : (2 : ℝ) ^ (C₂ * E) ≤ (2 : ℝ) ^ (max C₁ C₂ * E) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_right _ _) hE_nn)
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (3 * E) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (3 * E) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hE_ge])
    calc ((highPrimePowers T N k).card : ℝ)
        = (S_mod.card : ℝ) + (S_big.card : ℝ) := by rw [hsplit_card]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (C₁ * E) + (2 : ℝ) ^ (C₂ * E) := add_le_add hmod_bound hbig_bound
      _ ≤ (2 : ℝ) ^ (max C₁ C₂ * E) + (2 : ℝ) ^ (max C₁ C₂ * E) := add_le_add h1 h2
      _ = 2 * (2 : ℝ) ^ (max C₁ C₂ * E) := by ring
      _ ≤ (2 : ℝ) ^ (3 * E) * (2 : ℝ) ^ (max C₁ C₂ * E) := by gcongr
      _ = (2 : ℝ) ^ (C_skip * E) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; dsimp [C_skip]; ring
      _ = (2 : ℝ) ^ (C_skip * (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ)) := by
          congr 1; dsimp [E]; ring

/-- Alias for `lemma_10_ap_skip` matching the naming convention of `PrimeDirichletMath`. -/
theorem ap_skip_count_bound {A : ℝ} (hA : 1 ≤ A) :
    ∃ C_skip : ℝ, 0 < C_skip ∧
      ∀ (N k T : ℕ), 16 ≤ N → 1 ≤ k → k < N → Nat.Coprime k N →
        (T : ℝ) ≤ A * (N : ℝ) ^ 5 →
        ((highPrimePowers T N k).card : ℝ) ≤
          (2 : ℝ) ^ (C_skip * (bitLen N : ℝ) * Real.log (Real.log (bitLen N : ℝ)) /
            Real.log (bitLen N : ℝ)) :=
  lemma_10_ap_skip hA

end PrimeDirichletTM2.NumberTheory
