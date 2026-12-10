import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.ArithSubroutines.PrimeListHelpers

/-!
# First-`L` Prime Generation and Signed CRT Reconstruction (`FinTM2`)

Modular `FinTM2` primitives for Paper Lemma 6 (`BTNEngine`):

1. **First `L` primes (`firstKPrimes`, `tmFirstKPrimes`)**:
   - Elementary central-binomial prime-counting lower bound `prime_count_lower`:
     `L < ((Finset.Icc 2 (2 * (L + 7)^2)).filter Nat.Prime).card`.
   - `firstKPrimes L`: strictly increasing list of the first `L` primes, proving
     `firstKPrimes_length`, `firstKPrimes_prime`, `firstKPrimes_le`,
     `firstKPrimes_pairwise_lt`, `firstKPrimes_pairwise_coprime`, and
     `two_pow_le_firstKPrimes_prod : 2 ^ L ≤ (firstKPrimes L).prod`.
   - `[irreducible]` `tmFirstKPrimes : TM2Spec natEnc natListBitEnc firstKPrimes`
     in `poly(L)` time (`O((L + 1)^5)`) and space (`O((L + 1)^2)`).
2. **Signed CRT reconstruction (`signedCRTRecon`, `tmSignedCRTRecon`)**:
   - Iterative CRT fold over pairwise coprime moduli `qs` and residues `rs`, followed by
     centered lifting into `(-M/2, M/2]`.
   - `signedCRTRecon_eq` and `signedCRTRecon_eq_of_two_pow`: unique recovery of any
     `Z ∈ (-2^(P-1), 2^(P-1))` with `Z ≡ r_i (mod q_i)` when `2 ^ P < qs.prod`.
   - `[irreducible]` `tmSignedCRTRecon` in `O((|qs| + |rs| + |P| + 1)^4)` time and
     `O(|qs| + |rs| + |P| + 1)` space (hence `poly(L + P)` on `firstKPrimes L`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

set_option Elab.async false

/-! ## Section 1: Prime-Counting Lower Bound and `firstKPrimes` -/

private lemma two_mul_sq_le_two_pow (t : ℕ) (ht : 7 ≤ t) : 2 * t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 2 * (k + 1) ^ 2 ≤ 2 * (2 * k ^ 2) := by nlinarith
    rw [pow_succ' 2 k]
    exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

/-- Elementary central-binomial prime-counting lower bound: there are strictly more than `L`
primes in `[2, 2 * (L + 7)^2]`. -/
theorem prime_count_lower (L : ℕ) :
    L < ((Finset.Icc 2 (2 * (L + 7) ^ 2)).filter Nat.Prime).card := by
  set t := L + 7
  set n := t ^ 2
  have ht7 : 7 ≤ t := by omega
  have hn4 : 4 ≤ n := by dsimp only [n]; nlinarith
  have hcb_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have h2n_pos : 0 < 2 * n := by omega
  have hpow_cb : 2 ^ n < (2 * n).choose n := by
    have h4 : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn4
    have hn_le : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    have h4eq : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4eq, Nat.centralBinom] at h4
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h4 (Nat.mul_le_mul_right _ hn_le))
  set P := (Finset.Icc 2 (2 * n)).filter Nat.Prime
  have hsub : ((2 * n).choose n).primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_pr, hp_dvd, _⟩
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp_pr.two_le, ?_⟩, hp_pr⟩
    have h1 : 1 ≤ ((2 * n).choose n).factorization p :=
      hp_pr.factorization_pos_of_dvd (Nat.ne_of_gt hcb_pos) hp_dvd
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ ((2 * n).choose n).factorization p := Nat.pow_le_pow_right hp_pr.pos h1
      _ ≤ 2 * n := Nat.pow_factorization_choose_le h2n_pos
  have hcb_le : (2 * n).choose n ≤ (2 * n) ^ P.card := by
    calc (2 * n).choose n
        = ((2 * n).choose n).factorization.prod (fun p e => p ^ e) :=
          (Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hcb_pos)).symm
      _ = ∏ p ∈ ((2 * n).choose n).primeFactors, p ^ ((2 * n).choose n).factorization p := by
          rw [Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ _p ∈ ((2 * n).choose n).primeFactors, (2 * n) :=
          Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le h2n_pos)
      _ = (2 * n) ^ ((2 * n).choose n).primeFactors.card := by simp
      _ ≤ (2 * n) ^ P.card := Nat.pow_le_pow_right h2n_pos (Finset.card_le_card hsub)
  have hlt_pow : (2 * n) ^ L < (2 * n) ^ P.card := by
    calc (2 * n) ^ L ≤ (2 ^ t) ^ L := Nat.pow_le_pow_left (two_mul_sq_le_two_pow t ht7) L
      _ = 2 ^ (t * L) := (pow_mul 2 t L).symm
      _ < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2)
          (by dsimp only [n]; rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega : L < t) (by omega))
      _ < (2 * n).choose n := hpow_cb
      _ ≤ (2 * n) ^ P.card := hcb_le
  by_contra hge
  push Not at hge
  have : (2 * n) ^ P.card ≤ (2 * n) ^ L := Nat.pow_le_pow_right h2n_pos hge
  omega

private abbrev primeGenStateEnc := pairBitEnc nat3Enc natListBitEnc

private def primeGenStep (s : (ℕ × (ℕ × ℕ)) × List ℕ) : ((ℕ × (ℕ × ℕ)) × List ℕ) ⊕ List ℕ :=
  if s.1.1 = 0 then .inr s.2
  else if s.1.2.2 < s.1.2.1 then .inr s.2
  else if isPrimeTrial s.1.2.1 then .inl ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)
  else .inl ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)

private def primeGenFn (s : (ℕ × (ℕ × ℕ)) × List ℕ) : List ℕ :=
  if _h : s.1.1 = 0 ∨ s.1.2.2 < s.1.2.1 then s.2
  else if isPrimeTrial s.1.2.1 then
    primeGenFn ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)
  else
    primeGenFn ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)
termination_by s.1.2.2 + 1 - s.1.2.1

private def primeGenInv (L : ℕ) (s : (ℕ × (ℕ × ℕ)) × List ℕ) : Prop :=
  s.1.2.2 = 2 * (L + 7) ^ 2 ∧ 2 ≤ s.1.2.1 ∧ s.2.length + s.1.1 = L ∧
    (∀ p, p ∈ s.2 ↔ Nat.Prime p ∧ 2 ≤ p ∧ p < s.1.2.1) ∧
    s.2.Pairwise (· > ·) ∧ s.1.2.1 ≤ 2 * (L + 7) ^ 2 + 1

private lemma primeGenInv_cand_le {L : ℕ} {s : (ℕ × (ℕ × ℕ)) × List ℕ}
    (hI : primeGenInv L s) (_hrem : s.1.1 ≠ 0) : s.1.2.1 ≤ 2 * (L + 7) ^ 2 := by
  by_contra hgt
  push Not at hgt
  rcases hI with ⟨_, _, hlen, hmem, hpw, _⟩
  have hcard : s.2.toFinset.card = s.2.length :=
    List.toFinset_card_of_nodup (hpw.imp (fun h => ne_of_gt h))
  have hsub : (Finset.Icc 2 (2 * (L + 7) ^ 2)).filter Nat.Prime ⊆ s.2.toFinset := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [List.mem_toFinset, hmem]; exact ⟨hp.2, hp.1.1, by omega⟩
  have hle : ((Finset.Icc 2 (2 * (L + 7) ^ 2)).filter Nat.Prime).card ≤ s.2.length := by
    rw [← hcard]; exact Finset.card_le_card hsub
  have hlow := prime_count_lower L
  omega

private lemma primeGenFn_of_inv {L : ℕ} {s : (ℕ × (ℕ × ℕ)) × List ℕ} (hI : primeGenInv L s) :
    let out := primeGenFn s
    out.length = L ∧ (∀ q ∈ out, Nat.Prime q ∧ q ≤ 2 * (L + 7) ^ 2) ∧ out.Pairwise (· > ·) := by
  unfold primeGenFn
  by_cases hrem : s.1.1 = 0
  · simp only [hrem, true_or, ↓reduceDIte]
    rcases hI with ⟨_, _, hlen, hmem, hpw, hcand⟩
    exact ⟨by omega, fun q hq => ⟨((hmem q).mp hq).1, by have := ((hmem q).mp hq).2.2; omega⟩, hpw⟩
  · have hcand := primeGenInv_cand_le hI hrem
    have hcond : ¬ (s.1.1 = 0 ∨ s.1.2.2 < s.1.2.1) := by have := hI.1; omega
    simp only [hcond, ↓reduceDIte]
    rcases hI with ⟨hB, h2, hlen, hmem, hpw, _⟩
    split_ifs with hpr
    · refine primeGenFn_of_inv (L := L) ⟨hB, by dsimp only; omega, by dsimp only; simp; omega, ?_, ?_, by dsimp only; omega⟩
      · intro p; dsimp only; rw [List.mem_cons, hmem]
        have hpr' : Nat.Prime s.1.2.1 := (isPrimeTrial_iff s.1.2.1).mp hpr
        constructor
        · rintro (rfl | ⟨hp, hp2, hplt⟩)
          · exact ⟨hpr', h2, by omega⟩
          · exact ⟨hp, hp2, by omega⟩
        · rintro ⟨hp, hp2, hplt⟩
          by_cases heq : p = s.1.2.1
          · exact Or.inl heq
          · exact Or.inr ⟨hp, hp2, by omega⟩
      · exact List.pairwise_cons.mpr ⟨fun y hy => ((hmem y).mp hy).2.2, hpw⟩
    · refine primeGenFn_of_inv (L := L) ⟨hB, by dsimp only; omega, hlen, ?_, hpw, by dsimp only; omega⟩
      intro p; dsimp only; rw [hmem]
      have hnotpr : ¬ Nat.Prime s.1.2.1 := fun hp => hpr ((isPrimeTrial_iff s.1.2.1).mpr hp)
      constructor
      · rintro ⟨hp, hp2, hplt⟩; exact ⟨hp, hp2, by omega⟩
      · rintro ⟨hp, hp2, hplt⟩
        exact ⟨hp, hp2, by have hne : p ≠ s.1.2.1 := fun heq => hnotpr (heq ▸ hp); omega⟩
termination_by s.1.2.2 + 1 - s.1.2.1

/-- The first `L` prime numbers in strictly ascending order `[2, 3, 5, ...]`. -/
def firstKPrimes (L : ℕ) : List ℕ :=
  (primeGenFn ((L, (2, 2 * (L + 7) ^ 2)), [])).reverse

private lemma firstKPrimes_init_inv (L : ℕ) :
    primeGenInv L ((L, (2, 2 * (L + 7) ^ 2)), []) := by
  dsimp only [primeGenInv]
  exact ⟨rfl, le_rfl, by simp, by intro p; simp; omega, by simp, by rw [sq]; nlinarith⟩

theorem firstKPrimes_length (L : ℕ) : (firstKPrimes L).length = L := by
  unfold firstKPrimes; rw [List.length_reverse]
  exact (primeGenFn_of_inv (firstKPrimes_init_inv L)).1

theorem firstKPrimes_prime (L : ℕ) {q : ℕ} (hq : q ∈ firstKPrimes L) : Nat.Prime q := by
  unfold firstKPrimes at hq; rw [List.mem_reverse] at hq
  exact ((primeGenFn_of_inv (firstKPrimes_init_inv L)).2.1 q hq).1

theorem firstKPrimes_le (L : ℕ) {q : ℕ} (hq : q ∈ firstKPrimes L) : q ≤ 2 * (L + 7) ^ 2 := by
  unfold firstKPrimes at hq; rw [List.mem_reverse] at hq
  exact ((primeGenFn_of_inv (firstKPrimes_init_inv L)).2.1 q hq).2

theorem firstKPrimes_pairwise_lt (L : ℕ) : (firstKPrimes L).Pairwise (· < ·) := by
  unfold firstKPrimes; rw [List.pairwise_reverse]
  exact (primeGenFn_of_inv (firstKPrimes_init_inv L)).2.2.imp (fun h => h)

theorem firstKPrimes_pairwise_coprime (L : ℕ) : (firstKPrimes L).Pairwise Nat.Coprime := by
  have hlt := firstKPrimes_pairwise_lt L
  have hpr : ∀ q ∈ firstKPrimes L, Nat.Prime q := fun q hq => firstKPrimes_prime L hq
  revert hlt hpr; generalize firstKPrimes L = qs; intro hlt hpr
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.pairwise_cons] at hlt ⊢
    refine ⟨fun p hp => ?_, ih hlt.2 (fun r hr => hpr r (List.mem_cons_of_mem q hr))⟩
    exact (Nat.coprime_primes (hpr q (List.mem_cons_self ..))
      (hpr p (List.mem_cons_of_mem q hp))).mpr (ne_of_lt (hlt.1 p hp))

theorem two_pow_le_firstKPrimes_prod (L : ℕ) : 2 ^ L ≤ (firstKPrimes L).prod := by
  have hlen := firstKPrimes_length L
  have hge2 : ∀ q ∈ firstKPrimes L, 2 ≤ q := fun q hq => (firstKPrimes_prime L hq).two_le
  suffices h : ∀ qs : List ℕ, (∀ q ∈ qs, 2 ≤ q) → 2 ^ qs.length ≤ qs.prod by
    simpa [hlen] using h (firstKPrimes L) hge2
  intro qs hq
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hq q (List.mem_cons_self ..))
      (ih (fun r hr => hq r (List.mem_cons_of_mem q hr)))

/-! ## Section 2: `FinTM2` Realization of `firstKPrimes` (`tmFirstKPrimes`) -/

private noncomputable def tmPrimeGenYes :
    TM2Spec primeGenStateEnc (sumBitEnc primeGenStateEnc natListBitEnc)
      (fun s => .inl ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)) :=
  let mF := TM2Spec.fst nat3Enc natListBitEnc
  let mS := TM2Spec.snd nat3Enc natListBitEnc
  let mRem1 := TM2Spec.comp (TM2Spec.comp mF tmP3_1) (tmSubConst 1)
  let mCand := TM2Spec.comp mF tmP3_2
  let mCand1 := TM2Spec.comp mCand (tmAddConst 1)
  let mB := TM2Spec.comp mF tmP3_3
  let mCons := TM2Spec.comp (TM2Spec.pair mCand mS) (tmListCons natEnc)
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mRem1 (TM2Spec.pair mCand1 mB)) mCons)
    (tmInl primeGenStateEnc natListBitEnc)

private lemma tmPrimeGenYes_cost (s : (ℕ × (ℕ × ℕ)) × List ℕ) :
    tmPrimeGenYes.timeOf s ≤
      2 * 10 ^ 5 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 2 * 10 ^ 5 ∧
    tmPrimeGenYes.spaceOf s ≤
      5000 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 5000 := by
  dsimp only [tmPrimeGenYes]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natListBitEnc s.2).length + 1
  have h1W : (natEnc s.1.1).length ≤ W := by omega
  have h2W : (natEnc s.1.2.1).length ≤ W := by omega
  have h3W : (natEnc s.1.2.2).length ≤ W := by omega
  have h4W : (natListBitEnc s.2).length ≤ W := by omega
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc natListBitEnc s).length ≤ 5 * W + 10 := by
    rw [pairBitEnc_length]; omega
  have hF : (TM2Spec.fst nat3Enc natListBitEnc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.fst nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hS : (TM2Spec.snd nat3Enc natListBitEnc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.snd nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP3 := tmP3_cost s.1
  have hRem := comp_ts_poly _ tmP3_1 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hCand := comp_ts_poly _ tmP3_2 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hB := comp_ts_poly _ tmP3_3 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hC1L : (natEnc (s.1.2.1 + 1)).length ≤ (natEnc s.1.2.1).length + 1 := natEnc_length_succ_le _
  have hR1L : (natEnc (s.1.1 - 1)).length ≤ (natEnc s.1.1).length := natEnc_length_mono (Nat.sub_le _ _)
  have hCand1 := comp_ts_poly _ (tmAddConst 1) s hCand
    ⟨le_trans (tmAddConst_cost 1 _).1 (by rw [natEnc_length_one]; omega),
     le_trans (tmAddConst_cost 1 _).2 (by rw [natEnc_length_one]; omega)⟩
    (c₂ := 400) (s₂ := 200) (cT := 2500) (cS := 600) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRem1 := comp_ts_poly _ (tmSubConst 1) s hRem
    ⟨le_trans (tmSubConst_cost 1 _).1 (by rw [natEnc_length_one]; omega),
     le_trans (tmSubConst_cost 1 _).2 (by rw [natEnc_length_one]; omega)⟩
    (c₂ := 400) (s₂ := 200) (cT := 2500) (cS := 600) (by omega) (by omega) (by norm_num) (by norm_num)
  have hConsP := pair_ts_poly _ _ s hCand hS (cT := 1800) (cS := 400)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hConsL : (natListBitEnc (s.1.2.1 :: s.2)).length ≤ 3 * W + 2 := by
    rw [natListBitEnc_cons_len]; omega
  have hCons := comp_ts_poly _ (tmListCons natEnc) s hConsP
    ⟨le_trans (tmListCons_timeOf_le natEnc _) (by dsimp only; change 8 * _ + 4 * (natListBitEnc s.2).length + 14 ≤ _; omega),
     le_trans (tmListCons_spaceOf_le natEnc _) (by dsimp only; change 6 * _ + 3 * (natListBitEnc s.2).length + 7 ≤ _; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 4500) (cS := 600)
    (by simp only [pairBitEnc_length]; dsimp only [natListBitEnc] at h2W h4W hConsL ⊢; omega)
    (by simp only [pairBitEnc_length]; dsimp only [natListBitEnc] at h2W h4W hConsL ⊢; omega)
    (by norm_num) (by norm_num)
  have hCB := pair_ts_poly _ _ s hCand1 hB (cT := 6500) (cS := 1000)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hPYes := pair_ts_poly _ _ s hRem1 hCB (cT := 19000) (cS := 1800)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)
  have hSYes := pair_ts_poly _ _ s hPYes hCons (cT := 50000) (cS := 2800)
    (by rw [nat3Enc_len]; dsimp only [natListBitEnc] at hConsL hsL ⊢; omega)
    (by rw [nat3Enc_len]; dsimp only [natListBitEnc] at hConsL hsL ⊢; omega)
    (by norm_num) (by norm_num)
  have hYesL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)).length ≤
      7 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  exact comp_ts_poly _ (tmInl primeGenStateEnc natListBitEnc) s hSYes
    ⟨le_trans (tmInl_timeOf_le _ _ _) (by dsimp only [primeGenStateEnc]; omega),
     le_trans (tmInl_spaceOf_le _ _ _) (by dsimp only [primeGenStateEnc]; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 2 * 10 ^ 5) (cS := 5000)
    (by rw [sumBitEnc_inl_len]; dsimp only [primeGenStateEnc]; omega)
    (by rw [sumBitEnc_inl_len]; dsimp only [primeGenStateEnc]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmPrimeGenYes

private noncomputable def tmPrimeGenNo :
    TM2Spec primeGenStateEnc (sumBitEnc primeGenStateEnc natListBitEnc)
      (fun s => .inl ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)) :=
  let mF := TM2Spec.fst nat3Enc natListBitEnc
  let mS := TM2Spec.snd nat3Enc natListBitEnc
  let mRem := TM2Spec.comp mF tmP3_1
  let mCand1 := TM2Spec.comp (TM2Spec.comp mF tmP3_2) (tmAddConst 1)
  let mB := TM2Spec.comp mF tmP3_3
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mRem (TM2Spec.pair mCand1 mB)) mS)
    (tmInl primeGenStateEnc natListBitEnc)

private lemma tmPrimeGenNo_cost (s : (ℕ × (ℕ × ℕ)) × List ℕ) :
    tmPrimeGenNo.timeOf s ≤
      10 ^ 5 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 10 ^ 5 ∧
    tmPrimeGenNo.spaceOf s ≤
      4000 * ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 4000 := by
  dsimp only [tmPrimeGenNo]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natListBitEnc s.2).length + 1
  have h1W : (natEnc s.1.1).length ≤ W := by omega
  have h2W : (natEnc s.1.2.1).length ≤ W := by omega
  have h3W : (natEnc s.1.2.2).length ≤ W := by omega
  have h4W : (natListBitEnc s.2).length ≤ W := by omega
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc natListBitEnc s).length ≤ 5 * W + 10 := by
    rw [pairBitEnc_length]; omega
  have hF : (TM2Spec.fst nat3Enc natListBitEnc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.fst nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hS : (TM2Spec.snd nat3Enc natListBitEnc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.snd nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP3 := tmP3_cost s.1
  have hRem := comp_ts_poly _ tmP3_1 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hCand := comp_ts_poly _ tmP3_2 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hB := comp_ts_poly _ tmP3_3 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hC1L : (natEnc (s.1.2.1 + 1)).length ≤ (natEnc s.1.2.1).length + 1 := natEnc_length_succ_le _
  have hCand1 := comp_ts_poly _ (tmAddConst 1) s hCand
    ⟨le_trans (tmAddConst_cost 1 _).1 (by rw [natEnc_length_one]; omega),
     le_trans (tmAddConst_cost 1 _).2 (by rw [natEnc_length_one]; omega)⟩
    (c₂ := 400) (s₂ := 200) (cT := 2500) (cS := 600) (by omega) (by omega) (by norm_num) (by norm_num)
  have hCB := pair_ts_poly _ _ s hCand1 hB (cT := 6500) (cS := 1000)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hPNo := pair_ts_poly _ _ s hRem hCB (cT := 15000) (cS := 1500)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)
  have hSNo := pair_ts_poly _ _ s hPNo hS (cT := 31000) (cS := 1800)
    (by rw [nat3Enc_len]; dsimp only; omega) (by rw [nat3Enc_len]; dsimp only; omega)
    (by norm_num) (by norm_num)
  have hNoL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)).length ≤
      5 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  exact comp_ts_poly _ (tmInl primeGenStateEnc natListBitEnc) s hSNo
    ⟨le_trans (tmInl_timeOf_le _ _ _) (by dsimp only [primeGenStateEnc]; omega),
     le_trans (tmInl_spaceOf_le _ _ _) (by dsimp only [primeGenStateEnc]; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 10 ^ 5) (cS := 4000)
    (by rw [sumBitEnc_inl_len]; dsimp only [primeGenStateEnc]; omega)
    (by rw [sumBitEnc_inl_len]; dsimp only [primeGenStateEnc]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmPrimeGenNo

private noncomputable def tmPrimeGenInner1 :
    TM2Spec primeGenStateEnc (sumBitEnc primeGenStateEnc natListBitEnc)
      (fun s => if isPrimeTrial s.1.2.1 then .inl ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)
                else .inl ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)) :=
  let mCandP := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat3Enc natListBitEnc) tmP3_2) tmIsPrimeTrial
  TM2Spec.cond mCandP tmPrimeGenYes tmPrimeGenNo

private lemma tmPrimeGenInner1_cost (s : (ℕ × (ℕ × ℕ)) × List ℕ) :
    tmPrimeGenInner1.timeOf s ≤
      9 * 10 ^ 12 * (Nat.sqrt s.1.2.1 + 1) *
        ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) ^ 2 + 9 * 10 ^ 12 ∧
    tmPrimeGenInner1.spaceOf s ≤
      12 * 10 ^ 5 *
        ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 12 * 10 ^ 5 := by
  dsimp only [tmPrimeGenInner1]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natListBitEnc s.2).length + 1
  set R := Nat.sqrt s.1.2.1 + 1
  set X := R * W ^ 2
  have hW1 : 1 ≤ W := by omega
  have hR1 : 1 ≤ R := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hWX : W ≤ X := le_trans hWsq (Nat.le_mul_of_pos_left (W ^ 2) hR1)
  have h1W : (natEnc s.1.1).length ≤ W := by omega
  have h2W : (natEnc s.1.2.1).length ≤ W := by omega
  have h3W : (natEnc s.1.2.2).length ≤ W := by omega
  have h4W : (natListBitEnc s.2).length ≤ W := by omega
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc natListBitEnc s).length ≤ 5 * W + 10 := by
    rw [pairBitEnc_length]; omega
  have hF : (TM2Spec.fst nat3Enc natListBitEnc).timeOf s ≤ 40 * X + 40 ∧
      (TM2Spec.fst nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hP3 := tmP3_cost s.1
  have hCand := comp_ts_poly _ tmP3_2 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hPrRaw := tmIsPrimeTrial_cost s.1.2.1
  have hPrLe : tmIsPrimeTrial.timeOf s.1.2.1 ≤ 2 * 10 ^ 12 * X + 2 * 10 ^ 12 ∧
      tmIsPrimeTrial.spaceOf s.1.2.1 ≤ 10 ^ 6 * W + 10 ^ 6 := by
    have hle : (natEnc s.1.2.1).length + 1 ≤ W := by omega
    have hmul : R * ((natEnc s.1.2.1).length + 1) ^ 2 ≤ X :=
      Nat.mul_le_mul_left R (Nat.pow_le_pow_left hle 2)
    refine ⟨le_trans hPrRaw.1 ?_, le_trans hPrRaw.2 ?_⟩
    · rw [mul_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hmul) le_rfl
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ hle) le_rfl
  have hCandP := comp_ts_poly _ tmIsPrimeTrial s hCand hPrLe
    (cT := 41 * 10 ^ 11) (cS := 11 * 10 ^ 5)
    (by rw [boolBitEnc_len]; omega) (by rw [boolBitEnc_len]; omega) (by norm_num) (by norm_num)
  have hC1L : (natEnc (s.1.2.1 + 1)).length ≤ (natEnc s.1.2.1).length + 1 := natEnc_length_succ_le _
  have hR1L : (natEnc (s.1.1 - 1)).length ≤ (natEnc s.1.1).length := natEnc_length_mono (Nat.sub_le _ _)
  have hConsL : (natListBitEnc (s.1.2.1 :: s.2)).length ≤ 3 * W + 2 := by
    rw [natListBitEnc_cons_len]; omega
  have hYesL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)).length ≤
      7 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  have hNoL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)).length ≤
      5 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  have hYes := tmPrimeGenYes_cost s
  have hNo := tmPrimeGenNo_cost s
  have hRes := cond_ts_poly _ tmPrimeGenYes tmPrimeGenNo s hCandP
    ⟨by split_ifs
        · exact le_trans hYes.1 (by omega)
        · exact le_trans hNo.1 (by omega),
     by split_ifs
        · exact le_trans hYes.2 (by omega)
        · exact le_trans hNo.2 (by omega)⟩
    (c₂ := 2 * 10 ^ 5) (s₂ := 5000) (cT := 9 * 10 ^ 12) (cS := 12 * 10 ^ 5)
    (by split_ifs <;> (rw [sumBitEnc_inl_len]; dsimp only [primeGenStateEnc]; omega))
    (by split_ifs <;> (rw [sumBitEnc_inl_len]; dsimp only [primeGenStateEnc]; omega))
    (by norm_num) (by norm_num)
  exact ⟨by dsimp only [X, R, W] at hRes; rw [mul_assoc]; exact hRes.1, hRes.2⟩

attribute [irreducible] tmPrimeGenInner1

private noncomputable def tmPrimeGenInner2 :
    TM2Spec primeGenStateEnc (sumBitEnc primeGenStateEnc natListBitEnc)
      (fun s => if decide (s.1.2.2 < s.1.2.1) then .inr s.2
                else if isPrimeTrial s.1.2.1 then .inl ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)
                else .inl ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)) :=
  let mF := TM2Spec.fst nat3Enc natListBitEnc
  let mS := TM2Spec.snd nat3Enc natListBitEnc
  let mGtB := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mF tmP3_3) (TM2Spec.comp mF tmP3_2)) tmNatLt
  let mOut := TM2Spec.comp mS (tmInr primeGenStateEnc natListBitEnc)
  TM2Spec.cond mGtB mOut tmPrimeGenInner1

private lemma tmPrimeGenInner2_cost (s : (ℕ × (ℕ × ℕ)) × List ℕ) :
    tmPrimeGenInner2.timeOf s ≤
      2 * 10 ^ 13 * (Nat.sqrt s.1.2.1 + 1) *
        ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) ^ 2 + 2 * 10 ^ 13 ∧
    tmPrimeGenInner2.spaceOf s ≤
      14 * 10 ^ 5 *
        ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 14 * 10 ^ 5 := by
  dsimp only [tmPrimeGenInner2]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natListBitEnc s.2).length + 1
  set R := Nat.sqrt s.1.2.1 + 1
  set X := R * W ^ 2
  have hW1 : 1 ≤ W := by omega
  have hR1 : 1 ≤ R := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hWX : W ≤ X := le_trans hWsq (Nat.le_mul_of_pos_left (W ^ 2) hR1)
  have h1W : (natEnc s.1.1).length ≤ W := by omega
  have h2W : (natEnc s.1.2.1).length ≤ W := by omega
  have h3W : (natEnc s.1.2.2).length ≤ W := by omega
  have h4W : (natListBitEnc s.2).length ≤ W := by omega
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc natListBitEnc s).length ≤ 5 * W + 10 := by
    rw [pairBitEnc_length]; omega
  have hF : (TM2Spec.fst nat3Enc natListBitEnc).timeOf s ≤ 40 * X + 40 ∧
      (TM2Spec.fst nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hS : (TM2Spec.snd nat3Enc natListBitEnc).timeOf s ≤ 40 * X + 40 ∧
      (TM2Spec.snd nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP3 := tmP3_cost s.1
  have hCand := comp_ts_poly _ tmP3_2 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hB := comp_ts_poly _ tmP3_3 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hGtBP := pair_ts_poly _ _ s hB hCand (cT := 2800) (cS := 600)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hGtB := comp_ts_poly _ tmNatLt s hGtBP
    ⟨le_trans (tmNatLt_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatLt_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 6500) (cS := 800)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; omega)
    (by rw [nat2Enc_len, boolBitEnc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hOut := comp_ts_poly _ (tmInr primeGenStateEnc natListBitEnc) s hS
    ⟨le_trans (tmInr_timeOf_le _ _ _) (by omega), le_trans (tmInr_spaceOf_le _ _ _) (by omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 9 * 10 ^ 12) (cS := 12 * 10 ^ 5)
    (by rw [sumBitEnc_inr_len]; omega) (by rw [sumBitEnc_inr_len]; omega)
    (by norm_num) (by norm_num)
  have hIn1 := tmPrimeGenInner1_cost s
  have hIn1' : tmPrimeGenInner1.timeOf s ≤ 9 * 10 ^ 12 * X + 9 * 10 ^ 12 ∧
      tmPrimeGenInner1.spaceOf s ≤ 12 * 10 ^ 5 * W + 12 * 10 ^ 5 :=
    ⟨by dsimp only [X, R, W]; rw [← mul_assoc]; exact hIn1.1, hIn1.2⟩
  have hC1L : (natEnc (s.1.2.1 + 1)).length ≤ (natEnc s.1.2.1).length + 1 := natEnc_length_succ_le _
  have hR1L : (natEnc (s.1.1 - 1)).length ≤ (natEnc s.1.1).length := natEnc_length_mono (Nat.sub_le _ _)
  have hConsL : (natListBitEnc (s.1.2.1 :: s.2)).length ≤ 3 * W + 2 := by
    rw [natListBitEnc_cons_len]; omega
  have hYesL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)).length ≤
      7 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  have hNoL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)).length ≤
      5 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  have hRes := cond_ts_poly _ _ tmPrimeGenInner1 s hGtB
    ⟨by split_ifs
        · exact hOut.1
        · exact hIn1'.1,
     by split_ifs
        · exact hOut.2
        · exact hIn1'.2⟩
    (c₂ := 9 * 10 ^ 12) (s₂ := 12 * 10 ^ 5) (cT := 2 * 10 ^ 13) (cS := 14 * 10 ^ 5)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;> (dsimp only [primeGenStateEnc]; omega))
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;> (dsimp only [primeGenStateEnc]; omega))
    (by norm_num) (by norm_num)
  exact ⟨by dsimp only [X, R, W] at hRes; rw [mul_assoc]; exact hRes.1, hRes.2⟩

attribute [irreducible] tmPrimeGenInner2

private noncomputable def tmPrimeGenStep :
    TM2Spec primeGenStateEnc (sumBitEnc primeGenStateEnc natListBitEnc) primeGenStep :=
  let mF := TM2Spec.fst nat3Enc natListBitEnc
  let mS := TM2Spec.snd nat3Enc natListBitEnc
  let mRem0 := TM2Spec.comp (TM2Spec.comp mF tmP3_1) tmIsZero
  let mOut := TM2Spec.comp mS (tmInr primeGenStateEnc natListBitEnc)
  let m := TM2Spec.cond mRem0 mOut tmPrimeGenInner2
  m.weaken (fun s => by simp [primeGenStep]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPrimeGenStep_cost (s : (ℕ × (ℕ × ℕ)) × List ℕ) :
    tmPrimeGenStep.timeOf s ≤
      5 * 10 ^ 13 * (Nat.sqrt s.1.2.1 + 1) *
        ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) ^ 2 + 5 * 10 ^ 13 ∧
    tmPrimeGenStep.spaceOf s ≤
      3 * 10 ^ 6 *
        ((natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1) + 3 * 10 ^ 6 := by
  dsimp only [tmPrimeGenStep, TM2Spec.weaken]
  set W := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
    (natListBitEnc s.2).length + 1
  set R := Nat.sqrt s.1.2.1 + 1
  set X := R * W ^ 2
  have hW1 : 1 ≤ W := by omega
  have hR1 : 1 ≤ R := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hWX : W ≤ X := le_trans hWsq (Nat.le_mul_of_pos_left (W ^ 2) hR1)
  have h1W : (natEnc s.1.1).length ≤ W := by omega
  have h2W : (natEnc s.1.2.1).length ≤ W := by omega
  have h3W : (natEnc s.1.2.2).length ≤ W := by omega
  have h4W : (natListBitEnc s.2).length ≤ W := by omega
  have h1L : (nat3Enc s.1).length ≤ 2 * W + 4 := by rw [nat3Enc_len]; omega
  have hsL : (pairBitEnc nat3Enc natListBitEnc s).length ≤ 5 * W + 10 := by
    rw [pairBitEnc_length]; omega
  have hF : (TM2Spec.fst nat3Enc natListBitEnc).timeOf s ≤ 40 * X + 40 ∧
      (TM2Spec.fst nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hS : (TM2Spec.snd nat3Enc natListBitEnc).timeOf s ≤ 40 * X + 40 ∧
      (TM2Spec.snd nat3Enc natListBitEnc).spaceOf s ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hP3 := tmP3_cost s.1
  have hRem := comp_ts_poly _ tmP3_1 s hF ⟨by omega, by omega⟩
    (c₂ := 100) (s₂ := 40) (cT := 600) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRem0 := comp_ts_poly _ tmIsZero s hRem
    ⟨le_trans (tmIsZero_cost _).1 (by omega), le_trans (tmIsZero_cost _).2 (by omega)⟩
    (c₂ := 200) (s₂ := 50) (cT := 2000) (cS := 400)
    (by rw [boolBitEnc_len]; omega) (by rw [boolBitEnc_len]; omega) (by norm_num) (by norm_num)
  have hOut := comp_ts_poly _ (tmInr primeGenStateEnc natListBitEnc) s hS
    ⟨le_trans (tmInr_timeOf_le _ _ _) (by omega), le_trans (tmInr_spaceOf_le _ _ _) (by omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 2 * 10 ^ 13) (cS := 14 * 10 ^ 5)
    (by rw [sumBitEnc_inr_len]; omega) (by rw [sumBitEnc_inr_len]; omega)
    (by norm_num) (by norm_num)
  have hIn2 := tmPrimeGenInner2_cost s
  have hIn2' : tmPrimeGenInner2.timeOf s ≤ 2 * 10 ^ 13 * X + 2 * 10 ^ 13 ∧
      tmPrimeGenInner2.spaceOf s ≤ 14 * 10 ^ 5 * W + 14 * 10 ^ 5 :=
    ⟨by dsimp only [X, R, W]; rw [← mul_assoc]; exact hIn2.1, hIn2.2⟩
  have hC1L : (natEnc (s.1.2.1 + 1)).length ≤ (natEnc s.1.2.1).length + 1 := natEnc_length_succ_le _
  have hR1L : (natEnc (s.1.1 - 1)).length ≤ (natEnc s.1.1).length := natEnc_length_mono (Nat.sub_le _ _)
  have hConsL : (natListBitEnc (s.1.2.1 :: s.2)).length ≤ 3 * W + 2 := by
    rw [natListBitEnc_cons_len]; omega
  have hYesL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1 - 1, (s.1.2.1 + 1, s.1.2.2)), s.1.2.1 :: s.2)).length ≤
      7 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  have hNoL : (pairBitEnc nat3Enc natListBitEnc ((s.1.1, (s.1.2.1 + 1, s.1.2.2)), s.2)).length ≤
      5 * W + 16 := by rw [pairBitEnc_length, nat3Enc_len]; dsimp only; omega
  have hRes := cond_ts_poly _ _ tmPrimeGenInner2 s hRem0
    ⟨by split_ifs
        · exact hOut.1
        · exact hIn2'.1,
     by split_ifs
        · exact hOut.2
        · exact hIn2'.2⟩
    (c₂ := 2 * 10 ^ 13) (s₂ := 14 * 10 ^ 5) (cT := 5 * 10 ^ 13) (cS := 3 * 10 ^ 6)
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;> (dsimp only [primeGenStateEnc]; omega))
    (by split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;> (dsimp only [primeGenStateEnc]; omega))
    (by norm_num) (by norm_num)
  exact ⟨by dsimp only [X, R, W] at hRes; rw [mul_assoc]; exact hRes.1, hRes.2⟩

attribute [irreducible] tmPrimeGenStep

private def primeGenMaxW (s0 : (ℕ × (ℕ × ℕ)) × List ℕ) : ℕ :=
  (natEnc s0.1.1).length + max (natEnc s0.1.2.1).length ((natEnc s0.1.2.2).length + 1) +
    (natEnc s0.1.2.2).length +
    (natListBitEnc s0.2).length + s0.1.1 * (2 * (natEnc s0.1.2.2).length + 2) + 1

private noncomputable def tmPrimeGenLoop :
    TM2Spec primeGenStateEnc natListBitEnc primeGenFn :=
  tmLoopSimple primeGenFn tmPrimeGenStep
    (fun s0 s =>
      s.1.2.2 = s0.1.2.2 ∧ s.1.1 ≤ s0.1.1 ∧ s0.1.2.1 ≤ s.1.2.1 ∧
      s.1.2.1 ≤ max s0.1.2.1 (s0.1.2.2 + 1) ∧
      (natListBitEnc s.2).length + s.1.1 * (2 * (natEnc s0.1.2.2).length + 2) ≤
        (natListBitEnc s0.2).length + s0.1.1 * (2 * (natEnc s0.1.2.2).length + 2) ∧
      primeGenFn s = primeGenFn s0)
    (fun s => s.1.2.2 + 1 - s.1.2.1)
    (fun s0 => s0.1.2.2 + 2 - s0.1.2.1 + 1)
    (fun s0 => 11 * 10 ^ 13 * (Nat.sqrt (max s0.1.2.1 (s0.1.2.2 + 1)) + 1) *
        (primeGenMaxW s0) ^ 2 + 11 * 10 ^ 13)
    (fun s0 => 4 * 10 ^ 6 * primeGenMaxW s0 + 4 * 10 ^ 6)
    (fun _ => ⟨rfl, le_rfl, le_rfl, le_max_left _ _, le_rfl, rfl⟩)
    (fun s0 s ⟨hB, hrem, hclo, hchi, hlen, hfn⟩ => by
      dsimp only [primeGenStep]
      split_ifs with h0 hgt hpr
      · rw [← hfn]; unfold primeGenFn; simp [h0]
      · rw [← hfn]; unfold primeGenFn; simp [hgt]
      · have hcLeB : (natEnc s.1.2.1).length ≤ (natEnc s0.1.2.2).length :=
          natEnc_length_mono (by omega)
        have hrem1 : s.1.1 = (s.1.1 - 1) + 1 := by omega
        have hlen' : (natListBitEnc (s.1.2.1 :: s.2)).length +
            (s.1.1 - 1) * (2 * (natEnc s0.1.2.2).length + 2) ≤
            (natListBitEnc s0.2).length + s0.1.1 * (2 * (natEnc s0.1.2.2).length + 2) := by
          rw [natListBitEnc_cons_len]
          have hmul : s.1.1 * (2 * (natEnc s0.1.2.2).length + 2) =
              (s.1.1 - 1) * (2 * (natEnc s0.1.2.2).length + 2) +
                (2 * (natEnc s0.1.2.2).length + 2) := by
            conv_lhs => rw [hrem1, Nat.succ_mul]
          omega
        refine ⟨⟨hB, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hlen', ?_⟩, by dsimp only; omega⟩
        rw [← hfn]; conv_rhs => unfold primeGenFn
        have hnc : ¬ (s.1.1 = 0 ∨ s.1.2.2 < s.1.2.1) := by omega
        simp [hnc, hpr]
      · refine ⟨⟨hB, hrem, by dsimp only; omega, by dsimp only; omega, hlen, ?_⟩, by dsimp only; omega⟩
        rw [← hfn]; conv_rhs => unfold primeGenFn
        have hnc : ¬ (s.1.1 = 0 ∨ s.1.2.2 < s.1.2.1) := by omega
        simp [hnc, hpr])
    (fun _ => by omega)
    (fun s0 s ⟨hB, hrem, _, hchi, hlen, _⟩ => by
      have h1 : (natEnc s.1.1).length ≤ (natEnc s0.1.1).length := natEnc_length_mono hrem
      have h2 : (natEnc s.1.2.1).length ≤ max (natEnc s0.1.2.1).length ((natEnc s0.1.2.2).length + 1) := by
        rcases le_max_iff.mp hchi with h | h
        · exact le_trans (natEnc_length_mono h) (le_max_left _ _)
        · exact le_trans (natEnc_length_mono h)
            (le_trans (natEnc_length_succ_le s0.1.2.2) (le_max_right _ _))
      have hW : (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1 ≤ primeGenMaxW s0 := by
        dsimp only [primeGenMaxW]; rw [hB]; omega
      have hSq : Nat.sqrt s.1.2.1 + 1 ≤ Nat.sqrt (max s0.1.2.1 (s0.1.2.2 + 1)) + 1 :=
        Nat.add_le_add_right (Nat.sqrt_le_sqrt hchi) 1
      have hR1 : 1 ≤ Nat.sqrt (max s0.1.2.1 (s0.1.2.2 + 1)) + 1 := by omega
      have hW1 : 1 ≤ primeGenMaxW s0 := by dsimp only [primeGenMaxW]; omega
      have hWsq : primeGenMaxW s0 ≤ (primeGenMaxW s0) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
      have hWX : primeGenMaxW s0 ≤
          (Nat.sqrt (max s0.1.2.1 (s0.1.2.2 + 1)) + 1) * (primeGenMaxW s0) ^ 2 :=
        le_trans hWsq (Nat.le_mul_of_pos_left _ hR1)
      have hC : tmPrimeGenStep.timeOf s ≤
          5 * 10 ^ 13 * ((Nat.sqrt (max s0.1.2.1 (s0.1.2.2 + 1)) + 1) * (primeGenMaxW s0) ^ 2) +
            5 * 10 ^ 13 := by
        have hst := (tmPrimeGenStep_cost s).1
        rw [mul_assoc] at hst
        exact le_trans hst (Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.mul_le_mul hSq (Nat.pow_le_pow_left hW 2))) le_rfl)
      have hL1 : (primeGenStateEnc s).length ≤ 5 * primeGenMaxW s0 + 10 := by
        simp only [pairBitEnc_length]; omega
      have hL2 : Sum.elim (fun x' => (primeGenStateEnc x').length) (fun y => (natListBitEnc y).length)
          (primeGenStep s) ≤ 7 * primeGenMaxW s0 + 16 := by
        dsimp only [primeGenStep]; split_ifs
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inl, pairBitEnc_length, natListBitEnc_cons_len]
          have := natEnc_length_sub_le s.1.1 1; have := natEnc_length_succ_le s.1.2.1; omega
        · simp only [Sum.elim_inl, pairBitEnc_length]
          have := natEnc_length_succ_le s.1.2.1; omega
      set X := (Nat.sqrt (max s0.1.2.1 (s0.1.2.2 + 1)) + 1) * (primeGenMaxW s0) ^ 2
      rw [mul_assoc]; change _ ≤ 11 * 10 ^ 13 * X + 11 * 10 ^ 13
      have hsmall : 4 * (primeGenStateEnc s).length +
          4 * Sum.elim (fun x' => (primeGenStateEnc x').length) (fun y => (natListBitEnc y).length)
            (primeGenStep s) + 12 ≤ 10 ^ 13 * X + 10 ^ 13 := by omega
      omega)
    (fun s0 s ⟨hB, hrem, _, hchi, hlen, _⟩ => by
      have h1 : (natEnc s.1.1).length ≤ (natEnc s0.1.1).length := natEnc_length_mono hrem
      have h2 : (natEnc s.1.2.1).length ≤ max (natEnc s0.1.2.1).length ((natEnc s0.1.2.2).length + 1) := by
        rcases le_max_iff.mp hchi with h | h
        · exact le_trans (natEnc_length_mono h) (le_max_left _ _)
        · exact le_trans (natEnc_length_mono h)
            (le_trans (natEnc_length_succ_le s0.1.2.2) (le_max_right _ _))
      have hW : (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
          (natListBitEnc s.2).length + 1 ≤ primeGenMaxW s0 := by
        dsimp only [primeGenMaxW]; rw [hB]; omega
      have hC := le_trans (tmPrimeGenStep_cost s).2
        (Nat.add_le_add (Nat.mul_le_mul_left _ hW) le_rfl)
      have hL1 : (primeGenStateEnc s).length ≤ 5 * primeGenMaxW s0 + 10 := by
        simp only [pairBitEnc_length]; omega
      have hL2 : Sum.elim (fun x' => (primeGenStateEnc x').length) (fun y => (natListBitEnc y).length)
          (primeGenStep s) ≤ 7 * primeGenMaxW s0 + 16 := by
        dsimp only [primeGenStep]; split_ifs
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inl, pairBitEnc_length, natListBitEnc_cons_len]
          have := natEnc_length_sub_le s.1.1 1; have := natEnc_length_succ_le s.1.2.1; omega
        · simp only [Sum.elim_inl, pairBitEnc_length]
          have := natEnc_length_succ_le s.1.2.1; omega
      exact max_le (by omega) (max_le (by omega) (by omega)))

private lemma primeGen_out_len_le (L : ℕ) :
    (natListBitEnc (primeGenFn ((L, (2, 2 * (L + 7) ^ 2)), []))).length ≤
      L * (2 * (natEnc (2 * (L + 7) ^ 2)).length + 2) := by
  have h := primeGenFn_of_inv (firstKPrimes_init_inv L)
  have h1 := natListBitEnc_length_le_of_forall (W := (natEnc (2 * (L + 7) ^ 2)).length)
    (fun q hq => natEnc_length_mono (h.2.1 q hq).2)
  rw [h.1] at h1; exact h1

private lemma natEnc_two_mul_sq_le (L : ℕ) :
    (natEnc (2 * (L + 7) ^ 2)).length ≤ 2 * (natEnc L).length + 9 := by
  have h7 : (natEnc 7).length = 3 := by decide
  have h1 : (natEnc (L + 7)).length ≤ (natEnc L).length + 4 := by
    have := natEnc_length_add_le L 7; rw [h7] at this; omega
  have h2 : (natEnc ((L + 7) ^ 2)).length ≤ 2 * (natEnc L).length + 8 := by
    rw [sq]; have := natEnc_length_mul_le (L + 7) (L + 7); omega
  have h3 := natEnc_length_two_mul_le ((L + 7) ^ 2)
  omega

private lemma primeGenLoop_init_aux (L : ℕ) :
    let B := 2 * (L + 7) ^ 2
    let N := (natEnc L).length + 1
    let M := L + 1
    (natEnc B).length ≤ 2 * N + 7 ∧
    primeGenMaxW ((L, (2, B)), []) ≤ 24 * M * N ∧
    (natListBitEnc (primeGenFn ((L, (2, B)), []))).length ≤ 24 * (M * N) ∧
    Nat.sqrt (max 2 (B + 1)) + 1 ≤ 16 * M ∧
    B + 2 - 2 + 1 ≤ 130 * M ^ 2 := by
  intro B N M
  have h2L : (natEnc 2).length = 2 := by decide
  have hBL : (natEnc B).length ≤ 2 * N + 7 := by have := natEnc_two_mul_sq_le L; dsimp only [B, N]; omega
  have hWle : primeGenMaxW ((L, (2, B)), []) ≤ 24 * M * N := by
    dsimp only [primeGenMaxW]; rw [h2L, natListBitEnc_nil_len]
    have h1 : (natEnc L).length + max 2 ((natEnc B).length + 1) + (natEnc B).length + 0 + 1 ≤ 6 * N + 18 := by
      dsimp only [N]; omega
    have h2 : L * (2 * (natEnc B).length + 2) ≤ L * (20 * N) :=
      Nat.mul_le_mul_left L (by omega)
    have h6 : 24 * M * N = 24 * L * N + 24 * N := by dsimp only [M]; ring
    have h7 : L * (20 * N) ≤ 24 * L * N := by nlinarith
    omega
  have hOutL : (natListBitEnc (primeGenFn ((L, (2, B)), []))).length ≤ 24 * (M * N) := by
    have h0 : (natListBitEnc (primeGenFn ((L, (2, B)), []))).length ≤ L * (2 * (natEnc B).length + 2) :=
      primeGen_out_len_le L
    have h2 : L * (2 * (natEnc B).length + 2) ≤ L * (20 * N) :=
      Nat.mul_le_mul_left L (by omega)
    have h6 : 24 * (M * N) = 24 * L * N + 24 * N := by dsimp only [M]; ring
    have h7 : L * (20 * N) ≤ 24 * L * N := by nlinarith
    omega
  have hSqM : Nat.sqrt (max 2 (B + 1)) + 1 ≤ 16 * M := by
    have hle : max 2 (B + 1) ≤ (2 * (L + 7)) ^ 2 := by
      rw [max_le_iff]; dsimp only [B]; simp only [sq]; exact ⟨by nlinarith, by nlinarith⟩
    have := Nat.sqrt_le_sqrt hle; rw [Nat.sqrt_eq'] at this; dsimp only [M]; omega
  have hFuel : B + 2 - 2 + 1 ≤ 130 * M ^ 2 := by
    have h0 : B + 2 - 2 + 1 = B + 1 := by omega
    rw [h0]; dsimp only [B, M]; simp only [sq]; nlinarith
  exact ⟨hBL, hWle, hOutL, hSqM, hFuel⟩

private lemma tmPrimeGenLoop_init_time (L : ℕ) :
    tmPrimeGenLoop.timeOf ((L, (2, 2 * (L + 7) ^ 2)), []) ≤
      2 * 10 ^ 20 * (L + 1) ^ 5 * ((natEnc L).length + 1) ^ 2 + 2 * 10 ^ 20 := by
  set B := 2 * (L + 7) ^ 2
  set N := (natEnc L).length + 1
  set M := L + 1
  rcases primeGenLoop_init_aux L with ⟨hBL, hWle, hOutL, hSqM, hFuel⟩
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hLN : (natEnc L).length ≤ N := by omega
  have h2L : (natEnc 2).length = 2 := by decide
  dsimp only [tmPrimeGenLoop]
  rw [tmLoopSimple_timeOf]
  simp only [pairBitEnc_length, h2L, natListBitEnc_nil_len]
  have hWsq : (primeGenMaxW ((L, (2, B)), [])) ^ 2 ≤ 576 * (M ^ 2 * N ^ 2) := by
    have h1 := Nat.pow_le_pow_left hWle 2
    have h2 : (24 * M * N) ^ 2 = 576 * (M ^ 2 * N ^ 2) := by ring
    rwa [h2] at h1
  set X3 := M ^ 3 * N ^ 2
  set X5 := M ^ 5 * N ^ 2
  have hMN1 : 1 ≤ X3 := Nat.mul_pos (Nat.one_le_pow 3 M hM1) (Nat.one_le_pow 2 N hN1)
  have hP : (Nat.sqrt (max 2 (B + 1)) + 1) * (primeGenMaxW ((L, (2, B)), [])) ^ 2 ≤ 9216 * X3 := by
    calc _ ≤ (16 * M) * (576 * (M ^ 2 * N ^ 2)) := Nat.mul_le_mul hSqM hWsq
      _ = 9216 * X3 := by dsimp only [X3]; ring
  have hStepT : 11 * 10 ^ 13 * (Nat.sqrt (max 2 (B + 1)) + 1) * (primeGenMaxW ((L, (2, B)), [])) ^ 2 +
      11 * 10 ^ 13 ≤ 11 * 10 ^ 17 * X3 := by
    have hmul : (11 * 10 ^ 13) * ((Nat.sqrt (max 2 (B + 1)) + 1) * (primeGenMaxW ((L, (2, B)), [])) ^ 2) ≤
        ((11 * 10 ^ 13) * 9216) * X3 := by
      rw [Nat.mul_assoc (11 * 10 ^ 13) 9216 X3]
      exact Nat.mul_le_mul_left (11 * 10 ^ 13) hP
    rw [Nat.mul_assoc (11 * 10 ^ 13)]
    refine le_trans (Nat.add_le_add hmul (Nat.le_mul_of_pos_right _ hMN1)) ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right X3 (by norm_num)
  have hLoopT : (B + 2 - 2 + 1) * (11 * 10 ^ 13 * (Nat.sqrt (max 2 (B + 1)) + 1) *
      (primeGenMaxW ((L, (2, B)), [])) ^ 2 + 11 * 10 ^ 13) ≤ 15 * 10 ^ 19 * X5 := by
    have hM5eq : M ^ 2 * X3 = X5 := by dsimp only [X3, X5]; ring
    refine le_trans (Nat.mul_le_mul hFuel hStepT) ?_
    have h1 : (130 * M ^ 2) * (11 * 10 ^ 17 * X3) = (130 * (11 * 10 ^ 17)) * (M ^ 2 * X3) := by
      rw [Nat.mul_assoc 130, Nat.mul_left_comm (M ^ 2), ← Nat.mul_assoc 130]
    rw [h1, hM5eq]
    exact Nat.mul_le_mul_right X5 (by norm_num)
  have hMNle : M * N ≤ X5 :=
    Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right hM1 (by decide : 1 ≤ 5))
      (by rw [sq]; exact Nat.le_mul_of_pos_left N hN1)
  have hNle : N ≤ X5 := le_trans (Nat.le_mul_of_pos_left N hM1) hMNle
  have hOut' : (natListBitEnc (primeGenFn ((L, (2, B)), []))).length ≤ 24 * X5 :=
    le_trans hOutL (Nat.mul_le_mul_left 24 hMNle)
  have hSmall : 4 * (2 * (2 * (natEnc L).length + 2 + (2 * 2 + 2 + (natEnc B).length)) + 2 + 0) +
      4 * (natListBitEnc (primeGenFn ((L, (2, B)), []))).length + 14 ≤ 200 * X5 + 200 := by
    change (natEnc B).length ≤ 2 * N + 7 at hBL
    clear hStepT hLoopT hWsq hSqM hFuel hWle hP hMN1; omega
  have hFin : 15 * 10 ^ 19 * X5 + (200 * X5 + 200) ≤ 2 * 10 ^ 20 * X5 + 2 * 10 ^ 20 := by
    rw [← Nat.add_assoc, ← Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right X5 (by norm_num)) (by norm_num)
  have hRe : ∀ a b c d : ℕ, a + b + c + d = b + (a + c + d) := fun _ _ _ _ => by omega
  rw [hRe, Nat.mul_assoc (2 * 10 ^ 20)]
  exact le_trans (Nat.add_le_add hLoopT hSmall) hFin

private lemma tmPrimeGenLoop_init_space (L : ℕ) :
    tmPrimeGenLoop.spaceOf ((L, (2, 2 * (L + 7) ^ 2)), []) ≤
      10 ^ 9 * (L + 1) * ((natEnc L).length + 1) + 10 ^ 9 := by
  set B := 2 * (L + 7) ^ 2
  set N := (natEnc L).length + 1
  set M := L + 1
  set Y := M * N
  rcases primeGenLoop_init_aux L with ⟨hBL, hWle, hOutL, _, _⟩
  have hM1 : 1 ≤ M := by omega
  have hLN : (natEnc L).length ≤ N := by omega
  have hNle : N ≤ Y := Nat.le_mul_of_pos_left N hM1
  have h2L : (natEnc 2).length = 2 := by decide
  dsimp only [tmPrimeGenLoop]
  rw [tmLoopSimple_spaceOf]
  simp only [pairBitEnc_length, h2L, natListBitEnc_nil_len]
  have hS1 : 4 * 10 ^ 6 * primeGenMaxW ((L, (2, B)), []) + 4 * 10 ^ 6 ≤ 10 ^ 8 * Y + 4 * 10 ^ 6 := by
    have h1 : 4 * 10 ^ 6 * primeGenMaxW ((L, (2, B)), []) ≤ (4 * 10 ^ 6 * 24) * Y := by
      refine le_trans (Nat.mul_le_mul_left _ hWle) ?_
      dsimp only [Y]; rw [Nat.mul_assoc (4 * 10 ^ 6), Nat.mul_assoc 24]
    exact Nat.add_le_add_right (le_trans h1 (Nat.mul_le_mul_right Y (by norm_num))) _
  have hA : 2 * (2 * (natEnc L).length + 2 + (2 * 2 + 2 + (natEnc B).length)) + 2 + 0 ≤
      20 * Y + 30 := by change (natEnc B).length ≤ 2 * N + 7 at hBL; omega
  have hMax : max (4 * 10 ^ 6 * primeGenMaxW ((L, (2, B)), []) + 4 * 10 ^ 6)
      (max (2 * (2 * (natEnc L).length + 2 + (2 * 2 + 2 + (natEnc B).length)) + 2 + 0)
        (natListBitEnc (primeGenFn ((L, (2, B)), []))).length) ≤ 10 ^ 8 * Y + 4 * 10 ^ 6 :=
    max_le hS1 (max_le (le_trans hA (Nat.add_le_add (Nat.mul_le_mul_right Y (by norm_num)) (by norm_num)))
      (le_trans hOutL (le_trans (Nat.mul_le_mul_right Y (by norm_num)) (Nat.le_add_right _ _))))
  have hSum : max (4 * 10 ^ 6 * primeGenMaxW ((L, (2, B)), []) + 4 * 10 ^ 6)
      (max (2 * (2 * (natEnc L).length + 2 + (2 * 2 + 2 + (natEnc B).length)) + 2 + 0)
        (natListBitEnc (primeGenFn ((L, (2, B)), []))).length) + 1 +
      (2 * (2 * (natEnc L).length + 2 + (2 * 2 + 2 + (natEnc B).length)) + 2 + 0) +
      (natListBitEnc (primeGenFn ((L, (2, B)), []))).length ≤
      (10 ^ 8 * Y + 4 * 10 ^ 6) + 1 + (20 * Y + 30) + 24 * Y :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hMax 1) hA) hOutL
  rw [Nat.mul_assoc (10 ^ 9)]
  refine le_trans hSum ?_
  have hRe : ∀ a b c d e : ℕ, (a * Y + b) + 1 + (c * Y + d) + e * Y = (a + (c + e)) * Y + (b + d + 1) := by
    intro a b c d e; ring
  rw [hRe (10 ^ 8) (4 * 10 ^ 6) 20 30 24]
  exact Nat.add_le_add (Nat.mul_le_mul_right Y (by norm_num)) (by norm_num)

private lemma tmPrimeGenLoop_init_cost (L : ℕ) :
    tmPrimeGenLoop.timeOf ((L, (2, 2 * (L + 7) ^ 2)), []) ≤
      2 * 10 ^ 20 * (L + 1) ^ 5 * ((natEnc L).length + 1) ^ 2 + 2 * 10 ^ 20 ∧
    tmPrimeGenLoop.spaceOf ((L, (2, 2 * (L + 7) ^ 2)), []) ≤
      10 ^ 9 * (L + 1) * ((natEnc L).length + 1) + 10 ^ 9 :=
  ⟨tmPrimeGenLoop_init_time L, tmPrimeGenLoop_init_space L⟩

attribute [irreducible] tmPrimeGenLoop

private noncomputable def tmPrimeGenBound : TM2Spec natEnc natEnc (fun L => 2 * (L + 7) ^ 2) :=
  let mL7 := tmAddConst 7
  let mSq := TM2Spec.comp (TM2Spec.pair mL7 mL7) tmSchoolMul
  let m2 := TM2Spec.comp (TM2Spec.pair mSq mSq) tmNatAdd
  m2.weaken (fun L => by ring) m2.timeOf m2.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPrimeGenBound_cost (L : ℕ) :
    tmPrimeGenBound.timeOf L ≤ 4 * 10 ^ 9 * ((natEnc L).length + 1) ^ 2 + 4 * 10 ^ 9 ∧
    tmPrimeGenBound.spaceOf L ≤ 10 ^ 6 * ((natEnc L).length + 1) + 10 ^ 6 := by
  dsimp only [tmPrimeGenBound, TM2Spec.weaken]
  set N := (natEnc L).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have h7L : (natEnc 7).length = 3 := by decide
  have hL7L : (natEnc (L + 7)).length ≤ N + 3 := by
    have := natEnc_length_add_le L 7; rw [h7L] at this; dsimp only [N]; omega
  have hSqL : (natEnc ((L + 7) * (L + 7))).length ≤ 2 * N + 6 := by
    have := natEnc_length_mul_le (L + 7) (L + 7); omega
  have h2L : (natEnc ((L + 7) * (L + 7) + (L + 7) * (L + 7))).length ≤ 2 * N + 7 := by
    have := natEnc_length_add_le ((L + 7) * (L + 7)) ((L + 7) * (L + 7)); omega
  have hL7 : (tmAddConst 7).timeOf L ≤ 500 * N ^ 2 + 500 ∧
      (tmAddConst 7).spaceOf L ≤ 200 * N + 200 :=
    ⟨le_trans (tmAddConst_cost 7 L).1 (by rw [h7L]; dsimp only [N] at hNsq ⊢; omega),
     le_trans (tmAddConst_cost 7 L).2 (by rw [h7L]; dsimp only [N]; omega)⟩
  have hP1 := pair_ts_poly (tmAddConst 7) (tmAddConst 7) L hL7 hL7
    (cT := 2500) (cS := 700)
    (by dsimp only [N] at hNsq ⊢; omega) (by dsimp only [N]; omega) (by norm_num) (by norm_num)
  have hMul : tmSchoolMul.timeOf (L + 7, L + 7) ≤ 2 * 10 ^ 8 * N ^ 2 + 2 * 10 ^ 8 ∧
      tmSchoolMul.spaceOf (L + 7, L + 7) ≤ 15 * 10 ^ 4 * N + 15 * 10 ^ 4 := by
    have h1 := tmSchoolMul_timeOf_le (L + 7, L + 7); have h2 := tmSchoolMul_spaceOf_le (L + 7, L + 7)
    dsimp only at h1 h2
    have hle : (natEnc (L + 7)).length + (natEnc (L + 7)).length + 1 ≤ 9 * N := by omega
    have hsq : ((natEnc (L + 7)).length + (natEnc (L + 7)).length + 1) ^ 2 ≤ 81 * N ^ 2 := by
      have h0 := Nat.pow_le_pow_left hle 2
      have heq : (9 * N) ^ 2 = 81 * N ^ 2 := by ring
      rwa [heq] at h0
    constructor
    · have := Nat.mul_le_mul_left (2 * 10 ^ 6) hsq
      have heq : 2 * 10 ^ 6 * (81 * N ^ 2) = 162 * 10 ^ 6 * N ^ 2 := by ring
      omega
    · have := Nat.mul_le_mul_left 12000 hle
      have heq : 12000 * (9 * N) = 108000 * N := by ring
      omega
  have hSq := comp_ts_poly _ tmSchoolMul L hP1 hMul (cT := 41 * 10 ^ 7) (cS := 2 * 10 ^ 5)
    (by rw [nat2Enc_len]; dsimp only [N] at hNsq ⊢; omega)
    (by rw [nat2Enc_len]; dsimp only [N]; omega) (by norm_num) (by norm_num)
  have hP2 := pair_ts_poly _ _ L hSq hSq (cT := 17 * 10 ^ 8) (cS := 45 * 10 ^ 4)
    (by dsimp only [N] at hNsq ⊢; omega) (by dsimp only [N]; omega) (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmNatAdd L hP2
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 200) (s₂ := 100) (cT := 4 * 10 ^ 9) (cS := 10 ^ 6)
    (by rw [nat2Enc_len]; dsimp only [N] at hNsq ⊢; omega)
    (by rw [nat2Enc_len]; dsimp only [N]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmPrimeGenBound

/-- `FinTM2` realization of `firstKPrimes : ℕ → List ℕ` in `poly(L)` time and space. -/
noncomputable def tmFirstKPrimes : TM2Spec natEnc natListBitEnc firstKPrimes :=
  let mInit := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.pair (TM2Spec.const natEnc natEnc 2) tmPrimeGenBound))
    (tmListNil natEnc natEnc)
  let m := TM2Spec.comp (TM2Spec.comp mInit tmPrimeGenLoop) tmNatListRev
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmFirstKPrimes_cost (L : ℕ) :
    tmFirstKPrimes.timeOf L ≤ 10 ^ 21 * (L + 1) ^ 5 * ((natEnc L).length + 1) ^ 2 + 10 ^ 21 ∧
    tmFirstKPrimes.spaceOf L ≤ 3 * 10 ^ 9 * (L + 1) * ((natEnc L).length + 1) + 3 * 10 ^ 9 := by
  dsimp only [tmFirstKPrimes, TM2Spec.weaken]
  set N := (natEnc L).length + 1
  set M := L + 1
  set X := M ^ 5 * N ^ 2
  set Y := M * N
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hN2X : N ^ 2 ≤ X := Nat.le_mul_of_pos_left (N ^ 2) (Nat.one_le_pow 5 M hM1)
  have hNY : N ≤ Y := Nat.le_mul_of_pos_left N hM1
  have hYX : Y ≤ X := by
    have hM5 : M ≤ M ^ 5 := by simpa using Nat.pow_le_pow_right hM1 (by decide : 1 ≤ 5)
    exact Nat.mul_le_mul hM5 hNsq
  have hNX : N ≤ X := le_trans hNY hYX
  have h2L : (natEnc 2).length = 2 := by decide
  have hBL : (natEnc (2 * (L + 7) ^ 2)).length ≤ 2 * N + 7 := by
    have := natEnc_two_mul_sq_le L; dsimp only [N]; omega
  have hOutL : (natListBitEnc (primeGenFn ((L, (2, 2 * (L + 7) ^ 2)), []))).length ≤ 24 * Y := by
    have h0 := primeGen_out_len_le L
    have h2 : L * (2 * (natEnc (2 * (L + 7) ^ 2)).length + 2) ≤ L * (20 * N) :=
      Nat.mul_le_mul_left L (by omega)
    have h6 : 24 * Y = 24 * L * N + 24 * N := by dsimp only [Y, M]; ring
    have h7 : L * (20 * N) ≤ 24 * L * N := by nlinarith
    omega
  have hBd : tmPrimeGenBound.timeOf L ≤ 4 * 10 ^ 9 * X + 4 * 10 ^ 9 ∧
      tmPrimeGenBound.spaceOf L ≤ 10 ^ 6 * Y + 10 ^ 6 :=
    ⟨le_trans (tmPrimeGenBound_cost L).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN2X) le_rfl),
     le_trans (tmPrimeGenBound_cost L).2 (Nat.add_le_add (Nat.mul_le_mul_left _ hNY) le_rfl)⟩
  have h2B := pair_ts_poly (TM2Spec.const natEnc natEnc 2) tmPrimeGenBound L
    ⟨by rw [tm2Spec_const_timeOf]; dsimp only [N] at hNX ⊢; omega,
     by rw [tm2Spec_const_spaceOf, h2L]; dsimp only [N] at hNY ⊢; omega⟩
    hBd (c₁ := 10) (s₁ := 10) (cT := 9 * 10 ^ 9) (cS := 2 * 10 ^ 6)
    (by rw [h2L]; dsimp only [N] at hNX ⊢; omega) (by rw [h2L]; dsimp only [N] at hNY ⊢; omega)
    (by norm_num) (by norm_num)
  have hL2B := pair_ts_poly (TM2Spec.id natEnc) _ L
    ⟨by rw [tm2Spec_id_timeOf]; dsimp only [N] at hNX ⊢; omega,
     by rw [tm2Spec_id_spaceOf]; dsimp only [N] at hNY ⊢; omega⟩
    h2B (c₁ := 10) (s₁ := 10) (cT := 19 * 10 ^ 9) (cS := 3 * 10 ^ 6)
    (by rw [nat2Enc_len]; dsimp only; rw [h2L]; dsimp only [N] at hNX ⊢; omega)
    (by rw [nat2Enc_len]; dsimp only; rw [h2L]; dsimp only [N] at hNY ⊢; omega)
    (by norm_num) (by norm_num)
  have hInit := pair_ts_poly _ (tmListNil natEnc natEnc) L hL2B
    ⟨le_trans (tmListNil_timeOf_le _ _ L) (by dsimp only [N] at hNX ⊢; omega),
     le_trans (tmListNil_spaceOf_le _ _ L) (by dsimp only [N] at hNY ⊢; omega)⟩
    (c₂ := 10) (s₂ := 10) (cT := 39 * 10 ^ 9) (cS := 4 * 10 ^ 6)
    (by rw [nat3Enc_len, natListBitEnc_nil_len]; dsimp only; rw [h2L]; dsimp only [N] at hNX ⊢; omega)
    (by rw [nat3Enc_len, natListBitEnc_nil_len]; dsimp only; rw [h2L]; dsimp only [N] at hNY ⊢; omega)
    (by norm_num) (by norm_num)
  have hLoop := tmPrimeGenLoop_init_cost L
  have hLoop' : tmPrimeGenLoop.timeOf ((L, (2, 2 * (L + 7) ^ 2)), []) ≤ 2 * 10 ^ 20 * X + 2 * 10 ^ 20 ∧
      tmPrimeGenLoop.spaceOf ((L, (2, 2 * (L + 7) ^ 2)), []) ≤ 10 ^ 9 * Y + 10 ^ 9 := by
    refine ⟨?_, ?_⟩
    · have := hLoop.1; dsimp only [X, M, N]; rw [← mul_assoc]; exact this
    · have := hLoop.2; dsimp only [Y, M, N]; rw [← mul_assoc]; exact this
  have hGen := comp_ts_poly _ tmPrimeGenLoop L hInit hLoop' (cT := 45 * 10 ^ 19) (cS := 11 * 10 ^ 8)
    (by rw [pairBitEnc_length, nat3Enc_len, natListBitEnc_nil_len]; dsimp only; rw [h2L]
        dsimp only [N] at hNX hYX ⊢; omega)
    (by rw [pairBitEnc_length, nat3Enc_len, natListBitEnc_nil_len]; dsimp only; rw [h2L]
        dsimp only [N] at hNY ⊢; omega)
    (by norm_num) (by norm_num)
  have hRevC : tmNatListRev.timeOf (primeGenFn ((L, (2, 2 * (L + 7) ^ 2)), [])) ≤ 10 ^ 9 * X + 10 ^ 9 ∧
      tmNatListRev.spaceOf (primeGenFn ((L, (2, 2 * (L + 7) ^ 2)), [])) ≤ 3 * 10 ^ 5 * Y + 3 * 10 ^ 5 := by
    have hr := tmNatListRev_cost (primeGenFn ((L, (2, 2 * (L + 7) ^ 2)), []))
    have hYsq : (24 * Y + 1) ^ 2 ≤ 625 * X := by
      have h1 : 24 * Y + 1 ≤ 25 * Y := by have : 1 ≤ Y := Nat.mul_pos hM1 hN1; omega
      have h2 := Nat.pow_le_pow_left h1 2
      have h3 : (25 * Y) ^ 2 = 625 * (M ^ 2 * N ^ 2) := by dsimp only [Y]; ring
      have h4 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by decide)
      have h5 : M ^ 2 * N ^ 2 ≤ X := Nat.mul_le_mul_right (N ^ 2) h4
      omega
    have hpow := le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hOutL 1) 2) hYsq
    constructor
    · have := Nat.mul_le_mul_left (8 * 10 ^ 5) hpow
      have heq : 8 * 10 ^ 5 * (625 * X) = 5 * 10 ^ 8 * X := by ring
      omega
    · have := Nat.mul_le_mul_left (10 ^ 4) (Nat.add_le_add_right hOutL 1)
      have heq : 10 ^ 4 * (24 * Y + 1) = 24 * 10 ^ 4 * Y + 10 ^ 4 := by ring
      omega
  have hFin := comp_ts_poly _ tmNatListRev L hGen hRevC (cT := 10 ^ 21) (cS := 3 * 10 ^ 9)
    (by rw [natListBitEnc_reverse_length]; dsimp only [N] at hNX hYX ⊢; omega)
    (by rw [natListBitEnc_reverse_length]; dsimp only [N] at hNY ⊢; omega)
    (by norm_num) (by norm_num)
  exact ⟨by dsimp only [X, M, N] at hFin; rw [mul_assoc]; exact hFin.1,
         by dsimp only [Y, M, N] at hFin; rw [mul_assoc]; exact hFin.2⟩

attribute [irreducible] tmFirstKPrimes


end PrimeDirichletTM2.TM2.ArithSubroutines
