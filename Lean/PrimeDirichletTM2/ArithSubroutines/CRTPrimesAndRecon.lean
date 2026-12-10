import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.ArithSubroutines.GcdAndModInv
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith
import PrimeDirichletTM2.ArithSubroutines.PrimeListHelpers
import PrimeDirichletTM2.ArithSubroutines.FirstKPrimes
import PrimeDirichletTM2.ArithSubroutines.CRTReconHelpers

/-!
# First-`L` Primes (Re-exported) and Signed CRT Reconstruction (`FinTM2`)

Re-exports `firstKPrimes` / `tmFirstKPrimes` from `FirstKPrimes.lean` and implements
**Signed CRT reconstruction** for Paper Lemma 6 (`BTNEngine`):

1. `crtFoldFn`, `crtCenterLift`, `signedCRTRecon`:
   - `signedCRTRecon_eq`: unique recovery of any `Z` with `2 * Z.natAbs < qs.prod` and
     `Z ≡ rs[i] (mod qs[i])` for pairwise coprime `qs[i] ≥ 2`.
   - `signedCRTRecon_eq_of_two_pow`: precision-form corollary for `2 ^ P < qs.prod` and
     `-(2^(P-1)) < Z < 2^(P-1)`.
2. `[irreducible]` `tmSignedCRTRecon : TM2Spec crtInEnc intBitEnc signedCRTRecon`:
   - Runs in `O((|qs| + |rs| + |P| + 1)^4)` time and `O(|qs| + |rs| + |P| + 1)` space on `FinTM2`
     (hence `poly(L + P)` time and space when `qs = firstKPrimes L`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

set_option Elab.async false

/-! ## Section 1: Mathematical Specification of Signed CRT Reconstruction -/

abbrev crtInEnc : (List ℕ × List ℕ) × ℕ → List Bool :=
  pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) natEnc

private def crtStepFn (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    ((List ℕ × List ℕ) × (ℕ × ℕ)) ⊕ (ℕ × ℕ) :=
  if s.1.1.isEmpty then .inr s.2
  else if s.1.2.isEmpty then .inr s.2
  else
    let q := s.1.1.headD 0
    .inl ((s.1.1.tail, s.1.2.tail), (s.2.1 * q, s.2.2 + crtK s * s.2.1))

def crtFoldFn (s : (List ℕ × List ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  if _h : s.1.1.isEmpty ∨ s.1.2.isEmpty then s.2
  else
    let q := s.1.1.headD 0
    crtFoldFn ((s.1.1.tail, s.1.2.tail), (s.2.1 * q, s.2.2 + crtK s * s.2.1))
termination_by s.1.1.length
decreasing_by
  cases hq : s.1.1 with
  | nil => simp [hq] at _h
  | cons _ _ => simp

def crtCenterLift (p : ℕ × ℕ) : ℤ :=
  if 2 * p.2 < p.1 then (p.2 : ℤ) else (p.2 : ℤ) - (p.1 : ℤ)

/-- Signed CRT reconstruction: given `((qs, rs), P)`, computes the centered lift into `(-M/2, M/2]`
of the unique residue modulo `M = qs.prod` congruent to `rs[i]` modulo `qs[i]`. -/
def signedCRTRecon (p : (List ℕ × List ℕ) × ℕ) : ℤ :=
  crtCenterLift (crtFoldFn ((p.1.1, p.1.2), (1, 0)))

private lemma coprime_mod_left {M q : ℕ} (h : Nat.Coprime M q) : Nat.Coprime (M % q) q := by
  rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact h

private lemma crtFoldFn_spec (qs rs : List ℕ) (M x : ℕ)
    (hcop : qs.Pairwise Nat.Coprime)
    (hge2 : ∀ q ∈ qs, 2 ≤ q)
    (hlen : rs.length = qs.length)
    (hMpos : 0 < M) (hxlt : x < M)
    (hMcop : ∀ q ∈ qs, Nat.Coprime M q) :
    let res := crtFoldFn ((qs, rs), (M, x))
    res.1 = M * qs.prod ∧ res.2 < res.1 ∧
      res.2 % M = x ∧
      (∀ i (hi : i < qs.length), res.2 % qs[i] = rs[i]'(hlen ▸ hi) % qs[i]) := by
  induction qs generalizing rs M x with
  | nil =>
    cases rs with
    | nil => unfold crtFoldFn; simp [Nat.mod_eq_of_lt hxlt, hxlt]
    | cons _ _ => simp at hlen
  | cons q qs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hcop
      have hq2 : 2 ≤ q := hge2 q (List.mem_cons_self ..)
      have hqpos : 0 < q := by omega
      have hMq : Nat.Coprime M q := hMcop q (List.mem_cons_self ..)
      set inv := modInv (M % q) q
      set diff := (r % q + q - x % q) % q
      set k := (diff * inv) % q
      have hklt : k < q := Nat.mod_lt _ hqpos
      have hx'lt : x + k * M < M * q := by
        have h1 : k + 1 ≤ q := hklt
        calc x + k * M < M + k * M := by omega
          _ = (k + 1) * M := by ring
          _ ≤ q * M := Nat.mul_le_mul_right M h1
          _ = M * q := mul_comm q M
      have hM'cop : ∀ q' ∈ qs, Nat.Coprime (M * q) q' := fun q' hq' =>
        (hMcop q' (List.mem_cons_of_mem q hq')).mul_left (hcop.1 q' hq')
      have hrec := ih rs (M * q) (x + k * M) hcop.2
        (fun q' hq' => hge2 q' (List.mem_cons_of_mem q hq')) hlen
        (Nat.mul_pos hMpos hqpos) hx'lt hM'cop
      have hstep : crtFoldFn ((q :: qs, r :: rs), (M, x)) =
          crtFoldFn ((qs, rs), (M * q, x + k * M)) := by
        conv_lhs => unfold crtFoldFn
        simp [crtK, crtDiff, inv, diff, k]
      rw [hstep]
      have hM'mod : (x + k * M) % M = x := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlt]
      have hqmod : (x + k * M) % q = r % q := by
        have hinv : ((M % q) * inv) % q = 1 := mul_modInv_mod hq2 (coprime_mod_left hMq)
        have hkm : (k * M) % q = diff := by
          calc (k * M) % q
              = (((diff * inv) % q) * (M % q)) % q := by rw [Nat.mul_mod, Nat.mod_mod]
            _ = (diff * (inv * (M % q))) % q := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
            _ = (diff * (((M % q) * inv) % q)) % q := by
                rw [mul_comm inv (M % q), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (diff * 1) % q := by rw [hinv]
            _ = diff % q := by rw [mul_one]
            _ = diff := Nat.mod_eq_of_lt (Nat.mod_lt _ hqpos)
        have hxq : x % q < q := Nat.mod_lt x hqpos
        calc (x + k * M) % q
            = (x % q + (k * M) % q) % q := Nat.add_mod x (k * M) q
          _ = (x % q + diff) % q := by rw [hkm]
          _ = (x % q + (r % q + q - x % q)) % q := by
              dsimp only [diff]
              rw [Nat.add_mod (x % q), Nat.mod_mod (r % q + q - x % q), ← Nat.add_mod]
          _ = (r % q + q) % q := by congr 1; omega
          _ = r % q := by rw [Nat.add_mod_right, Nat.mod_mod]
      refine ⟨by rw [hrec.1, List.prod_cons]; ring, hrec.2.1, ?_, ?_⟩
      · have hdvd : M ∣ M * q := dvd_mul_right M q
        rw [← Nat.mod_mod_of_dvd _ hdvd, hrec.2.2.1, hM'mod]
      · intro i hi
        cases i with
        | zero =>
          have hdvd : q ∣ M * q := dvd_mul_left q M
          simp only [List.getElem_cons_zero]
          rw [← Nat.mod_mod_of_dvd _ hdvd, hrec.2.2.1, hqmod]
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hrec.2.2.2 j (by simp at hi; omega)

private lemma coprime_list_prod_right {q : ℕ} {qs : List ℕ}
    (h : ∀ p ∈ qs, Nat.Coprime q p) : Nat.Coprime q qs.prod := by
  induction qs with
  | nil => simp
  | cons p qs ih =>
    rw [List.prod_cons]
    exact (h p (List.mem_cons_self ..)).mul_right (ih (fun r hr => h r (List.mem_cons_of_mem p hr)))

private lemma list_prod_dvd_of_pairwise_coprime {qs : List ℕ} {a : ℤ}
    (hcop : qs.Pairwise Nat.Coprime)
    (hdvd : ∀ i (hi : i < qs.length), (qs[i] : ℤ) ∣ a) : (qs.prod : ℤ) ∣ a := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.pairwise_cons] at hcop
    have hq : (q : ℤ) ∣ a := hdvd 0 (by simp)
    have hqs : (qs.prod : ℤ) ∣ a := ih hcop.2 (fun j hj => hdvd (j + 1) (by simp; omega))
    have hcop_prod : Nat.Coprime q qs.prod := coprime_list_prod_right hcop.1
    rw [List.prod_cons, Nat.cast_mul]
    rcases hq with ⟨c, hc⟩; rcases hqs with ⟨d, hd⟩
    have hbez : (q : ℤ) * Nat.gcdA q qs.prod + (qs.prod : ℤ) * Nat.gcdB q qs.prod = 1 := by
      have := Nat.gcd_eq_gcd_ab q qs.prod; rw [hcop_prod.gcd_eq_one] at this; exact this.symm
    refine ⟨d * Nat.gcdA q qs.prod + c * Nat.gcdB q qs.prod, ?_⟩
    calc a = a * 1 := (mul_one a).symm
      _ = a * ((q : ℤ) * Nat.gcdA q qs.prod + (qs.prod : ℤ) * Nat.gcdB q qs.prod) := by rw [hbez]
      _ = ((qs.prod : ℤ) * d) * (q : ℤ) * Nat.gcdA q qs.prod +
          ((q : ℤ) * c) * (qs.prod : ℤ) * Nat.gcdB q qs.prod := by
          conv_lhs => rw [mul_add]; arg 1; rw [hd];
          conv_lhs => arg 2; rw [hc]
          ring
      _ = (q : ℤ) * (qs.prod : ℤ) * (d * Nat.gcdA q qs.prod + c * Nat.gcdB q qs.prod) := by ring

/-- Exact uniqueness theorem for `signedCRTRecon`: if `2 * Z.natAbs < qs.prod` and
`Z ≡ r_i (mod q_i)` for pairwise coprime `q_i ≥ 2`, then `signedCRTRecon ((qs, rs), P) = Z`. -/
theorem signedCRTRecon_eq {qs rs : List ℕ} {P : ℕ} {Z : ℤ}
    (hcop : qs.Pairwise Nat.Coprime) (hge2 : ∀ q ∈ qs, 2 ≤ q) (hlen : rs.length = qs.length)
    (hZ_range : 2 * Z.natAbs < qs.prod)
    (hZ_mod : ∀ i (hi : i < qs.length), Z % (qs[i] : ℤ) = (rs[i]'(hlen ▸ hi) : ℤ)) :
    signedCRTRecon ((qs, rs), P) = Z := by
  unfold signedCRTRecon crtCenterLift
  have hspec := crtFoldFn_spec qs rs 1 0 hcop hge2 hlen one_pos one_pos
    (fun _ _ => Nat.coprime_one_left _)
  set res := crtFoldFn ((qs, rs), (1, 0))
  have hM : res.1 = qs.prod := by simpa using hspec.1
  have hxlt : res.2 < res.1 := hspec.2.1
  have hdvd : (qs.prod : ℤ) ∣ ((res.2 : ℤ) - Z) := by
    apply list_prod_dvd_of_pairwise_coprime hcop
    intro i hi
    have hqpos : (0 : ℤ) < (qs[i] : ℤ) := by have := hge2 qs[i] (List.getElem_mem hi); omega
    have hri_lt : rs[i]'(hlen ▸ hi) < qs[i] := by
      have hmodlt := Int.emod_lt_of_pos Z hqpos
      rw [hZ_mod i hi] at hmodlt; omega
    have hxmod : (res.2 : ℤ) % (qs[i] : ℤ) = (rs[i]'(hlen ▸ hi) : ℤ) := by
      have h1 := hspec.2.2.2 i hi
      rw [Nat.mod_eq_of_lt hri_lt] at h1
      exact_mod_cast h1
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hxmod, hZ_mod i hi, sub_self, Int.zero_emod]
  rw [← hM] at hdvd hZ_range
  rcases hdvd with ⟨k, hk⟩
  by_cases hZ0 : 0 ≤ Z
  · have hZlt : 2 * Z < (res.1 : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have hxZ : (res.2 : ℤ) = Z := by omega
    split_ifs <;> omega
  · have hZlt : 2 * (-Z) < (res.1 : ℤ) := by omega
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    have hxZ : (res.2 : ℤ) = Z + (res.1 : ℤ) := by omega
    split_ifs <;> omega

/-- Precision-form corollary for Paper Lemma 6 (`BTNEngine`): if `2 ^ P < qs.prod` and
`-(2^(P-1)) < Z < 2^(P-1)` with `Z ≡ r_i (mod q_i)`, then `signedCRTRecon ((qs, rs), P) = Z`. -/
theorem signedCRTRecon_eq_of_two_pow {qs rs : List ℕ} {P : ℕ} {Z : ℤ}
    (hcop : qs.Pairwise Nat.Coprime) (hge2 : ∀ q ∈ qs, 2 ≤ q) (hlen : rs.length = qs.length)
    (hP : 1 ≤ P) (hprod : 2 ^ P < qs.prod)
    (hlo : -((2 ^ (P - 1) : ℕ) : ℤ) < Z) (hhi : Z < ((2 ^ (P - 1) : ℕ) : ℤ))
    (hZ_mod : ∀ i (hi : i < qs.length), Z % (qs[i] : ℤ) = (rs[i]'(hlen ▸ hi) : ℤ)) :
    signedCRTRecon ((qs, rs), P) = Z := by
  apply signedCRTRecon_eq hcop hge2 hlen _ hZ_mod
  have h2 : 2 * 2 ^ (P - 1) = 2 ^ P := by
    conv_rhs => rw [show P = (P - 1) + 1 by omega, pow_succ']
  have habs : Z.natAbs < 2 ^ (P - 1) := by omega
  omega

/-! ## Section 2: `FinTM2` Realization of `signedCRTRecon` (`tmSignedCRTRecon`) -/

private noncomputable def tmCrtStep :
    TM2Spec crtStateEnc (sumBitEnc crtStateEnc nat2Enc) crtStepFn :=
  let mL := TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mR := TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mQ0 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst natListBitEnc natListBitEnc)) (tmListIsNil natEnc)
  let mR0 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd natListBitEnc natListBitEnc)) (tmListIsNil natEnc)
  let mOut := TM2Spec.comp mR (tmInr crtStateEnc nat2Enc)
  let m := TM2Spec.cond mQ0 mOut (TM2Spec.cond mR0 mOut tmCrtStepNext)
  m.weaken (fun s => by simp [crtStepFn]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCrtStep_cost (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    tmCrtStep.timeOf s ≤
      2 * 10 ^ 26 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) ^ 3 + 2 * 10 ^ 26 ∧
    tmCrtStep.spaceOf s ≤
      12 * 10 ^ 8 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 12 * 10 ^ 8 := by
  dsimp only [tmCrtStep, TM2Spec.weaken]
  set W := (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natListBitEnc s.1.1).length ≤ W := by omega
  have h2W : (natListBitEnc s.1.2).length ≤ W := by omega
  have hMW : (natEnc s.2.1).length ≤ W := by omega
  have hXW : (natEnc s.2.2).length ≤ W := by omega
  have hqW : (natEnc (s.1.1.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.1) h1W
  have hqtW : (natListBitEnc s.1.1.tail).length ≤ W := le_trans (natListBitEnc_tail_le s.1.1) h1W
  have hrtW : (natListBitEnc s.1.2.tail).length ≤ W := le_trans (natListBitEnc_tail_le s.1.2) h2W
  have hKL : (natEnc (crtK s)).length ≤ W := le_trans (crtK_len_le s) hqW
  have hM'L : (natEnc (s.2.1 * s.1.1.headD 0)).length ≤ 2 * W := by
    have := natEnc_length_mul_le s.2.1 (s.1.1.headD 0); omega
  have hX'L : (natEnc (s.2.2 + crtK s * s.2.1)).length ≤ 3 * W + 1 := by
    have := natEnc_length_add_le s.2.2 (crtK s * s.2.1)
    have := natEnc_length_mul_le (crtK s) s.2.1; omega
  have hLL : (pairBitEnc natListBitEnc natListBitEnc s.1).length ≤ 3 * W + 2 := by
    rw [pairBitEnc_length]; omega
  have hRL : (pairBitEnc natEnc natEnc s.2).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hsL : (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) nat2Enc s).length ≤ 9 * W + 8 := by
    rw [pairBitEnc_length]; dsimp only [nat2Enc]; omega
  have hNxL : (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
      ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1))).length ≤
      14 * W + 12 := by rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len]; dsimp only; omega
  have hsL15 : (crtStateEnc s).length ≤ 15 * W + 12 := by dsimp only [crtStateEnc]; omega
  have hInL20 : (sumBitEnc crtStateEnc nat2Enc
      (if s.1.2.isEmpty = true then .inr s.2
       else .inl ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)))).length ≤
      20 * W + 16 := by
    split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;>
      (dsimp only [crtStateEnc, nat2Enc] at hNxL ⊢; omega)
  have hOutL20 : (sumBitEnc crtStateEnc nat2Enc
      (if s.1.1.isEmpty = true then .inr s.2
       else if s.1.2.isEmpty = true then .inr s.2
       else .inl ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)))).length ≤
      20 * W + 16 := by
    split_ifs <;> simp only [sumBitEnc_inr_len, sumBitEnc_inl_len] <;>
      (dsimp only [crtStateEnc, nat2Enc] at hNxL ⊢; omega)
  have hL : (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W ^ 3 + 40 ∧
      (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only [nat2Enc] at hRL ⊢; omega,
     by rw [tm2Spec_fst_spaceOf]; dsimp only [nat2Enc] at hRL ⊢; omega⟩
  have hR : (TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W ^ 3 + 40 ∧
      (TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only [nat2Enc] at hRL ⊢; omega,
     by rw [tm2Spec_snd_spaceOf]; dsimp only [nat2Enc] at hRL ⊢; omega⟩
  have hQs := comp_ts_poly _ (TM2Spec.fst natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRs := comp_ts_poly _ (TM2Spec.snd natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hQ0 := comp_ts_poly _ (tmListIsNil natEnc) s hQs
    ⟨le_trans (tmListIsNil_timeOf_le natEnc _) (by change 2 * (natListBitEnc s.1.1).length + 5 ≤ _; omega),
     le_trans (tmListIsNil_spaceOf_le natEnc _) (by change (natListBitEnc s.1.1).length + 2 ≤ _; omega)⟩
    (c₂ := 20) (s₂ := 10) (cT := 1200) (cS := 400)
    (by rw [boolBitEnc_len]; dsimp only [natListBitEnc] at h1W hsL ⊢; omega)
    (by rw [boolBitEnc_len]; dsimp only [natListBitEnc] at h1W hsL ⊢; omega) (by norm_num) (by norm_num)
  have hR0 := comp_ts_poly _ (tmListIsNil natEnc) s hRs
    ⟨le_trans (tmListIsNil_timeOf_le natEnc _) (by change 2 * (natListBitEnc s.1.2).length + 5 ≤ _; omega),
     le_trans (tmListIsNil_spaceOf_le natEnc _) (by change (natListBitEnc s.1.2).length + 2 ≤ _; omega)⟩
    (c₂ := 20) (s₂ := 10) (cT := 1200) (cS := 400)
    (by rw [boolBitEnc_len]; dsimp only [natListBitEnc] at h2W hsL ⊢; omega)
    (by rw [boolBitEnc_len]; dsimp only [natListBitEnc] at h2W hsL ⊢; omega) (by norm_num) (by norm_num)
  have hOut := comp_ts_poly _ (tmInr crtStateEnc nat2Enc) s hR
    ⟨le_trans (tmInr_timeOf_le _ _ _) (by dsimp only [nat2Enc]; omega),
     le_trans (tmInr_spaceOf_le _ _ _) (by dsimp only [nat2Enc]; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 3 * 10 ^ 25) (cS := 8 * 10 ^ 8)
    (by rw [sumBitEnc_inr_len]; dsimp only [nat2Enc] at hsL ⊢; omega)
    (by rw [sumBitEnc_inr_len]; dsimp only [nat2Enc] at hsL ⊢; omega) (by norm_num) (by norm_num)
  have hNx := tmCrtStepNext_cost s
  have hIn := cond_ts_poly _ _ tmCrtStepNext s hR0
    ⟨by split_ifs
        · exact hOut.1
        · exact hNx.1,
     by split_ifs
        · exact hOut.2
        · exact hNx.2⟩
    (c₂ := 3 * 10 ^ 25) (s₂ := 8 * 10 ^ 8) (cT := 7 * 10 ^ 25) (cS := 10 ^ 9)
    (hl_cond_t hW3 hsL15 hInL20) (hl_cond_s hsL15 hInL20) (by norm_num) (by norm_num)
  exact cond_ts_poly _ _ _ s hQ0
    ⟨by split_ifs
        · exact le_trans hOut.1 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
        · exact hIn.1,
     by split_ifs
        · exact le_trans hOut.2 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
        · exact hIn.2⟩
    (c₂ := 7 * 10 ^ 25) (s₂ := 10 ^ 9) (cT := 2 * 10 ^ 26) (cS := 12 * 10 ^ 8)
    (hl_cond_t hW3 hsL15 hOutL20) (hl_cond_s hsL15 hOutL20) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtStep

private def crtMaxW (s0 : (List ℕ × List ℕ) × (ℕ × ℕ)) : ℕ :=
  4 * ((natListBitEnc s0.1.1).length + (natListBitEnc s0.1.2).length +
    (natEnc s0.2.1).length + (natEnc s0.2.2).length + 1)

private noncomputable def tmCrtLoop : TM2Spec crtStateEnc nat2Enc crtFoldFn :=
  tmLoopSimple crtFoldFn tmCrtStep
    (fun s0 s =>
      s.1.1.length ≤ s0.1.1.length ∧
      (natListBitEnc s.1.1).length + (natEnc s.2.1).length ≤
        (natListBitEnc s0.1.1).length + (natEnc s0.2.1).length ∧
      (natListBitEnc s.1.2).length ≤ (natListBitEnc s0.1.2).length ∧
      (natEnc s.2.2).length + s.1.1.length ≤
        max (natEnc s0.2.2).length ((natListBitEnc s0.1.1).length + (natEnc s0.2.1).length) +
          s0.1.1.length ∧
      crtFoldFn s = crtFoldFn s0)
    (fun s => s.1.1.length)
    (fun s0 => (natListBitEnc s0.1.1).length + 1)
    (fun s0 => 6 * 10 ^ 26 * (crtMaxW s0) ^ 3 + 6 * 10 ^ 26)
    (fun s0 => 2 * 10 ^ 9 * crtMaxW s0 + 2 * 10 ^ 9)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl, by omega, rfl⟩)
    (fun s0 s ⟨hlen, hM, hR, hX, hfn⟩ => by
      dsimp only [crtStepFn]
      split_ifs with hq hr
      · rw [← hfn]; unfold crtFoldFn; simp [hq]
      · rw [← hfn]; unfold crtFoldFn; simp [hr]
      · cases hqs : s.1.1 with
        | nil => simp [hqs] at hq
        | cons q qs =>
          have hqL : (natListBitEnc (q :: qs)).length = 2 * (natEnc q).length + 2 + (natListBitEnc qs).length :=
            natListBitEnc_cons_len q qs
          have hM'L : (natEnc (s.2.1 * q)).length ≤ (natEnc s.2.1).length + (natEnc q).length :=
            natEnc_length_mul_le s.2.1 q
          have hkL : (natEnc (crtK s)).length ≤ (natEnc q).length := by
            have := crtK_len_le s; rw [hqs, List.headD_cons] at this; exact this
          have hkmL : (natEnc (crtK s * s.2.1)).length ≤
              (natListBitEnc s0.1.1).length + (natEnc s0.2.1).length := by
            have := natEnc_length_mul_le (crtK s) s.2.1; rw [hqs, hqL] at hM; omega
          have hx'L : (natEnc (s.2.2 + crtK s * s.2.1)).length ≤
              max (natEnc s.2.2).length (natEnc (crtK s * s.2.1)).length + 1 :=
            natEnc_length_add_le s.2.2 (crtK s * s.2.1)
          have hR' : (natListBitEnc s.1.2.tail).length ≤ (natListBitEnc s0.1.2).length :=
            le_trans (natListBitEnc_tail_le s.1.2) hR
          dsimp only
          rw [hqs] at hlen hM hX
          simp only [List.tail_cons, List.headD_cons, List.length_cons] at hlen hX ⊢
          refine ⟨⟨by omega, by omega, hR', by omega, ?_⟩, by omega⟩
          rw [← hfn]; conv_rhs => unfold crtFoldFn
          simp [hqs, hr])
    (fun s0 => by have := natListBitEnc_length_ge_two_mul s0.1.1; omega)
    (fun s0 s ⟨hlen, hM, hR, hX, _⟩ => by
      have hlen0 : s0.1.1.length ≤ (natListBitEnc s0.1.1).length := by
        have := natListBitEnc_length_ge_two_mul s0.1.1; omega
      have hW : (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
          (natEnc s.2.1).length + (natEnc s.2.2).length + 1 ≤ crtMaxW s0 := by
        dsimp only [crtMaxW]; omega
      have hW1 : 1 ≤ crtMaxW s0 := by dsimp only [crtMaxW]; omega
      have hW3 : crtMaxW s0 ≤ (crtMaxW s0) ^ 3 := by
        simpa using Nat.pow_le_pow_right hW1 (by decide : 1 ≤ 3)
      have hC := le_trans (tmCrtStep_cost s).1
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 3)) le_rfl)
      have hL1 : (crtStateEnc s).length ≤ 9 * crtMaxW s0 + 8 := by
        simp only [crtStateEnc, pairBitEnc_length]; omega
      have hL2 : Sum.elim (fun x' => (crtStateEnc x').length) (fun y => (nat2Enc y).length)
          (crtStepFn s) ≤ 14 * crtMaxW s0 + 12 := by
        dsimp only [crtStepFn]; split_ifs
        · simp only [Sum.elim_inr, nat2Enc_len]; omega
        · simp only [Sum.elim_inr, nat2Enc_len]; omega
        · simp only [Sum.elim_inl, crtStateEnc, pairBitEnc_length]
          have := natListBitEnc_tail_le s.1.1; have := natListBitEnc_tail_le s.1.2
          have := natEnc_headD_le_list s.1.1; have := crtK_len_le s
          have := natEnc_length_mul_le s.2.1 (s.1.1.headD 0)
          have := natEnc_length_add_le s.2.2 (crtK s * s.2.1)
          have := natEnc_length_mul_le (crtK s) s.2.1; omega
      have hsmall0 : 4 * (crtStateEnc s).length +
          4 * Sum.elim (fun x' => (crtStateEnc x').length) (fun y => (nat2Enc y).length)
            (crtStepFn s) + 12 ≤ 200 * crtMaxW s0 + 200 := by
        clear hC; omega
      have hsmall : 4 * (crtStateEnc s).length +
          4 * Sum.elim (fun x' => (crtStateEnc x').length) (fun y => (nat2Enc y).length)
            (crtStepFn s) + 12 ≤ 2 * 10 ^ 26 * (crtMaxW s0) ^ 3 + 2 * 10 ^ 26 :=
        le_trans hsmall0 (Nat.add_le_add (Nat.mul_le_mul (by norm_num) hW3) (by norm_num))
      have hComb : 2 * tmCrtStep.timeOf s ≤ 4 * 10 ^ 26 * (crtMaxW s0) ^ 3 + 4 * 10 ^ 26 := by
        have := Nat.mul_le_mul_left 2 hC
        have heq : 2 * (2 * 10 ^ 26 * (crtMaxW s0) ^ 3 + 2 * 10 ^ 26) =
            4 * 10 ^ 26 * (crtMaxW s0) ^ 3 + 4 * 10 ^ 26 := by
          have h : ∀ a Z : ℕ, 2 * (2 * a * Z + 2 * a) = 4 * a * Z + 4 * a := fun _ _ => by ring
          exact h (10 ^ 26) ((crtMaxW s0) ^ 3)
        rwa [heq] at this
      have hRe : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by omega
      rw [hRe]
      refine le_trans (Nat.add_le_add hComb hsmall) ?_
      have heq : ∀ a b Z : ℕ, (4 * a * Z + 4 * b) + (2 * a * Z + 2 * b) = 6 * a * Z + 6 * b := by
        intro a b Z; ring
      exact le_of_eq (heq (10 ^ 26) (10 ^ 26) ((crtMaxW s0) ^ 3)))
    (fun s0 s ⟨hlen, hM, hR, hX, _⟩ => by
      have hlen0 : s0.1.1.length ≤ (natListBitEnc s0.1.1).length := by
        have := natListBitEnc_length_ge_two_mul s0.1.1; omega
      have hW : (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
          (natEnc s.2.1).length + (natEnc s.2.2).length + 1 ≤ crtMaxW s0 := by
        dsimp only [crtMaxW]; omega
      have hC := le_trans (tmCrtStep_cost s).2 (Nat.add_le_add (Nat.mul_le_mul_left _ hW) le_rfl)
      have hL1 : (crtStateEnc s).length ≤ 9 * crtMaxW s0 + 8 := by
        simp only [crtStateEnc, pairBitEnc_length]; omega
      have hL2 : Sum.elim (fun x' => (crtStateEnc x').length) (fun y => (nat2Enc y).length)
          (crtStepFn s) ≤ 14 * crtMaxW s0 + 12 := by
        dsimp only [crtStepFn]; split_ifs
        · simp only [Sum.elim_inr, nat2Enc_len]; omega
        · simp only [Sum.elim_inr, nat2Enc_len]; omega
        · simp only [Sum.elim_inl, crtStateEnc, pairBitEnc_length]
          have := natListBitEnc_tail_le s.1.1; have := natListBitEnc_tail_le s.1.2
          have := natEnc_headD_le_list s.1.1; have := crtK_len_le s
          have := natEnc_length_mul_le s.2.1 (s.1.1.headD 0)
          have := natEnc_length_add_le s.2.2 (crtK s * s.2.1)
          have := natEnc_length_mul_le (crtK s) s.2.1; omega
      exact max_le (le_trans hC (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
        (max_le (le_trans hL1 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))
          (le_trans hL2 (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)))))

private lemma crtFoldFn_out_len (qs rs : List ℕ) (M x : ℕ) :
    (natEnc (crtFoldFn ((qs, rs), (M, x))).1).length ≤ (natListBitEnc qs).length + (natEnc M).length ∧
    (natEnc (crtFoldFn ((qs, rs), (M, x))).2).length ≤
      max (natEnc x).length ((natListBitEnc qs).length + (natEnc M).length) + qs.length := by
  induction qs generalizing rs M x with
  | nil => unfold crtFoldFn; simp
  | cons q qs ih =>
    cases rs with
    | nil => unfold crtFoldFn; simp; omega
    | cons r rs =>
      have hstep : crtFoldFn ((q :: qs, r :: rs), (M, x)) =
          crtFoldFn ((qs, rs), (M * q, x + crtK ((q :: qs, r :: rs), (M, x)) * M)) := by
        conv_lhs => unfold crtFoldFn; simp
      rw [hstep]
      have hrec := ih rs (M * q) (x + crtK ((q :: qs, r :: rs), (M, x)) * M)
      have hqL : (natListBitEnc (q :: qs)).length = 2 * (natEnc q).length + 2 + (natListBitEnc qs).length :=
        natListBitEnc_cons_len q qs
      have hM'L : (natEnc (M * q)).length ≤ (natEnc M).length + (natEnc q).length :=
        natEnc_length_mul_le M q
      have hkL : (natEnc (crtK ((q :: qs, r :: rs), (M, x)))).length ≤ (natEnc q).length := by
        have := crtK_len_le ((q :: qs, r :: rs), (M, x)); simpa using this
      have hkmL : (natEnc (crtK ((q :: qs, r :: rs), (M, x)) * M)).length ≤
          (natListBitEnc (q :: qs)).length + (natEnc M).length := by
        have := natEnc_length_mul_le (crtK ((q :: qs, r :: rs), (M, x))) M; omega
      have hx'L := natEnc_length_add_le x (crtK ((q :: qs, r :: rs), (M, x)) * M)
      simp only [List.length_cons]
      exact ⟨by omega, by omega⟩

private lemma tmCrtLoop_init_cost (qs rs : List ℕ) :
    tmCrtLoop.timeOf ((qs, rs), (1, 0)) ≤
      8 * 10 ^ 29 * ((natListBitEnc qs).length + (natListBitEnc rs).length + 1) ^ 4 + 8 * 10 ^ 29 ∧
    tmCrtLoop.spaceOf ((qs, rs), (1, 0)) ≤
      2 * 10 ^ 10 * ((natListBitEnc qs).length + (natListBitEnc rs).length + 1) + 2 * 10 ^ 10 := by
  set W := (natListBitEnc qs).length + (natListBitEnc rs).length + 1
  have hW1 : 1 ≤ W := by omega
  have hW4 : W ≤ W ^ 4 := by simpa using Nat.pow_le_pow_right hW1 (by decide : 1 ≤ 4)
  have hOut := crtFoldFn_out_len qs rs 1 0
  have hlen0 : qs.length ≤ (natListBitEnc qs).length := by
    have := natListBitEnc_length_ge_two_mul qs; omega
  have hOut1 : (natEnc (crtFoldFn ((qs, rs), (1, 0))).1).length ≤ W := by
    rw [natEnc_length_one] at hOut; omega
  have hOut2 : (natEnc (crtFoldFn ((qs, rs), (1, 0))).2).length ≤ 2 * W := by
    rw [natEnc_length_one, natEnc_length_zero] at hOut; omega
  have hMaxW : crtMaxW ((qs, rs), (1, 0)) ≤ 8 * W := by
    dsimp only [crtMaxW]; rw [natEnc_length_one, natEnc_length_zero]; omega
  dsimp only [tmCrtLoop]
  rw [tmLoopSimple_timeOf, tmLoopSimple_spaceOf]
  simp only [crtStateEnc, pairBitEnc_length, natEnc_length_one, natEnc_length_zero]
  constructor
  · have hcube : (crtMaxW ((qs, rs), (1, 0))) ^ 3 ≤ 512 * W ^ 3 := by
      have h0 := Nat.pow_le_pow_left hMaxW 3; have heq : (8 * W) ^ 3 = 512 * W ^ 3 := by ring
      rwa [heq] at h0
    have hStepT : 6 * 10 ^ 26 * (crtMaxW ((qs, rs), (1, 0))) ^ 3 + 6 * 10 ^ 26 ≤ 4 * 10 ^ 29 * W ^ 3 := by
      have h1 : 6 * 10 ^ 26 * (crtMaxW ((qs, rs), (1, 0))) ^ 3 ≤ (6 * 10 ^ 26 * 512) * W ^ 3 := by
        rw [Nat.mul_assoc (6 * 10 ^ 26)]; exact Nat.mul_le_mul_left _ hcube
      have h2 : 6 * 10 ^ 26 ≤ 6 * 10 ^ 26 * W ^ 3 :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 W hW1)
      refine le_trans (Nat.add_le_add h1 h2) ?_
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (W ^ 3) (by norm_num)
    have hLoopT : ((natListBitEnc qs).length + 1) *
        (6 * 10 ^ 26 * (crtMaxW ((qs, rs), (1, 0))) ^ 3 + 6 * 10 ^ 26) ≤ 4 * 10 ^ 29 * W ^ 4 := by
      have hfuel : (natListBitEnc qs).length + 1 ≤ W := by omega
      calc _ ≤ W * (4 * 10 ^ 29 * W ^ 3) := Nat.mul_le_mul hfuel hStepT
        _ = 4 * 10 ^ 29 * W ^ 4 := by rw [Nat.mul_left_comm, ← pow_succ']
    have hSmall : 4 * (2 * (2 * (natListBitEnc qs).length + 2 + (natListBitEnc rs).length) + 2 + (2 * 1 + 2 + 0)) +
        4 * (2 * (natEnc (crtFoldFn ((qs, rs), (1, 0))).1).length + 2 +
          (natEnc (crtFoldFn ((qs, rs), (1, 0))).2).length) + 14 ≤ 200 * W ^ 4 + 200 := by
      clear hStepT hLoopT; omega
    have hRe : ∀ a b c d : ℕ, a + b + c + d = b + (a + c + d) := fun _ _ _ _ => by omega
    rw [hRe]
    refine le_trans (Nat.add_le_add hLoopT hSmall) ?_
    rw [← Nat.add_assoc, ← Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right (W ^ 4) (by norm_num)) (by norm_num)
  · have hS1 : 2 * 10 ^ 9 * crtMaxW ((qs, rs), (1, 0)) + 2 * 10 ^ 9 ≤ 17 * 10 ^ 9 * W + 2 * 10 ^ 9 := by
      refine Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hMaxW) ?_) _
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
    have hA : 2 * (2 * (natListBitEnc qs).length + 2 + (natListBitEnc rs).length) + 2 + (2 * 1 + 2 + 0) ≤
        6 * W + 10 := by omega
    have hB : 2 * (natEnc (crtFoldFn ((qs, rs), (1, 0))).1).length + 2 +
        (natEnc (crtFoldFn ((qs, rs), (1, 0))).2).length ≤ 4 * W + 2 := by omega
    have hMax : max (2 * 10 ^ 9 * crtMaxW ((qs, rs), (1, 0)) + 2 * 10 ^ 9)
        (max (2 * (2 * (natListBitEnc qs).length + 2 + (natListBitEnc rs).length) + 2 + (2 * 1 + 2 + 0))
          (2 * (natEnc (crtFoldFn ((qs, rs), (1, 0))).1).length + 2 +
            (natEnc (crtFoldFn ((qs, rs), (1, 0))).2).length)) ≤ 17 * 10 ^ 9 * W + 2 * 10 ^ 9 :=
      max_le hS1 (max_le (le_trans hA (Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num)))
        (le_trans hB (Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num))))
    have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hMax 1) hA) hB
    refine le_trans hSum ?_
    have hRe : ∀ a b c d e f : ℕ, (a * W + b) + 1 + (c * W + d) + (e * W + f) =
        (a + c + e) * W + (b + d + f + 1) := by intro a b c d e f; ring
    rw [hRe (17 * 10 ^ 9) (2 * 10 ^ 9) 6 10 4 2]
    exact Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num)

attribute [irreducible] tmCrtLoop

private noncomputable def tmCrtCenterLt : TM2Spec nat2Enc boolBitEnc (fun p : ℕ × ℕ => decide (2 * p.2 < p.1)) :=
  let mM := TM2Spec.fst natEnc natEnc
  let mX := TM2Spec.snd natEnc natEnc
  let m2X := TM2Spec.comp (TM2Spec.pair mX mX) tmNatAdd
  let m := TM2Spec.comp (TM2Spec.pair m2X mM) tmNatLt
  m.weaken (fun p => by simp [two_mul]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCrtCenterLt_cost (p : ℕ × ℕ) :
    tmCrtCenterLt.timeOf p ≤ 6000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 6000 ∧
    tmCrtCenterLt.spaceOf p ≤ 800 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 800 := by
  dsimp only [tmCrtCenterLt, TM2Spec.weaken]
  set W := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2).length ≤ W := by omega
  have hpL : (pairBitEnc natEnc natEnc p).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have h2XL : (natEnc (p.2 + p.2)).length ≤ W + 1 := by have := natEnc_length_add_le p.2 p.2; omega
  have hM : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 15 * W + 15 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hX : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 15 * W + 15 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have h2XP := pair_ts_poly _ _ p hX hX (cT := 300) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have h2X := comp_ts_poly _ tmNatAdd p h2XP
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 1000) (cS := 400)
    (by simp only [pairBitEnc_length]; omega) (by simp only [pairBitEnc_length]; omega)
    (by norm_num) (by norm_num)
  have hLtP := pair_ts_poly _ _ p h2X hM (cT := 2500) (cS := 600)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmNatLt p hLtP
    ⟨le_trans (tmNatLt_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatLt_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 6000) (cS := 800)
    (by simp only [pairBitEnc_length, boolBitEnc_len]; omega)
    (by simp only [pairBitEnc_length, boolBitEnc_len]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtCenterLt

private noncomputable def tmCrtCenterSub : TM2Spec nat2Enc intBitEnc (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) :=
  let mXZ := TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatToInt
  let mMZ := TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatToInt
  TM2Spec.comp (TM2Spec.pair mXZ mMZ) tmIntSub

private lemma tmCrtCenterSub_cost (p : ℕ × ℕ) :
    tmCrtCenterSub.timeOf p ≤ 9 * 10 ^ 5 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 9 * 10 ^ 5 ∧
    tmCrtCenterSub.spaceOf p ≤ 7000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 7000 := by
  dsimp only [tmCrtCenterSub]
  set W := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2).length ≤ W := by omega
  have hpL : (pairBitEnc natEnc natEnc p).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hM : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 15 * W + 15 :=
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
  have hX : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 15 * W + 15 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hXZ := comp_ts_poly _ tmNatToInt p hX
    ⟨le_trans (tmNatToInt_timeOf_le _) (by omega), le_trans (tmNatToInt_spaceOf_le _) (by omega)⟩
    (c₂ := 20) (s₂ := 20) (cT := 300) (cS := 200)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hMZ := comp_ts_poly _ tmNatToInt p hM
    ⟨le_trans (tmNatToInt_timeOf_le _) (by omega), le_trans (tmNatToInt_spaceOf_le _) (by omega)⟩
    (c₂ := 20) (s₂ := 20) (cT := 300) (cS := 200)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hSubP := pair_ts_poly _ _ p hXZ hMZ (cT := 1500) (cS := 600)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hSubL : (natEnc ((p.2 : ℤ) - (p.1 : ℤ)).natAbs).length ≤ W := by
    have hle : ((p.2 : ℤ) - (p.1 : ℤ)).natAbs ≤ max p.1 p.2 := by omega
    rcases le_max_iff.mp hle with h | h
    · exact le_trans (natEnc_length_mono h) h1W
    · exact le_trans (natEnc_length_mono h) h2W
  have hSubT : tmIntSub.timeOf ((p.2 : ℤ), (p.1 : ℤ)) ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 := by
    have h := tmIntSub_timeOf_le ((p.2 : ℤ), (p.1 : ℤ))
    dsimp only at h; rw [Int.natAbs_natCast, Int.natAbs_natCast] at h; omega
  have hSubS : tmIntSub.spaceOf ((p.2 : ℤ), (p.1 : ℤ)) ≤ 5000 * W + 5000 := by
    have h := tmIntSub_spaceOf_le ((p.2 : ℤ), (p.1 : ℤ))
    dsimp only at h; rw [Int.natAbs_natCast, Int.natAbs_natCast] at h; omega
  exact comp_ts_poly _ tmIntSub p hSubP ⟨hSubT, hSubS⟩
    (c₂ := 4 * 10 ^ 5) (s₂ := 5000) (cT := 9 * 10 ^ 5) (cS := 7000)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmCrtCenterSub

private noncomputable def tmCrtCenterLift : TM2Spec nat2Enc intBitEnc crtCenterLift :=
  let mXZ := TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatToInt
  let m := TM2Spec.cond tmCrtCenterLt mXZ tmCrtCenterSub
  m.weaken (fun p => by simp [crtCenterLift]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCrtCenterLift_cost (p : ℕ × ℕ) :
    tmCrtCenterLift.timeOf p ≤ 2 * 10 ^ 6 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 2 * 10 ^ 6 ∧
    tmCrtCenterLift.spaceOf p ≤ 10 ^ 4 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 10 ^ 4 := by
  dsimp only [tmCrtCenterLift, TM2Spec.weaken]
  set W := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2).length ≤ W := by omega
  have hpL : (pairBitEnc natEnc natEnc p).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hX : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 20 * W + 20 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 15 * W + 15 :=
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
  have hXZ := comp_ts_poly _ tmNatToInt p hX
    ⟨le_trans (tmNatToInt_timeOf_le _) (by omega), le_trans (tmNatToInt_spaceOf_le _) (by omega)⟩
    (c₂ := 20) (s₂ := 20) (cT := 300) (cS := 200)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hSubL : (natEnc ((p.2 : ℤ) - (p.1 : ℤ)).natAbs).length ≤ W := by
    have hle : ((p.2 : ℤ) - (p.1 : ℤ)).natAbs ≤ max p.1 p.2 := by omega
    rcases le_max_iff.mp hle with h | h
    · exact le_trans (natEnc_length_mono h) h1W
    · exact le_trans (natEnc_length_mono h) h2W
  have hSub := tmCrtCenterSub_cost p
  exact cond_ts_poly tmCrtCenterLt _ tmCrtCenterSub p (tmCrtCenterLt_cost p)
    ⟨by split_ifs
        · exact le_trans hXZ.1 (by omega)
        · exact hSub.1,
     by split_ifs
        · exact le_trans hXZ.2 (by omega)
        · exact hSub.2⟩
    (c₂ := 9 * 10 ^ 5) (s₂ := 7000) (cT := 2 * 10 ^ 6) (cS := 10 ^ 4)
    (by split_ifs <;> (simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega))
    (by split_ifs <;> (simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega))
    (by norm_num) (by norm_num)

attribute [irreducible] tmCrtCenterLift

/-- `FinTM2` realization of `signedCRTRecon` in `O((|qs| + |rs| + |P| + 1)^4)` time and
`O(|qs| + |rs| + |P| + 1)` space (hence `poly(L + P)` when `qs = firstKPrimes L`). -/
noncomputable def tmSignedCRTRecon : TM2Spec crtInEnc intBitEnc signedCRTRecon :=
  let mInit := TM2Spec.pair (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) natEnc)
    (TM2Spec.const crtInEnc nat2Enc (1, 0))
  let m := TM2Spec.comp (TM2Spec.comp mInit tmCrtLoop) tmCrtCenterLift
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmSignedCRTRecon_cost (p : (List ℕ × List ℕ) × ℕ) :
    tmSignedCRTRecon.timeOf p ≤
      4 * 10 ^ 30 * ((natListBitEnc p.1.1).length + (natListBitEnc p.1.2).length +
        (natEnc p.2).length + 1) ^ 4 + 4 * 10 ^ 30 ∧
    tmSignedCRTRecon.spaceOf p ≤
      5 * 10 ^ 10 * ((natListBitEnc p.1.1).length + (natListBitEnc p.1.2).length +
        (natEnc p.2).length + 1) + 5 * 10 ^ 10 := by
  rcases p with ⟨⟨qs, rs⟩, P⟩
  dsimp only [tmSignedCRTRecon, TM2Spec.weaken]
  set W := (natListBitEnc qs).length + (natListBitEnc rs).length + (natEnc P).length + 1
  have hW1 : 1 ≤ W := by omega
  have hW4 : W ≤ W ^ 4 := by simpa using Nat.pow_le_pow_right hW1 (by decide : 1 ≤ 4)
  have h1W : (natListBitEnc qs).length ≤ W := by omega
  have h2W : (natListBitEnc rs).length ≤ W := by omega
  have hPW : (natEnc P).length ≤ W := by omega
  have h12L : (pairBitEnc natListBitEnc natListBitEnc (qs, rs)).length ≤ 3 * W + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hpL : (crtInEnc ((qs, rs), P)).length ≤ 7 * W + 6 := by simp only [crtInEnc, pairBitEnc_length]; omega
  have h10L : (nat2Enc (1, 0)).length = 4 := by
    rw [nat2Enc_len, natEnc_length_one, natEnc_length_zero]
  have hOut := crtFoldFn_out_len qs rs 1 0
  have hlen0 : qs.length ≤ (natListBitEnc qs).length := by
    have := natListBitEnc_length_ge_two_mul qs; omega
  have hOut1 : (natEnc (crtFoldFn ((qs, rs), (1, 0))).1).length ≤ W := by
    rw [natEnc_length_one] at hOut; omega
  have hOut2 : (natEnc (crtFoldFn ((qs, rs), (1, 0))).2).length ≤ 2 * W := by
    rw [natEnc_length_one, natEnc_length_zero] at hOut; omega
  have hOutZ : (natEnc (crtCenterLift (crtFoldFn ((qs, rs), (1, 0)))).natAbs).length ≤ 2 * W := by
    unfold crtCenterLift; split_ifs
    · simpa using hOut2
    · have hle : ((crtFoldFn ((qs, rs), (1, 0))).2 - ((crtFoldFn ((qs, rs), (1, 0))).1 : ℤ)).natAbs ≤
          max (crtFoldFn ((qs, rs), (1, 0))).1 (crtFoldFn ((qs, rs), (1, 0))).2 := by omega
      rcases le_max_iff.mp hle with h | h
      · exact le_trans (natEnc_length_mono h) (by omega)
      · exact le_trans (natEnc_length_mono h) hOut2
  have hpL15 : (crtInEnc ((qs, rs), P)).length ≤ 15 * W + 12 := by omega
  have hSt0L15 : (crtStateEnc ((qs, rs), (1, 0))).length ≤ 15 * W + 12 := by
    dsimp only [crtStateEnc]; rw [pairBitEnc_length, h10L]; dsimp only; omega
  have hFoldL15 : (nat2Enc (crtFoldFn ((qs, rs), (1, 0)))).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; omega
  have hOutZL15 : (intBitEnc (crtCenterLift (crtFoldFn ((qs, rs), (1, 0))))).length ≤ 15 * W + 12 := by
    rw [intBitEnc_length]; omega
  have hInit := pair_ts_poly (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) natEnc)
    (TM2Spec.const crtInEnc nat2Enc (1, 0)) ((qs, rs), P) (X := W ^ 4) (Y := W)
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only [crtInEnc] at hpL ⊢; omega,
     by rw [tm2Spec_fst_spaceOf]; dsimp only [crtInEnc] at hpL ⊢; omega⟩
    ⟨by rw [tm2Spec_const_timeOf]; dsimp only [crtInEnc] at hpL ⊢; omega,
     by rw [tm2Spec_const_spaceOf, h10L]; dsimp only [crtInEnc] at hpL ⊢; omega⟩
    (c₁ := 40) (s₁ := 30) (c₂ := 40) (s₂ := 30) (cT := 500) (cS := 300)
    (by rw [h10L]; dsimp only [crtInEnc] at hpL ⊢; omega)
    (by rw [h10L]; dsimp only [crtInEnc] at hpL ⊢; omega) (by norm_num) (by norm_num)
  have hLiftRaw := tmCrtCenterLift_cost (crtFoldFn ((qs, rs), (1, 0)))
  have hLift : tmCrtCenterLift.timeOf (crtFoldFn ((qs, rs), (1, 0))) ≤ 10 ^ 7 * W ^ 4 + 10 ^ 7 ∧
      tmCrtCenterLift.spaceOf (crtFoldFn ((qs, rs), (1, 0))) ≤ 5 * 10 ^ 4 * W + 5 * 10 ^ 4 :=
    ⟨le_trans hLiftRaw.1 (by omega), le_trans hLiftRaw.2 (by omega)⟩
  have hWle : (natListBitEnc qs).length + (natListBitEnc rs).length + 1 ≤ W := by omega
  have hLoopRaw := tmCrtLoop_init_cost qs rs
  have hLoop : tmCrtLoop.timeOf ((qs, rs), (1, 0)) ≤ 8 * 10 ^ 29 * W ^ 4 + 8 * 10 ^ 29 ∧
      tmCrtLoop.spaceOf ((qs, rs), (1, 0)) ≤ 2 * 10 ^ 10 * W + 2 * 10 ^ 10 :=
    ⟨le_trans hLoopRaw.1 (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWle 4)) le_rfl),
     le_trans hLoopRaw.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hWle) le_rfl)⟩
  have hFold := comp_ts_poly _ tmCrtLoop ((qs, rs), P) hInit hLoop (cT := 17 * 10 ^ 29) (cS := 25 * 10 ^ 9)
    (hl_comp_t hW4 hpL15 hSt0L15 hFoldL15) (hl_comp_s hpL15 hSt0L15 hFoldL15) (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmCrtCenterLift ((qs, rs), P) hFold hLift (cT := 4 * 10 ^ 30) (cS := 5 * 10 ^ 10)
    (hl_comp_t hW4 hpL15 hFoldL15 hOutZL15) (hl_comp_s hpL15 hFoldL15 hOutZL15) (by norm_num) (by norm_num)

attribute [irreducible] tmSignedCRTRecon

end PrimeDirichletTM2.TM2.ArithSubroutines
