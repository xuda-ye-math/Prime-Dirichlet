import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts

/-!
# Euclidean GCD and General Coprime Modular Inverse (`GcdAndModInv`)

Irreducible `Turing.FinTM2` (`TM2Spec`) subroutines over `PrimeDirichletTM2.TM2.ArithSubroutines`:

1. `tmEuclidGcd : TM2Spec nat2Enc natEnc (fun p => Nat.gcd p.1 p.2)` in `O((|a|+|b|+1)^3)` time
   and `O(|a|+|b|+1)` space (irreducible wrapper around `TapeSubroutines.tmNatGcd`).
2. `modInv (a m : ℕ) : ℕ` and `tmModInv : TM2Spec nat2Enc natEnc (fun p => modInv p.1 p.2)` via
   the unsigned modulo-`m` extended Euclidean algorithm, working for **all** coprime `(a, m)` with
   `m ≥ 2` (prime or composite) in `O((|a|+|m|+1)^3)` time and `O(|a|+|m|+1)` space:
   - `modInv_lt {a m} (hm : 2 ≤ m) : modInv a m < m`
   - `mul_modInv_mod {a m} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) : (a * modInv a m) % m = 1`
   - `modInv_mul_mod {a m} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) : (modInv a m * a) % m = 1`
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

/-! ## Section 1: Irreducible Euclidean GCD (`tmEuclidGcd`) -/

/-- Irreducible Euclidean GCD `(a, b) ↦ Nat.gcd a b` in `O((|a|+|b|+1)^3)` time
and `O(|a|+|b|+1)` space. -/
noncomputable def tmEuclidGcd : TM2Spec nat2Enc natEnc (fun p => Nat.gcd p.1 p.2) :=
  TapeSubroutines.tmNatGcd
lemma tmEuclidGcd_timeOf_le (p : ℕ × ℕ) :
    tmEuclidGcd.timeOf p ≤
      100000000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 + 100000000000 :=
  TapeSubroutines.tmNatGcd_timeOf_le p
lemma tmEuclidGcd_spaceOf_le (p : ℕ × ℕ) :
    tmEuclidGcd.spaceOf p ≤
      60000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60000 :=
  TapeSubroutines.tmNatGcd_spaceOf_le p
attribute [irreducible] tmEuclidGcd

/-! ## Section 2: Mathematical Definition & Correctness of `modInv` -/

/-- Unsigned modulo-`m` extended Euclidean loop on `(r0, r1, t0, t1, m)`. -/
def extGcdLoop (r0 r1 t0 t1 m : ℕ) : ℕ :=
  if _h : r1 = 0 then t0
  else
    let q := r0 / r1
    let r2 := r0 % r1
    let qt1 := (q * t1) % m
    let t2 := (t0 + (m - qt1)) % m
    extGcdLoop r1 r2 t1 t2 m
termination_by r1
decreasing_by exact Nat.mod_lt r0 (Nat.pos_of_ne_zero _h)

/-- General modular inverse `a⁻¹ mod m` for `m ≥ 2` (returns `0` when `m ≤ 1`). -/
def modInv (a m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else extGcdLoop m (a % m) 0 1 m

private lemma extGcdLoop_spec (a m : ℕ) (hm : 2 ≤ m) :
    ∀ r1 r0 t0 t1, t0 < m → t1 < m →
      (a * t0) % m = r0 % m → (a * t1) % m = r1 % m →
      extGcdLoop r0 r1 t0 t1 m < m ∧
      (a * extGcdLoop r0 r1 t0 t1 m) % m = (Nat.gcd r0 r1) % m := by
  intro r1
  induction r1 using Nat.strong_induction_on with
  | h r1 ih =>
    intro r0 t0 t1 ht0 ht1 hc0 hc1
    rw [extGcdLoop]
    by_cases hr1 : r1 = 0
    · simp only [hr1, ↓reduceDIte, Nat.gcd_zero_right]
      exact ⟨ht0, hc0⟩
    · simp only [hr1, ↓reduceDIte]
      have hmpos : 0 < m := by omega
      have hr2_lt : r0 % r1 < r1 := Nat.mod_lt r0 (Nat.pos_of_ne_zero hr1)
      set q := r0 / r1
      set r2 := r0 % r1
      set qt1 := (q * t1) % m
      set t2 := (t0 + (m - qt1)) % m
      have ht2_lt : t2 < m := Nat.mod_lt _ hmpos
      have hqt1_lt : qt1 < m := Nat.mod_lt _ hmpos
      have hgcd : Nat.gcd r1 r2 = Nat.gcd r0 r1 := by
        rw [Nat.gcd_comm r0 r1, Nat.gcd_rec r1 r0, Nat.gcd_comm]
      have hc2 : (a * t2) % m = r2 % m := by
        have hdiv : q * r1 + r2 = r0 := by
          rw [mul_comm]; exact Nat.div_add_mod r0 r1
        have hcong : ((a * t2 : ℕ) : ℤ) % (m : ℤ) = ((r2 : ℕ) : ℤ) % (m : ℤ) := by
          have h1 : ((t2 : ℕ) : ℤ) % (m : ℤ) = ((t0 : ℤ) - (q : ℤ) * (t1 : ℤ)) % (m : ℤ) := by
            have hle : qt1 ≤ m := le_of_lt hqt1_lt
            have hqt1_z : ((qt1 : ℕ) : ℤ) % (m : ℤ) = ((q : ℤ) * (t1 : ℤ)) % (m : ℤ) := by
              change (((q * t1) % m : ℕ) : ℤ) % (m : ℤ) = _
              push_cast; exact Int.emod_emod _ _
            have hsub : ((t0 + (m - qt1) : ℕ) : ℤ) = (t0 : ℤ) + (m : ℤ) - (qt1 : ℤ) := by omega
            calc ((t2 : ℕ) : ℤ) % (m : ℤ)
                = ((t0 + (m - qt1) : ℕ) : ℤ) % (m : ℤ) := by
                  change (((t0 + (m - qt1)) % m : ℕ) : ℤ) % (m : ℤ) = _
                  push_cast; exact Int.emod_emod _ _
              _ = ((t0 : ℤ) + (m : ℤ) - (qt1 : ℤ)) % (m : ℤ) := by rw [hsub]
              _ = ((t0 : ℤ) - (qt1 : ℤ)) % (m : ℤ) := by
                  rw [show (t0 : ℤ) + (m : ℤ) - (qt1 : ℤ) = ((t0 : ℤ) - (qt1 : ℤ)) + (m : ℤ) by ring,
                      Int.add_emod_right]
              _ = ((t0 : ℤ) % (m : ℤ) - ((qt1 : ℕ) : ℤ) % (m : ℤ)) % (m : ℤ) := by
                  rw [Int.sub_emod]
              _ = ((t0 : ℤ) % (m : ℤ) - ((q : ℤ) * (t1 : ℤ)) % (m : ℤ)) % (m : ℤ) := by
                  rw [hqt1_z]
              _ = ((t0 : ℤ) - (q : ℤ) * (t1 : ℤ)) % (m : ℤ) := by rw [← Int.sub_emod]
          have hc0z : ((a : ℤ) * (t0 : ℤ)) % (m : ℤ) = (r0 : ℤ) % (m : ℤ) := by
            exact_mod_cast hc0
          have hc1z : ((a : ℤ) * (t1 : ℤ)) % (m : ℤ) = (r1 : ℤ) % (m : ℤ) := by
            exact_mod_cast hc1
          have hr2z : (r2 : ℤ) = (r0 : ℤ) - (q : ℤ) * (r1 : ℤ) := by omega
          calc ((a * t2 : ℕ) : ℤ) % (m : ℤ)
              = ((a : ℤ) % (m : ℤ) * (((t2 : ℕ) : ℤ) % (m : ℤ))) % (m : ℤ) := by
                push_cast; rw [Int.mul_emod]
            _ = ((a : ℤ) % (m : ℤ) * (((t0 : ℤ) - (q : ℤ) * (t1 : ℤ)) % (m : ℤ))) % (m : ℤ) := by
                rw [h1]
            _ = ((a : ℤ) * ((t0 : ℤ) - (q : ℤ) * (t1 : ℤ))) % (m : ℤ) := by rw [← Int.mul_emod]
            _ = ((a : ℤ) * (t0 : ℤ) - (q : ℤ) * ((a : ℤ) * (t1 : ℤ))) % (m : ℤ) := by ring_nf
            _ = (((a : ℤ) * (t0 : ℤ)) % (m : ℤ) -
                  ((q : ℤ) % (m : ℤ) * (((a : ℤ) * (t1 : ℤ)) % (m : ℤ))) % (m : ℤ)) % (m : ℤ) := by
                rw [Int.sub_emod, Int.mul_emod (q : ℤ)]
            _ = ((r0 : ℤ) % (m : ℤ) -
                  ((q : ℤ) % (m : ℤ) * ((r1 : ℤ) % (m : ℤ))) % (m : ℤ)) % (m : ℤ) := by
                rw [hc0z, hc1z]
            _ = ((r0 : ℤ) - (q : ℤ) * (r1 : ℤ)) % (m : ℤ) := by
                rw [← Int.mul_emod, ← Int.sub_emod]
            _ = ((r2 : ℕ) : ℤ) % (m : ℤ) := by rw [hr2z]
        exact_mod_cast hcong
      have hrec := ih r2 hr2_lt r1 t1 t2 ht1 ht2_lt hc1 hc2
      rw [hgcd] at hrec
      exact hrec

theorem modInv_lt {a m : ℕ} (hm : 2 ≤ m) : modInv a m < m := by
  unfold modInv
  have h1 : ¬ m ≤ 1 := by omega
  simp only [h1, ↓reduceIte]
  exact (extGcdLoop_spec a m hm (a % m) m 0 1 (by omega) (by omega) (by simp) (by simp)).1
theorem mul_modInv_mod {a m : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) :
    (a * modInv a m) % m = 1 := by
  unfold modInv
  have h1 : ¬ m ≤ 1 := by omega
  simp only [h1, ↓reduceIte]
  have hspec := (extGcdLoop_spec a m hm (a % m) m 0 1 (by omega) (by omega) (by simp) (by simp)).2
  have hgcd : Nat.gcd m (a % m) = 1 := by
    rw [Nat.gcd_comm m (a % m), ← Nat.gcd_rec m a, Nat.gcd_comm]; exact hcop
  rw [hgcd, Nat.mod_eq_of_lt (by omega : 1 < m)] at hspec
  exact hspec
theorem modInv_mul_mod {a m : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) :
    (modInv a m * a) % m = 1 := by
  rw [mul_comm]; exact mul_modInv_mod hm hcop

/-! ## Section 3: `FinTM2` Machine for Extended Euclidean Modular Inverse (`tmModInv`) -/

private abbrev extState := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))
private abbrev extStateEnc : extState → List Bool := pairBitEnc nat2Enc nat3Enc

private lemma extStateEnc_len (s : extState) :
    (extStateEnc s).length =
      4 * (natEnc s.1.1).length + 2 * (natEnc s.1.2).length +
      2 * (natEnc s.2.1).length + 2 * (natEnc s.2.2.1).length +
      (natEnc s.2.2.2).length + 10 := by
  rw [pairBitEnc_length, nat2Enc_len, nat3Enc_len]; omega

private noncomputable def tmExtR0 : TM2Spec extStateEnc natEnc (fun s => s.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmExtR1 : TM2Spec extStateEnc natEnc (fun s => s.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def tmExtT0 : TM2Spec extStateEnc natEnc (fun s => s.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat3Enc) tmP3_1
private noncomputable def tmExtT1 : TM2Spec extStateEnc natEnc (fun s => s.2.2.1) :=
  TM2Spec.comp (g := fun p : ℕ × (ℕ × ℕ) => p.2.1) (TM2Spec.snd nat2Enc nat3Enc) tmP3_2
private noncomputable def tmExtM : TM2Spec extStateEnc natEnc (fun s => s.2.2.2) :=
  TM2Spec.comp (g := fun p : ℕ × (ℕ × ℕ) => p.2.2) (TM2Spec.snd nat2Enc nat3Enc) tmP3_3

private lemma tmExtProj_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    (tmExtR0.timeOf s ≤ 90 * L + 160 ∧ tmExtR0.spaceOf s ≤ 40 * L + 60) ∧
    (tmExtR1.timeOf s ≤ 90 * L + 160 ∧ tmExtR1.spaceOf s ≤ 40 * L + 60) ∧
    (tmExtT0.timeOf s ≤ 100 * L + 180 ∧ tmExtT0.spaceOf s ≤ 45 * L + 70) ∧
    (tmExtT1.timeOf s ≤ 200 * L + 320 ∧ tmExtT1.spaceOf s ≤ 75 * L + 100) ∧
    (tmExtM.timeOf s ≤ 200 * L + 320 ∧ tmExtM.spaceOf s ≤ 75 * L + 100) := by
  intro L
  have hp3 := tmP3_cost s.2
  have h1 := comp_ts (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.fst natEnc natEnc) s ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h2 := comp_ts (TM2Spec.fst nat2Enc nat3Enc) (TM2Spec.snd natEnc natEnc) s ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h3 := comp_ts (TM2Spec.snd nat2Enc nat3Enc) tmP3_1 s ⟨le_rfl, le_rfl⟩ hp3.1
  have h4 := comp_ts (TM2Spec.snd nat2Enc nat3Enc) tmP3_2 s ⟨le_rfl, le_rfl⟩ hp3.2.1
  have h5 := comp_ts (TM2Spec.snd nat2Enc nat3Enc) tmP3_3 s ⟨le_rfl, le_rfl⟩ hp3.2.2
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    extStateEnc_len, nat2Enc_len, nat3Enc_len] at h1 h2 h3 h4 h5
  exact ⟨⟨by dsimp only [tmExtR0, L] at h1 ⊢; omega, by dsimp only [tmExtR0, L] at h1 ⊢; omega⟩,
         ⟨by dsimp only [tmExtR1, L] at h2 ⊢; omega, by dsimp only [tmExtR1, L] at h2 ⊢; omega⟩,
         ⟨by dsimp only [tmExtT0, L] at h3 ⊢; omega, by dsimp only [tmExtT0, L] at h3 ⊢; omega⟩,
         ⟨by dsimp only [tmExtT1, L] at h4 ⊢; omega, by dsimp only [tmExtT1, L] at h4 ⊢; omega⟩,
         ⟨by dsimp only [tmExtM, L] at h5 ⊢; omega, by dsimp only [tmExtM, L] at h5 ⊢; omega⟩⟩

attribute [irreducible] tmExtR0 tmExtR1 tmExtT0 tmExtT1 tmExtM

private noncomputable def tmExtQ : TM2Spec extStateEnc natEnc (fun s => s.1.1 / s.1.2) :=
  TM2Spec.comp (TM2Spec.pair tmExtR0 tmExtR1) tmNatDiv

private lemma tmExtQ_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtQ.timeOf s ≤ 10 ^ 9 * L ^ 2 + 10 ^ 9 ∧ tmExtQ.spaceOf s ≤ 30000 * L + 30000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hqL : (natEnc (s.1.1 / s.1.2)).length ≤ L :=
    le_trans (natEnc_length_div_le s.1.1 s.1.2) (by dsimp only [L]; omega)
  have hP := pair_ts tmExtR0 tmExtR1 s hp.1 hp.2.1
  have hC := comp_ts _ tmNatDiv s hP ⟨tmNatDiv_timeOf_le (s.1.1, s.1.2), tmNatDiv_spaceOf_le (s.1.1, s.1.2)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hC
  have hsq : ((natEnc s.1.1).length + (natEnc s.1.2).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
  dsimp only [tmExtQ]
  exact ⟨by dsimp only [L] at hqL hLsq hsq hC ⊢; omega,
         by dsimp only [L] at hqL hC ⊢; omega⟩

attribute [irreducible] tmExtQ

private noncomputable def tmExtQT1 :
    TM2Spec extStateEnc natEnc (fun s => (s.1.1 / s.1.2) * s.2.2.1) :=
  TM2Spec.comp (TM2Spec.pair tmExtQ tmExtT1) tmSchoolMul

private lemma tmExtQT1_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtQT1.timeOf s ≤ 5 * 10 ^ 9 * L ^ 2 + 5 * 10 ^ 9 ∧
    tmExtQT1.spaceOf s ≤ 70000 * L + 70000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hQ := tmExtQ_cost s
  have hqL : (natEnc (s.1.1 / s.1.2)).length ≤ L :=
    le_trans (natEnc_length_div_le s.1.1 s.1.2) (by dsimp only [L]; omega)
  have hmL : (natEnc ((s.1.1 / s.1.2) * s.2.2.1)).length ≤ 2 * L := by
    have := natEnc_length_mul_le (s.1.1 / s.1.2) s.2.2.1; dsimp only [L] at hqL ⊢; omega
  have hP := pair_ts tmExtQ tmExtT1 s hQ hp.2.2.2.1
  have hC := comp_ts _ tmSchoolMul s hP
    ⟨tmSchoolMul_timeOf_le (s.1.1 / s.1.2, s.2.2.1), tmSchoolMul_spaceOf_le (s.1.1 / s.1.2, s.2.2.1)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hC
  have hsq : ((natEnc (s.1.1 / s.1.2)).length + (natEnc s.2.2.1).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
    have h1 := Nat.pow_le_pow_left (show (natEnc (s.1.1 / s.1.2)).length + (natEnc s.2.2.1).length + 1 ≤ 2 * L by
      dsimp only [L] at hqL ⊢; omega) 2
    have h2 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    omega
  dsimp only [tmExtQT1]
  exact ⟨by dsimp only [L] at hqL hmL hLsq hsq hC ⊢; omega,
         by dsimp only [L] at hqL hmL hC ⊢; omega⟩

attribute [irreducible] tmExtQT1

private noncomputable def tmExtQT1Mod :
    TM2Spec extStateEnc natEnc (fun s => ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2) :=
  TM2Spec.comp (TM2Spec.pair tmExtQT1 tmExtM) tmNatMod

private lemma tmExtQT1Mod_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtQT1Mod.timeOf s ≤ 3 * 10 ^ 10 * L ^ 2 + 3 * 10 ^ 10 ∧
    tmExtQT1Mod.spaceOf s ≤ 160000 * L + 160000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hM := tmExtQT1_cost s
  have hmL : (natEnc ((s.1.1 / s.1.2) * s.2.2.1)).length ≤ 2 * L := by
    have h1 := natEnc_length_div_le s.1.1 s.1.2
    have h2 := natEnc_length_mul_le (s.1.1 / s.1.2) s.2.2.1
    dsimp only [L]; omega
  have hmodL : (natEnc (((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)).length ≤ 2 * L :=
    le_trans (natEnc_length_mod_le _ s.2.2.2) hmL
  have hP := pair_ts tmExtQT1 tmExtM s hM hp.2.2.2.2
  have hC := comp_ts _ tmNatMod s hP
    ⟨tmNatMod_timeOf_le ((s.1.1 / s.1.2) * s.2.2.1, s.2.2.2),
     tmNatMod_spaceOf_le ((s.1.1 / s.1.2) * s.2.2.1, s.2.2.2)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hC
  have hsq : ((natEnc ((s.1.1 / s.1.2) * s.2.2.1)).length + (natEnc s.2.2.2).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
    have h1 := Nat.pow_le_pow_left (show (natEnc ((s.1.1 / s.1.2) * s.2.2.1)).length + (natEnc s.2.2.2).length + 1 ≤ 3 * L by
      dsimp only [L] at hmL ⊢; omega) 2
    have h2 : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
    omega
  dsimp only [tmExtQT1Mod]
  exact ⟨by dsimp only [L] at hmL hmodL hLsq hsq hC ⊢; omega,
         by dsimp only [L] at hmL hmodL hC ⊢; omega⟩

attribute [irreducible] tmExtQT1Mod

private noncomputable def tmExtSub :
    TM2Spec extStateEnc natEnc
      (fun s => s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2) :=
  TM2Spec.comp (TM2Spec.pair tmExtM tmExtQT1Mod) tmNatSub

private lemma tmExtSub_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtSub.timeOf s ≤ 13 * 10 ^ 10 * L ^ 2 + 13 * 10 ^ 10 ∧
    tmExtSub.spaceOf s ≤ 190000 * L + 190000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hMod := tmExtQT1Mod_cost s
  have hqt1L : (natEnc (((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)).length ≤ 2 * L := by
    have h1 := natEnc_length_div_le s.1.1 s.1.2
    have h2 := natEnc_length_mul_le (s.1.1 / s.1.2) s.2.2.1
    have h3 := natEnc_length_mod_le ((s.1.1 / s.1.2) * s.2.2.1) s.2.2.2
    dsimp only [L]; omega
  have hdiffL : (natEnc (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)).length ≤ L :=
    le_trans (natEnc_length_sub_le s.2.2.2 _) (by dsimp only [L]; omega)
  have hPS := pair_ts tmExtM tmExtQT1Mod s hp.2.2.2.2 hMod
  have hSub := comp_ts _ tmNatSub s hPS
    ⟨tmNatSub_timeOf_le (s.2.2.2, ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2),
     tmNatSub_spaceOf_le (s.2.2.2, ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hSub
  dsimp only [tmExtSub]
  exact ⟨by dsimp only [L] at hqt1L hdiffL hLsq hSub ⊢; omega,
         by dsimp only [L] at hqt1L hdiffL hSub ⊢; omega⟩

attribute [irreducible] tmExtSub

private noncomputable def tmExtSum :
    TM2Spec extStateEnc natEnc
      (fun s => s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) :=
  TM2Spec.comp (TM2Spec.pair tmExtT0 tmExtSub) tmNatAdd

private lemma tmExtSum_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtSum.timeOf s ≤ 6 * 10 ^ 11 * L ^ 2 + 6 * 10 ^ 11 ∧
    tmExtSum.spaceOf s ≤ 220000 * L + 220000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hSub := tmExtSub_cost s
  have hdiffL : (natEnc (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)).length ≤ L :=
    le_trans (natEnc_length_sub_le s.2.2.2 _) (by dsimp only [L]; omega)
  have htotL : (natEnc (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2))).length ≤ 2 * L := by
    have := natEnc_length_add_le s.2.1 (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    dsimp only [L] at hdiffL ⊢; omega
  have hPA := pair_ts tmExtT0 tmExtSub s hp.2.2.1 hSub
  have hAdd := comp_ts _ tmNatAdd s hPA
    ⟨tmNatAdd_timeOf_le (s.2.1, s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2),
     tmNatAdd_spaceOf_le (s.2.1, s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hAdd
  dsimp only [tmExtSum]
  exact ⟨by dsimp only [L] at hdiffL htotL hLsq hAdd ⊢; omega,
         by dsimp only [L] at hdiffL htotL hAdd ⊢; omega⟩

attribute [irreducible] tmExtSum

private noncomputable def tmExtT2 :
    TM2Spec extStateEnc natEnc
      (fun s => (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2) :=
  TM2Spec.comp (TM2Spec.pair tmExtSum tmExtM) tmNatMod

private lemma tmExtT2_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtT2.timeOf s ≤ 3 * 10 ^ 12 * L ^ 2 + 3 * 10 ^ 12 ∧
    tmExtT2.spaceOf s ≤ 350000 * L + 350000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hSum := tmExtSum_cost s
  have htotL : (natEnc (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2))).length ≤ 2 * L := by
    have h1 := natEnc_length_sub_le s.2.2.2 (((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h2 := natEnc_length_add_le s.2.1 (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    dsimp only [L]; omega
  have ht2L : (natEnc ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2)).length ≤ 2 * L :=
    le_trans (natEnc_length_mod_le _ s.2.2.2) htotL
  have hP := pair_ts tmExtSum tmExtM s hSum hp.2.2.2.2
  have hC := comp_ts _ tmNatMod s hP
    ⟨tmNatMod_timeOf_le (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2), s.2.2.2),
     tmNatMod_spaceOf_le (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2), s.2.2.2)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hC
  have hsq : ((natEnc (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2))).length +
      (natEnc s.2.2.2).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
    have h1 := Nat.pow_le_pow_left (show (natEnc (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2))).length +
        (natEnc s.2.2.2).length + 1 ≤ 3 * L by dsimp only [L] at htotL ⊢; omega) 2
    have h2 : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
    omega
  dsimp only [tmExtT2]
  exact ⟨by dsimp only [L] at htotL ht2L hLsq hsq hC ⊢; omega,
         by dsimp only [L] at htotL ht2L hC ⊢; omega⟩

attribute [irreducible] tmExtT2

private def extGcdStepFn (s : extState) : extState ⊕ ℕ :=
  if decide (s.1.2 = 0) then .inr s.2.1
  else
    let q := s.1.1 / s.1.2
    let r2 := s.1.1 % s.1.2
    let qt1 := (q * s.2.2.1) % s.2.2.2
    let t2 := (s.2.1 + (s.2.2.2 - qt1)) % s.2.2.2
    .inl ((s.1.2, r2), (s.2.2.1, (t2, s.2.2.2)))

private noncomputable def tmExtR2 : TM2Spec extStateEnc natEnc (fun s => s.1.1 % s.1.2) :=
  TM2Spec.comp (TM2Spec.pair tmExtR0 tmExtR1) tmNatMod

private lemma tmExtR2_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtR2.timeOf s ≤ 10 ^ 9 * L ^ 2 + 10 ^ 9 ∧ tmExtR2.spaceOf s ≤ 30000 * L + 30000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hr2L : (natEnc (s.1.1 % s.1.2)).length ≤ L :=
    le_trans (natEnc_length_mod_le s.1.1 s.1.2) (by dsimp only [L]; omega)
  have hP := pair_ts tmExtR0 tmExtR1 s hp.1 hp.2.1
  have hC := comp_ts _ tmNatMod s hP ⟨tmNatMod_timeOf_le (s.1.1, s.1.2), tmNatMod_spaceOf_le (s.1.1, s.1.2)⟩
  simp only [extStateEnc_len, nat2Enc_len] at hC
  have hsq : ((natEnc s.1.1).length + (natEnc s.1.2).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
  dsimp only [tmExtR2]
  exact ⟨by dsimp only [L] at hr2L hLsq hsq hC ⊢; omega, by dsimp only [L] at hr2L hC ⊢; omega⟩

attribute [irreducible] tmExtR2

private noncomputable def tmExtNextL : TM2Spec extStateEnc nat2Enc (fun s => (s.1.2, s.1.1 % s.1.2)) :=
  TM2Spec.pair tmExtR1 tmExtR2

private lemma tmExtNextL_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtNextL.timeOf s ≤ 3 * 10 ^ 9 * L ^ 2 + 3 * 10 ^ 9 ∧
    tmExtNextL.spaceOf s ≤ 40000 * L + 40000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hR2 := tmExtR2_cost s
  have hr2L : (natEnc (s.1.1 % s.1.2)).length ≤ L :=
    le_trans (natEnc_length_mod_le s.1.1 s.1.2) (by dsimp only [L]; omega)
  have hP := pair_ts tmExtR1 tmExtR2 s hp.2.1 hR2
  simp only [extStateEnc_len] at hP
  dsimp only [tmExtNextL]
  exact ⟨by dsimp only [L] at hr2L hLsq hP ⊢; omega, by dsimp only [L] at hr2L hP ⊢; omega⟩

attribute [irreducible] tmExtNextL

private noncomputable def tmExtNextR :
    TM2Spec extStateEnc nat3Enc
      (fun s => (s.2.2.1, ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2, s.2.2.2))) :=
  TM2Spec.pair tmExtT1 (TM2Spec.pair tmExtT2 tmExtM)

private lemma tmExtNextR_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtNextR.timeOf s ≤ 13 * 10 ^ 12 * L ^ 2 + 13 * 10 ^ 12 ∧
    tmExtNextR.spaceOf s ≤ 380000 * L + 380000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have ht2 := tmExtT2_cost s
  have ht2L : (natEnc ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2)).length ≤ 2 * L := by
    have h1 := natEnc_length_sub_le s.2.2.2 (((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h2 := natEnc_length_add_le s.2.1 (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h3 := natEnc_length_mod_le (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) s.2.2.2
    dsimp only [L]; omega
  have hT2M := pair_ts tmExtT2 tmExtM s ht2 hp.2.2.2.2
  have hRight := pair_ts tmExtT1 _ s hp.2.2.2.1 hT2M
  simp only [extStateEnc_len, nat2Enc_len] at hRight
  dsimp only [tmExtNextR]
  exact ⟨by dsimp only [L] at ht2L hLsq hRight ⊢; omega, by dsimp only [L] at ht2L hRight ⊢; omega⟩

attribute [irreducible] tmExtNextR

private noncomputable def tmExtInl :
    TM2Spec extStateEnc (sumBitEnc extStateEnc natEnc)
      (fun s => .inl ((s.1.2, s.1.1 % s.1.2),
        (s.2.2.1, ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2, s.2.2.2)))) :=
  TM2Spec.comp (TM2Spec.pair tmExtNextL tmExtNextR) (tmInl extStateEnc natEnc)

private lemma tmExtInl_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtInl.timeOf s ≤ 6 * 10 ^ 13 * L ^ 2 + 6 * 10 ^ 13 ∧
    tmExtInl.spaceOf s ≤ 480000 * L + 480000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hNL := tmExtNextL_cost s
  have hNR := tmExtNextR_cost s
  have hr2L : (natEnc (s.1.1 % s.1.2)).length ≤ L :=
    le_trans (natEnc_length_mod_le s.1.1 s.1.2) (by dsimp only [L]; omega)
  have ht2L : (natEnc ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2)).length ≤ 2 * L := by
    have h1 := natEnc_length_sub_le s.2.2.2 (((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h2 := natEnc_length_add_le s.2.1 (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h3 := natEnc_length_mod_le (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) s.2.2.2
    dsimp only [L]; omega
  have hNext := pair_ts tmExtNextL tmExtNextR s hNL hNR
  have hInl := comp_ts _ (tmInl extStateEnc natEnc) s hNext
    ⟨tmInl_timeOf_le extStateEnc natEnc _, tmInl_spaceOf_le extStateEnc natEnc _⟩
  simp only [extStateEnc_len, nat2Enc_len, nat3Enc_len, sumBitEnc_inl_len] at hInl
  dsimp only [tmExtInl]
  exact ⟨by dsimp only [L] at hr2L ht2L hLsq hInl ⊢; omega,
         by dsimp only [L] at hr2L ht2L hInl ⊢; omega⟩

attribute [irreducible] tmExtInl

private noncomputable def tmExtGcdStep :
    TM2Spec extStateEnc (sumBitEnc extStateEnc natEnc) extGcdStepFn :=
  TM2Spec.cond (TM2Spec.comp tmExtR1 tmIsZero)
    (TM2Spec.comp tmExtT0 (tmInr extStateEnc natEnc)) tmExtInl

private lemma tmExtGcdStep_cost (s : extState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
    tmExtGcdStep.timeOf s ≤ 2 * 10 ^ 14 * L ^ 2 + 2 * 10 ^ 14 ∧
    tmExtGcdStep.spaceOf s ≤ 550000 * L + 550000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmExtProj_cost s
  have hInl := tmExtInl_cost s
  have hr2L : (natEnc (s.1.1 % s.1.2)).length ≤ L :=
    le_trans (natEnc_length_mod_le s.1.1 s.1.2) (by dsimp only [L]; omega)
  have ht2L : (natEnc ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2)).length ≤ 2 * L := by
    have h1 := natEnc_length_sub_le s.2.2.2 (((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h2 := natEnc_length_add_le s.2.1 (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)
    have h3 := natEnc_length_mod_le (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) s.2.2.2
    dsimp only [L]; omega
  have hT0 := comp_ts tmExtR1 tmIsZero s hp.2.1 (tmIsZero_cost s.1.2)
  have hDone := comp_ts tmExtT0 (tmInr extStateEnc natEnc) s hp.2.2.1
    ⟨tmInr_timeOf_le extStateEnc natEnc s.2.1, tmInr_spaceOf_le extStateEnc natEnc s.2.1⟩
  simp only [extStateEnc_len, boolBitEnc_len, sumBitEnc_inr_len] at hT0 hDone
  have hc := cond_ts (TM2Spec.comp tmExtR1 tmIsZero) (TM2Spec.comp tmExtT0 (tmInr extStateEnc natEnc))
    tmExtInl s hT0 (tB := 6 * 10 ^ 13 * L ^ 2 + 6 * 10 ^ 13) (sB := 480000 * L + 480000)
    ⟨by split_ifs <;> [exact hDone.1.trans (by dsimp only [L] at hLsq ⊢; omega); exact hInl.1],
     by split_ifs <;> [exact hDone.2.trans (by dsimp only [L]; omega); exact hInl.2]⟩
  simp only [extStateEnc_len] at hc
  dsimp only [tmExtGcdStep]
  exact ⟨le_trans hc.1 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, extStateEnc_len] <;>
           (dsimp only [L] at hr2L ht2L hLsq ⊢; omega)),
         le_trans hc.2 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, extStateEnc_len] <;>
           (dsimp only [L] at hr2L ht2L ⊢; omega))⟩

attribute [irreducible] tmExtGcdStep

private lemma two_mul_mod_lt_of_lt {r0 r1 : ℕ} (hr1 : 0 < r1) (hlt : r1 < r0) :
    2 * (r0 % r1) < r0 := by
  by_cases h : 2 * r1 ≤ r0
  · have := Nat.mod_lt r0 hr1; omega
  · have hq : r0 / r1 = 1 := by
      have h1 : 1 ≤ r0 / r1 := Nat.div_pos (le_of_lt hlt) hr1
      have h2 : r0 / r1 < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hdiv := Nat.div_add_mod r0 r1
    rw [hq, mul_one] at hdiv; omega

private lemma extGcdLoop_trace_ordered {Tstep Sstep : extState → ℕ}
    (W : ℕ)
    (hTstep : ∀ s, (natEnc s.1.1).length ≤ W → (natEnc s.1.2).length ≤ W →
      (natEnc s.2.1).length ≤ W → (natEnc s.2.2.1).length ≤ W → (natEnc s.2.2.2).length ≤ W →
      Tstep s ≤ 2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16)
    (hSstep : ∀ s, (natEnc s.1.1).length ≤ W → (natEnc s.1.2).length ≤ W →
      (natEnc s.2.1).length ≤ W → (natEnc s.2.2.1).length ≤ W → (natEnc s.2.2.2).length ≤ W →
      Sstep s ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6)
    (s0 : extState) (hord : s0.1.2 < s0.1.1 ∨ s0.1.2 = 0)
    (hl0 : (natEnc s0.1.1).length ≤ W) (hl1 : (natEnc s0.1.2).length ≤ W)
    (ht0 : (natEnc s0.2.1).length ≤ W) (ht1 : (natEnc s0.2.2.1).length ≤ W)
    (hm : (natEnc s0.2.2.2).length ≤ W) :
    ∃ t sp,
      t ≤ ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 1) *
            (2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16) ∧
      sp ≤ 5 * 10 ^ 6 * W + 5 * 10 ^ 6 ∧
      LoopTrace extGcdStepFn Tstep Sstep
        s0 (extGcdLoop s0.1.1 s0.1.2 s0.2.1 s0.2.2.1 s0.2.2.2) t sp := by
  refine loopTrace_of_measure_le
    (fun s : extState =>
      extGcdLoop s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2 =
        extGcdLoop s0.1.1 s0.1.2 s0.2.1 s0.2.2.1 s0.2.2.2 ∧
      (s.1.2 < s.1.1 ∨ s.1.2 = 0) ∧
      (natEnc s.1.1).length ≤ W ∧ (natEnc s.1.2).length ≤ W ∧
      (natEnc s.2.1).length ≤ W ∧ (natEnc s.2.2.1).length ≤ W ∧
      (natEnc s.2.2.2).length ≤ W)
    (fun s => (natEnc s.1.1).length + (natEnc s.1.2).length)
    (fun s => extGcdLoop s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2)
    ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 1)
    (2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16) (5 * 10 ^ 6 * W + 5 * 10 ^ 6)
    (fun s hs => by
      rcases hs with ⟨hinv, hsord, sl0, sl1, st0, st1, sm⟩
      set r2 := s.1.1 % s.1.2
      set t2 := (s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2
      have hr2L : (natEnc r2).length ≤ W := le_trans (natEnc_length_mod_le s.1.1 s.1.2) sl0
      have ht2L : (natEnc t2).length ≤ W := by
        by_cases hm0 : s.2.2.2 = 0
        · have : t2 = s.2.1 := by simp [t2, hm0]
          rw [this]; exact st0
        · exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)))) sm
      refine ⟨hTstep s sl0 sl1 st0 st1 sm, hSstep s sl0 sl1 st0 st1 sm, ?_⟩
      dsimp only [extGcdStepFn]
      by_cases hr1 : s.1.2 = 0
      · simp only [hr1, decide_true, ↓reduceIte]; rw [extGcdLoop]; simp only [↓reduceDIte]
      · simp only [decide_eq_false hr1, Bool.false_eq_true, ↓reduceIte]
        have hlt : s.1.2 < s.1.1 := by omega
        have h2r2 : 2 * r2 < s.1.1 := two_mul_mod_lt_of_lt (Nat.pos_of_ne_zero hr1) hlt
        have hr2_len_lt : (natEnc r2).length < (natEnc s.1.1).length :=
          natEnc_length_lt_of_two_mul_lt h2r2
        have hrec : extGcdLoop s.1.2 r2 s.2.2.1 t2 s.2.2.2 =
            extGcdLoop s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2 := by
          conv_rhs => rw [extGcdLoop]; simp only [hr1, ↓reduceDIte, r2, t2]
        exact ⟨⟨hrec.trans hinv, Or.inl (Nat.mod_lt s.1.1 (Nat.pos_of_ne_zero hr1)),
          sl1, hr2L, st1, ht2L, sm⟩, hrec, by dsimp only [r2] at hr2_len_lt; omega⟩)
    s0 ⟨rfl, hord, hl0, hl1, ht0, ht1, hm⟩ le_rfl

private lemma extGcdStep_len_bound {W : ℕ} (hW1 : 1 ≤ W) (s : extState)
    (sl0 : (natEnc s.1.1).length ≤ W) (sl1 : (natEnc s.1.2).length ≤ W)
    (st0 : (natEnc s.2.1).length ≤ W) (st1 : (natEnc s.2.2.1).length ≤ W)
    (sm : (natEnc s.2.2.2).length ≤ W) :
    let outLen := Sum.elim (fun x' => (extStateEnc x').length) (fun b => (natEnc b).length) (extGcdStepFn s)
    2 * tmExtGcdStep.timeOf s + 4 * (extStateEnc s).length + 4 * outLen + 12 ≤
      2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16 ∧
    max (tmExtGcdStep.spaceOf s) (max (extStateEnc s).length outLen) ≤
      5 * 10 ^ 6 * W + 5 * 10 ^ 6 := by
  intro outLen
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hC := tmExtGcdStep_cost s
  set Lx := (natEnc s.1.1).length + (natEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
  have hLx : Lx ≤ 6 * W := by dsimp only [Lx]; omega
  have hLxSq : Lx ^ 2 ≤ 36 * W ^ 2 := by
    have h1 := Nat.pow_le_pow_left hLx 2
    have h2 : (6 * W) ^ 2 = 36 * W ^ 2 := by ring
    omega
  have hr2L : (natEnc (s.1.1 % s.1.2)).length ≤ W := le_trans (natEnc_length_mod_le s.1.1 s.1.2) sl0
  have ht2L : (natEnc ((s.2.1 + (s.2.2.2 - ((s.1.1 / s.1.2) * s.2.2.1) % s.2.2.2)) % s.2.2.2)).length ≤ W := by
    by_cases hm0 : s.2.2.2 = 0
    · simp [hm0]; exact st0
    · exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)))) sm
  have hCT : tmExtGcdStep.timeOf s ≤ 72 * 10 ^ 14 * W ^ 2 + 2 * 10 ^ 14 :=
    le_trans hC.1 (Nat.add_le_add_right
      (le_trans (Nat.mul_le_mul_left _ hLxSq) (by rw [← mul_assoc]; exact le_rfl)) _)
  have hCS : tmExtGcdStep.spaceOf s ≤ 3300000 * W + 550000 :=
    le_trans hC.2 (Nat.add_le_add_right
      (le_trans (Nat.mul_le_mul_left _ hLx) (by rw [← mul_assoc]; exact le_rfl)) _)
  have hout : outLen ≤ 11 * W + 10 := by
    dsimp only [outLen, extGcdStepFn]; split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, extStateEnc_len] <;> omega
  have hcur : (extStateEnc s).length ≤ 11 * W + 10 := by rw [extStateEnc_len]; omega
  exact ⟨by omega, by omega⟩

private noncomputable def tmExtGcdLoop :
    TM2Spec extStateEnc natEnc (fun s => extGcdLoop s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2) :=
  let M0 : extState → ℕ := fun s =>
    (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length +
    (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 1
  tmLoopBounded (fun s => extGcdLoop s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2) tmExtGcdStep
    (fun s => ((natEnc s.1.1).length + (natEnc s.1.2).length + 2) *
      (2 * 10 ^ 16 * M0 s ^ 2 + 2 * 10 ^ 16))
    (fun s => 5 * 10 ^ 6 * M0 s + 5 * 10 ^ 6)
    (fun s0 => by
      set W := (natEnc s0.1.1).length + (natEnc s0.1.2).length + (natEnc s0.2.1).length +
        (natEnc s0.2.2.1).length + (natEnc s0.2.2.2).length + 1
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      by_cases hord : s0.1.2 < s0.1.1 ∨ s0.1.2 = 0
      · refine (fun ⟨t, sp, ht, hsp, htr⟩ =>
            ⟨t, sp, le_trans ht (Nat.mul_le_mul_right _ (by omega)), hsp, htr⟩)
          (extGcdLoop_trace_ordered W
            (fun s a b c d e => by
              have hB := (extGcdStep_len_bound hW1 s a b c d e).1
              cases h : extGcdStepFn s <;> simp only [h, Sum.elim_inl, Sum.elim_inr] at hB ⊢ <;> exact hB)
            (fun s a b c d e => by
              have hB := (extGcdStep_len_bound hW1 s a b c d e).2
              cases h : extGcdStepFn s <;> simp only [h, Sum.elim_inl, Sum.elim_inr] at hB ⊢ <;> exact hB)
            s0 hord (by dsimp only [W]; omega) (by dsimp only [W]; omega)
            (by dsimp only [W]; omega) (by dsimp only [W]; omega) (by dsimp only [W]; omega))
      · have hr1ne : s0.1.2 ≠ 0 := by omega
        have hr1pos : 0 < s0.1.2 := Nat.pos_of_ne_zero hr1ne
        set r2 := s0.1.1 % s0.1.2
        set t2 := (s0.2.1 + (s0.2.2.2 - ((s0.1.1 / s0.1.2) * s0.2.2.1) % s0.2.2.2)) % s0.2.2.2
        let s1 : extState := ((s0.1.2, r2), (s0.2.2.1, (t2, s0.2.2.2)))
        have hstep0 : extGcdStepFn s0 = .inl s1 := by
          simp only [extGcdStepFn, decide_eq_false hr1ne, Bool.false_eq_true, ↓reduceIte, s1, r2, t2]
        have hrec0 : extGcdLoop s1.1.1 s1.1.2 s1.2.1 s1.2.2.1 s1.2.2.2 =
            extGcdLoop s0.1.1 s0.1.2 s0.2.1 s0.2.2.1 s0.2.2.2 := by
          conv_rhs => rw [extGcdLoop]; simp only [hr1ne, ↓reduceDIte, s1, r2, t2]
        have hr2L : (natEnc r2).length ≤ W := le_trans (natEnc_length_mod_le s0.1.1 s0.1.2) (by dsimp only [W]; omega)
        have ht2L : (natEnc t2).length ≤ W := by
          by_cases hm0 : s0.2.2.2 = 0
          · have : t2 = s0.2.1 := by simp [t2, hm0]
            rw [this]; dsimp only [W]; omega
          · exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0))))
              (by dsimp only [W]; omega)
        have h0B := extGcdStep_len_bound hW1 s0 (by dsimp only [W]; omega) (by dsimp only [W]; omega)
          (by dsimp only [W]; omega) (by dsimp only [W]; omega) (by dsimp only [W]; omega)
        have hlen_s1 : (natEnc s1.1.1).length + (natEnc s1.1.2).length + 1 ≤
            (natEnc s0.1.1).length + (natEnc s0.1.2).length + 1 := by
          have := natEnc_length_mod_le s0.1.1 s0.1.2; dsimp only [s1, r2]; omega
        refine (fun ⟨t1, sp1, ht1, hsp1, htr1⟩ =>
          ⟨_, _, ?_, max_le (by have hB := h0B.2; simp only [hstep0, Sum.elim_inl] at hB ⊢; exact hB) hsp1,
            LoopTrace.more hstep0 (hrec0 ▸ htr1)⟩)
          (extGcdLoop_trace_ordered W
            (fun s a b c d e => by
              have hB := (extGcdStep_len_bound hW1 s a b c d e).1
              cases h : extGcdStepFn s <;> simp only [h, Sum.elim_inl, Sum.elim_inr] at hB ⊢ <;> exact hB)
            (fun s a b c d e => by
              have hB := (extGcdStep_len_bound hW1 s a b c d e).2
              cases h : extGcdStepFn s <;> simp only [h, Sum.elim_inl, Sum.elim_inr] at hB ⊢ <;> exact hB)
            s1 (Or.inl (Nat.mod_lt s0.1.1 hr1pos))
            (by dsimp only [s1, W]; omega) hr2L
            (by dsimp only [s1, W]; omega) ht2L (by dsimp only [s1, W]; omega))
        have ht1' : t1 ≤ ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 1) *
            (2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16) := le_trans ht1 (Nat.mul_le_mul_right _ hlen_s1)
        have hmul : ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 2) *
            (2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16) =
            (2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16) +
            ((natEnc s0.1.1).length + (natEnc s0.1.2).length + 1) *
              (2 * 10 ^ 16 * W ^ 2 + 2 * 10 ^ 16) := by ring
        rw [hmul]; exact Nat.add_le_add (by have hB := h0B.1; simp only [hstep0, Sum.elim_inl] at hB ⊢; exact hB) ht1')

private lemma extGcdLoop_out_len (a m : ℕ) :
    (natEnc (extGcdLoop m (a % m) 0 1 m)).length ≤ (natEnc a).length + (natEnc m).length + 1 := by
  by_cases hm : m ≤ 1
  · by_cases hm0 : m = 0
    · rw [hm0, Nat.mod_zero]
      by_cases ha0 : a = 0
      · rw [ha0, extGcdLoop]; simp [natEnc_length_zero]
      · rw [extGcdLoop]; simp only [ha0, ↓reduceDIte, Nat.zero_mod]
        rw [extGcdLoop]; simp [natEnc_length_one]
    · have hm1 : m = 1 := by omega
      rw [hm1, Nat.mod_one, extGcdLoop]; simp [natEnc_length_zero]
  · have hlt := modInv_lt (a := a) (by omega : 2 ≤ m)
    have heq : modInv a m = extGcdLoop m (a % m) 0 1 m := by simp [modInv, hm]
    rw [← heq]; exact le_trans (natEnc_length_mono (le_of_lt hlt)) (by omega)

private lemma tmExtGcdLoop_init_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmExtGcdLoop.timeOf ((p.2, p.1 % p.2), (0, (1, p.2))) ≤ 2 * 10 ^ 18 * L ^ 3 + 2 * 10 ^ 18 ∧
    tmExtGcdLoop.spaceOf ((p.2, p.1 % p.2), (0, (1, p.2))) ≤ 16 * 10 ^ 6 * L + 16 * 10 ^ 6 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLcube : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (L ^ 2) hL1
  have hmodL : (natEnc (p.1 % p.2)).length ≤ (natEnc p.1).length := natEnc_length_mod_le p.1 p.2
  have houtLoop : (natEnc (extGcdLoop p.2 (p.1 % p.2) 0 1 p.2)).length ≤ L := extGcdLoop_out_len p.1 p.2
  constructor
  · dsimp only [tmExtGcdLoop]; rw [tmLoopBounded_timeOf]
    simp only [extStateEnc_len, natEnc_length_zero, natEnc_length_one]
    have hM0 : (natEnc p.2).length + (natEnc (p.1 % p.2)).length + 0 + 1 + (natEnc p.2).length + 1 ≤ 3 * L := by
      dsimp only [L] at hmodL ⊢; omega
    have hM0sq : ((natEnc p.2).length + (natEnc (p.1 % p.2)).length + 0 + 1 + (natEnc p.2).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
      have h1 := Nat.pow_le_pow_left hM0 2
      have h2 : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
      omega
    have hcnt : (natEnc p.2).length + (natEnc (p.1 % p.2)).length + 2 ≤ 2 * L := by
      dsimp only [L] at hmodL ⊢; omega
    have hmul1 : ((natEnc p.2).length + (natEnc (p.1 % p.2)).length + 2) *
        (2 * 10 ^ 16 * ((natEnc p.2).length + (natEnc (p.1 % p.2)).length + 0 + 1 + (natEnc p.2).length + 1) ^ 2 +
          2 * 10 ^ 16) ≤
        (2 * L) * (18 * 10 ^ 16 * L ^ 2 + 2 * 10 ^ 16) :=
      Nat.mul_le_mul hcnt (Nat.add_le_add_right
        (le_trans (Nat.mul_le_mul_left _ hM0sq) (by rw [← mul_assoc]; exact le_rfl)) _)
    have hmul2 : (2 * L) * (18 * 10 ^ 16 * L ^ 2 + 2 * 10 ^ 16) =
        36 * 10 ^ 16 * L ^ 3 + 4 * 10 ^ 16 * L := by ring
    have hmul3 : (2 * L) * (18 * 10 ^ 16 * L ^ 2 + 2 * 10 ^ 16) ≤ 40 * 10 ^ 16 * L ^ 3 := by
      rw [hmul2]
      have hL3 : L ≤ L ^ 3 := le_trans hLsq hLcube
      have hadd : 36 * 10 ^ 16 * L ^ 3 + 4 * 10 ^ 16 * L ^ 3 = 40 * 10 ^ 16 * L ^ 3 := by ring
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (4 * 10 ^ 16) hL3) _) (le_of_eq hadd)
    have hsmall : 4 * (4 * (natEnc p.2).length + 2 * (natEnc (p.1 % p.2)).length + 0 + 2 +
        (natEnc p.2).length + 10) + 4 * (natEnc (extGcdLoop p.2 (p.1 % p.2) 0 1 p.2)).length + 14 ≤
        100 * L ^ 3 + 100 := by
      have hL3 : L ≤ L ^ 3 := le_trans hLsq hLcube
      dsimp only [L] at hmodL houtLoop hL3 ⊢; omega
    have hloop_le := le_trans hmul1 hmul3
    omega
  · dsimp only [tmExtGcdLoop]; rw [tmLoopBounded_spaceOf]
    simp only [extStateEnc_len, natEnc_length_zero, natEnc_length_one]
    dsimp only [L] at hmodL houtLoop ⊢; omega

attribute [irreducible] tmExtGcdLoop

private noncomputable def tmModInvInit :
    TM2Spec nat2Enc extStateEnc (fun p => ((p.2, p.1 % p.2), (0, (1, p.2)))) :=
  TM2Spec.pair
    (TM2Spec.pair (TM2Spec.snd natEnc natEnc) tmNatMod)
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0)
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 1) (TM2Spec.snd natEnc natEnc)))

private lemma tmModInvInit_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmModInvInit.timeOf p ≤ 2 * 10 ^ 9 * L ^ 2 + 2 * 10 ^ 9 ∧
    tmModInvInit.spaceOf p ≤ 30000 * L + 30000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hmodL : (natEnc (p.1 % p.2)).length ≤ (natEnc p.1).length := natEnc_length_mod_le p.1 p.2
  have hInitL := pair_ts (TM2Spec.snd natEnc natEnc) tmNatMod p ⟨le_rfl, le_rfl⟩
    ⟨tmNatMod_timeOf_le p, tmNatMod_spaceOf_le p⟩
  have hInitR1 := pair_ts (TM2Spec.const nat2Enc natEnc 1) (TM2Spec.snd natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hInitR := pair_ts (TM2Spec.const nat2Enc natEnc 0) _ p ⟨le_rfl, le_rfl⟩ hInitR1
  have hInit := pair_ts _ _ p hInitL hInitR
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    nat2Enc_len, nat3Enc_len, natEnc_length_zero, natEnc_length_one] at hInit
  dsimp only [tmModInvInit]
  exact ⟨by dsimp only [L] at hLsq hmodL hInit ⊢; omega,
         by dsimp only [L] at hmodL hInit ⊢; omega⟩

attribute [irreducible] tmModInvInit

private noncomputable def tmModInvRaw :
    TM2Spec nat2Enc natEnc (fun p => if decide (p.2 ≤ 1) then 0 else extGcdLoop p.2 (p.1 % p.2) 0 1 p.2) :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatLe)
    (TM2Spec.const nat2Enc natEnc 0)
    (TM2Spec.comp tmModInvInit tmExtGcdLoop)

private lemma tmModInvRaw_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmModInvRaw.timeOf p ≤ 10 ^ 19 * L ^ 3 + 10 ^ 19 ∧
    tmModInvRaw.spaceOf p ≤ 2 * 10 ^ 7 * L + 2 * 10 ^ 7 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLcube : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (L ^ 2) hL1
  have hL3 : L ≤ L ^ 3 := le_trans hLsq hLcube
  have hmodL : (natEnc (p.1 % p.2)).length ≤ (natEnc p.1).length := natEnc_length_mod_le p.1 p.2
  have houtLoop : (natEnc (extGcdLoop p.2 (p.1 % p.2) 0 1 p.2)).length ≤ L := extGcdLoop_out_len p.1 p.2
  have hTestP := pair_ts (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hTest := comp_ts _ tmNatLe p hTestP ⟨tmNatLe_timeOf_le (p.2, 1), tmNatLe_spaceOf_le (p.2, 1)⟩
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    nat2Enc_len, natEnc_length_one, boolBitEnc_len] at hTest
  have hInit := tmModInvInit_cost p
  have hLoop := tmExtGcdLoop_init_cost p
  have hComp := comp_ts tmModInvInit tmExtGcdLoop p hInit hLoop
  simp only [nat2Enc_len, extStateEnc_len, natEnc_length_zero, natEnc_length_one] at hComp
  have hCompT : (TM2Spec.comp tmModInvInit tmExtGcdLoop).timeOf p ≤ 45 * 10 ^ 17 * L ^ 3 + 45 * 10 ^ 17 := by
    have h1 : 2 * (2 * 10 ^ 9 * L ^ 2 + 2 * 10 ^ 9) ≤ 4 * 10 ^ 9 * L ^ 3 + 4 * 10 ^ 9 := by
      have := Nat.mul_le_mul_left (4 * 10 ^ 9) hLcube; omega
    have hsmall : 4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (4 * (natEnc p.2).length + 2 * (natEnc (p.1 % p.2)).length + 0 + 2 + (natEnc p.2).length + 10) +
        4 * (natEnc (extGcdLoop p.2 (p.1 % p.2) 0 1 p.2)).length + 18 ≤ 100 * L ^ 3 + 100 := by
      dsimp only [L] at hmodL houtLoop hL3 ⊢; omega
    have hComp1 : (TM2Spec.comp tmModInvInit tmExtGcdLoop).timeOf p ≤
        2 * (2 * 10 ^ 9 * L ^ 2 + 2 * 10 ^ 9) + 2 * (2 * 10 ^ 18 * L ^ 3 + 2 * 10 ^ 18) +
        (100 * L ^ 3 + 100) := by
      have hc1 := hComp.1; dsimp only [L] at hsmall ⊢; omega
    omega
  have hCompS : (TM2Spec.comp tmModInvInit tmExtGcdLoop).spaceOf p ≤ 17 * 10 ^ 6 * L + 17 * 10 ^ 6 := by
    dsimp only [L] at hmodL houtLoop hComp ⊢; omega
  have hCond := cond_ts _ (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.comp tmModInvInit tmExtGcdLoop) p hTest
    (tB := 45 * 10 ^ 17 * L ^ 3 + 45 * 10 ^ 17) (sB := 17 * 10 ^ 6 * L + 17 * 10 ^ 6)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf, nat2Enc_len]
          have h0 : 2 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 5 ≤ 10 * L ^ 3 + 10 := by
            dsimp only [L] at hL3 ⊢; omega
          omega
        · exact hCompT,
     by split_ifs
        · simp only [tm2Spec_const_spaceOf, nat2Enc_len, natEnc_length_zero]; dsimp only [L]; omega
        · exact hCompS⟩
  simp only [nat2Enc_len] at hCond
  dsimp only [tmModInvRaw]
  constructor
  · have hsmall : 2 * (2 * (2 * (2 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10) +
        2 * (2 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 5) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (natEnc p.2).length + 4 + 22) +
        2 * (12 * ((natEnc p.2).length + 1 + 1) + 20) +
        4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (2 * (natEnc p.2).length + 2 + 1) + 4 + 18) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (natEnc (if decide (p.2 ≤ 1) = true then 0 else extGcdLoop p.2 (p.1 % p.2) 0 1 p.2)).length + 20 ≤
        500 * L ^ 3 + 500 := by
      split_ifs <;> (try simp only [natEnc_length_zero]) <;> (dsimp only [L] at houtLoop hL3 ⊢; omega)
    omega
  · exact le_trans hCond.2 (by split_ifs <;> (try simp only [natEnc_length_zero]) <;> (dsimp only [L] at houtLoop ⊢; omega))

attribute [irreducible] tmModInvRaw

/-- General modular inverse `(a, m) ↦ modInv a m` on `FinTM2` in `O((|a|+|m|+1)^3)` time and
`O(|a|+|m|+1)` space, working for all coprime `(a, m)` with `m ≥ 2`. -/
noncomputable def tmModInv : TM2Spec nat2Enc natEnc (fun p => modInv p.1 p.2) :=
  tmModInvRaw.weaken
    (fun p => (show (if decide (p.2 ≤ 1) then 0 else extGcdLoop p.2 (p.1 % p.2) 0 1 p.2) = modInv p.1 p.2 by
      simp only [modInv, decide_eq_true_eq]))
    tmModInvRaw.timeOf tmModInvRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmModInv_timeOf_le (p : ℕ × ℕ) :
    tmModInv.timeOf p ≤
      10 ^ 19 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 + 10 ^ 19 := by
  dsimp only [tmModInv]; rw [tm2Spec_weaken_timeOf]; exact (tmModInvRaw_cost p).1

lemma tmModInv_spaceOf_le (p : ℕ × ℕ) :
    tmModInv.spaceOf p ≤
      2 * 10 ^ 7 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 2 * 10 ^ 7 := by
  dsimp only [tmModInv]; rw [tm2Spec_weaken_spaceOf]; exact (tmModInvRaw_cost p).2

attribute [irreducible] tmModInv

end PrimeDirichletTM2.TM2.ArithSubroutines
