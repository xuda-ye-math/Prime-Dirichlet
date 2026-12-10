import PrimeDirichletTM2.SubexpLeastPrime.Alg3InnerLoopsTM2

/-!
# Paper Algorithm 3 Outer Step & Direct Scan (`Alg3OuterStepTM2`)

Helper module for `Alg3SearchMachine.lean` containing:
1. **`tmDirectScanAll`**: unconditional sequential scan `m ← m + N` using `ptmAksIsPrimeUncond`
   (dispatched on the `N < 16` branch in `O(1)` time and space).
2. **`OuterSt`**, **`outerMStar_props`**, **`outerNext`**, **`outerMeas`**, **`outerMeas_lt`**:
   exact state invariant and Lemma 10 high-prime-power progress measure for Paper Algorithm 3's
   outer loop.
3. **`tmOuterStep`** & **`tmOuterStep_cost`**: one outer iteration on `FinTM2` running
   `tmAlg3Double` → `tmAlg3BinSearch` → `ptmAksIsPrimeUncond` and (if composite) evaluating
   `F_{30}(m*)` via `tmEvalF30` to update `(T₀, F₀) ← (m* + 1, F_{30}(m*))`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Direct Sequential Scan Branch (`tmDirectScanAll`, `O(1)` for `N < 16`) -/

def apNK (x : APInput) : List Bool := nat2Enc (x.k, x.N)

private structure DirectScanSt where
  x : APInput
  m : ℕ
  hmod : m ≡ x.k [MOD x.N]
  hle : m ≤ leastPrimeOfInput x
  hno : ∀ q, q < m → q ≡ x.k [MOD x.N] → ¬ q.Prime

private def directScanStEnc (s : DirectScanSt) : List Bool := nat2Enc (s.m, s.x.N)

private noncomputable def ptmDirectScanStep :
    PTM2 nat2Enc (sumBitEnc nat2Enc natEnc) (fun p => if decide p.1.Prime then .inr p.1 else .inl (p.1 + p.2, p.2)) :=
  let mM := PTM2.fst natEnc natEnc
  let mN := PTM2.snd natEnc natEnc
  let mPrime := mM.comp ptmAksIsPrimeUncond
  let mNext := (PTM2.natAdd.pair mN).comp (PTM2.inl nat2Enc natEnc)
  (mPrime.cond (mM.comp (PTM2.inr nat2Enc natEnc)) mNext).weaken (fun _ => rfl)
attribute [irreducible] ptmDirectScanStep

private noncomputable def directScanStep (s : DirectScanSt) : DirectScanSt ⊕ ℕ :=
  if hpr : s.m.Prime then .inr s.m
  else .inl
    { x := s.x
      m := s.m + s.x.N
      hmod := (Nat.ModEq.add_right s.x.N s.hmod).trans (by simp [Nat.ModEq])
      hle := by
        set pstar := leastPrimeOfInput s.x
        have hp_spec := Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
        have hlt : s.m < pstar := lt_of_le_of_ne s.hle (fun heq => hpr (heq ▸ hp_spec.1))
        have hdvd : s.x.N ∣ pstar - s.m := (Nat.modEq_iff_dvd' s.hle).mp (hp_spec.2.trans s.hmod.symm).symm
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · rw [mul_zero] at hq; omega
          · exact hpos
        have : s.x.N ≤ s.x.N * q := Nat.le_mul_of_pos_right s.x.N hq1
        omega
      hno := fun q hq hqmod hqpr => by
        have hge : s.m ≤ q := by by_contra hltq; exact s.hno q (by omega) hqmod hqpr
        have hne : q ≠ s.m := fun heq => hpr (heq ▸ hqpr)
        have hdvd : s.x.N ∣ q - s.m := (Nat.modEq_iff_dvd' hge).mp (hqmod.trans s.hmod.symm).symm
        rcases hdvd with ⟨r, hr⟩
        have hr1 : 1 ≤ r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · rw [mul_zero] at hr; omega
          · exact hpos
        have : s.x.N ≤ s.x.N * r := Nat.le_mul_of_pos_right s.x.N hr1
        omega }

private noncomputable def tmDirectScanStStep :
    TM2Spec directScanStEnc (sumBitEnc directScanStEnc natEnc) directScanStep :=
  tmReencOut (tmComap ptmDirectScanStep.spec (fun s : DirectScanSt => (s.m, s.x.N)) (fun _ => rfl))
    directScanStep (fun s => by
      dsimp only [directScanStep]
      by_cases hpr : s.m.Prime
      · simp [hpr, sumBitEnc]
      · simp [hpr, sumBitEnc, directScanStEnc])
attribute [irreducible] tmDirectScanStStep

/-- Direct unconditional sequential scan along `k + t * N` on `FinTM2` for any `APInput`
(dispatched by Paper Algorithm 3 on the `N < 16` branch in `O(1)` time and space). -/
noncomputable def tmDirectScanAll (hL : Model.UnconditionalLinnik5) :
    TM2Spec apNK natEnc leastPrimeOfInput :=
  let C₀ := Classical.choose hL
  let ptmPoly := ptmDirectScanStep.poly
  let Cs := Classical.choose ptmPoly
  let ds := Classical.choose (Classical.choose_spec ptmPoly)
  let Kstep := fun x : APInput => C₀ * x.N ^ 5 + 20
  let Lmax := fun x : APInput => 10 * (natEnc (C₀ * x.N ^ 5 + x.N + 32)).length + 30
  let tStep := fun x : APInput => 4 * (Cs * (Lmax x) ^ ds) + 100 * Lmax x + 100
  let sStep := fun x : APInput => Cs * (Lmax x) ^ ds + 20 * Lmax x + 20
  let mLoop : TM2Spec directScanStEnc natEnc (fun s => leastPrimeOfInput s.x) :=
    tmLoopBounded (fun s => leastPrimeOfInput s.x)
      tmDirectScanStStep
      (fun s => Kstep s.x * tStep s.x)
      (fun s => sStep s.x)
      (fun s0 => by
        have hC₀ := Classical.choose_spec hL
        have hStep := Classical.choose_spec (Classical.choose_spec ptmPoly)
        refine loopTrace_of_measure_le
          (fun s : DirectScanSt => s.x = s0.x)
          (fun s => leastPrimeOfInput s.x - s.m)
          (fun s => leastPrimeOfInput s.x)
          (Kstep s0.x) (tStep s0.x) (sStep s0.x)
          (fun s hsx => by
            set pstar := leastPrimeOfInput s.x
            have hp_le : pstar ≤ C₀ * s.x.N ^ 5 := hC₀.2 s.x.N s.x.k s.x.hN s.x.hk1 s.x.hkN s.x.hcop
            have hL_s : (nat2Enc (s.m, s.x.N)).length + 1 ≤ Lmax s.x := by
              rw [BTNEngine.nat2Enc_len]
              have h1 := natEnc_length_mono (show s.m ≤ C₀ * s.x.N ^ 5 + s.x.N + 32 by have := s.hle; omega)
              have h2 := natEnc_length_mono (show s.x.N ≤ C₀ * s.x.N ^ 5 + s.x.N + 32 by omega)
              dsimp only [Lmax]; omega
            have hL_next : (nat2Enc (s.m + s.x.N, s.x.N)).length ≤ Lmax s.x := by
              rw [BTNEngine.nat2Enc_len]
              have h1 := natEnc_length_mono (show s.m + s.x.N ≤ C₀ * s.x.N ^ 5 + s.x.N + 32 by have := s.hle; omega)
              have h2 := natEnc_length_mono (show s.x.N ≤ C₀ * s.x.N ^ 5 + s.x.N + 32 by omega)
              dsimp only [Lmax]; omega
            have hL_out : (natEnc s.m).length ≤ Lmax s.x := by
              have h1 := natEnc_length_mono (show s.m ≤ C₀ * s.x.N ^ 5 + s.x.N + 32 by have := s.hle; omega)
              dsimp only [Lmax]; omega
            have hcs := hStep (s.m, s.x.N)
            have hpow : ((nat2Enc (s.m, s.x.N)).length + 1) ^ ds ≤ (Lmax s.x) ^ ds := Nat.pow_le_pow_left hL_s ds
            have hT : tmDirectScanStStep.timeOf s ≤ Cs * (Lmax s.x) ^ ds := by
              unfold tmDirectScanStStep; rw [tmReencOut_timeOf, tmComap_timeOf]
              exact le_trans hcs.1 (Nat.mul_le_mul_left Cs hpow)
            have hS : tmDirectScanStStep.spaceOf s ≤ Cs * (Lmax s.x) ^ ds := by
              unfold tmDirectScanStStep; rw [tmReencOut_spaceOf, tmComap_spaceOf]
              exact le_trans hcs.2 (Nat.mul_le_mul_left Cs hpow)
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [directScanStep, tStep]
              split_ifs <;> (dsimp only; dsimp only [directScanStEnc]; rw [hsx] at hT hL_s hL_next hL_out ⊢; omega)
            · dsimp only [directScanStep, sStep]
              split_ifs <;> (dsimp only; dsimp only [directScanStEnc]; rw [hsx] at hS hL_s hL_next hL_out ⊢; omega)
            · dsimp only [directScanStep]
              by_cases hpr : s.m.Prime
              · simp only [hpr, ↓reduceDIte]
                have hge : pstar ≤ s.m := Nat.find_min' (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop) ⟨hpr, s.hmod⟩
                have := s.hle; omega
              · simp only [hpr, ↓reduceDIte]
                have hp_spec := Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
                have hlt : s.m < pstar := lt_of_le_of_ne s.hle (fun heq => hpr (heq ▸ hp_spec.1))
                have hNpos : 0 < s.x.N := by have := s.x.hN; omega
                exact ⟨hsx, rfl, by omega⟩)
          s0 rfl
          (by
            have hp_le : leastPrimeOfInput s0.x ≤ C₀ * s0.x.N ^ 5 :=
              hC₀.2 s0.x.N s0.x.k s0.x.hN s0.x.hk1 s0.x.hkN s0.x.hcop
            dsimp only [Kstep]; omega))
  tmComap mLoop (fun x : APInput =>
    { x := x
      m := x.k
      hmod := Nat.ModEq.refl x.k
      hle := by
        have hspec := Nat.find_spec (exists_prime_modEq x.N x.k x.hN x.hcop)
        have hmod : leastPrimeOfInput x % x.N = x.k % x.N := hspec.2
        rw [Nat.mod_eq_of_lt x.hkN] at hmod
        have := Nat.mod_le (leastPrimeOfInput x) x.N; omega
      hno := fun q hq hqmod _ => by
        have hmod : q % x.N = x.k % x.N := hqmod
        rw [Nat.mod_eq_of_lt x.hkN, Nat.mod_eq_of_lt (lt_trans hq x.hkN)] at hmod; omega })
    (fun _ => rfl)
attribute [irreducible] tmDirectScanAll

theorem tmDirectScanAll_small_cost (hL : Model.UnconditionalLinnik5) :
    ∃ K : ℕ, ∀ x : APInput, x.N < 16 →
      (tmDirectScanAll hL).timeOf x ≤ K ∧ (tmDirectScanAll hL).spaceOf x ≤ K := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let ptmPoly := ptmDirectScanStep.poly
  let Cs := Classical.choose ptmPoly
  let ds := Classical.choose (Classical.choose_spec ptmPoly)
  let K0 := C₀ * 16 ^ 5 + 20
  let L0 := 10 * (natEnc (C₀ * 16 ^ 5 + 16 + 32)).length + 30
  let t0 := 4 * (Cs * L0 ^ ds) + 100 * L0 + 100
  let s0 := Cs * L0 ^ ds + 20 * L0 + 20
  refine ⟨K0 * t0 + s0 + 10 * L0 + 100, fun x hN16 => ?_⟩
  have hN5 : x.N ^ 5 ≤ 16 ^ 5 := Nat.pow_le_pow_left (le_of_lt hN16) 5
  have hCN5 : C₀ * x.N ^ 5 ≤ C₀ * 16 ^ 5 := Nat.mul_le_mul_left C₀ hN5
  have hp_le : leastPrimeOfInput x ≤ C₀ * 16 ^ 5 :=
    le_trans (hC₀.2 x.N x.k x.hN x.hk1 x.hkN x.hcop) hCN5
  have hLle : 10 * (natEnc (C₀ * x.N ^ 5 + x.N + 32)).length + 30 ≤ L0 := by
    have h1 := natEnc_length_mono (Nat.add_le_add_right (Nat.add_le_add hCN5 (le_of_lt hN16)) 32)
    dsimp only [L0]; omega
  have hLpow : (10 * (natEnc (C₀ * x.N ^ 5 + x.N + 32)).length + 30) ^ ds ≤ L0 ^ ds :=
    Nat.pow_le_pow_left hLle ds
  have hInL : (nat2Enc (x.k, x.N)).length ≤ L0 := by
    rw [BTNEngine.nat2Enc_len]
    have h1 := natEnc_length_mono (Nat.le_add_right_of_le (Nat.le_add_left_of_le (le_trans (le_of_lt x.hkN) (le_of_lt hN16))) : x.k ≤ C₀ * 16 ^ 5 + 16 + 32)
    have h2 := natEnc_length_mono (Nat.le_add_right_of_le (Nat.le_add_left_of_le (le_of_lt hN16)) : x.N ≤ C₀ * 16 ^ 5 + 16 + 32)
    dsimp only [L0]; omega
  have hOutL : (natEnc (leastPrimeOfInput x)).length ≤ L0 := by
    have h1 := natEnc_length_mono (le_trans hp_le (Nat.le_add_right _ (16 + 32)) : leastPrimeOfInput x ≤ C₀ * 16 ^ 5 + (16 + 32))
    rw [← Nat.add_assoc] at h1
    dsimp only [L0]; omega
  have hCsLe : Cs * (10 * (natEnc (C₀ * x.N ^ 5 + x.N + 32)).length + 30) ^ ds ≤ Cs * L0 ^ ds :=
    Nat.mul_le_mul_left Cs hLpow
  have hProd : (C₀ * x.N ^ 5 + 20) * (4 * (Cs * (10 * (natEnc (C₀ * x.N ^ 5 + x.N + 32)).length + 30) ^ ds) +
      100 * (10 * (natEnc (C₀ * x.N ^ 5 + x.N + 32)).length + 30) + 100) ≤ K0 * t0 :=
    Nat.mul_le_mul (Nat.add_le_add_right hCN5 20) (by dsimp only [t0]; omega)
  unfold tmDirectScanAll
  dsimp only [tmComap, tmLoopBounded, TM2Spec.weaken, directScanStEnc]
  dsimp only [K0, t0, s0, L0, Cs, ds, ptmPoly, C₀] at hProd hCsLe hLle hInL hOutL ⊢
  exact ⟨by omega, by omega⟩

/-! ## Section 2: Outer Loop State, Loop-Invariant Correctness, and Lemma 10 Measure -/

/-- State of Paper Algorithm 3's outer search loop (`T₀`, `F₀ = F_{30}(T₀ - 1)`). -/
structure OuterSt (C₀ : ℕ) where
  x : APInput
  T₀ : ℕ
  F₀ : RawRat
  hT0 : 2 ≤ T₀
  hT0_le : T₀ ≤ leastPrimeOfInput x
  hno : ∀ q, q < T₀ → q.Prime → ¬ (q ≡ x.k [MOD x.N])
  hF0_pos : 0 < F₀.2
  hF0_val : rawRatVal F₀ = F30_rat (T₀ - 1) x.N x.k
  hF0_len : (rawRatEnc F₀).length ≤ 300 * apMMax C₀ x

def outerStEnc {C₀ : ℕ} (s : OuterSt C₀) : List Bool :=
  pairBitEnc natEnc (pairBitEnc nat2Enc rawRatEnc) (s.T₀, ((s.x.N, s.x.k), s.F₀))

lemma outerStEnc_len {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (s : OuterSt C₀) :
    (outerStEnc s).length ≤ 400 * apMMax C₀ s.x := by
  have hTL := natEnc_len_le_apMMax hC₀ (show s.T₀ ≤ 2 * leastPrimeOfInput s.x by have := s.hT0_le; omega)
  have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
  have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
  have hF0 := s.hF0_len
  have hM10 := (apMMax_ge C₀ s.x).1
  unfold outerStEnc
  rw [pairBitEnc_length, pairBitEnc_length, BTNEngine.nat2Enc_len]
  dsimp only
  unfold apMMax at hF0 hM10 ⊢
  omega

def outerToDouble {C₀ : ℕ} (s : OuterSt C₀) : DoubleSt C₀ where
  x := s.x; T₀ := s.T₀; T := s.T₀; F₀ := s.F₀
  hT0 := s.hT0; hT0_le := s.hT0_le; hT_ge := le_rfl
  hT_le := by have := s.hT0_le; omega
  hF0_pos := s.hF0_pos; hF0_val := s.hF0_val; hF0_len := s.hF0_len

noncomputable def outerTEnd {C₀ : ℕ} (s : OuterSt C₀) : ℕ :=
  doubleFinal (outerToDouble s)

noncomputable def outerToBin {C₀ : ℕ} (s : OuterSt C₀) : BinSt C₀ where
  x := s.x; T₀ := s.T₀; lo := s.T₀; hi := outerTEnd s; F₀ := s.F₀
  hT0 := s.hT0; hlo_ge := le_rfl
  hlo_le := (doubleFinal_spec (outerToDouble s)).1
  hhi_le := (doubleFinal_spec (outerToDouble s)).2.1
  hF0_pos := s.hF0_pos; hF0_val := s.hF0_val; hF0_len := s.hF0_len
  hlo_sat := le_rfl
  hhi_sat := (doubleFinal_spec (outerToDouble s)).2.2

noncomputable def outerMStar {C₀ : ℕ} (s : OuterSt C₀) : ℕ :=
  binFinal (outerToBin s)

lemma outerMStar_props {C₀ : ℕ} (s : OuterSt C₀) :
    s.T₀ ≤ outerMStar s ∧
    outerMStar s ≤ leastPrimeOfInput s.x ∧
    outerMStar s ≡ s.x.k [MOD s.x.N] ∧
    ((outerMStar s).Prime ∨ outerMStar s ∈ highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k) := by
  classical
  have hspec := binFinal_spec (outerToBin s)
  change s.T₀ ≤ outerMStar s ∧ outerMStar s ≤ outerTEnd s ∧
    F30_rat (outerMStar s - 1) s.x.N s.x.k ≤ F30_rat (s.T₀ - 1) s.x.N s.x.k ∧
    F30_rat (s.T₀ - 1) s.x.N s.x.k < F30_rat (outerMStar s) s.x.N s.x.k at hspec
  have hlo : s.T₀ ≤ outerMStar s := hspec.1
  have hle : outerMStar s ≤ leastPrimeOfInput s.x := by
    by_contra hgt
    push Not at hgt
    have hp_spec := Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
    have h1 := F30_rat_gt_of_prime_in s.hT0 s.hT0_le (show leastPrimeOfInput s.x ≤ outerMStar s - 1 by omega)
      hp_spec.1 hp_spec.2
    linarith [hspec.2.2.1]
  have hjump : F30_rat (outerMStar s - 1) s.x.N s.x.k < F30_rat (outerMStar s) s.x.N s.x.k :=
    lt_of_le_of_lt hspec.2.2.1 hspec.2.2.2
  have h2 : 2 ≤ outerMStar s := le_trans s.hT0 hlo
  obtain ⟨hmod, hor⟩ := F30_rat_strict_jump h2 hjump
  refine ⟨hlo, hle, hmod, ?_⟩
  rcases hor with hpr | ⟨p, ν, hp, h7, _, heq⟩
  · exact Or.inl hpr
  · right
    unfold highPrimePowers
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h2, hle⟩, hmod, p, ν, hp, h7, heq⟩

lemma outerMStar_eq_leastPrime_of_prime {C₀ : ℕ} (s : OuterSt C₀) (hpr : (outerMStar s).Prime) :
    outerMStar s = leastPrimeOfInput s.x := by
  have hp := outerMStar_props s
  have hge : leastPrimeOfInput s.x ≤ outerMStar s :=
    Nat.find_min' (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop) ⟨hpr, hp.2.2.1⟩
  omega

noncomputable def outerNext {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (s : OuterSt C₀) (hnp : ¬ (outerMStar s).Prime) : OuterSt C₀ where
  x := s.x
  T₀ := outerMStar s + 1
  F₀ := f30RawFn (outerMStar s) s.x.N s.x.k
  hT0 := by have := (outerMStar_props s).1; have := s.hT0; omega
  hT0_le := by
    have hle := (outerMStar_props s).2.1
    have hp_spec := Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
    have hne : outerMStar s ≠ leastPrimeOfInput s.x := fun heq => hnp (heq ▸ hp_spec.1)
    omega
  hno := fun q hq hqpr hqmod => by
    by_cases hlt : q < s.T₀
    · exact s.hno q hlt hqpr hqmod
    · have hne : q ≠ outerMStar s := fun heq => hnp (heq ▸ hqpr)
      have hspec := binFinal_spec (outerToBin s)
      change s.T₀ ≤ outerMStar s ∧ outerMStar s ≤ outerTEnd s ∧
        F30_rat (outerMStar s - 1) s.x.N s.x.k ≤ F30_rat (s.T₀ - 1) s.x.N s.x.k ∧
        F30_rat (s.T₀ - 1) s.x.N s.x.k < F30_rat (outerMStar s) s.x.N s.x.k at hspec
      have hgt := F30_rat_gt_of_prime_in s.hT0 (by omega) (show q ≤ outerMStar s - 1 by omega) hqpr hqmod
      linarith [hspec.2.2.1]
  hF0_pos := f30RawFn_pos (outerMStar s) s.x.N s.x.k
  hF0_val := by simpa using f30RawFn_val (outerMStar s) s.x.N s.x.k
  hF0_len := f30RawFn_len_le_apMMax hC₀ (by have := (outerMStar_props s).2.1; omega)

noncomputable def outerMeas {C₀ : ℕ} (s : OuterSt C₀) : ℕ := by
  classical
  exact ((highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k).filter (fun m => s.T₀ ≤ m)).card

lemma outerMeas_lt {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (s : OuterSt C₀) (hnp : ¬ (outerMStar s).Prime) :
    outerMeas (outerNext hC₀ s hnp) < outerMeas s := by
  classical
  unfold outerMeas outerNext; dsimp only
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  have hp := outerMStar_props s
  have hmem : outerMStar s ∈ highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k :=
    hp.2.2.2.resolve_left hnp
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by have := hp.1; omega⟩
  · intro heq
    have h1 : outerMStar s ∈ (highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k).filter (fun m => s.T₀ ≤ m) :=
      Finset.mem_filter.mpr ⟨hmem, hp.1⟩
    rw [← heq, Finset.mem_filter] at h1
    omega

noncomputable def outerStepFn {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (s : OuterSt C₀) : OuterSt C₀ ⊕ ℕ :=
  if hpr : (outerMStar s).Prime then .inr (outerMStar s)
  else .inl (outerNext hC₀ s hpr)

/-! ## Section 3: `FinTM2` Outer Step (`tmOuterStep` & `tmOuterStep_cost`) -/

abbrev OuterRaw := ℕ × ((ℕ × ℕ) × RawRat)
abbrev outerRawEnc : OuterRaw → List Bool :=
  pairBitEnc natEnc (pairBitEnc nat2Enc rawRatEnc)

private noncomputable def ptmOuterToDoubleRaw :
    PTM2 outerRawEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) rawRatEnc) (fun r => ((r.1, r.2.1), r.2.2)) :=
  let mT := PTM2.fst natEnc (pairBitEnc nat2Enc rawRatEnc)
  let mRest := PTM2.snd natEnc (pairBitEnc nat2Enc rawRatEnc)
  (mT.pair (mRest.comp (PTM2.fst nat2Enc rawRatEnc))).pair (mRest.comp (PTM2.snd nat2Enc rawRatEnc))
attribute [irreducible] ptmOuterToDoubleRaw

private noncomputable def ptmPairTEndToBinRaw :
    PTM2 (pairBitEnc natEnc outerRawEnc) (pairBitEnc nat2Enc (pairBitEnc nat2Enc rawRatEnc))
      (fun p => ((p.2.1, p.1), p.2.2)) :=
  let mTEnd := PTM2.fst natEnc outerRawEnc
  let mS := PTM2.snd natEnc outerRawEnc
  ((mS.comp (PTM2.fst natEnc (pairBitEnc nat2Enc rawRatEnc))).pair mTEnd).pair
    (mS.comp (PTM2.snd natEnc (pairBitEnc nat2Enc rawRatEnc)))
attribute [irreducible] ptmPairTEndToBinRaw

private noncomputable def ptmOuterTestPrime :
    PTM2 (pairBitEnc natEnc outerRawEnc) boolBitEnc (fun p => decide p.1.Prime) :=
  (PTM2.fst natEnc outerRawEnc).comp ptmAksIsPrimeUncond
attribute [irreducible] ptmOuterTestPrime

private noncomputable def ptmOuterHalt :
    PTM2 (pairBitEnc natEnc outerRawEnc) (sumBitEnc outerRawEnc natEnc) (fun p => .inr p.1) :=
  (PTM2.fst natEnc outerRawEnc).comp (PTM2.inr outerRawEnc natEnc)
attribute [irreducible] ptmOuterHalt

private noncomputable def ptmOuterToF30Q :
    PTM2 (pairBitEnc natEnc outerRawEnc) (pairBitEnc natEnc nat2Enc) (fun p => (p.1, p.2.2.1)) :=
  (PTM2.fst natEnc outerRawEnc).pair
    (((PTM2.snd natEnc outerRawEnc).comp (PTM2.snd natEnc (pairBitEnc nat2Enc rawRatEnc))).comp
      (PTM2.fst nat2Enc rawRatEnc))
attribute [irreducible] ptmOuterToF30Q

private noncomputable def ptmOuterPackNext :
    PTM2 (pairBitEnc rawRatEnc (pairBitEnc natEnc outerRawEnc)) (sumBitEnc outerRawEnc natEnc)
      (fun q => .inl (q.2.1 + 1, (q.2.2.2.1, q.1))) :=
  let mF := PTM2.fst rawRatEnc (pairBitEnc natEnc outerRawEnc)
  let mP := PTM2.snd rawRatEnc (pairBitEnc natEnc outerRawEnc)
  let mM1 := (mP.comp (PTM2.fst natEnc outerRawEnc)).comp (PTM2.addConst 1)
  let mNK := ((mP.comp (PTM2.snd natEnc outerRawEnc)).comp (PTM2.snd natEnc (pairBitEnc nat2Enc rawRatEnc))).comp
    (PTM2.fst nat2Enc rawRatEnc)
  (mM1.pair (mNK.pair mF)).comp (PTM2.inl outerRawEnc natEnc)
attribute [irreducible] ptmOuterPackNext

private noncomputable def tmOuterFindMStar (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    TM2Spec (outerStEnc (C₀ := Classical.choose hL)) natEnc outerMStar :=
  let C₀ := Classical.choose hL
  let toRaw : OuterSt C₀ → OuterRaw := fun s => (s.T₀, ((s.x.N, s.x.k), s.F₀))
  let mToD : TM2Spec outerStEnc doubleStEnc outerToDouble :=
    tmReencOut (tmComap ptmOuterToDoubleRaw.spec toRaw (fun _ => rfl)) outerToDouble (fun _ => rfl)
  let mTEnd : TM2Spec outerStEnc natEnc outerTEnd :=
    tmReencOut (TM2Spec.comp mToD (tmAlg3Double hL O)) outerTEnd (fun _ => rfl)
  let mToB : TM2Spec outerStEnc binStEnc outerToBin :=
    tmReencOut
      (TM2Spec.comp (TM2Spec.pair mTEnd (TM2Spec.id outerStEnc))
        (tmComap ptmPairTEndToBinRaw.spec (fun p : ℕ × OuterSt C₀ => (p.1, toRaw p.2)) (fun _ => rfl)))
      outerToBin (fun _ => rfl)
  tmReencOut (TM2Spec.comp mToB (tmAlg3BinSearch hL O)) outerMStar (fun _ => rfl)
attribute [irreducible] tmOuterFindMStar

private lemma tmOuterFindMStar_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ s : OuterSt (Classical.choose hL),
      (tmOuterFindMStar hL O).timeOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d * evalTimeNat (evalF30Uniform hL O).C_eval s.x ∧
      (tmOuterFindMStar hL O).spaceOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  obtain ⟨Cd, dd, _, hDoub⟩ := tmAlg3Double_cost hL O
  obtain ⟨Cb, db, _, hBin⟩ := tmAlg3BinSearch_cost hL O
  obtain ⟨C1, d1, hP1⟩ := ptmOuterToDoubleRaw.poly
  obtain ⟨C2, d2, hP2⟩ := ptmPairTEndToBinRaw.poly
  let D := max (max dd db) (max d1 d2) + 2
  let C := 10 ^ 5 * (Cd + Cb + C1 * 3000 ^ D + C2 * 3000 ^ D + 1000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s => ?_⟩
  set M := apMMax (Classical.choose hL) s.x
  set E := evalTimeNat (evalF30Uniform hL O).C_eval s.x
  have hM10 : 10 ≤ M := (apMMax_ge _ s.x).1
  have hM1 : 1 ≤ M := by omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hSL : (outerStEnc s).length ≤ 400 * M := outerStEnc_len hC₀.2 s
  have hDL : (doubleStEnc (outerToDouble s)).length ≤ 400 * M := doubleStEnc_len hC₀.2 (outerToDouble s)
  have hBL : (binStEnc (outerToBin s)).length ≤ 400 * M := binStEnc_len hC₀.2 (outerToBin s)
  have hTEndL : (natEnc (outerTEnd s)).length ≤ M := by
    have := natEnc_len_le_apMMax (x := s.x) (T := outerTEnd s) hC₀.2 (doubleFinal_spec (outerToDouble s)).2.1
    unfold M apMMax; omega
  have hMStarL : (natEnc (outerMStar s)).length ≤ M := by
    have := natEnc_len_le_apMMax (x := s.x) (T := outerMStar s) hC₀.2 (by have := (outerMStar_props s).2.1; omega)
    unfold M apMMax; omega
  have hPair1L : (pairBitEnc natEnc outerStEnc (outerTEnd s, s)).length ≤ 500 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPow : ∀ (L deg : ℕ), L + 1 ≤ 3000 * M → deg ≤ D → (L + 1) ^ deg ≤ 3000 ^ D * M ^ D := fun L deg hLb hdeg => by
    calc (L + 1) ^ deg ≤ (3000 * M) ^ deg := Nat.pow_le_pow_left hLb deg
      _ ≤ (3000 * M) ^ D := Nat.pow_le_pow_right (by omega) hdeg
      _ = 3000 ^ D * M ^ D := mul_pow 3000 M D
  have hMD : M ≤ M ^ D := by
    have h1 : 1 ≤ D := by dsimp only [D]; omega
    simpa [pow_one] using Nat.pow_le_pow_right hM1 h1
  have hCdM : Cd * M ^ dd ≤ Cd * M ^ D := Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hCbM : Cb * M ^ db ≤ Cb * M ^ D := Nat.mul_le_mul_left Cb (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hDoubTS : (tmAlg3Double hL O).timeOf (outerToDouble s) ≤ Cd * M ^ D * E ∧
      (tmAlg3Double hL O).spaceOf (outerToDouble s) ≤ Cd * M ^ D :=
    ⟨le_trans (hDoub (outerToDouble s)).1 (Nat.mul_le_mul_right E hCdM), le_trans (hDoub (outerToDouble s)).2 hCdM⟩
  have hBinTS : (tmAlg3BinSearch hL O).timeOf (outerToBin s) ≤ Cb * M ^ D * E ∧
      (tmAlg3BinSearch hL O).spaceOf (outerToBin s) ≤ Cb * M ^ D :=
    ⟨le_trans (hBin (outerToBin s)).1 (Nat.mul_le_mul_right E hCbM), le_trans (hBin (outerToBin s)).2 hCbM⟩
  set rawS : OuterRaw := (s.T₀, ((s.x.N, s.x.k), s.F₀))
  have hRawS : outerRawEnc rawS = outerStEnc s := rfl
  have hPairRawS : pairBitEnc natEnc outerRawEnc (outerTEnd s, rawS) =
      pairBitEnc natEnc outerStEnc (outerTEnd s, s) := rfl
  have b1 := hP1 rawS
  have p1 := hPow (outerRawEnc rawS).length d1 (by rw [hRawS]; omega) (by dsimp only [D]; omega)
  have b2 := hP2 (outerTEnd s, rawS)
  have p2 := hPow (pairBitEnc natEnc outerRawEnc (outerTEnd s, rawS)).length d2
    (by rw [hPairRawS]; omega) (by dsimp only [D]; omega)
  have hIdS : (TM2Spec.id outerStEnc).timeOf s ≤ 4 * (400 * M) + 10 ∧
      (TM2Spec.id outerStEnc).spaceOf s ≤ 1200 * M + 10 := by
    have ht := tm2Spec_id_timeOf outerStEnc s; have hs := tm2Spec_id_spaceOf outerStEnc s; omega
  have hTS : (tmOuterFindMStar hL O).timeOf s ≤
      16 * (Cd * M ^ D * E) + 4 * (Cb * M ^ D * E) + 32 * (C1 * (3000 ^ D * M ^ D)) +
      8 * (C2 * (3000 ^ D * M ^ D)) + 200000 * M ∧
      (tmOuterFindMStar hL O).spaceOf s ≤
      Cd * M ^ D + Cb * M ^ D + C1 * (3000 ^ D * M ^ D) + C2 * (3000 ^ D * M ^ D) + 20000 * M := by
    unfold tmOuterFindMStar; dsimp only [tmReencOut]
    let toRaw : OuterSt C₀ → OuterRaw := fun s => (s.T₀, ((s.x.N, s.x.k), s.F₀))
    let mToD : TM2Spec outerStEnc doubleStEnc outerToDouble :=
      tmReencOut (tmComap ptmOuterToDoubleRaw.spec toRaw (fun _ => rfl)) outerToDouble (fun _ => rfl)
    let mTEnd : TM2Spec outerStEnc natEnc outerTEnd :=
      tmReencOut (TM2Spec.comp mToD (tmAlg3Double hL O)) outerTEnd (fun _ => rfl)
    let mToB : TM2Spec outerStEnc binStEnc outerToBin :=
      tmReencOut
        (TM2Spec.comp (TM2Spec.pair mTEnd (TM2Spec.id outerStEnc))
          (tmComap ptmPairTEndToBinRaw.spec (fun p : ℕ × OuterSt C₀ => (p.1, toRaw p.2)) (fun _ => rfl)))
        outerToBin (fun _ => rfl)
    have h1 := ArithSubroutines.comp_ts mToD (tmAlg3Double hL O) s
      (by dsimp only [mToD, tmReencOut, tmComap]
          exact ⟨le_trans b1.1 (Nat.mul_le_mul_left C1 p1), le_trans b1.2 (Nat.mul_le_mul_left C1 p1)⟩)
      hDoubTS
    have h2 := ArithSubroutines.pair_ts mTEnd (TM2Spec.id outerStEnc) s
      (by dsimp only [mTEnd, tmReencOut]; exact h1) hIdS
    have h3 := ArithSubroutines.comp_ts (TM2Spec.pair mTEnd (TM2Spec.id outerStEnc))
      (tmComap ptmPairTEndToBinRaw.spec (fun p : ℕ × OuterSt C₀ => (p.1, toRaw p.2)) (fun _ => rfl))
      s h2
      (by dsimp only [tmComap]
          exact ⟨le_trans b2.1 (Nat.mul_le_mul_left C2 p2), le_trans b2.2 (Nat.mul_le_mul_left C2 p2)⟩)
    have h4 := ArithSubroutines.comp_ts mToB (tmAlg3BinSearch hL O) s
      (by dsimp only [mToB, tmReencOut]; exact h3) hBinTS
    dsimp only at h4
    have hj1 : (natEnc (doubleFinal (outerToDouble s))).length ≤ M := hTEndL
    have ht1 : (natEnc (binFinal (outerToBin s))).length ≤ M := hMStarL
    have hs1 : (pairBitEnc nat2Enc (pairBitEnc nat2Enc rawRatEnc)
        (((toRaw s).1, outerTEnd s), (toRaw s).2)).length ≤ 400 * M := hBL
    exact ⟨h4.1.trans (by omega), h4.2.trans (by omega)⟩
  have hCM : C * M ^ D = 10 ^ 5 * (Cd * M ^ D) + 10 ^ 5 * (Cb * M ^ D) +
      10 ^ 5 * (C1 * (3000 ^ D * M ^ D)) + 10 ^ 5 * (C2 * (3000 ^ D * M ^ D)) + 10 ^ 8 * M ^ D := by
    dsimp only [C]; ring
  have hCME : C * M ^ D * E = 10 ^ 5 * (Cd * M ^ D * E) + 10 ^ 5 * (Cb * M ^ D * E) +
      10 ^ 5 * (C1 * (3000 ^ D * M ^ D) * E) + 10 ^ 5 * (C2 * (3000 ^ D * M ^ D) * E) + 10 ^ 8 * (M ^ D * E) := by
    rw [hCM]; ring
  have hS1 : C1 * (3000 ^ D * M ^ D) ≤ C1 * (3000 ^ D * M ^ D) * E := Nat.le_mul_of_pos_right _ hE1
  have hS2 : C2 * (3000 ^ D * M ^ D) ≤ C2 * (3000 ^ D * M ^ D) * E := Nat.le_mul_of_pos_right _ hE1
  have hSM : M ≤ M ^ D * E := le_trans hMD (Nat.le_mul_of_pos_right _ hE1)
  exact ⟨by omega, by omega⟩

private noncomputable def tmOuterCheckMStar {C₀ : ℕ} (O : PiJEvalOracleTM2) :
    TM2Spec (pairBitEnc natEnc (outerStEnc (C₀ := C₀))) (sumBitEnc outerRawEnc natEnc)
      (fun p => if decide p.1.Prime then .inr p.1
        else .inl (p.1 + 1, ((p.2.x.N, p.2.x.k), f30RawFn p.1 p.2.x.N p.2.x.k))) :=
  let toPairRaw : ℕ × OuterSt C₀ → ℕ × OuterRaw := fun p => (p.1, (p.2.T₀, ((p.2.x.N, p.2.x.k), p.2.F₀)))
  let mTest : TM2Spec (pairBitEnc natEnc outerStEnc) boolBitEnc (fun p => decide p.1.Prime) :=
    tmComap (ea' := pairBitEnc natEnc outerStEnc) ptmOuterTestPrime.spec toPairRaw (fun _ => rfl)
  let mHalt : TM2Spec (pairBitEnc natEnc outerStEnc) (sumBitEnc outerRawEnc natEnc) (fun p => .inr p.1) :=
    tmComap (ea' := pairBitEnc natEnc outerStEnc) ptmOuterHalt.spec toPairRaw (fun _ => rfl)
  let toQ : ℕ × OuterSt C₀ → F30Query := fun p => mkF30Query p.2.x p.1
  let mQ : TM2Spec (pairBitEnc natEnc outerStEnc) f30QueryEnc toQ :=
    tmReencOut (tmComap (ea' := pairBitEnc natEnc outerStEnc) ptmOuterToF30Q.spec toPairRaw (fun _ => rfl)) toQ (fun _ => rfl)
  let mEvalF := TM2Spec.comp mQ (tmEvalF30 O)
  let mNext : TM2Spec (pairBitEnc natEnc outerStEnc) (sumBitEnc outerRawEnc natEnc)
      (fun p => .inl (p.1 + 1, ((p.2.x.N, p.2.x.k), f30RawFn p.1 p.2.x.N p.2.x.k))) :=
    tmReencOut (ec := sumBitEnc outerRawEnc natEnc)
      (TM2Spec.comp (TM2Spec.pair mEvalF (TM2Spec.id (pairBitEnc natEnc outerStEnc)))
        (tmComap (ea' := pairBitEnc rawRatEnc (pairBitEnc natEnc outerStEnc))
          ptmOuterPackNext.spec (fun q : RawRat × (ℕ × OuterSt C₀) => (q.1, toPairRaw q.2)) (fun _ => rfl)))
      (fun p => .inl (p.1 + 1, ((p.2.x.N, p.2.x.k), f30RawFn p.1 p.2.x.N p.2.x.k)))
      (fun p => by dsimp only [toPairRaw, toQ, mkF30Query])
  TM2Spec.cond mTest mHalt mNext
attribute [irreducible] tmOuterCheckMStar

private lemma tmOuterCheckMStar_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ (s : OuterSt (Classical.choose hL)) (m : ℕ),
      m ≤ 2 * leastPrimeOfInput s.x →
      (tmOuterCheckMStar O).timeOf (m, s) ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d * evalTimeNat (evalF30Uniform hL O).C_eval s.x ∧
      (tmOuterCheckMStar O).spaceOf (m, s) ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let U := evalF30Uniform hL O
  obtain ⟨C3, d3, hP3⟩ := ptmOuterTestPrime.poly
  obtain ⟨C4, d4, hP4⟩ := ptmOuterHalt.poly
  obtain ⟨C5, d5, hP5⟩ := ptmOuterToF30Q.poly
  obtain ⟨C6, d6, hP6⟩ := ptmOuterPackNext.poly
  let D := max (max U.d_sp d3) (max d4 (max d5 d6)) + 2
  let C := 10 ^ 5 * (U.C_sp + (C3 + C4 + C5 + C6 + 10) * 3000 ^ D + 1000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s m hm => ?_⟩
  set M := apMMax (Classical.choose hL) s.x
  set E := evalTimeNat (evalF30Uniform hL O).C_eval s.x
  have hM10 : 10 ≤ M := (apMMax_ge _ s.x).1
  have hM1 : 1 ≤ M := by omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hSL : (outerStEnc s).length ≤ 400 * M := outerStEnc_len hC₀.2 s
  have hML : (natEnc m).length ≤ M := by
    have := natEnc_len_le_apMMax (T := m) hC₀.2 hm; unfold M apMMax; omega
  have hFL : (rawRatEnc (f30RawFn m s.x.N s.x.k)).length ≤ 300 * M := f30RawFn_len_le_apMMax hC₀.2 hm
  have hPairML : (pairBitEnc natEnc outerStEnc (m, s)).length ≤ 500 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPairFL : (pairBitEnc rawRatEnc (pairBitEnc natEnc outerStEnc) (f30RawFn m s.x.N s.x.k, (m, s))).length ≤ 1200 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hQL : (f30QueryEnc (mkF30Query s.x m)).length ≤ 400 * M := by
    have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
    have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
    unfold f30QueryEnc mkF30Query; rw [pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only
    have hMx := (apMMax_ge (Classical.choose hL) s.x).2; omega
  have hOutInr : (sumBitEnc outerRawEnc natEnc (Sum.inr m)).length ≤ 500 * M := by
    simp only [sumBitEnc, List.length_cons]; omega
  have hOutInl : (sumBitEnc outerRawEnc natEnc
      (Sum.inl (m + 1, ((s.x.N, s.x.k), f30RawFn m s.x.N s.x.k)))).length ≤ 500 * M := by
    simp only [sumBitEnc, List.length_cons, outerRawEnc]
    rw [pairBitEnc_length, pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only
    have hM1L : (natEnc (m + 1)).length ≤ M + 1 := by
      have := natEnc_length_add_le m 1
      have h1 : (natEnc 1).length = 1 := by decide
      omega
    have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
    have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
    have hMx := (apMMax_ge (Classical.choose hL) s.x).2; omega
  have hPow : ∀ (L deg : ℕ), L + 1 ≤ 3000 * M → deg ≤ D → (L + 1) ^ deg ≤ 3000 ^ D * M ^ D := fun L deg hLb hdeg => by
    calc (L + 1) ^ deg ≤ (3000 * M) ^ deg := Nat.pow_le_pow_left hLb deg
      _ ≤ (3000 * M) ^ D := Nat.pow_le_pow_right (by omega) hdeg
      _ = 3000 ^ D * M ^ D := mul_pow 3000 M D
  have hMD : M ≤ M ^ D := by
    have h1 : 1 ≤ D := by dsimp only [D]; omega
    simpa [pow_one] using Nat.pow_le_pow_right hM1 h1
  have hUsp : U.C_sp * M ^ U.d_sp ≤ U.C_sp * M ^ D :=
    Nat.mul_le_mul_left U.C_sp (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hEvalTS : (tmEvalF30 O).timeOf (mkF30Query s.x m) ≤ E ∧
      (tmEvalF30 O).spaceOf (mkF30Query s.x m) ≤ U.C_sp * M ^ D :=
    ⟨tmEvalF30_timeOf_le_evalTimeNat U hm, le_trans (U.hBound s.x m hm).2 hUsp⟩
  set rawP : ℕ × OuterRaw := (m, (s.T₀, ((s.x.N, s.x.k), s.F₀)))
  have hPairRawP : pairBitEnc natEnc outerRawEnc rawP = pairBitEnc natEnc outerStEnc (m, s) := rfl
  have hPairFRawP : pairBitEnc rawRatEnc (pairBitEnc natEnc outerRawEnc) (f30RawFn m s.x.N s.x.k, rawP) =
      pairBitEnc rawRatEnc (pairBitEnc natEnc outerStEnc) (f30RawFn m s.x.N s.x.k, (m, s)) := rfl
  have b3 := hP3 rawP
  have p3 := hPow (pairBitEnc natEnc outerRawEnc rawP).length d3 (by rw [hPairRawP]; omega) (by dsimp only [D]; omega)
  have b4 := hP4 rawP
  have p4 := hPow (pairBitEnc natEnc outerRawEnc rawP).length d4 (by rw [hPairRawP]; omega) (by dsimp only [D]; omega)
  have b5 := hP5 rawP
  have p5 := hPow (pairBitEnc natEnc outerRawEnc rawP).length d5 (by rw [hPairRawP]; omega) (by dsimp only [D]; omega)
  have b6 := hP6 (f30RawFn m s.x.N s.x.k, rawP)
  have p6 := hPow (pairBitEnc rawRatEnc (pairBitEnc natEnc outerRawEnc) (f30RawFn m s.x.N s.x.k, rawP)).length d6
    (by rw [hPairFRawP]; omega) (by dsimp only [D]; omega)
  have hIdP : (TM2Spec.id (pairBitEnc natEnc outerStEnc)).timeOf (m, s) ≤ 4 * (500 * M) + 10 ∧
      (TM2Spec.id (pairBitEnc natEnc outerStEnc)).spaceOf (m, s) ≤ 1500 * M + 10 := by
    have ht := tm2Spec_id_timeOf (pairBitEnc natEnc outerStEnc) (m, s)
    have hs := tm2Spec_id_spaceOf (pairBitEnc natEnc outerStEnc) (m, s); omega
  have hTS : (tmOuterCheckMStar O).timeOf (m, s) ≤
      16 * E + 16 * (C3 * (3000 ^ D * M ^ D)) + 16 * (C4 * (3000 ^ D * M ^ D)) +
      16 * (C5 * (3000 ^ D * M ^ D)) + 16 * (C6 * (3000 ^ D * M ^ D)) + 200000 * M ∧
      (tmOuterCheckMStar O).spaceOf (m, s) ≤
      U.C_sp * M ^ D + C3 * (3000 ^ D * M ^ D) + C4 * (3000 ^ D * M ^ D) +
      C5 * (3000 ^ D * M ^ D) + C6 * (3000 ^ D * M ^ D) + 20000 * M := by
    unfold tmOuterCheckMStar; dsimp only
    let toPairRaw : ℕ × OuterSt C₀ → ℕ × OuterRaw := fun p => (p.1, (p.2.T₀, ((p.2.x.N, p.2.x.k), p.2.F₀)))
    let toQ : ℕ × OuterSt C₀ → F30Query := fun p => mkF30Query p.2.x p.1
    let mQ : TM2Spec (pairBitEnc natEnc outerStEnc) f30QueryEnc toQ :=
      tmReencOut (tmComap (ea' := pairBitEnc natEnc outerStEnc) ptmOuterToF30Q.spec toPairRaw (fun _ => rfl)) toQ (fun _ => rfl)
    let mEvalF := TM2Spec.comp mQ (tmEvalF30 O)
    let mNext : TM2Spec (pairBitEnc natEnc outerStEnc) (sumBitEnc outerRawEnc natEnc)
        (fun p => .inl (p.1 + 1, ((p.2.x.N, p.2.x.k), f30RawFn p.1 p.2.x.N p.2.x.k))) :=
      tmReencOut (ec := sumBitEnc outerRawEnc natEnc)
        (TM2Spec.comp (TM2Spec.pair mEvalF (TM2Spec.id (pairBitEnc natEnc outerStEnc)))
          (tmComap (ea' := pairBitEnc rawRatEnc (pairBitEnc natEnc outerStEnc))
            ptmOuterPackNext.spec (fun q : RawRat × (ℕ × OuterSt C₀) => (q.1, toPairRaw q.2)) (fun _ => rfl)))
        (fun p => .inl (p.1 + 1, ((p.2.x.N, p.2.x.k), f30RawFn p.1 p.2.x.N p.2.x.k)))
        (fun p => by dsimp only [toPairRaw, toQ, mkF30Query])
    have hEvalFTS := ArithSubroutines.comp_ts mQ (tmEvalF30 O) (m, s)
      (by dsimp only [mQ, tmReencOut, tmComap]
          exact ⟨le_trans b5.1 (Nat.mul_le_mul_left C5 p5), le_trans b5.2 (Nat.mul_le_mul_left C5 p5)⟩)
      hEvalTS
    have hPairFTS := ArithSubroutines.pair_ts mEvalF (TM2Spec.id (pairBitEnc natEnc outerStEnc)) (m, s) hEvalFTS hIdP
    have hNextTS0 := ArithSubroutines.comp_ts (TM2Spec.pair mEvalF (TM2Spec.id (pairBitEnc natEnc outerStEnc)))
      (tmComap (ea' := pairBitEnc rawRatEnc (pairBitEnc natEnc outerStEnc))
        ptmOuterPackNext.spec (fun q : RawRat × (ℕ × OuterSt C₀) => (q.1, toPairRaw q.2)) (fun _ => rfl))
      (m, s) hPairFTS
      (by dsimp only [tmComap]
          exact ⟨le_trans b6.1 (Nat.mul_le_mul_left C6 p6), le_trans b6.2 (Nat.mul_le_mul_left C6 p6)⟩)
    have hBrTS := cond_ts_both
      (tmComap (ea' := pairBitEnc natEnc outerStEnc) ptmOuterTestPrime.spec toPairRaw (fun _ => rfl))
      (tmComap (ea' := pairBitEnc natEnc outerStEnc) ptmOuterHalt.spec toPairRaw (fun _ => rfl))
      mNext (m, s)
      (by dsimp only [tmComap]; exact ⟨le_trans b3.1 (Nat.mul_le_mul_left C3 p3), le_trans b3.2 (Nat.mul_le_mul_left C3 p3)⟩)
      (by dsimp only [tmComap]; exact ⟨le_trans b4.1 (Nat.mul_le_mul_left C4 p4), le_trans b4.2 (Nat.mul_le_mul_left C4 p4)⟩)
      (by dsimp only [mNext, tmReencOut]; exact hNextTS0)
    dsimp only [toPairRaw, toQ, mkF30Query, boolBitEnc, List.length_singleton] at hQL hBrTS
    have hOutIf : (sumBitEnc outerRawEnc natEnc (if decide m.Prime then Sum.inr m
        else Sum.inl (m + 1, ((s.x.N, s.x.k), f30RawFn m s.x.N s.x.k)))).length ≤ 500 * M := by
      split_ifs
      · exact hOutInr
      · exact hOutInl
    exact ⟨hBrTS.1.trans (by omega), hBrTS.2.trans (by omega)⟩
  have hCM : C * M ^ D = 10 ^ 5 * (U.C_sp * M ^ D) +
      10 ^ 5 * (C3 * (3000 ^ D * M ^ D)) + 10 ^ 5 * (C4 * (3000 ^ D * M ^ D)) +
      10 ^ 5 * (C5 * (3000 ^ D * M ^ D)) + 10 ^ 5 * (C6 * (3000 ^ D * M ^ D)) +
      10 ^ 6 * (3000 ^ D * M ^ D) + 10 ^ 8 * M ^ D := by dsimp only [C]; ring
  have hCME : C * M ^ D * E = 10 ^ 5 * (U.C_sp * M ^ D * E) +
      10 ^ 5 * (C3 * (3000 ^ D * M ^ D) * E) + 10 ^ 5 * (C4 * (3000 ^ D * M ^ D) * E) +
      10 ^ 5 * (C5 * (3000 ^ D * M ^ D) * E) + 10 ^ 5 * (C6 * (3000 ^ D * M ^ D) * E) +
      10 ^ 6 * (3000 ^ D * M ^ D * E) + 10 ^ 8 * (M ^ D * E) := by rw [hCM]; ring
  have hS3 : C3 * (3000 ^ D * M ^ D) ≤ C3 * (3000 ^ D * M ^ D) * E := Nat.le_mul_of_pos_right _ hE1
  have hS4 : C4 * (3000 ^ D * M ^ D) ≤ C4 * (3000 ^ D * M ^ D) * E := Nat.le_mul_of_pos_right _ hE1
  have hS5 : C5 * (3000 ^ D * M ^ D) ≤ C5 * (3000 ^ D * M ^ D) * E := Nat.le_mul_of_pos_right _ hE1
  have hS6 : C6 * (3000 ^ D * M ^ D) ≤ C6 * (3000 ^ D * M ^ D) * E := Nat.le_mul_of_pos_right _ hE1
  have hSM : M ≤ M ^ D * E := le_trans hMD (Nat.le_mul_of_pos_right _ hE1)
  have hSE : E ≤ M ^ D * E := Nat.le_mul_of_pos_left E (Nat.one_le_pow _ _ hM1)
  exact ⟨by omega, by omega⟩

/-- One outer iteration of Paper Algorithm 3 on `FinTM2`. -/
noncomputable def tmOuterStep (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    TM2Spec (outerStEnc (C₀ := Classical.choose hL))
      (sumBitEnc (outerStEnc (C₀ := Classical.choose hL)) natEnc)
      (outerStepFn (Classical.choose_spec hL).2) :=
  let mWithM := TM2Spec.pair (tmOuterFindMStar hL O) (TM2Spec.id outerStEnc)
  tmReencOut (TM2Spec.comp mWithM (tmOuterCheckMStar O)) (outerStepFn (Classical.choose_spec hL).2) (fun s => by
    dsimp only [outerStepFn, outerNext]
    by_cases hpr : (outerMStar s).Prime
    · simp [hpr, sumBitEnc]
    · simp [hpr, sumBitEnc, outerStEnc, outerRawEnc])
attribute [irreducible] tmOuterStep

theorem tmOuterStep_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ s : OuterSt (Classical.choose hL),
      (tmOuterStep hL O).timeOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d * evalTimeNat (evalF30Uniform hL O).C_eval s.x ∧
      (tmOuterStep hL O).spaceOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  have hC₀ := Classical.choose_spec hL
  obtain ⟨Cf, df, _, hFind⟩ := tmOuterFindMStar_cost hL O
  obtain ⟨Cc, dc, _, hChk⟩ := tmOuterCheckMStar_cost hL O
  let D := max df dc + 2
  let C := 1000 * (Cf + Cc + 1000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s => ?_⟩
  set M := apMMax (Classical.choose hL) s.x
  set E := evalTimeNat (evalF30Uniform hL O).C_eval s.x
  have hM10 : 10 ≤ M := (apMMax_ge _ s.x).1
  have hM1 : 1 ≤ M := by omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hSL : (outerStEnc s).length ≤ 400 * M := outerStEnc_len hC₀.2 s
  have hMStarLe : outerMStar s ≤ 2 * leastPrimeOfInput s.x := by have := (outerMStar_props s).2.1; omega
  have hMStarL : (natEnc (outerMStar s)).length ≤ M := by
    have := natEnc_len_le_apMMax (T := outerMStar s) hC₀.2 hMStarLe; unfold M apMMax; omega
  have hPairML : (pairBitEnc natEnc outerStEnc (outerMStar s, s)).length ≤ 500 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (sumBitEnc outerRawEnc natEnc (if decide (outerMStar s).Prime then .inr (outerMStar s)
      else .inl (outerMStar s + 1, ((s.x.N, s.x.k), f30RawFn (outerMStar s) s.x.N s.x.k)))).length ≤ 500 * M := by
    split_ifs
    · simp only [sumBitEnc, List.length_cons]; omega
    · simp only [sumBitEnc, List.length_cons, outerRawEnc]
      rw [pairBitEnc_length, pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only
      have hM1L : (natEnc (outerMStar s + 1)).length ≤ M + 1 := by
        have := natEnc_length_add_le (outerMStar s) 1
        have h1 : (natEnc 1).length = 1 := by decide
        omega
      have hFL : (rawRatEnc (f30RawFn (outerMStar s) s.x.N s.x.k)).length ≤ 300 * M := f30RawFn_len_le_apMMax hC₀.2 hMStarLe
      have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
      have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
      have hMx := (apMMax_ge (Classical.choose hL) s.x).2; omega
  have hMD : M ≤ M ^ D := by
    have h1 : 1 ≤ D := by dsimp only [D]; omega
    simpa [pow_one] using Nat.pow_le_pow_right hM1 h1
  have hCfM : Cf * M ^ df ≤ Cf * M ^ D := Nat.mul_le_mul_left Cf (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hCcM : Cc * M ^ dc ≤ Cc * M ^ D := Nat.mul_le_mul_left Cc (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hIdS : (TM2Spec.id outerStEnc).timeOf s ≤ 4 * (400 * M) + 10 ∧
      (TM2Spec.id outerStEnc).spaceOf s ≤ 1200 * M + 10 := by
    have ht := tm2Spec_id_timeOf outerStEnc s; have hs := tm2Spec_id_spaceOf outerStEnc s; omega
  unfold tmOuterStep; dsimp only [tmReencOut]
  have hPairTS := ArithSubroutines.pair_ts (tmOuterFindMStar hL O) (TM2Spec.id outerStEnc) s
    ⟨le_trans (hFind s).1 (Nat.mul_le_mul_right E hCfM), le_trans (hFind s).2 hCfM⟩ hIdS
  have hCompTS := ArithSubroutines.comp_ts (TM2Spec.pair (tmOuterFindMStar hL O) (TM2Spec.id outerStEnc))
    (tmOuterCheckMStar O) s hPairTS
    ⟨le_trans (hChk s (outerMStar s) hMStarLe).1 (Nat.mul_le_mul_right E hCcM),
     le_trans (hChk s (outerMStar s) hMStarLe).2 hCcM⟩
  dsimp only at hCompTS
  have hCM : C * M ^ D = 1000 * (Cf * M ^ D) + 1000 * (Cc * M ^ D) + 10 ^ 6 * M ^ D := by dsimp only [C]; ring
  have hCME : C * M ^ D * E = 1000 * (Cf * M ^ D * E) + 1000 * (Cc * M ^ D * E) + 10 ^ 6 * (M ^ D * E) := by rw [hCM]; ring
  have hSM : M ≤ M ^ D * E := le_trans hMD (Nat.le_mul_of_pos_right _ hE1)
  exact ⟨hCompTS.1.trans (by omega), hCompTS.2.trans (by omega)⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
