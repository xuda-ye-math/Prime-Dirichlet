import PrimeDirichletTM2.ArithSubroutines.Transcendentals.PiAndLogSpec

/-!
# `FinTM2` Realizations of `π`, `log 2`, `log (3/2)`, and `log m` (`Transcendentals.PiAndLog`)

Re-exports all analytic definitions and certified `≤ 2^(-B)` error bounds from
`Transcendentals.PiAndLogSpec` and provides `[irreducible]` `FinTM2` machines with
explicit polynomial time and linear space bounds:
- `tmFixedConstSeries`, `tmFixedConstSeries_cost`
- `tmLog2Fixed`, `tmLog2Fixed_cost` (`O((B + 1)^3)` time, `O(B + 1)` space)
- `tmLogThreeHalvesFixed`, `tmLogThreeHalvesFixed_cost` (`O((B + 1)^3)` time, `O(B + 1)` space)
- `tmPiFixed`, `tmPiFixed_cost` (`O((B + 1)^3)` time, `O(B + 1)` space)
- `tmLogSmallFixed`, `tmLogSmallFixed_cost` (`O((B + |m| + 1)^3)` time, `O(B + |m| + 1)` space)
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Shared Combinator Cost Lemmas & `tmFixedConstSeries` -/

lemma comp_ts_big {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {X Y c₁ c₂ s₁ s₂ cT cS : ℕ}
    (h1 : M₁.timeOf a ≤ c₁ * X + c₁ ∧ M₁.spaceOf a ≤ s₁ * Y + s₁)
    (h2 : M₂.timeOf (f a) ≤ c₂ * X + c₂ ∧ M₂.spaceOf (f a) ≤ s₂ * Y + s₂)
    (hlT : 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ≤ 2000 * X + 2000)
    (hlS : 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 ≤ 1000 * Y + 1000)
    (hT : 2 * c₁ + 2 * c₂ + 2000 ≤ cT) (hS : s₁ + s₂ + 1000 ≤ cS) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ cT * X + cT ∧ (TM2Spec.comp M₁ M₂).spaceOf a ≤ cS * Y + cS := by
  have hc := comp_ts M₁ M₂ a h1 h2
  have hTX := Nat.mul_le_mul_right X hT; have hSY := Nat.mul_le_mul_right Y hS
  have heT : (2 * c₁ + 2 * c₂ + 2000) * X = 2 * (c₁ * X) + 2 * (c₂ * X) + 2000 * X := by ring
  have heS : (s₁ + s₂ + 1000) * Y = s₁ * Y + s₂ * Y + 1000 * Y := by ring
  have hreT : ∀ p q r s t u : ℕ, p + q + r + s + t + u = p + q + (r + s + t + u) := fun _ _ _ _ _ _ => by ring
  have hreS : ∀ p q r s t u : ℕ, p + q + r + s + t + u = p + q + (r + s + t + u) := fun _ _ _ _ _ _ => by ring
  constructor
  · refine le_trans hc.1 ?_; rw [hreT]
    have hsum : 2 * (c₁ * X + c₁) + 2 * (c₂ * X + c₂) + (2000 * X + 2000) =
        (2 * (c₁ * X) + 2 * (c₂ * X) + 2000 * X) + (2 * c₁ + 2 * c₂ + 2000) := by ring
    exact le_trans (Nat.add_le_add_left hlT _) (by rw [hsum, ← heT]; exact Nat.add_le_add hTX hT)
  · refine le_trans hc.2 ?_; rw [hreS]
    have hsum : (s₁ * Y + s₁) + (s₂ * Y + s₂) + (1000 * Y + 1000) =
        (s₁ * Y + s₂ * Y + 1000 * Y) + (s₁ + s₂ + 1000) := by ring
    exact le_trans (Nat.add_le_add_left hlS _) (by rw [hsum, ← heS]; exact Nat.add_le_add hSY hS)

lemma pair_ts_big {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {X Y c₁ c₂ s₁ s₂ cT cS : ℕ}
    (h1 : M₁.timeOf a ≤ c₁ * X + c₁ ∧ M₁.spaceOf a ≤ s₁ * Y + s₁)
    (h2 : M₂.timeOf a ≤ c₂ * X + c₂ ∧ M₂.spaceOf a ≤ s₂ * Y + s₂)
    (hlT : 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ≤ 2000 * X + 2000)
    (hlS : 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 ≤ 1000 * Y + 1000)
    (hT : 2 * c₁ + 2 * c₂ + 2000 ≤ cT) (hS : s₁ + s₂ + 1000 ≤ cS) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ cT * X + cT ∧ (TM2Spec.pair M₁ M₂).spaceOf a ≤ cS * Y + cS := by
  have hc := pair_ts M₁ M₂ a h1 h2
  have hTX := Nat.mul_le_mul_right X hT; have hSY := Nat.mul_le_mul_right Y hS
  have heT : (2 * c₁ + 2 * c₂ + 2000) * X = 2 * (c₁ * X) + 2 * (c₂ * X) + 2000 * X := by ring
  have heS : (s₁ + s₂ + 1000) * Y = s₁ * Y + s₂ * Y + 1000 * Y := by ring
  have hreT : ∀ p q r s t u : ℕ, p + q + r + s + t + u = p + q + (r + s + t + u) := fun _ _ _ _ _ _ => by ring
  have hreS : ∀ p q r s t u : ℕ, p + q + r + s + t + u = p + q + (r + s + t + u) := fun _ _ _ _ _ _ => by ring
  constructor
  · refine le_trans hc.1 ?_; rw [hreT]
    have hsum : 2 * (c₁ * X + c₁) + 2 * (c₂ * X + c₂) + (2000 * X + 2000) =
        (2 * (c₁ * X) + 2 * (c₂ * X) + 2000 * X) + (2 * c₁ + 2 * c₂ + 2000) := by ring
    exact le_trans (Nat.add_le_add_left hlT _) (by rw [hsum, ← heT]; exact Nat.add_le_add hTX hT)
  · refine le_trans hc.2 ?_; rw [hreS]
    have hsum : (s₁ * Y + s₁) + (s₂ * Y + s₂) + (1000 * Y + 1000) =
        (s₁ * Y + s₂ * Y + 1000 * Y) + (s₁ + s₂ + 1000) := by ring
    exact le_trans (Nat.add_le_add_left hlS _) (by rw [hsum, ← heS]; exact Nat.add_le_add hSY hS)

lemma scale_cube_le {a c K C1 C2 N : ℕ} (h : a ≤ K * N)
    (h1 : C1 * K ^ 3 ≤ C2) (h2 : c ≤ C2) :
    C1 * a ^ 3 + c ≤ C2 * N ^ 3 + C2 := by
  have hcu : a ^ 3 ≤ K ^ 3 * N ^ 3 := by
    have := Nat.pow_le_pow_left h 3; rwa [mul_pow] at this
  refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left C1 hcu) ?_) h2
  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) h1

lemma scale_sq_to_cube_le {a c K C1 C2 N : ℕ} (hN : 1 ≤ N) (h : a ≤ K * N)
    (h1 : C1 * K ^ 2 ≤ C2) (h2 : c ≤ C2) :
    C1 * a ^ 2 + c ≤ C2 * N ^ 3 + C2 := by
  have hsq : a ^ 2 ≤ K ^ 2 * N ^ 2 := by
    have := Nat.pow_le_pow_left h 2; rwa [mul_pow] at this
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN
  refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left C1 (le_trans hsq (Nat.mul_le_mul_left _ hNcu))) ?_) h2
  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) h1

lemma scale_lin_le {a c K C1 C2 N : ℕ} (h : a ≤ K * N)
    (h1 : C1 * K ≤ C2) (h2 : c ≤ C2) :
    C1 * a + c ≤ C2 * N + C2 := by
  refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left C1 h) ?_) h2
  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right N h1

private noncomputable def tmFixedConstIn (numMul denDiv dStep dInit d0 : ℕ) :
    TM2Spec nat2Enc ratGeomInEnc
      (fun p : ℕ × ℕ => ((numMul, (denDiv, dStep)), (2 ^ p.1 / dInit, (d0, p.2)))) :=
  let mC1 := TM2Spec.const nat2Enc nat3Enc (numMul, (denDiv, dStep))
  let mPow0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmTwoPow) (tmNatDivConst dInit)
  let mD0K := TM2Spec.pair (TM2Spec.const nat2Enc natEnc d0) (TM2Spec.snd natEnc natEnc)
  TM2Spec.pair mC1 (TM2Spec.pair mPow0 mD0K)

private lemma tmFixedConstIn_cost (numMul denDiv dStep dInit d0 : ℕ) (p : ℕ × ℕ) :
    let C := (natEnc numMul).length + (natEnc denDiv).length + (natEnc dStep).length +
      (natEnc dInit).length + (natEnc d0).length + 1
    let M := p.1 + p.2 + C + 2
    (tmFixedConstIn numMul denDiv dStep dInit d0).timeOf p ≤ 3 * 10 ^ 10 * M ^ 3 + 3 * 10 ^ 10 ∧
    (tmFixedConstIn numMul denDiv dStep dInit d0).spaceOf p ≤ 5 * 10 ^ 5 * M + 5 * 10 ^ 5 := by
  intro C M
  rcases p with ⟨B', K⟩
  dsimp only [tmFixedConstIn]
  have hB'L : (natEnc B').length ≤ B' := natEnc_length_le_self B'
  have hKL : (natEnc K).length ≤ K := natEnc_length_le_self K
  have hM1 : 1 ≤ M := by omega
  have hMsq : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left M hM1
  have hMcu : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM_cu : M ≤ M ^ 3 := le_trans hMsq hMcu
  have hPowL : (natEnc (2 ^ B')).length ≤ B' + 1 := natEnc_length_two_pow_le B'
  have hPow0L : (natEnc (2 ^ B' / dInit)).length ≤ B' + 1 := le_trans (natEnc_length_div_le _ _) hPowL
  have hC1L : (nat3Enc (numMul, (denDiv, dStep))).length ≤ 4 * C + 4 := by rw [nat3Enc_len]; dsimp only; omega
  have hpL : (nat2Enc (B', K)).length ≤ 3 * M + 2 := by rw [nat2Enc_len]; dsimp only; omega
  have hD0KL : (nat2Enc (d0, K)).length ≤ 3 * M + 2 := by rw [nat2Enc_len]; dsimp only; omega
  have hR3L : (nat3Enc (2 ^ B' / dInit, (d0, K))).length ≤ 6 * M + 6 := by rw [nat3Enc_len]; dsimp only; omega
  have hL_tp_t : 4 * (nat2Enc (B', K)).length + 4 * (natEnc B').length + 4 * (natEnc (2 ^ B')).length + 18 ≤
      2000 * M ^ 3 + 2000 := by omega
  have hL_tp_s : 2 * (nat2Enc (B', K)).length + (natEnc B').length + 2 * (natEnc (2 ^ B')).length + 1 ≤
      1000 * M + 1000 := by omega
  have hL_dv_t : 4 * (nat2Enc (B', K)).length + 4 * (natEnc (2 ^ B')).length +
      4 * (natEnc (2 ^ B' / dInit)).length + 18 ≤ 2000 * M ^ 3 + 2000 := by omega
  have hL_dv_s : 2 * (nat2Enc (B', K)).length + (natEnc (2 ^ B')).length +
      2 * (natEnc (2 ^ B' / dInit)).length + 1 ≤ 1000 * M + 1000 := by omega
  have hL_r3_t : 6 * (nat2Enc (B', K)).length + 4 * (natEnc (2 ^ B' / dInit)).length +
      4 * (nat2Enc (d0, K)).length + 22 ≤ 2000 * M ^ 3 + 2000 := by omega
  have hL_r3_s : 3 * (nat2Enc (B', K)).length + 3 * (natEnc (2 ^ B' / dInit)).length +
      2 * (nat2Enc (d0, K)).length + 3 ≤ 1000 * M + 1000 := by omega
  have hL_in_t : 6 * (nat2Enc (B', K)).length + 4 * (nat3Enc (numMul, (denDiv, dStep))).length +
      4 * (nat3Enc (2 ^ B' / dInit, (d0, K))).length + 22 ≤ 2000 * M ^ 3 + 2000 := by omega
  have hL_in_s : 3 * (nat2Enc (B', K)).length + 3 * (nat3Enc (numMul, (denDiv, dStep))).length +
      2 * (nat3Enc (2 ^ B' / dInit, (d0, K))).length + 3 ≤ 1000 * M + 1000 := by omega
  have hFst : (TM2Spec.fst natEnc natEnc).timeOf (B', K) ≤ 20 * M ^ 3 + 20 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf (B', K) ≤ 20 * M + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
  have hSnd : (TM2Spec.snd natEnc natEnc).timeOf (B', K) ≤ 20 * M ^ 3 + 20 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf (B', K) ≤ 20 * M + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
  have hD0C : (TM2Spec.const nat2Enc natEnc d0).timeOf (B', K) ≤ 20 * M ^ 3 + 20 ∧
      (TM2Spec.const nat2Enc natEnc d0).spaceOf (B', K) ≤ 20 * M + 20 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
  have hC1 : (TM2Spec.const nat2Enc nat3Enc (numMul, (denDiv, dStep))).timeOf (B', K) ≤ 30 * M ^ 3 + 30 ∧
      (TM2Spec.const nat2Enc nat3Enc (numMul, (denDiv, dStep))).spaceOf (B', K) ≤ 30 * M + 30 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
  have hD0K := pair_ts_big _ _ (B', K) hD0C hSnd (cT := 3000) (cS := 2000)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hTwo : tmTwoPow.timeOf B' ≤ 10 ^ 6 * M ^ 3 + 10 ^ 6 ∧ tmTwoPow.spaceOf B' ≤ 5000 * M + 5000 :=
    ⟨le_trans (tmTwoPow_cost B').1 (scale_sq_to_cube_le hM1 (K := 1) (by omega) (by norm_num) (by norm_num)),
     le_trans (tmTwoPow_cost B').2 (scale_lin_le (K := 1) (by omega) (by norm_num) (by norm_num))⟩
  have hTP := comp_ts_big _ tmTwoPow (B', K) hFst hTwo (cT := 3 * 10 ^ 6) (cS := 10 ^ 4)
    hL_tp_t hL_tp_s (by norm_num) (by norm_num)
  have hDivC : (tmNatDivConst dInit).timeOf (2 ^ B') ≤ 2 * 10 ^ 9 * M ^ 3 + 2 * 10 ^ 9 ∧
      (tmNatDivConst dInit).spaceOf (2 ^ B') ≤ 10 ^ 5 * M + 10 ^ 5 :=
    ⟨le_trans (tmNatDivConst_cost dInit (2 ^ B')).1
        (scale_sq_to_cube_le hM1 (K := 1) (by omega) (by norm_num) (by norm_num)),
     le_trans (tmNatDivConst_cost dInit (2 ^ B')).2
        (scale_lin_le (K := 1) (by omega) (by norm_num) (by norm_num))⟩
  have hPow0 := comp_ts_big _ (tmNatDivConst dInit) (B', K) hTP hDivC (cT := 5 * 10 ^ 9) (cS := 2 * 10 ^ 5)
    hL_dv_t hL_dv_s (by norm_num) (by norm_num)
  have hR3 := pair_ts_big _ _ (B', K) hPow0 hD0K (cT := 11 * 10 ^ 9) (cS := 3 * 10 ^ 5)
    hL_r3_t hL_r3_s (by norm_num) (by norm_num)
  exact pair_ts_big _ _ (B', K) hC1 hR3 (cT := 3 * 10 ^ 10) (cS := 5 * 10 ^ 5)
    hL_in_t hL_in_s (by norm_num) (by norm_num)

attribute [irreducible] tmFixedConstIn

/-- Generic `FinTM2` machine computing `fixedConstSeries numMul denDiv dStep dInit d0 B' K`
from `(B', K)` in `O((B' + K + C + 2)^3)` time and `O(B' + K + C + 2)` space. -/
noncomputable def tmFixedConstSeries (numMul denDiv dStep dInit d0 : ℕ) :
    TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => fixedConstSeries numMul denDiv dStep dInit d0 p.1 p.2) :=
  TM2Spec.comp (tmFixedConstIn numMul denDiv dStep dInit d0) tmRatGeomSum

theorem tmFixedConstSeries_cost (numMul denDiv dStep dInit d0 : ℕ) (p : ℕ × ℕ) :
    let C := (natEnc numMul).length + (natEnc denDiv).length + (natEnc dStep).length +
      (natEnc dInit).length + (natEnc d0).length + 1
    let M := p.1 + p.2 + C + 2
    (tmFixedConstSeries numMul denDiv dStep dInit d0).timeOf p ≤ 10 ^ 17 * M ^ 3 + 10 ^ 17 ∧
    (tmFixedConstSeries numMul denDiv dStep dInit d0).spaceOf p ≤ 10 ^ 8 * M + 10 ^ 8 := by
  intro C M
  rcases p with ⟨B', K⟩
  dsimp only [tmFixedConstSeries, fixedConstSeries]
  have hB'L : (natEnc B').length ≤ B' := natEnc_length_le_self B'
  have hKL : (natEnc K).length ≤ K := natEnc_length_le_self K
  have hM1 : 1 ≤ M := by omega
  have hMsq : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left M hM1
  have hMcu : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM_cu : M ≤ M ^ 3 := le_trans hMsq hMcu
  have hPow0L : (natEnc (2 ^ B' / dInit)).length ≤ B' + 1 :=
    le_trans (natEnc_length_div_le _ _) (natEnc_length_two_pow_le B')
  have hOutL : (natEnc (ratGeomSum numMul denDiv dStep (2 ^ B' / dInit) d0 K)).length ≤ 2 * M := by
    have h1 := natEnc_length_mono (ratGeomSum_le_mul numMul denDiv dStep (2 ^ B' / dInit) d0 K)
    have h2 := natEnc_length_mul_le K (2 ^ B' / dInit); omega
  have hpL : (nat2Enc (B', K)).length ≤ 3 * M + 2 := by rw [nat2Enc_len]; dsimp only; omega
  have hInEncL : (ratGeomInEnc ((numMul, (denDiv, dStep)), (2 ^ B' / dInit, (d0, K)))).length ≤
      15 * M + 12 := by
    simp only [ratGeomInEnc, pairBitEnc_length]; omega
  have hLt : 4 * (nat2Enc (B', K)).length +
      4 * (ratGeomInEnc ((numMul, (denDiv, dStep)), (2 ^ B' / dInit, (d0, K)))).length +
      4 * (natEnc (ratGeomSum numMul denDiv dStep (2 ^ B' / dInit) d0 K)).length + 18 ≤
      2000 * M ^ 3 + 2000 := by omega
  have hLs : 2 * (nat2Enc (B', K)).length +
      (ratGeomInEnc ((numMul, (denDiv, dStep)), (2 ^ B' / dInit, (d0, K)))).length +
      2 * (natEnc (ratGeomSum numMul denDiv dStep (2 ^ B' / dInit) d0 K)).length + 1 ≤
      1000 * M + 1000 := by omega
  have hWle : (natEnc numMul).length + (natEnc denDiv).length + (natEnc dStep).length +
      (natEnc (2 ^ B' / dInit)).length + (natEnc d0).length + (natEnc K).length + 1 ≤ M := by omega
  have hK1M : K + 1 ≤ M := by omega
  have hKM3 : (K + 1) * ((natEnc numMul).length + (natEnc denDiv).length + (natEnc dStep).length +
      (natEnc (2 ^ B' / dInit)).length + (natEnc d0).length + (natEnc K).length + 1) ^ 2 ≤ M ^ 3 := by
    calc _ ≤ M * M ^ 2 := Nat.mul_le_mul hK1M (Nat.pow_le_pow_left hWle 2)
      _ = M ^ 3 := by ring
  have hRG_raw := tmRatGeomSum_cost ((numMul, (denDiv, dStep)), (2 ^ B' / dInit, (d0, K)))
  dsimp only at hRG_raw
  have hRG : tmRatGeomSum.timeOf ((numMul, (denDiv, dStep)), (2 ^ B' / dInit, (d0, K))) ≤
        3 * 10 ^ 16 * M ^ 3 + 3 * 10 ^ 16 ∧
      tmRatGeomSum.spaceOf ((numMul, (denDiv, dStep)), (2 ^ B' / dInit, (d0, K))) ≤
        5 * 10 ^ 7 * M + 5 * 10 ^ 7 := by
    refine ⟨le_trans hRG_raw.1 ?_, le_trans hRG_raw.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hWle) le_rfl)⟩
    have h1 := Nat.mul_le_mul_left (10 ^ 16) hKM3
    have h2 := Nat.mul_le_mul_left (10 ^ 16) (le_trans hK1M hM_cu)
    have hre : 10 ^ 16 * M ^ 3 + 10 ^ 16 * M ^ 3 = 2 * 10 ^ 16 * M ^ 3 := (fun a x => by ring) (10 ^ 16) (M ^ 3)
    exact le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) (show 10 ^ 16 ≤ 3 * 10 ^ 16 by norm_num))
      (by rw [hre]; exact Nat.add_le_add (Nat.mul_le_mul_right (M ^ 3) (by norm_num)) le_rfl)
  exact comp_ts_big (tmFixedConstIn numMul denDiv dStep dInit d0) tmRatGeomSum (B', K)
    (tmFixedConstIn_cost numMul denDiv dStep dInit d0 (B', K)) hRG
    (cT := 10 ^ 17) (cS := 10 ^ 8) hLt hLs (by norm_num) (by norm_num)

attribute [irreducible] tmFixedConstSeries

/-! ## Section 2: `tmLog2Fixed`, `tmLogThreeHalvesFixed`, and `tmPiFixed` -/

lemma roundHalfUp_natAbs_le (u : ℤ) (s : ℕ) : (roundHalfUp u s).natAbs ≤ u.natAbs + 1 := by
  have h := roundHalfUp_abs_sub_le u s
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast (show 1 ≤ 2 ^ s from Nat.one_le_two_pow)
  have habs : |(roundHalfUp u s : ℝ)| ≤ |(u : ℝ)| + 1 / 2 := by
    have hdiv : |(u : ℝ) / (2 : ℝ) ^ s| ≤ |(u : ℝ)| := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ s by positivity)]
      exact div_le_self (abs_nonneg _) h2ge1
    linarith [abs_sub_abs_le_abs_sub (roundHalfUp u s : ℝ) ((u : ℝ) / (2 : ℝ) ^ s)]
  have hcast : ((roundHalfUp u s).natAbs : ℝ) ≤ (u.natAbs : ℝ) + 1 := by
    have h1 : ((roundHalfUp u s).natAbs : ℝ) = |(roundHalfUp u s : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have h2 : (u.natAbs : ℝ) = |(u : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    linarith
  exact_mod_cast hcast

private noncomputable def tmPrecPair : TM2Spec natEnc nat2Enc (fun B : ℕ => (2 * B + 20, B + 10)) :=
  let m1 := TM2Spec.comp tmNatShiftL1 (tmAddConst 20)
  let m2 := tmAddConst 10
  TM2Spec.pair m1 m2

private lemma tmPrecPair_cost (B : ℕ) :
    tmPrecPair.timeOf B ≤ 10 ^ 4 * (B + 1) + 10 ^ 4 ∧
    tmPrecPair.spaceOf B ≤ 2000 * (B + 1) + 2000 := by
  dsimp only [tmPrecPair]
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have h2BL : (natEnc (2 * B)).length ≤ B + 1 := le_trans (natEnc_length_two_mul_le B) (by omega)
  have h20L : (natEnc 20).length ≤ 5 := by decide
  have h10L : (natEnc 10).length ≤ 4 := by decide
  have hL1 : (natEnc (2 * B + 20)).length ≤ B + 7 := by have := natEnc_length_add_le (2 * B) 20; omega
  have hL2 : (natEnc (B + 10)).length ≤ B + 5 := by have := natEnc_length_add_le B 10; omega
  have hSh : tmNatShiftL1.timeOf B ≤ 20 * (B + 1) + 20 ∧ tmNatShiftL1.spaceOf B ≤ 20 * (B + 1) + 20 :=
    ⟨le_trans (tmNatShiftL1_timeOf_le B) (by omega), le_trans (tmNatShiftL1_spaceOf_le B) (by omega)⟩
  have hA20 : (tmAddConst 20).timeOf (2 * B) ≤ 200 * (B + 1) + 1200 ∧
      (tmAddConst 20).spaceOf (2 * B) ≤ 80 * (B + 1) + 400 :=
    ⟨le_trans (tmAddConst_cost 20 (2 * B)).1 (by omega), le_trans (tmAddConst_cost 20 (2 * B)).2 (by omega)⟩
  have hP1 := comp_ts _ (tmAddConst 20) B hSh hA20
  have hA10 : (tmAddConst 10).timeOf B ≤ 200 * (B + 1) + 1200 ∧
      (tmAddConst 10).spaceOf B ≤ 80 * (B + 1) + 400 :=
    ⟨le_trans (tmAddConst_cost 10 B).1 (by omega), le_trans (tmAddConst_cost 10 B).2 (by omega)⟩
  have hPr := pair_ts _ (tmAddConst 10) B hP1 hA10
  exact ⟨by omega, by omega⟩

attribute [irreducible] tmPrecPair

lemma fixedConstSeries_len_le (numMul denDiv dStep dInit d0 B : ℕ) :
    (natEnc (fixedConstSeries numMul denDiv dStep dInit d0 (2 * B + 20) (B + 10))).length ≤
      4 * (B + 1) + 30 := by
  dsimp only [fixedConstSeries]
  have h1 := natEnc_length_mono (ratGeomSum_le_mul numMul denDiv dStep (2 ^ (2 * B + 20) / dInit) d0 (B + 10))
  have h2 := natEnc_length_mul_le (B + 10) (2 ^ (2 * B + 20) / dInit)
  have h3 : (natEnc (2 ^ (2 * B + 20) / dInit)).length ≤ 2 * B + 21 :=
    le_trans (natEnc_length_div_le _ _) (natEnc_length_two_pow_le _)
  have h4 : (natEnc (B + 10)).length ≤ B + 10 := natEnc_length_le_self _
  omega

private noncomputable def tmStdSeriesInt (numMul denDiv dStep dInit d0 : ℕ) :
    TM2Spec natEnc intBitEnc
      (fun B : ℕ => (fixedConstSeries numMul denDiv dStep dInit d0 (2 * B + 20) (B + 10) : ℤ)) :=
  TM2Spec.comp (TM2Spec.comp tmPrecPair (tmFixedConstSeries numMul denDiv dStep dInit d0)) tmNatToInt

private lemma tmStdSeriesInt_cost (numMul denDiv dStep dInit d0 B : ℕ)
    (hC : (natEnc numMul).length + (natEnc denDiv).length + (natEnc dStep).length +
          (natEnc dInit).length + (natEnc d0).length + 1 ≤ 70) :
    (tmStdSeriesInt numMul denDiv dStep dInit d0).timeOf B ≤ 10 ^ 24 * (B + 1) ^ 3 + 10 ^ 24 ∧
    (tmStdSeriesInt numMul denDiv dStep dInit d0).spaceOf B ≤ 2 * 10 ^ 10 * (B + 1) + 2 * 10 ^ 10 := by
  dsimp only [tmStdSeriesInt]
  set N := B + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self B) (by omega)
  have hPPL : (nat2Enc (2 * B + 20, B + 10)).length ≤ 10 * N + 60 := by
    rw [nat2Enc_len]; dsimp only
    have := natEnc_length_le_self (2 * B + 20); have := natEnc_length_le_self (B + 10); omega
  set S := fixedConstSeries numMul denDiv dStep dInit d0 (2 * B + 20) (B + 10)
  have hSL : (natEnc S).length ≤ 4 * N + 30 := fixedConstSeries_len_le numMul denDiv dStep dInit d0 B
  have hIntSL : (intBitEnc (S : ℤ)).length ≤ 4 * N + 31 := by
    rw [intBitEnc_length, Int.natAbs_natCast]; omega
  have hL1t : 4 * (natEnc B).length + 4 * (nat2Enc (2 * B + 20, B + 10)).length + 4 * (natEnc S).length + 18 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hL1s : 2 * (natEnc B).length + (nat2Enc (2 * B + 20, B + 10)).length + 2 * (natEnc S).length + 1 ≤
      1000 * N + 1000 := by omega
  have hL2t : 4 * (natEnc B).length + 4 * (natEnc S).length + 4 * (intBitEnc (S : ℤ)).length + 18 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hL2s : 2 * (natEnc B).length + (natEnc S).length + 2 * (intBitEnc (S : ℤ)).length + 1 ≤
      1000 * N + 1000 := by omega
  have hToI : tmNatToInt.timeOf S ≤ 100 * N ^ 3 + 100 ∧ tmNatToInt.spaceOf S ≤ 100 * N + 100 :=
    ⟨le_trans (tmNatToInt_timeOf_le S) (by omega), le_trans (tmNatToInt_spaceOf_le S) (by omega)⟩
  have hPP : tmPrecPair.timeOf B ≤ 10 ^ 4 * N ^ 3 + 10 ^ 4 ∧ tmPrecPair.spaceOf B ≤ 2000 * N + 2000 :=
    ⟨le_trans (tmPrecPair_cost B).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmPrecPair_cost B).2⟩
  have hFCS_raw := tmFixedConstSeries_cost numMul denDiv dStep dInit d0 (2 * B + 20, B + 10)
  dsimp only at hFCS_raw
  have hMle : (2 * B + 20) + (B + 10) + ((natEnc numMul).length + (natEnc denDiv).length +
      (natEnc dStep).length + (natEnc dInit).length + (natEnc d0).length + 1) + 2 ≤ 102 * N := by omega
  have hFCS : (tmFixedConstSeries numMul denDiv dStep dInit d0).timeOf (2 * B + 20, B + 10) ≤
        2 * 10 ^ 23 * N ^ 3 + 2 * 10 ^ 23 ∧
      (tmFixedConstSeries numMul denDiv dStep dInit d0).spaceOf (2 * B + 20, B + 10) ≤
        11 * 10 ^ 9 * N + 11 * 10 ^ 9 :=
    ⟨le_trans hFCS_raw.1 (scale_cube_le hMle (by norm_num) (by norm_num)),
     le_trans hFCS_raw.2 (scale_lin_le hMle (by norm_num) (by norm_num))⟩
  have hSer := comp_ts_big _ (tmFixedConstSeries numMul denDiv dStep dInit d0) B hPP hFCS
    (cT := 45 * 10 ^ 22) (cS := 12 * 10 ^ 9) hL1t hL1s (by norm_num) (by norm_num)
  exact comp_ts_big _ tmNatToInt B hSer hToI (cT := 10 ^ 24) (cS := 2 * 10 ^ 10)
    hL2t hL2s (by norm_num) (by norm_num)

attribute [irreducible] tmStdSeriesInt

private noncomputable def tmRoundAtB20 {f : ℕ → ℤ} (M : TM2Spec natEnc intBitEnc f) :
    TM2Spec natEnc intBitEnc (fun B => roundHalfUp (f B) (B + 20)) :=
  TM2Spec.comp (TM2Spec.pair M (tmAddConst 20)) tmRoundHalfUp

private lemma tmRoundAtB20_cost {f : ℕ → ℤ} (M : TM2Spec natEnc intBitEnc f) (B : ℕ)
    {cM sM cT cS : ℕ}
    (hM : M.timeOf B ≤ cM * (B + 1) ^ 3 + cM ∧ M.spaceOf B ≤ sM * (B + 1) + sM)
    (hLen : (natEnc (f B).natAbs).length ≤ 10 * (B + 1) + 50)
    (hT : 4 * cM + 10 ^ 17 ≤ cT) (hS : sM + 10 ^ 9 ≤ cS) :
    (tmRoundAtB20 M).timeOf B ≤ cT * (B + 1) ^ 3 + cT ∧
    (tmRoundAtB20 M).spaceOf B ≤ cS * (B + 1) + cS := by
  dsimp only [tmRoundAtB20]
  set N := B + 1
  have hN1 : 1 ≤ N := by clear hM hT hS; omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self B) (by clear hM hT hS; omega)
  have h20L : (natEnc 20).length ≤ 5 := by decide
  have hB20L : (natEnc (B + 20)).length ≤ N + 6 := by
    have := natEnc_length_add_le B 20; clear hM hT hS; omega
  have hfL : (intBitEnc (f B)).length ≤ 10 * N + 51 := by rw [intBitEnc_length]; clear hM hT hS; omega
  have hPL : (pairBitEnc intBitEnc natEnc (f B, B + 20)).length ≤ 25 * N + 120 := by
    rw [pairBitEnc_length]; dsimp only; clear hM hT hS; omega
  have hOutL : (intBitEnc (roundHalfUp (f B) (B + 20))).length ≤ 12 * N + 60 := by
    rw [intBitEnc_length]
    have h1 := natEnc_length_mono (roundHalfUp_natAbs_le (f B) (B + 20))
    have h2 := natEnc_length_add_le (f B).natAbs 1
    have h1L : (natEnc 1).length = 1 := by decide
    clear hM hT hS; omega
  have hLpT : 6 * (natEnc B).length + 4 * (intBitEnc (f B)).length + 4 * (natEnc (B + 20)).length + 22 ≤
      2000 * N ^ 3 + 2000 := by clear hM hT hS; omega
  have hLpS : 3 * (natEnc B).length + 3 * (intBitEnc (f B)).length + 2 * (natEnc (B + 20)).length + 3 ≤
      1000 * N + 1000 := by clear hM hT hS; omega
  have hLcT : 4 * (natEnc B).length + 4 * (pairBitEnc intBitEnc natEnc (f B, B + 20)).length +
      4 * (intBitEnc (roundHalfUp (f B) (B + 20))).length + 18 ≤ 2000 * N ^ 3 + 2000 := by
    clear hM hT hS; omega
  have hLcS : 2 * (natEnc B).length + (pairBitEnc intBitEnc natEnc (f B, B + 20)).length +
      2 * (intBitEnc (roundHalfUp (f B) (B + 20))).length + 1 ≤ 1000 * N + 1000 := by
    clear hM hT hS; omega
  have hA20 : (tmAddConst 20).timeOf B ≤ 10 ^ 4 * N ^ 3 + 10 ^ 4 ∧
      (tmAddConst 20).spaceOf B ≤ 10 ^ 3 * N + 10 ^ 3 :=
    ⟨le_trans (tmAddConst_cost 20 B).1 (by clear hM hT hS; omega),
     le_trans (tmAddConst_cost 20 B).2 (by clear hM hT hS; omega)⟩
  have hPair := pair_ts_big M (tmAddConst 20) B hM hA20
    (cT := 2 * cM + 3 * 10 ^ 4) (cS := sM + 3000) hLpT hLpS (by clear hM hT hS; omega) (by clear hM hT hS; omega)
  have hRH_raw := tmRoundHalfUp_cost (f B, B + 20)
  dsimp only at hRH_raw
  have hRHL : (natEnc (f B).natAbs).length + (B + 20) + 1 ≤ 90 * N := by
    clear hM hT hS hPair hRH_raw; omega
  have hRH : tmRoundHalfUp.timeOf (f B, B + 20) ≤ 2 * 10 ^ 16 * N ^ 3 + 2 * 10 ^ 16 ∧
      tmRoundHalfUp.spaceOf (f B, B + 20) ≤ 5 * 10 ^ 8 * N + 5 * 10 ^ 8 :=
    ⟨le_trans hRH_raw.1 (scale_sq_to_cube_le hN1 hRHL (by norm_num) (by norm_num)),
     le_trans hRH_raw.2 (scale_lin_le hRHL (by norm_num) (by norm_num))⟩
  have hTfin : 2 * (2 * cM + 3 * 10 ^ 4) + 2 * (2 * 10 ^ 16) + 2000 ≤ cT := by
    have h1 : ∀ x a b c : ℕ, 2 * (2 * x + a) + b + c = 4 * x + (2 * a + b + c) := fun _ _ _ _ => by ring
    rw [h1]; exact le_trans (Nat.add_le_add_left (by norm_num) _) hT
  have hSfin : sM + 3000 + 5 * 10 ^ 8 + 1000 ≤ cS := by
    have h1 : ∀ x a b c : ℕ, x + a + b + c = x + (a + b + c) := fun _ _ _ _ => by ring
    rw [h1]; exact le_trans (Nat.add_le_add_left (by norm_num) _) hS
  exact comp_ts_big _ tmRoundHalfUp B hPair hRH (cT := cT) (cS := cS) hLcT hLcS hTfin hSfin

attribute [irreducible] tmRoundAtB20

private noncomputable def tmLogConstRaw (denDiv dInit : ℕ) :
    TM2Spec natEnc intBitEnc
      (fun B : ℕ => ((2 * fixedConstSeries 1 denDiv 2 dInit 1 (2 * B + 20) (B + 10) : ℕ) : ℤ)) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.comp tmPrecPair (tmFixedConstSeries 1 denDiv 2 dInit 1))
    tmNatShiftL1) tmNatToInt

private lemma tmLogConstRaw_cost (denDiv dInit B : ℕ)
    (hC : (natEnc 1).length + (natEnc denDiv).length + (natEnc 2).length +
          (natEnc dInit).length + (natEnc 1).length + 1 ≤ 70) :
    (tmLogConstRaw denDiv dInit).timeOf B ≤ 2 * 10 ^ 24 * (B + 1) ^ 3 + 2 * 10 ^ 24 ∧
    (tmLogConstRaw denDiv dInit).spaceOf B ≤ 2 * 10 ^ 10 * (B + 1) + 2 * 10 ^ 10 := by
  dsimp only [tmLogConstRaw]
  set N := B + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self B) (by omega)
  have hPPL : (nat2Enc (2 * B + 20, B + 10)).length ≤ 10 * N + 60 := by
    rw [nat2Enc_len]; dsimp only
    have := natEnc_length_le_self (2 * B + 20); have := natEnc_length_le_self (B + 10); omega
  set S := fixedConstSeries 1 denDiv 2 dInit 1 (2 * B + 20) (B + 10)
  have hSL : (natEnc S).length ≤ 4 * N + 30 := fixedConstSeries_len_le 1 denDiv 2 dInit 1 B
  have h2SL : (natEnc (2 * S)).length ≤ 4 * N + 31 := le_trans (natEnc_length_two_mul_le S) (by omega)
  have hInt2SL : (intBitEnc ((2 * S : ℕ) : ℤ)).length ≤ 4 * N + 32 := by
    rw [intBitEnc_length, Int.natAbs_natCast]; omega
  have hL1t : 4 * (natEnc B).length + 4 * (nat2Enc (2 * B + 20, B + 10)).length + 4 * (natEnc S).length + 18 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hL1s : 2 * (natEnc B).length + (nat2Enc (2 * B + 20, B + 10)).length + 2 * (natEnc S).length + 1 ≤
      1000 * N + 1000 := by omega
  have hL2t : 4 * (natEnc B).length + 4 * (natEnc S).length + 4 * (natEnc (2 * S)).length + 18 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hL2s : 2 * (natEnc B).length + (natEnc S).length + 2 * (natEnc (2 * S)).length + 1 ≤
      1000 * N + 1000 := by omega
  have hL3t : 4 * (natEnc B).length + 4 * (natEnc (2 * S)).length + 4 * (intBitEnc ((2 * S : ℕ) : ℤ)).length + 18 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hL3s : 2 * (natEnc B).length + (natEnc (2 * S)).length + 2 * (intBitEnc ((2 * S : ℕ) : ℤ)).length + 1 ≤
      1000 * N + 1000 := by omega
  have hSh : tmNatShiftL1.timeOf S ≤ 200 * N ^ 3 + 500 ∧ tmNatShiftL1.spaceOf S ≤ 200 * N + 500 :=
    ⟨le_trans (tmNatShiftL1_timeOf_le S) (by omega), le_trans (tmNatShiftL1_spaceOf_le S) (by omega)⟩
  have hSh2 : tmNatShiftL1.timeOf S ≤ 500 * N ^ 3 + 500 ∧ tmNatShiftL1.spaceOf S ≤ 500 * N + 500 :=
    ⟨le_trans hSh.1 (by omega), le_trans hSh.2 (by omega)⟩
  have hToI : tmNatToInt.timeOf (2 * S) ≤ 500 * N ^ 3 + 500 ∧ tmNatToInt.spaceOf (2 * S) ≤ 500 * N + 500 :=
    ⟨le_trans (tmNatToInt_timeOf_le (2 * S)) (by omega), le_trans (tmNatToInt_spaceOf_le (2 * S)) (by omega)⟩
  have hPP : tmPrecPair.timeOf B ≤ 10 ^ 4 * N ^ 3 + 10 ^ 4 ∧ tmPrecPair.spaceOf B ≤ 2000 * N + 2000 :=
    ⟨le_trans (tmPrecPair_cost B).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmPrecPair_cost B).2⟩
  have hFCS_raw := tmFixedConstSeries_cost 1 denDiv 2 dInit 1 (2 * B + 20, B + 10)
  dsimp only at hFCS_raw
  have hMle : (2 * B + 20) + (B + 10) + ((natEnc 1).length + (natEnc denDiv).length +
      (natEnc 2).length + (natEnc dInit).length + (natEnc 1).length + 1) + 2 ≤ 102 * N := by omega
  have hFCS : (tmFixedConstSeries 1 denDiv 2 dInit 1).timeOf (2 * B + 20, B + 10) ≤
        2 * 10 ^ 23 * N ^ 3 + 2 * 10 ^ 23 ∧
      (tmFixedConstSeries 1 denDiv 2 dInit 1).spaceOf (2 * B + 20, B + 10) ≤
        11 * 10 ^ 9 * N + 11 * 10 ^ 9 :=
    ⟨le_trans hFCS_raw.1 (scale_cube_le hMle (by norm_num) (by norm_num)),
     le_trans hFCS_raw.2 (scale_lin_le hMle (by norm_num) (by norm_num))⟩
  have h1 := comp_ts_big _ (tmFixedConstSeries 1 denDiv 2 dInit 1) B hPP hFCS
    (cT := 45 * 10 ^ 22) (cS := 12 * 10 ^ 9) hL1t hL1s (by norm_num) (by norm_num)
  have h2 := comp_ts_big _ tmNatShiftL1 B h1 hSh2 (cT := 95 * 10 ^ 22) (cS := 13 * 10 ^ 9)
    hL2t hL2s (by norm_num) (by norm_num)
  exact comp_ts_big _ tmNatToInt B h2 hToI (cT := 2 * 10 ^ 24) (cS := 2 * 10 ^ 10)
    hL3t hL3s (by norm_num) (by norm_num)

attribute [irreducible] tmLogConstRaw

/-- `FinTM2` realization of `log2Fixed` in `O((B + 1)^3)` time and `O(B + 1)` space. -/
noncomputable def tmLog2Fixed : TM2Spec natEnc intBitEnc log2Fixed :=
  tmRoundAtB20 (tmLogConstRaw 9 3)

theorem tmLog2Fixed_cost (B : ℕ) :
    tmLog2Fixed.timeOf B ≤ 10 ^ 25 * (B + 1) ^ 3 + 10 ^ 25 ∧
    tmLog2Fixed.spaceOf B ≤ 3 * 10 ^ 10 * (B + 1) + 3 * 10 ^ 10 :=
  tmRoundAtB20_cost (tmLogConstRaw 9 3) B (tmLogConstRaw_cost 9 3 B (by decide))
    (by rw [Int.natAbs_natCast]
        have := natEnc_length_two_mul_le (fixedConstSeries 1 9 2 3 1 (2 * B + 20) (B + 10))
        have := fixedConstSeries_len_le 1 9 2 3 1 B; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmLog2Fixed

/-- `FinTM2` realization of `logThreeHalvesFixed` in `O((B + 1)^3)` time and `O(B + 1)` space. -/
noncomputable def tmLogThreeHalvesFixed : TM2Spec natEnc intBitEnc logThreeHalvesFixed :=
  tmRoundAtB20 (tmLogConstRaw 25 5)

theorem tmLogThreeHalvesFixed_cost (B : ℕ) :
    tmLogThreeHalvesFixed.timeOf B ≤ 10 ^ 25 * (B + 1) ^ 3 + 10 ^ 25 ∧
    tmLogThreeHalvesFixed.spaceOf B ≤ 3 * 10 ^ 10 * (B + 1) + 3 * 10 ^ 10 :=
  tmRoundAtB20_cost (tmLogConstRaw 25 5) B (tmLogConstRaw_cost 25 5 B (by decide))
    (by rw [Int.natAbs_natCast]
        have := natEnc_length_two_mul_le (fixedConstSeries 1 25 2 5 1 (2 * B + 20) (B + 10))
        have := fixedConstSeries_len_le 1 25 2 5 1 B; omega)
    (by norm_num) (by norm_num)

attribute [irreducible] tmLogThreeHalvesFixed

/-- Signed Machin arctan term `k * (aPos - aNeg)`. -/
private noncomputable def tmPiMachinTerm (k : ℤ) (denDiv d1 d2 : ℕ) :
    TM2Spec natEnc intBitEnc
      (fun B : ℕ => k * ((fixedConstSeries 1 denDiv 4 d1 1 (2 * B + 20) (B + 10) : ℤ) -
                         (fixedConstSeries 1 denDiv 4 d2 3 (2 * B + 20) (B + 10) : ℤ))) :=
  let mDiff := TM2Spec.comp
    (TM2Spec.pair (tmStdSeriesInt 1 denDiv 4 d1 1) (tmStdSeriesInt 1 denDiv 4 d2 3)) tmIntSub
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc intBitEnc k) mDiff) tmIntMul
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiMachinTerm_cost (k : ℤ) (denDiv d1 d2 B : ℕ)
    (hkL : (natEnc k.natAbs).length ≤ 6)
    (hC1 : (natEnc 1).length + (natEnc denDiv).length + (natEnc 4).length +
           (natEnc d1).length + (natEnc 1).length + 1 ≤ 70)
    (hC2 : (natEnc 1).length + (natEnc denDiv).length + (natEnc 4).length +
           (natEnc d2).length + (natEnc 3).length + 1 ≤ 70) :
    (tmPiMachinTerm k denDiv d1 d2).timeOf B ≤ 5 * 10 ^ 25 * (B + 1) ^ 3 + 5 * 10 ^ 25 ∧
    (tmPiMachinTerm k denDiv d1 d2).spaceOf B ≤ 5 * 10 ^ 10 * (B + 1) + 5 * 10 ^ 10 := by
  dsimp only [tmPiMachinTerm, TM2Spec.weaken]
  set N := B + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self B) (by omega)
  set s1 := fixedConstSeries 1 denDiv 4 d1 1 (2 * B + 20) (B + 10)
  set s2 := fixedConstSeries 1 denDiv 4 d2 3 (2 * B + 20) (B + 10)
  have hs1L : (natEnc s1).length ≤ 4 * N + 30 := fixedConstSeries_len_le 1 denDiv 4 d1 1 B
  have hs2L : (natEnc s2).length ≤ 4 * N + 30 := fixedConstSeries_len_le 1 denDiv 4 d2 3 B
  have hi1L : (intBitEnc (s1 : ℤ)).length ≤ 4 * N + 31 := by rw [intBitEnc_length, Int.natAbs_natCast]; omega
  have hi2L : (intBitEnc (s2 : ℤ)).length ≤ 4 * N + 31 := by rw [intBitEnc_length, Int.natAbs_natCast]; omega
  have hdiffAbsL : (natEnc ((s1 : ℤ) - (s2 : ℤ)).natAbs).length ≤ 4 * N + 31 := by
    have h1 : ((s1 : ℤ) - (s2 : ℤ)).natAbs ≤ s1 + s2 := by omega
    have h2 := natEnc_length_mono h1
    have h3 := natEnc_length_add_le s1 s2; omega
  have hdiffL : (intBitEnc ((s1 : ℤ) - (s2 : ℤ))).length ≤ 4 * N + 32 := by rw [intBitEnc_length]; omega
  have hprodAbsL : (natEnc (k * ((s1 : ℤ) - (s2 : ℤ))).natAbs).length ≤ 4 * N + 40 := by
    rw [Int.natAbs_mul]; have := natEnc_length_mul_le k.natAbs ((s1 : ℤ) - (s2 : ℤ)).natAbs; omega
  have hprodL : (intBitEnc (k * ((s1 : ℤ) - (s2 : ℤ)))).length ≤ 4 * N + 41 := by rw [intBitEnc_length]; omega
  have hP1L : (pairBitEnc intBitEnc intBitEnc ((s1 : ℤ), (s2 : ℤ))).length ≤ 12 * N + 100 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hkEncL : (intBitEnc k).length ≤ 7 := by rw [intBitEnc_length]; omega
  have hP2L : (pairBitEnc intBitEnc intBitEnc (k, (s1 : ℤ) - (s2 : ℤ))).length ≤ 10 * N + 60 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hLp1T : 6 * (natEnc B).length + 4 * (intBitEnc (s1 : ℤ)).length + 4 * (intBitEnc (s2 : ℤ)).length + 22 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hLp1S : 3 * (natEnc B).length + 3 * (intBitEnc (s1 : ℤ)).length + 2 * (intBitEnc (s2 : ℤ)).length + 3 ≤
      1000 * N + 1000 := by omega
  have hLsbT : 4 * (natEnc B).length + 4 * (pairBitEnc intBitEnc intBitEnc ((s1 : ℤ), (s2 : ℤ))).length +
      4 * (intBitEnc ((s1 : ℤ) - (s2 : ℤ))).length + 18 ≤ 2000 * N ^ 3 + 2000 := by omega
  have hLsbS : 2 * (natEnc B).length + (pairBitEnc intBitEnc intBitEnc ((s1 : ℤ), (s2 : ℤ))).length +
      2 * (intBitEnc ((s1 : ℤ) - (s2 : ℤ))).length + 1 ≤ 1000 * N + 1000 := by omega
  have hLp2T : 6 * (natEnc B).length + 4 * (intBitEnc k).length + 4 * (intBitEnc ((s1 : ℤ) - (s2 : ℤ))).length + 22 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hLp2S : 3 * (natEnc B).length + 3 * (intBitEnc k).length + 2 * (intBitEnc ((s1 : ℤ) - (s2 : ℤ))).length + 3 ≤
      1000 * N + 1000 := by omega
  have hLmT : 4 * (natEnc B).length + 4 * (pairBitEnc intBitEnc intBitEnc (k, (s1 : ℤ) - (s2 : ℤ))).length +
      4 * (intBitEnc (k * ((s1 : ℤ) - (s2 : ℤ)))).length + 18 ≤ 2000 * N ^ 3 + 2000 := by omega
  have hLmS : 2 * (natEnc B).length + (pairBitEnc intBitEnc intBitEnc (k, (s1 : ℤ) - (s2 : ℤ))).length +
      2 * (intBitEnc (k * ((s1 : ℤ) - (s2 : ℤ)))).length + 1 ≤ 1000 * N + 1000 := by omega
  have hSubC : tmIntSub.timeOf ((s1 : ℤ), (s2 : ℤ)) ≤ 10 ^ 8 * N ^ 3 + 10 ^ 8 ∧
      tmIntSub.spaceOf ((s1 : ℤ), (s2 : ℤ)) ≤ 10 ^ 6 * N + 10 ^ 6 := by
    have h1 := tmIntSub_timeOf_le ((s1 : ℤ), (s2 : ℤ)); have h2 := tmIntSub_spaceOf_le ((s1 : ℤ), (s2 : ℤ))
    dsimp only at h1 h2; rw [Int.natAbs_natCast, Int.natAbs_natCast] at h1 h2
    exact ⟨le_trans h1 (by omega), le_trans h2 (by omega)⟩
  have hKC : (TM2Spec.const natEnc intBitEnc k).timeOf B ≤ 20 * N ^ 3 + 20 ∧
      (TM2Spec.const natEnc intBitEnc k).spaceOf B ≤ 20 * N + 20 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
  have hMulC : tmIntMul.timeOf (k, (s1 : ℤ) - (s2 : ℤ)) ≤ 10 ^ 11 * N ^ 3 + 10 ^ 11 ∧
      tmIntMul.spaceOf (k, (s1 : ℤ) - (s2 : ℤ)) ≤ 10 ^ 6 * N + 10 ^ 6 := by
    have h1 := tmIntMul_timeOf_le (k, (s1 : ℤ) - (s2 : ℤ)); have h2 := tmIntMul_spaceOf_le (k, (s1 : ℤ) - (s2 : ℤ))
    dsimp only at h1 h2
    have hW : (natEnc k.natAbs).length + (natEnc ((s1 : ℤ) - (s2 : ℤ)).natAbs).length + 1 ≤ 50 * N := by omega
    exact ⟨le_trans h1 (scale_sq_to_cube_le hN1 hW (by norm_num) (by norm_num)),
           le_trans h2 (scale_lin_le hW (by norm_num) (by norm_num))⟩
  have hP1 := pair_ts_big _ _ B (tmStdSeriesInt_cost 1 denDiv 4 d1 1 B hC1)
    (tmStdSeriesInt_cost 1 denDiv 4 d2 3 B hC2) (cT := 5 * 10 ^ 24) (cS := 41 * 10 ^ 9)
    hLp1T hLp1S (by norm_num) (by norm_num)
  have hDiff := comp_ts_big _ tmIntSub B hP1 hSubC (cT := 11 * 10 ^ 24) (cS := 42 * 10 ^ 9)
    hLsbT hLsbS (by norm_num) (by norm_num)
  have hP2 := pair_ts_big _ _ B hKC hDiff (cT := 23 * 10 ^ 24) (cS := 43 * 10 ^ 9)
    hLp2T hLp2S (by norm_num) (by norm_num)
  exact comp_ts_big _ tmIntMul B hP2 hMulC (cT := 5 * 10 ^ 25) (cS := 5 * 10 ^ 10)
    hLmT hLmS (by norm_num) (by norm_num)

attribute [irreducible] tmPiMachinTerm

private noncomputable def tmPiRaw :
    TM2Spec natEnc intBitEnc
      (fun B : ℕ =>
        16 * ((fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10) : ℤ) -
              (fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10) : ℤ)) -
        4 * ((fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10) : ℤ) -
             (fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10) : ℤ))) :=
  TM2Spec.comp (TM2Spec.pair (tmPiMachinTerm 16 625 5 125) (tmPiMachinTerm 4 (239 ^ 4) 239 (239 ^ 3)))
    tmIntSub

private lemma tmPiRaw_cost (B : ℕ) :
    tmPiRaw.timeOf B ≤ 5 * 10 ^ 26 * (B + 1) ^ 3 + 5 * 10 ^ 26 ∧
    tmPiRaw.spaceOf B ≤ 2 * 10 ^ 11 * (B + 1) + 2 * 10 ^ 11 := by
  dsimp only [tmPiRaw]
  set N := B + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self B) (by omega)
  set t1 : ℤ := 16 * ((fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10) : ℤ) -
                      (fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10) : ℤ))
  set t2 : ℤ := 4 * ((fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10) : ℤ) -
                     (fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10) : ℤ))
  have ht1L : (natEnc t1.natAbs).length ≤ 4 * N + 40 := by
    dsimp only [t1]; rw [Int.natAbs_mul]
    have h1 : ((fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10) : ℤ) -
               (fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10) : ℤ)).natAbs ≤
        fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10) +
        fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10) := by omega
    have := natEnc_length_mul_le (16 : ℤ).natAbs
      ((fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10) : ℤ) -
       (fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10) : ℤ)).natAbs
    have := natEnc_length_mono h1
    have := natEnc_length_add_le (fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10))
      (fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10))
    have := fixedConstSeries_len_le 1 625 4 5 1 B
    have := fixedConstSeries_len_le 1 625 4 125 3 B
    have : (natEnc (16 : ℤ).natAbs).length ≤ 6 := by decide
    omega
  have ht2L : (natEnc t2.natAbs).length ≤ 4 * N + 40 := by
    dsimp only [t2]; rw [Int.natAbs_mul]
    have h1 : ((fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10) : ℤ) -
               (fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10) : ℤ)).natAbs ≤
        fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10) +
        fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10) := by omega
    have := natEnc_length_mul_le (4 : ℤ).natAbs
      ((fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10) : ℤ) -
       (fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10) : ℤ)).natAbs
    have := natEnc_length_mono h1
    have := natEnc_length_add_le (fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10))
      (fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10))
    have := fixedConstSeries_len_le 1 (239 ^ 4) 4 239 1 B
    have := fixedConstSeries_len_le 1 (239 ^ 4) 4 (239 ^ 3) 3 B
    have : (natEnc (4 : ℤ).natAbs).length ≤ 6 := by decide
    omega
  have hsubL : (natEnc (t1 - t2).natAbs).length ≤ 4 * N + 42 := by
    have h1 : (t1 - t2).natAbs ≤ t1.natAbs + t2.natAbs := by omega
    have := natEnc_length_mono h1; have := natEnc_length_add_le t1.natAbs t2.natAbs; omega
  have hi1L : (intBitEnc t1).length ≤ 4 * N + 41 := by rw [intBitEnc_length]; omega
  have hi2L : (intBitEnc t2).length ≤ 4 * N + 41 := by rw [intBitEnc_length]; omega
  have hPL : (pairBitEnc intBitEnc intBitEnc (t1, t2)).length ≤ 12 * N + 125 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (intBitEnc (t1 - t2)).length ≤ 4 * N + 43 := by rw [intBitEnc_length]; omega
  have hLpT : 6 * (natEnc B).length + 4 * (intBitEnc t1).length + 4 * (intBitEnc t2).length + 22 ≤
      2000 * N ^ 3 + 2000 := by omega
  have hLpS : 3 * (natEnc B).length + 3 * (intBitEnc t1).length + 2 * (intBitEnc t2).length + 3 ≤
      1000 * N + 1000 := by omega
  have hLsT : 4 * (natEnc B).length + 4 * (pairBitEnc intBitEnc intBitEnc (t1, t2)).length +
      4 * (intBitEnc (t1 - t2)).length + 18 ≤ 2000 * N ^ 3 + 2000 := by omega
  have hLsS : 2 * (natEnc B).length + (pairBitEnc intBitEnc intBitEnc (t1, t2)).length +
      2 * (intBitEnc (t1 - t2)).length + 1 ≤ 1000 * N + 1000 := by omega
  have hSubC : tmIntSub.timeOf (t1, t2) ≤ 10 ^ 8 * N ^ 3 + 10 ^ 8 ∧
      tmIntSub.spaceOf (t1, t2) ≤ 10 ^ 6 * N + 10 ^ 6 :=
    ⟨le_trans (tmIntSub_timeOf_le (t1, t2)) (by dsimp only; omega),
     le_trans (tmIntSub_spaceOf_le (t1, t2)) (by dsimp only; omega)⟩
  have hM1 := tmPiMachinTerm_cost 16 625 5 125 B (by decide) (by decide) (by decide)
  have hM2 := tmPiMachinTerm_cost 4 (239 ^ 4) 239 (239 ^ 3) B (by decide) (by decide) (by decide)
  have hP := pair_ts_big _ _ B hM1 hM2 (cT := 21 * 10 ^ 25) (cS := 11 * 10 ^ 10)
    hLpT hLpS (by norm_num) (by norm_num)
  exact comp_ts_big _ tmIntSub B hP hSubC (cT := 5 * 10 ^ 26) (cS := 2 * 10 ^ 11)
    hLsT hLsS (by norm_num) (by norm_num)

attribute [irreducible] tmPiRaw

/-- `FinTM2` realization of `piFixed` in `O((B + 1)^3)` time and `O(B + 1)` space. -/
noncomputable def tmPiFixed : TM2Spec natEnc intBitEnc piFixed :=
  tmRoundAtB20 tmPiRaw

theorem tmPiFixed_cost (B : ℕ) :
    tmPiFixed.timeOf B ≤ 3 * 10 ^ 27 * (B + 1) ^ 3 + 3 * 10 ^ 27 ∧
    tmPiFixed.spaceOf B ≤ 3 * 10 ^ 11 * (B + 1) + 3 * 10 ^ 11 := by
  refine tmRoundAtB20_cost tmPiRaw B (tmPiRaw_cost B) ?_ (by norm_num) (by norm_num)
  set N := B + 1
  have h1 := fixedConstSeries_len_le 1 625 4 5 1 B
  have h2 := fixedConstSeries_len_le 1 625 4 125 3 B
  have h3 := fixedConstSeries_len_le 1 (239 ^ 4) 4 239 1 B
  have h4 := fixedConstSeries_len_le 1 (239 ^ 4) 4 (239 ^ 3) 3 B
  set a := fixedConstSeries 1 625 4 5 1 (2 * B + 20) (B + 10)
  set b := fixedConstSeries 1 625 4 125 3 (2 * B + 20) (B + 10)
  set c := fixedConstSeries 1 (239 ^ 4) 4 239 1 (2 * B + 20) (B + 10)
  set d := fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 (2 * B + 20) (B + 10)
  have hbd : (16 * ((a : ℤ) - (b : ℤ)) - 4 * ((c : ℤ) - (d : ℤ))).natAbs ≤ 16 * (a + b + c + d) := by omega
  have h5 := natEnc_length_mono hbd
  have h6 := natEnc_length_mul_le 16 (a + b + c + d)
  have h16 : (natEnc 16).length ≤ 5 := by decide
  have h7 := natEnc_length_add_le (a + b + c) d
  have h8 := natEnc_length_add_le (a + b) c
  have h9 := natEnc_length_add_le a b
  omega

attribute [irreducible] tmPiFixed

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
