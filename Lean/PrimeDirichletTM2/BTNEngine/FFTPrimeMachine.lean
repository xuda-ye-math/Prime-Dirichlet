import PrimeDirichletTM2.BTNEngine.GateEvalPrimitives
import PrimeDirichletTM2.BTNMath.FFTPrime

/-!
# Constructive `FinTM2` FFT Prime & Primitive Root Finder (Paper Lemma 3)

Implements Lemma 3 (`lem:fft-prime`) constructively on `FinTM2`:
1. `tmFFTParamsDQ`: computes `((FFTParams M).D, (FFTParams M).Q)` in `poly(|M|)` time and space.
2. `tmFindLeastFFTPrime`: scans `c = 1, 2, ...` checking `c * Q + 1` via the unconditional
   deterministic `FinTM2` AKS machine `tmAksIsPrimeUncond`, returning `leastFFTPrime hM` for `16 ≤ M`.
3. `tmFindQuadNonres`: scans `g = 2, 3, ..., p - 1` checking `natPowMod g ((p - 1) / 2) p = p - 1`,
   returning `leastQuadNonres hM` for `p = leastFFTPrime hM`.
4. `tmFindFFTPrime`: returns `((p, ρ), (D_inv, ω))` matching `leastFFTPrimeData hM` together with
   a primitive `Q`-th root of unity `ω` mod `p`, running in `poly(M)` bit time and `poly(log M)`
   working space under `Model.UnconditionalLinnik5`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.PrimalityTesting PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

private lemma fft_comp_cost {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ s₁ s₂ l : ℕ} (ht₁ : M₁.timeOf a ≤ t₁) (ht₂ : M₂.timeOf (f a) ≤ t₂)
    (hs₁ : M₁.spaceOf a ≤ s₁) (hs₂ : M₂.spaceOf (f a) ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 18 * l ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s₁ + s₂ + 3 * l := by
  have h1 := tm2Spec_comp_timeOf M₁ M₂ a
  have h2 := tm2Spec_comp_spaceOf_le M₁ M₂ a
  omega

private lemma fft_pair_cost {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ s₁ s₂ l : ℕ} (ht₁ : M₁.timeOf a ≤ t₁) (ht₂ : M₂.timeOf a ≤ t₂)
    (hs₁ : M₁.spaceOf a ≤ s₁) (hs₂ : M₂.spaceOf a ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 22 * l ∧
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s₁ + s₂ + 4 * l := by
  have h1 := tm2Spec_pair_timeOf M₁ M₂ a
  have h2 := tm2Spec_pair_spaceOf_le M₁ M₂ a
  omega

/-! ## Section 1: `tmFFTParamsDQ` — Exact `D` and `Q` Parameters in `poly(|M|)` -/

private lemma nat_clog2_eq (n : ℕ) :
    Nat.clog 2 n = if decide (n ≤ 1) then 0 else Nat.log 2 (n - 1) + 1 := by
  by_cases h : n ≤ 1
  · simp only [h, decide_true, ↓reduceIte]; interval_cases n <;> simp
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt1 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
    have hupper : Nat.clog 2 n ≤ Nat.log 2 (n - 1) + 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hlower : Nat.log 2 (n - 1) < Nat.clog 2 n := by
      by_contra hnot
      have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
      have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ Nat.log 2 (n - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h3 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      omega
    omega

private noncomputable def ptmClog2 : PTM2 natEnc natEnc (Nat.clog 2) :=
  ((((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 1)).comp PTM2.natLe).cond
    (PTM2.const natEnc natEnc 0)
    (((PTM2.subConst 1).comp PTM2.natLog2).comp (PTM2.addConst 1))).weaken
    (fun n => (nat_clog2_eq n).symm)

private def nextPow2Aux (n pw : ℕ) : ℕ :=
  if _h : pw < n ∧ 0 < pw then nextPow2Aux n (2 * pw) else pw
termination_by n - pw
decreasing_by omega

private lemma nextPow2Aux_pow (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    nextPow2Aux n (2 ^ k) = 2 ^ Nat.clog 2 n := by
  generalize hm : Nat.clog 2 n - k = m
  induction m generalizing k with
  | zero =>
    have hkeq : k = Nat.clog 2 n := by omega
    subst hkeq
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [nextPow2Aux, dite_eq_right (by omega)]
  | succ m ih =>
    have hlt_n : 2 ^ k < n := by
      by_contra hge
      have hcl : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
      omega
    rw [nextPow2Aux, dite_eq_left ⟨hlt_n, Nat.two_pow_pos k⟩]
    have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    rw [hmul]
    exact ih (k + 1) (by omega) (by omega)

private def nextPow2StepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if (decide (p.2 < p.1) && decide (0 < p.2)) then .inl (p.1, 2 * p.2) else .inr p.2

private noncomputable def ptmNextPow2Step :
    PTM2 nat2Enc (sumBitEnc nat2Enc natEnc) nextPow2StepFn :=
  let mN := PTM2.fst natEnc natEnc
  let mPw := PTM2.snd natEnc natEnc
  let mCond := (((mPw.pair mN).comp PTM2.natLt).pair
    (((PTM2.const nat2Enc natEnc 0).pair mPw).comp PTM2.natLt)).comp PTM2.boolAnd
  (mCond.cond
    ((mN.pair (mPw.comp PTM2.natShiftL1)).comp (PTM2.inl nat2Enc natEnc))
    (mPw.comp (PTM2.inr nat2Enc natEnc))).weaken (fun _ => rfl)

private noncomputable def tmNextPow2Step := ptmNextPow2Step.spec
private lemma polyTM2_nextPow2Step : PolyTM2 tmNextPow2Step := ptmNextPow2Step.poly
attribute [irreducible] tmNextPow2Step

private noncomputable def ptmNextPow2 : PTM2 natEnc natEnc (fun n => 2 ^ Nat.clog 2 n) := by
  let lp := PTM2.loop (fun p : ℕ × ℕ => nextPow2Aux p.1 p.2)
    ⟨tmNextPow2Step, polyTM2_nextPow2Step⟩
    (fun p0 q =>
      q.1 = p0.1 ∧ nextPow2Aux q.1 q.2 = nextPow2Aux p0.1 p0.2 ∧
      (natEnc q.2).length ≤ (natEnc p0.1).length + (natEnc p0.2).length + 1)
    (fun p0 q => (natEnc p0.1).length + 1 - (natEnc q.2).length)
    (fun _ => ⟨rfl, rfl, by omega⟩)
    (fun p0 q ⟨hq1, hinv, hlen⟩ => by
      dsimp only [nextPow2StepFn]
      by_cases hc : q.2 < q.1 ∧ 0 < q.2
      · have htrue : (decide (q.2 < q.1) && decide (0 < q.2)) = true := by simp [hc.1, hc.2]
        simp only [htrue, ↓reduceIte]
        have hlen_le : (natEnc q.2).length ≤ (natEnc p0.1).length := by
          rw [← hq1]; exact natEnc_length_mono (le_of_lt hc.1)
        have htwo : (natEnc (2 * q.2)).length = (natEnc q.2).length + 1 := by
          rw [natEnc_two_mul (by omega : q.2 ≠ 0), List.length_cons]
        refine ⟨⟨hq1, ?_, ?_⟩, ?_⟩
        · rw [← hinv]; conv_rhs => rw [nextPow2Aux, dite_eq_left hc]
        · omega
        · omega
      · have hfalse : (decide (q.2 < q.1) && decide (0 < q.2)) = false := by
          by_cases h1 : q.2 < q.1
          · have h2 : ¬ (0 < q.2) := fun h => hc ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [← hinv, nextPow2Aux, dite_eq_right hc])
    ⟨2, 1, fun p0 => by simp only [nat2Enc_len, pow_one]; omega⟩
    ⟨4, 1, fun p0 q ⟨hq1, _, hlen⟩ => by simp only [nat2Enc_len, pow_one]; rw [hq1]; omega⟩
  exact (((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 1)).comp lp).weaken
    (fun n => by change nextPow2Aux n 1 = 2 ^ Nat.clog 2 n; simpa using nextPow2Aux_pow n 0 (Nat.zero_le _))

private noncomputable def ptmFFTParamsDQ :
    PTM2 natEnc nat2Enc (fun M => ((FFTParams M).D, (FFTParams M).Q)) :=
  let mB := ptmClog2
  let mK0 := (((((PTM2.id natEnc).pair mB).comp PTM2.natAdd).comp (PTM2.subConst 1)).pair mB).comp PTM2.natDiv
  let mD := (mK0.comp PTM2.natShiftL1).comp ptmNextPow2
  let mPow2b := ptmNextPow2
  let mPow2_2b := (mPow2b.pair mPow2b).comp PTM2.natMul
  let mQ := (((mK0.pair mPow2_2b).comp PTM2.natMul).comp (PTM2.addConst 1)).comp ptmNextPow2
  (mD.pair mQ).weaken (fun M => by simp only [FFTParams, two_mul, pow_add, id_eq])

/-- Polynomial-time `FinTM2` computing `((FFTParams M).D, (FFTParams M).Q)`. -/
noncomputable def tmFFTParamsDQ :
    TM2Spec natEnc nat2Enc (fun M => ((FFTParams M).D, (FFTParams M).Q)) :=
  ptmFFTParamsDQ.spec

theorem polyTM2_fftParamsDQ : PolyTM2 tmFFTParamsDQ := ptmFFTParamsDQ.poly
attribute [irreducible] tmFFTParamsDQ

/-! ## Section 2: Unconditional Constructive Prime Scanner (`tmFindLeastFFTPrime`) -/

/-- Total function returning `leastFFTPrime hM` for `16 ≤ M` and `0` otherwise. -/
noncomputable def findFFTPrimeNat (M : ℕ) : ℕ :=
  if hM : 16 ≤ M then leastFFTPrime hM else 0

private lemma leastFFTMultiplier_congr {M₁ M₂ : ℕ} (h : M₁ = M₂) (h1 : 16 ≤ M₁) (h2 : 16 ≤ M₂) :
    leastFFTMultiplier h1 = leastFFTMultiplier h2 := by subst h; rfl

private def primeScanStepRaw (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (16 ≤ x.1) then
    if decide (x.2.2 * x.2.1 + 1).Prime then .inr (x.2.2 * x.2.1 + 1)
    else .inl (x.1, (x.2.1, x.2.2 + 1))
  else .inr 0

private noncomputable def ptmAksIsPrime : PTM2 natEnc boolBitEnc (fun n => decide n.Prime) :=
  ⟨tmAksIsPrimeUncond, tmAksIsPrimeUncond_poly_time_space⟩

private noncomputable def ptmPrimeScanStepRaw :
    PTM2 nat3Enc (sumBitEnc nat3Enc natEnc) primeScanStepRaw :=
  let mM := PTM2.fst natEnc nat2Enc
  let mQC := PTM2.snd natEnc nat2Enc
  let mQ := mQC.comp (PTM2.fst natEnc natEnc)
  let mC := mQC.comp (PTM2.snd natEnc natEnc)
  let mGe16 := ((PTM2.const nat3Enc natEnc 16).pair mM).comp PTM2.natLe
  let mCand := ((mC.pair mQ).comp PTM2.natMul).comp (PTM2.addConst 1)
  let mPrime := mCand.comp ptmAksIsPrime
  let mNext := (mM.pair (mQ.pair (mC.comp (PTM2.addConst 1)))).comp (PTM2.inl nat3Enc natEnc)
  let mFound := mCand.comp (PTM2.inr nat3Enc natEnc)
  let mZero := (PTM2.const nat3Enc natEnc 0).comp (PTM2.inr nat3Enc natEnc)
  (mGe16.cond (mPrime.cond mFound mNext) mZero).weaken (fun _ => rfl)

private noncomputable def tmPrimeScanStepRaw := ptmPrimeScanStepRaw.spec
private lemma polyTM2_primeScanStepRaw : PolyTM2 tmPrimeScanStepRaw := ptmPrimeScanStepRaw.poly
attribute [irreducible] tmPrimeScanStepRaw

private abbrev PrimeScanState :=
  { x : ℕ × (ℕ × ℕ) //
    ∀ (hM : 16 ≤ x.1),
      x.2.1 = (FFTParams x.1).Q ∧
      1 ≤ x.2.2 ∧
      x.2.2 ≤ leastFFTMultiplier hM ∧
      ∀ k, 1 ≤ k → k < x.2.2 → ¬ (k * x.2.1 + 1).Prime }

private def primeScanStateEnc (s : PrimeScanState) : List Bool := nat3Enc s.val

private noncomputable def primeScanStep (s : PrimeScanState) : PrimeScanState ⊕ ℕ :=
  if hM : 16 ≤ s.val.1 then
    if hp : (s.val.2.2 * s.val.2.1 + 1).Prime then
      .inr (s.val.2.2 * s.val.2.1 + 1)
    else
      .inl ⟨(s.val.1, (s.val.2.1, s.val.2.2 + 1)), fun hM' => by
        dsimp only
        obtain ⟨hQ, hc1, hcle, hmin⟩ := s.property hM'
        refine ⟨hQ, by omega, ?_, ?_⟩
        · have hne : s.val.2.2 ≠ leastFFTMultiplier hM' := by
            intro heq; apply hp; rw [heq, hQ]; exact leastFFTPrime_prime hM'
          omega
        · intro k hk1 hklt
          by_cases hkeq : k = s.val.2.2
          · subst hkeq; exact hp
          · exact hmin k hk1 (by omega)⟩
  else .inr 0

private lemma primeScanStep_raw_enc (s : PrimeScanState) :
    sumBitEnc primeScanStateEnc natEnc (primeScanStep s) =
      sumBitEnc nat3Enc natEnc (primeScanStepRaw s.val) := by
  dsimp only [primeScanStep, primeScanStepRaw]
  by_cases hM : 16 ≤ s.val.1
  · simp only [hM, decide_true, ↓reduceDIte, ↓reduceIte]
    by_cases hp : (s.val.2.2 * s.val.2.1 + 1).Prime
    · simp [hp, sumBitEnc]
    · simp [hp, sumBitEnc, primeScanStateEnc]
  · simp [hM, sumBitEnc]

private noncomputable def tmPrimeScanStep :
    TM2Spec primeScanStateEnc (sumBitEnc primeScanStateEnc natEnc) primeScanStep where
  tm := tmPrimeScanStepRaw.tm
  inputAlphabet := tmPrimeScanStepRaw.inputAlphabet
  outputAlphabet := tmPrimeScanStepRaw.outputAlphabet
  timeOf s := tmPrimeScanStepRaw.timeOf s.val
  spaceOf s := tmPrimeScanStepRaw.spaceOf s.val
  runs s := by
    have h := tmPrimeScanStepRaw.runs s.val
    rwa [← primeScanStep_raw_enc s] at h

private noncomputable def primeStepC : ℕ := Classical.choose polyTM2_primeScanStepRaw
private noncomputable def primeStepD : ℕ := Classical.choose (Classical.choose_spec polyTM2_primeScanStepRaw)

private lemma tmPrimeScanStep_cost (s : PrimeScanState) :
    tmPrimeScanStep.timeOf s ≤ primeStepC * ((nat3Enc s.val).length + 1) ^ primeStepD ∧
    tmPrimeScanStep.spaceOf s ≤ primeStepC * ((nat3Enc s.val).length + 1) ^ primeStepD :=
  Classical.choose_spec (Classical.choose_spec polyTM2_primeScanStepRaw) s.val

private noncomputable def primeScanBoundW (s : PrimeScanState) : ℕ :=
  8 * ((natEnc (findFFTPrimeNat s.val.1)).length + (nat3Enc s.val).length + 1)

private noncomputable def primeScanIterBound (s : PrimeScanState) : ℕ :=
  (if hM : 16 ≤ s.val.1 then leastFFTMultiplier hM else 0) + 1

private noncomputable def tmPrimeScanLoop :
    TM2Spec primeScanStateEnc natEnc (fun s => findFFTPrimeNat s.val.1) :=
  tmLoopBounded (fun s => findFFTPrimeNat s.val.1) tmPrimeScanStep
    (fun s0 => primeScanIterBound s0 *
      ((2 * primeStepC + 20) * (primeScanBoundW s0) ^ (primeStepD + 1)))
    (fun s0 => (primeStepC + 1) * (primeScanBoundW s0) ^ (primeStepD + 1))
    (fun s0 => by
      set W := primeScanBoundW s0
      have hW1 : 1 ≤ W := by dsimp only [W, primeScanBoundW]; omega
      have hWpow : W ^ primeStepD ≤ W ^ (primeStepD + 1) := Nat.pow_le_pow_right hW1 (by omega)
      have hWle : W ≤ W ^ (primeStepD + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hW1 (by omega : 1 ≤ primeStepD + 1)
      let I : PrimeScanState → Prop := fun q => q.val.1 = s0.val.1 ∧ q.val.2.1 = s0.val.2.1 ∧ (¬ 16 ≤ q.val.1 → q = s0)
      let Φ : PrimeScanState → ℕ := fun q => if hM : 16 ≤ q.val.1 then leastFFTMultiplier hM - q.val.2.2 else 0
      refine loopTrace_of_measure_le I Φ (fun q => findFFTPrimeNat q.val.1) (primeScanIterBound s0)
        ((2 * primeStepC + 20) * W ^ (primeStepD + 1)) ((primeStepC + 1) * W ^ (primeStepD + 1))
        (fun q ⟨hqM, hqQ, hqSmall⟩ => by
          have hInL : (nat3Enc q.val).length + 1 ≤ W := by
            by_cases hM : 16 ≤ q.val.1
            · obtain ⟨_, _, hcle, _⟩ := q.property hM
              have hM0 : 16 ≤ s0.val.1 := by omega
              have hfp : findFFTPrimeNat s0.val.1 = leastFFTPrime hM0 := by simp [findFFTPrimeNat, hM0]
              have hcle0 : q.val.2.2 ≤ leastFFTMultiplier hM0 := le_trans hcle (le_of_eq (leastFFTMultiplier_congr hqM hM hM0))
              have hc_le_p : q.val.2.2 ≤ findFFTPrimeNat s0.val.1 := by
                rw [hfp]; unfold leastFFTPrime
                have hqpos : 1 ≤ (FFTParams s0.val.1).Q := by have := FFTParams.K₀_mul_pow_lt_Q s0.val.1; omega
                have := Nat.le_mul_of_pos_right (leastFFTMultiplier hM0) hqpos; omega
              have hlen_c := natEnc_length_mono hc_le_p
              have hlen0 := nat3Enc_len s0.val; have hlenq := nat3Enc_len q.val
              rw [hqM, hqQ] at hlenq; dsimp only [W, primeScanBoundW]; omega
            · rw [hqSmall hM]; dsimp only [W, primeScanBoundW]; omega
          have hOutL : (match primeScanStep q with
              | .inl x' => (primeScanStateEnc x').length | .inr b => (natEnc b).length) ≤ W := by
            dsimp only [primeScanStep]
            by_cases hM : 16 ≤ q.val.1
            · simp only [hM, ↓reduceDIte]
              obtain ⟨hQ, _, hcle, _⟩ := q.property hM
              have hM0 : 16 ≤ s0.val.1 := by omega
              have hfp : findFFTPrimeNat s0.val.1 = leastFFTPrime hM0 := by simp [findFFTPrimeNat, hM0]
              by_cases hp : (q.val.2.2 * q.val.2.1 + 1).Prime
              · simp only [hp, ↓reduceDIte]
                have hcle0 : q.val.2.2 ≤ leastFFTMultiplier hM0 := le_trans hcle (le_of_eq (leastFFTMultiplier_congr hqM hM hM0))
                have hQ0 : q.val.2.1 = (FFTParams s0.val.1).Q := by rw [hQ, hqM]
                have hcand_le : q.val.2.2 * q.val.2.1 + 1 ≤ findFFTPrimeNat s0.val.1 := by
                  rw [hfp, hQ0]; unfold leastFFTPrime; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcle0) 1
                have := natEnc_length_mono hcand_le; dsimp only [W, primeScanBoundW]; omega
              · simp only [hp, ↓reduceDIte, primeScanStateEnc]
                have hsucc := natEnc_length_succ_le q.val.2.2; have hlenq := nat3Enc_len q.val
                have hlenn := nat3Enc_len (q.val.1, (q.val.2.1, q.val.2.2 + 1)); dsimp only at hlenn; omega
            · simp only [hM, ↓reduceDIte, natEnc_length_zero]; omega
          have hst := tmPrimeScanStep_cost q
          have hpow_q : ((nat3Enc q.val).length + 1) ^ primeStepD ≤ W ^ (primeStepD + 1) := le_trans (Nat.pow_le_pow_left hInL _) hWpow
          have hTm : tmPrimeScanStep.timeOf q ≤ primeStepC * W ^ (primeStepD + 1) := le_trans hst.1 (Nat.mul_le_mul_left _ hpow_q)
          have hSm : tmPrimeScanStep.spaceOf q ≤ primeStepC * W ^ (primeStepD + 1) := le_trans hst.2 (Nat.mul_le_mul_left _ hpow_q)
          refine ⟨?_, ?_, ?_⟩
          · have hring : (2 * primeStepC + 20) * W ^ (primeStepD + 1) = 2 * (primeStepC * W ^ (primeStepD + 1)) + 20 * W ^ (primeStepD + 1) := by ring
            cases hs : primeScanStep q <;> rw [hs] at hOutL <;> dsimp only [primeScanStateEnc] at hOutL ⊢ <;> omega
          · have hring : (primeStepC + 1) * W ^ (primeStepD + 1) = primeStepC * W ^ (primeStepD + 1) + W ^ (primeStepD + 1) := by ring
            cases hs : primeScanStep q <;> rw [hs] at hOutL <;> dsimp only [primeScanStateEnc] at hOutL ⊢ <;> omega
          · dsimp only [primeScanStep]
            by_cases hM : 16 ≤ q.val.1
            · simp only [hM, ↓reduceDIte]
              obtain ⟨hQ, hc1, hcle, _⟩ := q.property hM
              by_cases hp : (q.val.2.2 * q.val.2.1 + 1).Prime
              · simp only [hp, ↓reduceDIte, findFFTPrimeNat, hM]
                have hge : leastFFTMultiplier hM ≤ q.val.2.2 := Nat.find_min' (exists_fft_multiplier hM) ⟨hc1, by rw [← hQ]; exact hp⟩
                have hceq : q.val.2.2 = leastFFTMultiplier hM := by omega
                unfold leastFFTPrime; rw [hceq, hQ]
              · simp only [hp, ↓reduceDIte]
                have hne : q.val.2.2 ≠ leastFFTMultiplier hM := fun heq => hp (by rw [heq, hQ]; exact leastFFTPrime_prime hM)
                refine ⟨⟨hqM, hqQ, fun h => absurd hM h⟩, trivial, ?_⟩
                dsimp only [Φ]; simp only [hM, ↓reduceDIte]; omega
            · simp only [hM, ↓reduceDIte, findFFTPrimeNat])
        s0 ⟨rfl, rfl, fun _ => rfl⟩ (by dsimp only [Φ, primeScanIterBound]; split_ifs <;> omega))

private noncomputable def initPrimeScanState (M : ℕ) : PrimeScanState :=
  ⟨(M, ((FFTParams M).Q, 1)), fun hM => by
    dsimp only; exact ⟨rfl, le_rfl, leastFFTMultiplier_pos hM, fun _ hk1 hklt => by omega⟩⟩

private noncomputable def ptmInitPrimeScanRaw :
    PTM2 natEnc nat3Enc (fun M => (M, ((FFTParams M).Q, 1))) :=
  (PTM2.id natEnc).pair
    (((⟨tmFFTParamsDQ, polyTM2_fftParamsDQ⟩ : PTM2 natEnc nat2Enc _).comp (PTM2.snd natEnc natEnc)).pair
      (PTM2.const natEnc natEnc 1))

private noncomputable def tmInitPrimeScan :
    TM2Spec natEnc primeScanStateEnc initPrimeScanState where
  tm := ptmInitPrimeScanRaw.spec.tm
  inputAlphabet := ptmInitPrimeScanRaw.spec.inputAlphabet
  outputAlphabet := ptmInitPrimeScanRaw.spec.outputAlphabet
  timeOf := ptmInitPrimeScanRaw.spec.timeOf
  spaceOf := ptmInitPrimeScanRaw.spec.spaceOf
  runs M := ptmInitPrimeScanRaw.spec.runs M

/-- Unconditional constructive `FinTM2` prime scanner implementing Paper Lemma 3:
scans `c = 1, 2, ...` with `tmAksIsPrimeUncond` and outputs `leastFFTPrime hM` for `16 ≤ M`. -/
noncomputable def tmFindLeastFFTPrime : TM2Spec natEnc natEnc findFFTPrimeNat :=
  let mRaw := TM2Spec.comp tmInitPrimeScan tmPrimeScanLoop
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

attribute [irreducible] tmFindLeastFFTPrime

private lemma tmFindLeastFFTPrime_cost :
    ∃ C d, ∀ (M : ℕ) (hM : 16 ≤ M),
      tmFindLeastFFTPrime.timeOf M ≤
        C * (leastFFTMultiplier hM + 1) *
          ((natEnc (leastFFTPrime hM)).length + (natEnc M).length + 1) ^ d ∧
      tmFindLeastFFTPrime.spaceOf M ≤
        C * ((natEnc (leastFFTPrime hM)).length + (natEnc M).length + 1) ^ d := by
  obtain ⟨Ci, di, hInit⟩ := ptmInitPrimeScanRaw.poly
  let D := max di (primeStepD + 1) + 1; let K := (16 * (primeStepC + 20) + 16 * Ci + 300) * 64 ^ D
  refine ⟨K, D, fun M hM => ?_⟩
  set p := leastFFTPrime hM; set cMax := leastFFTMultiplier hM; set L := (natEnc p).length + (natEnc M).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hQ_le_p : (FFTParams M).Q ≤ p := by
    unfold p leastFFTPrime; have := Nat.le_mul_of_pos_left (FFTParams M).Q (leastFFTMultiplier_pos hM); omega
  have hQL : (natEnc (FFTParams M).Q).length ≤ (natEnc p).length := natEnc_length_mono hQ_le_p
  have hs0Enc : (primeScanStateEnc (initPrimeScanState M)).length ≤ 5 * L := by
    change (nat3Enc (M, ((FFTParams M).Q, 1))).length ≤ 5 * L; rw [nat3Enc_len, natEnc_length_one]; dsimp only [L]; omega
  have hfp : findFFTPrimeNat M = p := by simp [findFFTPrimeNat, hM, p]
  have hWle : primeScanBoundW (initPrimeScanState M) ≤ 56 * L := by
    dsimp only [primeScanBoundW, initPrimeScanState]
    change 8 * ((natEnc (findFFTPrimeNat M)).length + (primeScanStateEnc (initPrimeScanState M)).length + 1) ≤ 56 * L
    rw [hfp]; dsimp only [L] at hs0Enc ⊢; omega
  set S := 64 ^ D * L ^ D
  have hWpowD : (primeScanBoundW (initPrimeScanState M)) ^ (primeStepD + 1) ≤ S := by
    calc (primeScanBoundW (initPrimeScanState M)) ^ (primeStepD + 1)
        ≤ (56 * L) ^ (primeStepD + 1) := Nat.pow_le_pow_left hWle _
      _ = 56 ^ (primeStepD + 1) * L ^ (primeStepD + 1) := mul_pow 56 L _
      _ ≤ 64 ^ D * L ^ D := Nat.mul_le_mul
          (le_trans (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) (by dsimp only [D]; omega)))
          (Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega))
  have hLD_le_S : L ^ D ≤ S := Nat.le_mul_of_pos_left _ (Nat.one_le_pow D 64 (by decide))
  have hL_le_S : L ≤ S := le_trans (by simpa [pow_one] using Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega : 1 ≤ D)) hLD_le_S
  have hInitPow : ((natEnc M).length + 1) ^ di ≤ S :=
    le_trans (Nat.pow_le_pow_left (by dsimp only [L]; omega) di) (le_trans (Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega)) hLD_le_S)
  have hInitT : tmInitPrimeScan.timeOf M ≤ Ci * S := le_trans (hInit M).1 (Nat.mul_le_mul_left _ hInitPow)
  have hInitS : tmInitPrimeScan.spaceOf M ≤ Ci * S := le_trans (hInit M).2 (Nat.mul_le_mul_left _ hInitPow)
  have hIter : primeScanIterBound (initPrimeScanState M) = cMax + 1 := by dsimp only [primeScanIterBound, initPrimeScanState, cMax]; simp [hM]
  have hLoopT : tmPrimeScanLoop.timeOf (initPrimeScanState M) ≤ (cMax + 1) * ((2 * primeStepC + 20) * S) + 40 * S := by
    dsimp only [tmPrimeScanLoop]; rw [tmLoopBounded_timeOf, hIter]
    have hmul := Nat.mul_le_mul_left (cMax + 1) (Nat.mul_le_mul_left (2 * primeStepC + 20) hWpowD)
    change 4 * (primeScanStateEnc (initPrimeScanState M)).length + _ + 4 * (natEnc (findFFTPrimeNat M)).length + 14 ≤ _
    rw [hfp]; dsimp only [L] at hs0Enc hL_le_S ⊢; omega
  have hLoopS : tmPrimeScanLoop.spaceOf (initPrimeScanState M) ≤ (primeStepC + 1) * S + 15 * S := by
    dsimp only [tmPrimeScanLoop]; rw [tmLoopBounded_spaceOf]
    have hmul := Nat.mul_le_mul_left (primeStepC + 1) hWpowD
    change max _ (max (primeScanStateEnc (initPrimeScanState M)).length (natEnc (findFFTPrimeNat M)).length) + 1 +
      (primeScanStateEnc (initPrimeScanState M)).length + (natEnc (findFFTPrimeNat M)).length ≤ _
    rw [hfp]; dsimp only [L] at hs0Enc hL_le_S ⊢; omega
  have hcomp := fft_comp_cost tmInitPrimeScan tmPrimeScanLoop M hInitT hLoopT hInitS hLoopS (l := 8 * S) (by
    change (natEnc M).length + (primeScanStateEnc (initPrimeScanState M)).length + (natEnc (findFFTPrimeNat M)).length + 1 ≤ 8 * S
    rw [hfp]; dsimp only [L] at hs0Enc hL_le_S ⊢; omega)
  have hKeq : K * L ^ D = 16 * (primeStepC * S) + 16 * (Ci * S) + 620 * S := by dsimp only [K, S]; ring
  have hKeqT : K * (cMax + 1) * L ^ D = (cMax + 1) * (16 * (primeStepC * S) + 16 * (Ci * S) + 620 * S) := by dsimp only [K, S]; ring
  unfold tmFindLeastFFTPrime
  change (TM2Spec.comp tmInitPrimeScan tmPrimeScanLoop).timeOf M ≤ _ ∧ (TM2Spec.comp tmInitPrimeScan tmPrimeScanLoop).spaceOf M ≤ _
  constructor
  · rw [hKeqT]
    have h1 : 2 * (Ci * S) ≤ (cMax + 1) * (2 * (Ci * S)) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 224 * S ≤ (cMax + 1) * (224 * S) := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (cMax + 1) * (2 * (Ci * S)) + 2 * ((cMax + 1) * ((2 * primeStepC + 20) * S)) + (cMax + 1) * (224 * S) =
        (cMax + 1) * (4 * (primeStepC * S) + 2 * (Ci * S) + 264 * S) := by ring
    have h4 : (cMax + 1) * (4 * (primeStepC * S) + 2 * (Ci * S) + 264 * S) ≤
        (cMax + 1) * (16 * (primeStepC * S) + 16 * (Ci * S) + 620 * S) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [hKeq]
    have hps : (primeStepC + 1) * S = primeStepC * S + S := by ring
    omega

/-! ## Section 3: Constructive Least Quadratic Nonresidue Finder (`tmFindQuadNonres`) -/

/-- Deterministic scan `g, g + 1, ..., p - 1` returning the least `g' ≥ g` (`g' < p`) with
`natPowMod g' ((p - 1) / 2) p = p - 1` (or `0` if none exists). -/
def findQuadNonresAux (p g : ℕ) : ℕ :=
  if _h : p ≤ g then 0
  else if natPowMod g ((p - 1) / 2) p = p - 1 then g
  else findQuadNonresAux p (g + 1)
termination_by p - g
decreasing_by omega

private lemma natPowMod_half_eq_sub_one_iff {p g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    natPowMod g ((p - 1) / 2) p = p - 1 ↔ (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [natPowMod_eq_pow_mod hp.ne_zero]
  have hneg1_val : (-1 : ZMod p).val = p - 1 := by
    have hcast : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  have hpow_val : ((g : ZMod p) ^ ((p - 1) / 2)).val = g ^ ((p - 1) / 2) % p := by
    rw [← Nat.cast_pow, ZMod.val_natCast]
  constructor
  · intro h; apply ZMod.val_injective p; rw [hpow_val, hneg1_val, h]
  · intro h; rw [← hpow_val, h, hneg1_val]

theorem findQuadNonresAux_eq_leastQuadNonres {M : ℕ} (hM : 16 ≤ M) :
    findQuadNonresAux (leastFFTPrime hM) 2 = leastQuadNonres hM := by
  set p := leastFFTPrime hM
  set gStar := leastQuadNonres hM
  have hp : p.Prime := leastFFTPrime_prime hM
  have hp2 : p ≠ 2 := by
    have hD4 := FFTParams.D_ge_four hM
    have hDle := Nat.le_of_dvd (by have := hp.two_le; omega) (leastFFTPrime_D_dvd hM)
    omega
  obtain ⟨hg2, hgLt, hgPow⟩ := leastQuadNonres_spec hM
  have hgen : ∀ (k g : ℕ), 2 ≤ g → g ≤ gStar → gStar - g = k → findQuadNonresAux p g = gStar := by
    intro k
    induction k with
    | zero =>
      intro g _ hgle hk0
      have hgeq : g = gStar := by omega
      subst hgeq
      rw [findQuadNonresAux, dite_eq_right (by omega : ¬ p ≤ gStar)]
      have hcond : natPowMod gStar ((p - 1) / 2) p = p - 1 :=
        (natPowMod_half_eq_sub_one_iff hp hp2).mpr hgPow
      simp only [hcond, ↓reduceIte]
    | succ k ih =>
      intro g hg_ge hgle hk
      have hglt : g < gStar := by omega
      rw [findQuadNonresAux, dite_eq_right (by omega : ¬ p ≤ g)]
      have hnot : natPowMod g ((p - 1) / 2) p ≠ p - 1 := by
        intro hEq
        exact leastQuadNonres_min hM hglt ⟨hg_ge, by omega, (natPowMod_half_eq_sub_one_iff hp hp2).mp hEq⟩
      simp only [hnot, ↓reduceIte]
      exact ih (g + 1) (by omega) (by omega) (by omega)
  exact hgen (gStar - 2) 2 le_rfl hg2 rfl

private def qnrStepFn (x : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (x.1 ≤ x.2) then .inr 0
  else if decide (natPowMod x.2 ((x.1 - 1) / 2) x.1 = x.1 - 1) then .inr x.2
  else .inl (x.1, x.2 + 1)

private noncomputable def ptmQnrStep :
    PTM2 nat2Enc (sumBitEnc nat2Enc natEnc) qnrStepFn :=
  let mP := PTM2.fst natEnc natEnc
  let mG := PTM2.snd natEnc natEnc
  let mDone := (mP.pair mG).comp PTM2.natLe
  let mPm1 := mP.comp (PTM2.subConst 1)
  let mExp := mPm1.comp PTM2.natShiftR1
  let mPow := (mG.pair (mExp.pair mP)).comp PTM2.natPowMod
  let mHit := (mPow.pair mPm1).comp PTM2.natEq
  let mZero := (PTM2.const nat2Enc natEnc 0).comp (PTM2.inr nat2Enc natEnc)
  let mFound := mG.comp (PTM2.inr nat2Enc natEnc)
  let mNext := (mP.pair (mG.comp (PTM2.addConst 1))).comp (PTM2.inl nat2Enc natEnc)
  (mDone.cond mZero (mHit.cond mFound mNext)).weaken (fun _ => rfl)

private noncomputable def tmQnrStep := ptmQnrStep.spec
private lemma polyTM2_qnrStep : PolyTM2 tmQnrStep := ptmQnrStep.poly
attribute [irreducible] tmQnrStep

private noncomputable def qnrStepC : ℕ := Classical.choose polyTM2_qnrStep
private noncomputable def qnrStepD : ℕ := Classical.choose (Classical.choose_spec polyTM2_qnrStep)

private lemma tmQnrStep_cost (x : ℕ × ℕ) :
    tmQnrStep.timeOf x ≤ qnrStepC * ((nat2Enc x).length + 1) ^ qnrStepD ∧
    tmQnrStep.spaceOf x ≤ qnrStepC * ((nat2Enc x).length + 1) ^ qnrStepD :=
  Classical.choose_spec (Classical.choose_spec polyTM2_qnrStep) x

private def qnrBoundW (x : ℕ × ℕ) : ℕ := 6 * ((nat2Enc x).length + 1)

private noncomputable def tmQnrLoop :
    TM2Spec nat2Enc natEnc (fun x => findQuadNonresAux x.1 x.2) :=
  tmLoopBounded (fun x => findQuadNonresAux x.1 x.2) tmQnrStep
    (fun x0 => (x0.1 + 1) * ((2 * qnrStepC + 20) * (qnrBoundW x0) ^ (qnrStepD + 1)))
    (fun x0 => (qnrStepC + 1) * (qnrBoundW x0) ^ (qnrStepD + 1))
    (fun x0 => by
      set W := qnrBoundW x0
      have hW1 : 1 ≤ W := by dsimp only [W, qnrBoundW]; omega
      have hWpow : W ^ qnrStepD ≤ W ^ (qnrStepD + 1) := Nat.pow_le_pow_right hW1 (by omega)
      have hWle : W ≤ W ^ (qnrStepD + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hW1 (by omega : 1 ≤ qnrStepD + 1)
      let I : ℕ × ℕ → Prop := fun q => q.1 = x0.1 ∧ q.2 ≤ max x0.1 x0.2
      let Φ : ℕ × ℕ → ℕ := fun q => q.1 - q.2
      refine loopTrace_of_measure_le I Φ (fun q => findQuadNonresAux q.1 q.2) (x0.1 + 1)
        ((2 * qnrStepC + 20) * W ^ (qnrStepD + 1)) ((qnrStepC + 1) * W ^ (qnrStepD + 1))
        (fun q ⟨hq1, hq2⟩ => by
          have hgLen : (natEnc q.2).length ≤ (natEnc x0.1).length + (natEnc x0.2).length := by
            rcases le_total x0.1 x0.2 with h | h
            · have := natEnc_length_mono (by omega : q.2 ≤ x0.2); omega
            · have := natEnc_length_mono (by omega : q.2 ≤ x0.1); omega
          have hInL : (nat2Enc q).length + 1 ≤ W := by
            have hlen0 := nat2Enc_len x0; have hlenq := nat2Enc_len q; rw [hq1] at hlenq; dsimp only [W, qnrBoundW]; omega
          have hOutL : (match qnrStepFn q with | .inl x' => (nat2Enc x').length | .inr b => (natEnc b).length) ≤ W := by
            dsimp only [qnrStepFn]
            by_cases h1 : q.1 ≤ q.2
            · simp only [h1, decide_true, ↓reduceIte, natEnc_length_zero]; omega
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : natPowMod q.2 ((q.1 - 1) / 2) q.1 = q.1 - 1
              · simp only [h2, decide_true, ↓reduceIte]; have hlenq := nat2Enc_len q; omega
              · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hsucc := natEnc_length_succ_le q.2; have hlen0 := nat2Enc_len x0
                have hlenn := nat2Enc_len (q.1, q.2 + 1); dsimp only at hlenn; rw [hq1] at hlenn ⊢
                dsimp only [W, qnrBoundW]; omega
          have hst := tmQnrStep_cost q
          have hpow_q : ((nat2Enc q).length + 1) ^ qnrStepD ≤ W ^ (qnrStepD + 1) := le_trans (Nat.pow_le_pow_left hInL _) hWpow
          have hTm : tmQnrStep.timeOf q ≤ qnrStepC * W ^ (qnrStepD + 1) := le_trans hst.1 (Nat.mul_le_mul_left _ hpow_q)
          have hSm : tmQnrStep.spaceOf q ≤ qnrStepC * W ^ (qnrStepD + 1) := le_trans hst.2 (Nat.mul_le_mul_left _ hpow_q)
          refine ⟨?_, ?_, ?_⟩
          · have hring : (2 * qnrStepC + 20) * W ^ (qnrStepD + 1) = 2 * (qnrStepC * W ^ (qnrStepD + 1)) + 20 * W ^ (qnrStepD + 1) := by ring
            cases hs : qnrStepFn q <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · have hring : (qnrStepC + 1) * W ^ (qnrStepD + 1) = qnrStepC * W ^ (qnrStepD + 1) + W ^ (qnrStepD + 1) := by ring
            cases hs : qnrStepFn q <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · dsimp only [qnrStepFn]
            by_cases h1 : q.1 ≤ q.2
            · simp only [h1, decide_true, ↓reduceIte]; rw [findQuadNonresAux, dite_eq_left h1]
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : natPowMod q.2 ((q.1 - 1) / 2) q.1 = q.1 - 1
              · simp only [h2, decide_true, ↓reduceIte]; rw [findQuadNonresAux, dite_eq_right h1]; simp only [h2, ↓reduceIte]
              · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨⟨hq1, by omega⟩, ?_, by dsimp only [Φ]; omega⟩
                conv_rhs => rw [findQuadNonresAux, dite_eq_right h1]; simp only [h2, ↓reduceIte])
        x0 ⟨rfl, le_max_right _ _⟩ (by dsimp only [Φ]; omega))

/-- Constructive `FinTM2` finding the least quadratic nonresidue `g ∈ [2, p - 1]` by scanning
`g = 2, 3, ..., p - 1`. -/
noncomputable def tmFindQuadNonres : TM2Spec natEnc natEnc (fun p => findQuadNonresAux p 2) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmQnrLoop

attribute [irreducible] tmFindQuadNonres

private lemma findQuadNonresAux_le (p g : ℕ) : findQuadNonresAux p g ≤ p := by
  generalize hk : p - g = k
  induction k generalizing g with
  | zero => rw [findQuadNonresAux, dite_eq_left (by omega : p ≤ g)]; exact Nat.zero_le p
  | succ k ih => rw [findQuadNonresAux, dite_eq_right (by omega : ¬ p ≤ g)]; split_ifs <;> [omega; exact ih (g + 1) (by omega)]

private lemma tmFindQuadNonres_cost :
    ∃ C d, ∀ p : ℕ,
      tmFindQuadNonres.timeOf p ≤ C * (p + 1) * ((natEnc p).length + 1) ^ d ∧
      tmFindQuadNonres.spaceOf p ≤ C * ((natEnc p).length + 1) ^ d := by
  let D := qnrStepD + 1; let K := (16 * (qnrStepC + 20) + 300) * 64 ^ D
  refine ⟨K, D, fun p => ?_⟩
  set L := (natEnc p).length + 1; set S := 64 ^ D * L ^ D
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have h2Len : (natEnc 2).length = 2 := rfl
  have hPairLen : (nat2Enc (p, 2)).length ≤ 4 * L := by rw [nat2Enc_len, h2Len]; dsimp only [L]; omega
  have hWle : qnrBoundW (p, 2) ≤ 30 * L := by dsimp only [qnrBoundW]; omega
  have hWpow : (qnrBoundW (p, 2)) ^ D ≤ S := by
    calc (qnrBoundW (p, 2)) ^ D ≤ (30 * L) ^ D := Nat.pow_le_pow_left hWle D
      _ = 30 ^ D * L ^ D := mul_pow 30 L D
      _ ≤ 64 ^ D * L ^ D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) D)
  have hL_le_S : L ≤ S := le_trans (by simpa [pow_one] using Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega : 1 ≤ D))
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow D 64 (by decide)))
  have hPL : (natEnc p).length ≤ S := by dsimp only [L] at hL_le_S; omega
  have h1S : 1 ≤ S := le_trans hL1 hL_le_S
  have hPairS : (nat2Enc (p, 2)).length ≤ 4 * S := le_trans hPairLen (Nat.mul_le_mul_left 4 hL_le_S)
  have hOutLen : (natEnc (findQuadNonresAux p 2)).length ≤ S := le_trans (natEnc_length_mono (findQuadNonresAux_le p 2)) hPL
  have hPair := fft_pair_cost (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2) p
    (t₁ := 10 * S) (t₂ := 10 * S) (s₁ := 10 * S) (s₂ := 10 * S) (l := 5 * S)
    (by rw [tm2Spec_id_timeOf]; omega) (by rw [tm2Spec_const_timeOf]; omega)
    (by rw [tm2Spec_id_spaceOf]; omega) (by rw [tm2Spec_const_spaceOf, h2Len]; omega) (by rw [h2Len]; omega)
  have hLoopT : tmQnrLoop.timeOf (p, 2) ≤ (p + 1) * ((2 * qnrStepC + 20) * S) + 40 * S := by
    dsimp only [tmQnrLoop]; rw [tmLoopBounded_timeOf]; dsimp only
    have hmul := Nat.mul_le_mul_left (p + 1) (Nat.mul_le_mul_left (2 * qnrStepC + 20) hWpow); dsimp only [D] at hmul; omega
  have hLoopS : tmQnrLoop.spaceOf (p, 2) ≤ (qnrStepC + 1) * S + 15 * S := by
    dsimp only [tmQnrLoop]; rw [tmLoopBounded_spaceOf]; dsimp only
    have hmul := Nat.mul_le_mul_left (qnrStepC + 1) hWpow; dsimp only [D] at hmul; omega
  have hcomp := fft_comp_cost (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmQnrLoop p
    hPair.1 hLoopT hPair.2 hLoopS (l := 8 * S)
    (by change (natEnc p).length + (nat2Enc (p, 2)).length + (natEnc (findQuadNonresAux p 2)).length + 1 ≤ 8 * S; omega)
  have hKeq : K * L ^ D = 16 * (qnrStepC * S) + 620 * S := by dsimp only [K, S]; ring
  have hKeqT : K * (p + 1) * L ^ D = (p + 1) * (16 * (qnrStepC * S) + 620 * S) := by dsimp only [K, S]; ring
  unfold tmFindQuadNonres
  constructor
  · rw [hKeqT]
    have h1 : 540 * S ≤ (p + 1) * (540 * S) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * ((p + 1) * ((2 * qnrStepC + 20) * S)) + (p + 1) * (540 * S) = (p + 1) * (4 * (qnrStepC * S) + 580 * S) := by ring
    have h3 : (p + 1) * (4 * (qnrStepC * S) + 580 * S) ≤ (p + 1) * (16 * (qnrStepC * S) + 620 * S) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [hKeq]
    have hqs : (qnrStepC + 1) * S = qnrStepC * S + S := by ring
    omega

/-! ## Section 4: `tmFindFFTPrime`, Exact Specification, and Lemma 3 Complexity -/

/-- Canonical binary encoding for 4-tuples `((p, ρ), (D_inv, ω))`. -/
abbrev nat4Enc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

/-- Constructive tuple `((p, ρ), (D_inv, ω))` returned by `tmFindFFTPrime`. -/
noncomputable def findFFTPrimeTuple (M : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let D := (FFTParams M).D
  let Q := (FFTParams M).Q
  let p := findFFTPrimeNat M
  let g := findQuadNonresAux p 2
  let ρ := natPowMod g ((p - 1) / D) p
  let D_inv := natPowMod D (p - 2) p
  let ω := natPowMod g ((p - 1) / Q) p
  ((p, ρ), (D_inv, ω))

private def computeRootsFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let D := x.1.1; let Q := x.1.2; let p := x.2.1; let g := x.2.2
  ((p, natPowMod g ((p - 1) / D) p), (natPowMod D (p - 2) p, natPowMod g ((p - 1) / Q) p))

private noncomputable def ptmComputeRoots : PTM2 nat4Enc nat4Enc computeRootsFn :=
  let mDQ := PTM2.fst nat2Enc nat2Enc; let mPG := PTM2.snd nat2Enc nat2Enc
  let mD := mDQ.comp (PTM2.fst natEnc natEnc); let mQ := mDQ.comp (PTM2.snd natEnc natEnc)
  let mP := mPG.comp (PTM2.fst natEnc natEnc); let mG := mPG.comp (PTM2.snd natEnc natEnc)
  let mPm1 := mP.comp (PTM2.subConst 1); let mPm2 := mP.comp (PTM2.subConst 2)
  let mRho := (mG.pair (((mPm1.pair mD).comp PTM2.natDiv).pair mP)).comp PTM2.natPowMod
  let mDinv := (mD.pair (mPm2.pair mP)).comp PTM2.natPowMod
  let mOmega := (mG.pair (((mPm1.pair mQ).comp PTM2.natDiv).pair mP)).comp PTM2.natPowMod
  ((mP.pair mRho).pair (mDinv.pair mOmega)).weaken (fun _ => rfl)

private noncomputable def tmComputeRoots := ptmComputeRoots.spec
private lemma polyTM2_computeRoots : PolyTM2 tmComputeRoots := ptmComputeRoots.poly
attribute [irreducible] tmComputeRoots

/-- **Paper Lemma 3 (`lem:fft-prime`) on `FinTM2`:**
Given `M`, constructs `((p, ρ), (D_inv, ω))` where `(p, ρ, D_inv)` matches `leastFFTPrimeData hM`
exactly and `ω` is a primitive `Q`-th root of unity in `ZMod p`. -/
noncomputable def tmFindFFTPrime : TM2Spec natEnc nat4Enc findFFTPrimeTuple :=
  let mDQP := TM2Spec.pair tmFFTParamsDQ tmFindLeastFFTPrime
  let mAddG := TM2Spec.pair (TM2Spec.fst nat2Enc natEnc)
    (TM2Spec.comp (TM2Spec.snd nat2Enc natEnc) (TM2Spec.pair (TM2Spec.id natEnc) tmFindQuadNonres))
  let mRaw := TM2Spec.comp (TM2Spec.comp mDQP mAddG) tmComputeRoots
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

attribute [irreducible] tmFindFFTPrime

/-- Exact correctness of `findFFTPrimeTuple M` for every `M ≥ 16`: matches `leastFFTPrimeData hM`
on `(p, ρ, D_inv)` and additionally yields a certified primitive `Q`-th root of unity `ω < p`. -/
theorem findFFTPrimeTuple_spec {M : ℕ} (hM : 16 ≤ M) :
    (findFFTPrimeTuple M).1.1 = (leastFFTPrimeData hM).p ∧
    (findFFTPrimeTuple M).1.2 = (leastFFTPrimeData hM).ρ.val ∧
    (findFFTPrimeTuple M).2.1 = (leastFFTPrimeData hM).D_inv.val ∧
    IsPrimitiveRoot ((findFFTPrimeTuple M).2.2 : ZMod (leastFFTPrime hM)) (FFTParams M).Q ∧
    (findFFTPrimeTuple M).2.2 < leastFFTPrime hM := by
  set p := leastFFTPrime hM
  set D := (FFTParams M).D
  set Q := (FFTParams M).Q
  have hp : p.Prime := leastFFTPrime_prime hM
  have : Fact p.Prime := ⟨hp⟩
  have hfp : findFFTPrimeNat M = p := by simp [findFFTPrimeNat, hM, p]
  have hg : findQuadNonresAux p 2 = leastQuadNonres hM := findQuadNonresAux_eq_leastQuadNonres hM
  have hDge4 := FFTParams.D_ge_four hM
  have hD_dvd := leastFFTPrime_D_dvd hM
  have hp_ge5 : 5 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hD_dvd; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [findFFTPrimeTuple, hfp, leastFFTPrimeData, p]
  · dsimp only [findFFTPrimeTuple, leastFFTPrimeData]
    rw [hfp, hg, natPowMod_eq_pow_mod hp.ne_zero]
    change (leastQuadNonres hM) ^ ((p - 1) / D) % p = (primitiveRoot hM).val
    unfold primitiveRoot; rw [← Nat.cast_pow, ZMod.val_natCast]
  · dsimp only [findFFTPrimeTuple, leastFFTPrimeData]
    rw [hfp, natPowMod_eq_pow_mod hp.ne_zero]
    have hD_ne : (D : ZMod p) ≠ 0 := by
      intro h0
      have hple := Nat.le_of_dvd (by omega : 0 < D) ((ZMod.natCast_eq_zero_iff D p).mp h0)
      have hDle := Nat.le_of_dvd (by omega : 0 < p - 1) hD_dvd
      omega
    have hpow_eq : (D : ZMod p) ^ (p - 2) = (D : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ hD_ne
      rw [mul_inv_cancel₀ hD_ne]
      have hexp : 1 + (p - 2) = p - 1 := by omega
      calc (D : ZMod p) * (D : ZMod p) ^ (p - 2)
          = (D : ZMod p) ^ 1 * (D : ZMod p) ^ (p - 2) := by rw [pow_one]
        _ = (D : ZMod p) ^ (1 + (p - 2)) := (pow_add _ _ _).symm
        _ = (D : ZMod p) ^ (p - 1) := by rw [hexp]
        _ = 1 := ZMod.pow_card_sub_one_eq_one hD_ne
    change D ^ (p - 2) % p = ((D : ZMod p)⁻¹).val
    rw [← hpow_eq, ← Nat.cast_pow, ZMod.val_natCast (n := p)]
  · dsimp only [findFFTPrimeTuple]
    rw [hfp, hg, natPowMod_eq_pow_mod hp.ne_zero]
    have hcast : (((leastQuadNonres hM ^ ((p - 1) / Q) % p : ℕ)) : ZMod p) =
        (leastQuadNonres hM : ZMod p) ^ ((p - 1) / Q) := by rw [ZMod.natCast_mod, Nat.cast_pow]
    rw [hcast]
    have hQ_dvd : Q ∣ p - 1 := by
      have hsub : p - 1 = leastFFTMultiplier hM * Q := by dsimp only [p, Q, leastFFTPrime]; omega
      rw [hsub]; exact dvd_mul_left Q _
    have hclog_ge1 : 1 ≤ Nat.clog 2 ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) := by
      have hpow : 1 ≤ (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) :=
        Nat.mul_pos (FFTParams.K₀_pos hM) Nat.one_le_two_pow
      exact le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
    simpa [Q, FFTParams.Q_def] using
      isPrimitiveRoot_of_half_pow_eq_neg_one (p := p)
        (d := Nat.clog 2 ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1)) hclog_ge1
        (by simpa [Q, FFTParams.Q_def] using hQ_dvd) _ (leastQuadNonres_spec hM).2.2
  · dsimp only [findFFTPrimeTuple]
    rw [hfp, natPowMod_eq_pow_mod hp.ne_zero]
    exact Nat.mod_lt _ hp.pos

private lemma natEnc_length_leastFFTPrime_le {C₀ M : ℕ} (hM : 16 ≤ M)
    (hp_le : leastFFTPrime hM ≤ C₀ * (FFTParams M).Q ^ 5) :
    (natEnc (leastFFTPrime hM)).length ≤ (natEnc C₀).length + 15 * (natEnc M).length + 40 := by
  have hQpow : (FFTParams M).Q ^ 5 ≤ (16 * M ^ 3) ^ 5 := Nat.pow_le_pow_left (FFTParams.Q_le_bound hM) 5
  have h16 : (16 * M ^ 3) ^ 5 = 2 ^ 20 * M ^ 15 := by ring
  have hple : leastFFTPrime hM ≤ C₀ * (2 ^ 20 * M ^ 15) :=
    le_trans hp_le (Nat.mul_le_mul_left C₀ (h16 ▸ hQpow))
  have hpowLen : ∀ (k a : ℕ), (natEnc (a ^ k)).length ≤ k * (natEnc a).length + k + 1 := by
    intro k a
    induction k with
    | zero => simp [natEnc_length_one]
    | succ k ih =>
      rw [pow_succ]
      have hmul := natEnc_length_mul_le (a ^ k) a
      have : (k + 1) * (natEnc a).length + (k + 1) + 1 =
          k * (natEnc a).length + k + 1 + (natEnc a).length + 1 := by ring
      omega
  have h1 := natEnc_length_mono hple
  have h2 := natEnc_length_mul_le C₀ (2 ^ 20 * M ^ 15)
  have h3 := natEnc_length_mul_le (2 ^ 20) (M ^ 15)
  have h4 : (natEnc (2 ^ 20)).length = 21 := by decide
  have h5 := hpowLen 15 M
  omega

private lemma natEnc_length_add_one_le_self {M : ℕ} (hM : 16 ≤ M) : (natEnc M).length + 1 ≤ M := by
  have hlog := natEnc_length_le_log2_add_one M
  have hpow : 2 ^ (Nat.log 2 M) ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hstep : ∀ k, k + 2 ≤ 2 ^ k ∨ k ≤ 2 := by
    intro k
    induction k with
    | zero => right; omega
    | succ k ih =>
      rcases ih with h | h
      · left; rw [pow_succ]; omega
      · by_cases hk : k = 2
        · subst hk; left; decide
        · right; omega
  rcases hstep (Nat.log 2 M) with hk | hk <;> omega

private lemma tmFindFFTPrime_combine_cost {M p Cdq Cp Cq Cr S : ℕ}
    (hM : 16 ≤ M) (hp : p = leastFFTPrime hM) (h1S : 1 ≤ S)
    (hML : (natEnc M).length ≤ S)
    (hDQL : (nat2Enc ((FFTParams M).D, (FFTParams M).Q)).length ≤ 5 * S)
    (hPL : (natEnc p).length ≤ S) (hGL : (natEnc (findQuadNonresAux p 2)).length ≤ S)
    (hOutL : (nat4Enc (findFFTPrimeTuple M)).length ≤ 20 * S)
    (hDQT : tmFFTParamsDQ.timeOf M ≤ Cdq * S) (hDQS : tmFFTParamsDQ.spaceOf M ≤ Cdq * S)
    (hPrT : tmFindLeastFFTPrime.timeOf M ≤ Cp * (p + 1) * S) (hPrS : tmFindLeastFFTPrime.spaceOf M ≤ Cp * S)
    (hQnT : tmFindQuadNonres.timeOf p ≤ Cq * (p + 1) * S) (hQnS : tmFindQuadNonres.spaceOf p ≤ Cq * S)
    (hRoT : tmComputeRoots.timeOf (((FFTParams M).D, (FFTParams M).Q), (p, findQuadNonresAux p 2)) ≤ Cr * S)
    (hRoS : tmComputeRoots.spaceOf (((FFTParams M).D, (FFTParams M).Q), (p, findQuadNonresAux p 2)) ≤ Cr * S) :
    tmFindFFTPrime.timeOf M ≤ (200 * (Cdq + Cp + Cq + Cr + 100)) * (p + 1) * S ∧
    tmFindFFTPrime.spaceOf M ≤ (200 * (Cdq + Cp + Cq + Cr + 100)) * S := by
  have hfp : findFFTPrimeNat M = p := by simp [findFFTPrimeNat, hM, hp]
  set dq := ((FFTParams M).D, (FFTParams M).Q)
  set g := findQuadNonresAux p 2
  change (nat2Enc dq).length ≤ 5 * S at hDQL
  change (natEnc g).length ≤ S at hGL
  have hDQP_len : (pairBitEnc nat2Enc natEnc (dq, p)).length ≤ 13 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPG_len : (nat2Enc (p, g)).length ≤ 5 * S := by rw [nat2Enc_len]; dsimp only; omega
  have hDQPG_len : (nat4Enc (dq, (p, g))).length ≤ 18 * S := by
    change (pairBitEnc nat2Enc nat2Enc (dq, (p, g))).length ≤ 18 * S
    rw [pairBitEnc_length]; dsimp only; omega
  let mDQP := TM2Spec.pair tmFFTParamsDQ tmFindLeastFFTPrime
  let mIdQnr := TM2Spec.pair (TM2Spec.id natEnc) tmFindQuadNonres
  let mPG := TM2Spec.comp (TM2Spec.snd nat2Enc natEnc) mIdQnr
  let mAddG := TM2Spec.pair (TM2Spec.fst nat2Enc natEnc) mPG
  have cDQP := fft_pair_cost tmFFTParamsDQ tmFindLeastFFTPrime M hDQT hPrT hDQS hPrS
    (l := 8 * S) (by change (natEnc M).length + (nat2Enc dq).length + (natEnc (findFFTPrimeNat M)).length + 1 ≤ 8 * S; rw [hfp]; omega)
  have cIdQ := fft_pair_cost (TM2Spec.id natEnc) tmFindQuadNonres p
    (t₁ := 10 * S) (s₁ := 10 * S)
    (by rw [tm2Spec_id_timeOf]; omega) hQnT (by rw [tm2Spec_id_spaceOf]; omega) hQnS
    (l := 4 * S) (by change (natEnc p).length + (natEnc p).length + (natEnc g).length + 1 ≤ 4 * S; omega)
  have cPG := fft_comp_cost (TM2Spec.snd nat2Enc natEnc) mIdQnr (dq, p)
    (t₁ := 30 * S) (s₁ := 30 * S)
    (by rw [tm2Spec_snd_timeOf]; dsimp only; omega) cIdQ.1
    (by rw [tm2Spec_snd_spaceOf]; dsimp only; omega) cIdQ.2
    (l := 20 * S) (by change (pairBitEnc nat2Enc natEnc (dq, p)).length + (natEnc p).length + (nat2Enc (p, g)).length + 1 ≤ 20 * S; omega)
  have cAddG := fft_pair_cost (TM2Spec.fst nat2Enc natEnc) mPG (dq, p)
    (t₁ := 40 * S) (s₁ := 40 * S)
    (by rw [tm2Spec_fst_timeOf]; dsimp only; omega) cPG.1
    (by rw [tm2Spec_fst_spaceOf]; dsimp only; omega) cPG.2
    (l := 24 * S) (by change (pairBitEnc nat2Enc natEnc (dq, p)).length + (nat2Enc dq).length + (nat2Enc (p, g)).length + 1 ≤ 24 * S; omega)
  have cAddG1 : mAddG.timeOf (dq, findFFTPrimeNat M) ≤ 8 * (Cq * (p + 1) * S) + 2000 * S := by
    rw [hfp]; dsimp only [mAddG]; omega
  have cAddG2 : mAddG.spaceOf (dq, findFFTPrimeNat M) ≤ Cq * S + 300 * S := by
    rw [hfp]; dsimp only [mAddG]; omega
  have c12 := fft_comp_cost mDQP mAddG M cDQP.1 cAddG1 cDQP.2 cAddG2
    (l := 33 * S) (by
      change (natEnc M).length + (pairBitEnc nat2Enc natEnc (dq, findFFTPrimeNat M)).length +
        (nat4Enc (dq, (findFFTPrimeNat M, findQuadNonresAux (findFFTPrimeNat M) 2))).length + 1 ≤ 33 * S
      rw [hfp]; exact (by change _ + _ + (nat4Enc (dq, (p, g))).length + 1 ≤ 33 * S; omega))
  have hRoT' : tmComputeRoots.timeOf (dq, (findFFTPrimeNat M, findQuadNonresAux (findFFTPrimeNat M) 2)) ≤ Cr * S := by
    rw [hfp]; exact hRoT
  have hRoS' : tmComputeRoots.spaceOf (dq, (findFFTPrimeNat M, findQuadNonresAux (findFFTPrimeNat M) 2)) ≤ Cr * S := by
    rw [hfp]; exact hRoS
  have cAll := fft_comp_cost (TM2Spec.comp mDQP mAddG) tmComputeRoots M c12.1 hRoT' c12.2 hRoS'
    (l := 40 * S) (by
      change (natEnc M).length +
        (nat4Enc (dq, (findFFTPrimeNat M, findQuadNonresAux (findFFTPrimeNat M) 2))).length +
        (nat4Enc (findFFTPrimeTuple M)).length + 1 ≤ 40 * S
      rw [hfp]; exact (by change _ + (nat4Enc (dq, (p, g))).length + _ + 1 ≤ 40 * S; omega))
  have hS_pS : S ≤ (p + 1) * S := Nat.le_mul_of_pos_left S (by omega)
  have hCdq_p : Cdq * S ≤ Cdq * (p + 1) * S := by
    calc Cdq * S ≤ Cdq * ((p + 1) * S) := Nat.mul_le_mul_left Cdq hS_pS
      _ = Cdq * (p + 1) * S := by ring
  have hCr_p : Cr * S ≤ Cr * (p + 1) * S := by
    calc Cr * S ≤ Cr * ((p + 1) * S) := Nat.mul_le_mul_left Cr hS_pS
      _ = Cr * (p + 1) * S := by ring
  have hTexp : (200 * (Cdq + Cp + Cq + Cr + 100)) * (p + 1) * S =
      200 * (Cdq * (p + 1) * S) + 200 * (Cp * (p + 1) * S) +
      200 * (Cq * (p + 1) * S) + 200 * (Cr * (p + 1) * S) + 20000 * ((p + 1) * S) := by ring
  have hSexp : (200 * (Cdq + Cp + Cq + Cr + 100)) * S =
      200 * (Cdq * S) + 200 * (Cp * S) + 200 * (Cq * S) + 200 * (Cr * S) + 20000 * S := by ring
  unfold tmFindFFTPrime
  change (TM2Spec.comp (TM2Spec.comp mDQP mAddG) tmComputeRoots).timeOf M ≤ _ ∧
    (TM2Spec.comp (TM2Spec.comp mDQP mAddG) tmComputeRoots).spaceOf M ≤ _
  rw [hTexp, hSexp]
  exact ⟨by omega, by omega⟩

private lemma fftPrime_bitLen_bounds {C₀ M : ℕ} (hM : 16 ≤ M)
    (hp_linnik : leastFFTPrime hM ≤ C₀ * (FFTParams M).Q ^ 5) :
    let B := (natEnc C₀).length + 50
    let L := (natEnc M).length + 1
    let p := leastFFTPrime hM
    leastFFTMultiplier hM ≤ p ∧ p ≤ C₀ * 16 ^ 5 * M ^ 15 ∧
    (natEnc p).length ≤ B * L ∧ (natEnc (FFTParams M).Q).length ≤ B * L ∧
    (natEnc (FFTParams M).D).length ≤ B * L ∧ (natEnc (findQuadNonresAux p 2)).length ≤ B * L ∧
    (nat4Enc (findFFTPrimeTuple M)).length ≤ 16 * (B * L) + 16 := by
  intro B L p
  have hp_M : p ≤ C₀ * 16 ^ 5 * M ^ 15 := by
    have h1 : (FFTParams M).Q ^ 5 ≤ (16 * M ^ 3) ^ 5 := Nat.pow_le_pow_left (FFTParams.Q_le_bound hM) 5
    have h2 : (16 * M ^ 3) ^ 5 = 16 ^ 5 * M ^ 15 := by ring
    calc p ≤ C₀ * (FFTParams M).Q ^ 5 := hp_linnik
      _ ≤ C₀ * (16 ^ 5 * M ^ 15) := Nat.mul_le_mul_left C₀ (h2 ▸ h1)
      _ = C₀ * 16 ^ 5 * M ^ 15 := by ring
  have hcMax_le_p : leastFFTMultiplier hM ≤ p := by
    dsimp only [p, leastFFTPrime]
    have hqpos : 1 ≤ (FFTParams M).Q := by have := FFTParams.K₀_mul_pow_lt_Q M; omega
    have := Nat.le_mul_of_pos_right (leastFFTMultiplier hM) hqpos; omega
  have hp_len : (natEnc p).length ≤ B * L := by
    have h1 := natEnc_length_leastFFTPrime_le hM hp_linnik; dsimp only [B, L]; nlinarith only [h1]
  have hQ_len : (natEnc (FFTParams M).Q).length ≤ B * L := by
    have hQ_le_p : (FFTParams M).Q ≤ p := by
      dsimp only [p, leastFFTPrime]
      have := Nat.le_mul_of_pos_left (FFTParams M).Q (leastFFTMultiplier_pos hM); omega
    exact le_trans (natEnc_length_mono hQ_le_p) hp_len
  have hD_len : (natEnc (FFTParams M).D).length ≤ B * L :=
    le_trans (natEnc_length_mono (Nat.le_of_dvd (by have := FFTParams.K₀_mul_pow_lt_Q M; omega)
      (FFTParams.D_dvd_Q hM))) hQ_len
  have hg_len : (natEnc (findQuadNonresAux p 2)).length ≤ B * L :=
    le_trans (natEnc_length_mono (findQuadNonresAux_le p 2)) hp_len
  have hp_pos : 0 < p := (leastFFTPrime_prime hM).pos
  have hmodLen : ∀ a e, (natEnc (natPowMod a e p)).length ≤ B * L := fun a e => by
    rw [natPowMod_eq_pow_mod hp_pos.ne']
    exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ hp_pos))) hp_len
  have hOutL : (nat4Enc (findFFTPrimeTuple M)).length ≤ 16 * (B * L) + 16 := by
    have hfp : findFFTPrimeNat M = p := by simp [findFFTPrimeNat, hM, p]
    dsimp only [findFFTPrimeTuple]; rw [hfp]
    have h1 := hmodLen (findQuadNonresAux p 2) ((p - 1) / (FFTParams M).D)
    have h2 := hmodLen (FFTParams M).D (p - 2)
    have h3 := hmodLen (findQuadNonresAux p 2) ((p - 1) / (FFTParams M).Q)
    simp only [nat4Enc, nat2Enc, pairBitEnc_length]
    change 2 * (2 * (natEnc p).length + 2 + (natEnc (natPowMod (findQuadNonresAux p 2) ((p - 1) / (FFTParams M).D) p)).length) + 2 +
      (2 * (natEnc (natPowMod (FFTParams M).D (p - 2) p)).length + 2 + (natEnc (natPowMod (findQuadNonresAux p 2) ((p - 1) / (FFTParams M).Q) p)).length) ≤ _
    omega
  exact ⟨hcMax_le_p, hp_M, hp_len, hQ_len, hD_len, hg_len, hOutL⟩

/-- **Paper Lemma 3 (`lem:fft-prime`) complexity theorem (poly time & polylog working space):**
Under `Model.UnconditionalLinnik5`, `tmFindFFTPrime` runs in `poly(M)` bit time and
`poly(log M)` working space for all `M ≥ 16`. -/
theorem tmFindFFTPrime_poly_time_polylog_space (hL : Model.UnconditionalLinnik5) :
    ∃ C d, ∀ (M : ℕ), 16 ≤ M →
      tmFindFFTPrime.timeOf M ≤ C * M ^ d ∧
      tmFindFFTPrime.spaceOf M ≤ C * ((natEnc M).length + 1) ^ d := by
  obtain ⟨C₀, _, hLinnik⟩ := fft_prime_bound hL
  obtain ⟨Cdq, ddq, hDQ⟩ := polyTM2_fftParamsDQ
  obtain ⟨Cp, dp, hPrime⟩ := tmFindLeastFFTPrime_cost
  obtain ⟨Cq, dq, hQnr⟩ := tmFindQuadNonres_cost
  obtain ⟨Cr, dr, hRoots⟩ := polyTM2_computeRoots
  let B := (natEnc C₀).length + 50
  let D := max (max ddq dp) (max dq dr) + 1
  let A := 16 * (B + 1)
  let K0 := (200 * (Cdq + Cp + Cq + Cr + 100)) * A ^ D
  let C_time := K0 * (C₀ * 16 ^ 5 + 2)
  refine ⟨max C_time K0, D + 15, fun M hM => ?_⟩
  set p := leastFFTPrime hM; set L := (natEnc M).length + 1; set S := A ^ D * L ^ D
  obtain ⟨hcMax_le_p, hp_M, hp_len, hQ_len, hD_len, hg_len, hOutBL⟩ :=
    fftPrime_bitLen_bounds hM (hLinnik M hM).1
  change (nat4Enc (findFFTPrimeTuple M)).length ≤ 16 * (B * L) + 16 at hOutBL
  change (natEnc p).length ≤ B * L at hp_len
  change (natEnc (FFTParams M).Q).length ≤ B * L at hQ_len
  change (natEnc (FFTParams M).D).length ≤ B * L at hD_len
  change (natEnc (findQuadNonresAux p 2)).length ≤ B * L at hg_len
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hA1 : 1 ≤ A := by dsimp only [A, B]; omega
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hpowS : ∀ (x d' : ℕ), x ≤ A * L → d' ≤ D → x ^ d' ≤ S := fun x d' hx hd' => by
    calc x ^ d' ≤ (A * L) ^ d' := Nat.pow_le_pow_left hx d'
      _ ≤ (A * L) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hA1 hL1) hd'
      _ = S := by rw [mul_pow]
  have hAL_le_S : A * L ≤ S := by simpa [pow_one] using hpowS (A * L) 1 le_rfl (by dsimp only [D]; omega)
  have hBL_le_S : B * L ≤ S := le_trans (Nat.mul_le_mul_right L (by dsimp only [A]; omega)) hAL_le_S
  have hL_le_S : L ≤ S := le_trans (Nat.le_mul_of_pos_left L hB1) hBL_le_S
  have h1S : 1 ≤ S := le_trans hL1 hL_le_S
  have hAL_eq : A * L = 16 * (B * L) + 16 * L := by dsimp only [A]; ring
  have hDQL : (nat2Enc ((FFTParams M).D, (FFTParams M).Q)).length ≤ 5 * S := by rw [nat2Enc_len]; dsimp only; omega
  have hPrL : (natEnc p).length + (natEnc M).length + 1 ≤ A * L := by dsimp only [L] at hp_len hAL_eq ⊢; omega
  have hRtL : (nat4Enc (((FFTParams M).D, (FFTParams M).Q), (p, findQuadNonresAux p 2))).length + 1 ≤ A * L := by
    simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega
  have hcomb := tmFindFFTPrime_combine_cost (Cdq := Cdq) (Cp := Cp) (Cq := Cq) (Cr := Cr) (S := S)
    hM rfl h1S (by dsimp only [L] at hL_le_S ⊢; omega) hDQL
    (le_trans hp_len hBL_le_S) (le_trans hg_len hBL_le_S) (by omega)
    (le_trans (hDQ M).1 (Nat.mul_le_mul_left _ (hpowS L ddq (Nat.le_mul_of_pos_left L hA1) (by dsimp only [D]; omega))))
    (le_trans (hDQ M).2 (Nat.mul_le_mul_left _ (hpowS L ddq (Nat.le_mul_of_pos_left L hA1) (by dsimp only [D]; omega))))
    (le_trans (hPrime M hM).1 (Nat.mul_le_mul (Nat.mul_le_mul_left Cp (by omega)) (hpowS _ dp hPrL (by dsimp only [D]; omega))))
    (le_trans (hPrime M hM).2 (Nat.mul_le_mul_left _ (hpowS _ dp hPrL (by dsimp only [D]; omega))))
    (le_trans (hQnr p).1 (Nat.mul_le_mul_left _ (hpowS _ dq (by omega) (by dsimp only [D]; omega))))
    (le_trans (hQnr p).2 (Nat.mul_le_mul_left _ (hpowS _ dq (by omega) (by dsimp only [D]; omega))))
    (le_trans (hRoots _).1 (Nat.mul_le_mul_left _ (hpowS _ dr hRtL (by dsimp only [D]; omega))))
    (le_trans (hRoots _).2 (Nat.mul_le_mul_left _ (hpowS _ dr hRtL (by dsimp only [D]; omega))))
  have hK0S : (200 * (Cdq + Cp + Cq + Cr + 100)) * S = K0 * L ^ D := by dsimp only [K0, S]; ring
  have hK0T : (200 * (Cdq + Cp + Cq + Cr + 100)) * (p + 1) * S = K0 * (p + 1) * L ^ D := by dsimp only [K0, S]; ring
  constructor
  · have hM15 : 1 ≤ M ^ 15 := Nat.one_le_pow 15 M (by omega)
    have hp1 : p + 1 ≤ (C₀ * 16 ^ 5 + 2) * M ^ 15 := by
      have : (C₀ * 16 ^ 5 + 2) * M ^ 15 = C₀ * 16 ^ 5 * M ^ 15 + 2 * M ^ 15 := by ring
      omega
    have hprod : K0 * (p + 1) * L ^ D ≤ C_time * M ^ (D + 15) := by
      calc K0 * (p + 1) * L ^ D
          ≤ K0 * ((C₀ * 16 ^ 5 + 2) * M ^ 15) * M ^ D :=
            Nat.mul_le_mul (Nat.mul_le_mul_left K0 hp1) (Nat.pow_le_pow_left (natEnc_length_add_one_le_self hM) D)
        _ = C_time * M ^ (D + 15) := by dsimp only [C_time]; rw [pow_add]; ring
    exact le_trans (hK0T ▸ hcomb.1) (le_trans hprod (Nat.mul_le_mul_right _ (le_max_left _ _)))
  · exact le_trans (hK0S ▸ hcomb.2) (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hL1 (by omega)))

/-- **Paper Lemma 3 (`lem:fft-prime`) complexity theorem (polynomial time & space in `M`):**
Under `Model.UnconditionalLinnik5`, `tmFindFFTPrime` runs in `poly(M)` time and `poly(M)` space
for all `M ≥ 16`. -/
theorem tmFindFFTPrime_poly_time_space (hL : Model.UnconditionalLinnik5) :
    ∃ C d, ∀ (M : ℕ), 16 ≤ M →
      tmFindFFTPrime.timeOf M ≤ C * M ^ d ∧
      tmFindFFTPrime.spaceOf M ≤ C * M ^ d := by
  obtain ⟨C, d, h⟩ := tmFindFFTPrime_poly_time_polylog_space hL
  exact ⟨C, d, fun M hM =>
    ⟨(h M hM).1, le_trans (h M hM).2 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (natEnc_length_add_one_le_self hM) d))⟩⟩

end PrimeDirichletTM2.TM2.BTNEngine
