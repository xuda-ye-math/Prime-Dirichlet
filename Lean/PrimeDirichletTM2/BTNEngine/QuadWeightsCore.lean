import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers
import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ComplexLog
import PrimeDirichletTM2.QuadratureMath.RotatedQuadrature

/-!
# Core Fixed-Point Complex Arithmetic, Padded `PTM2` Wrappers, and Quadrature Index Bijections

Shared foundation for `QuadPhaseEvalTM2`, `QuadLogEvalTM2`, and `QuadratureMachine`:
1. **`PolyTM2.condGuarded` & `polyBound_of_padComp`**: guarded conditional for value-polynomial
   primitives (turning `piFixed`, `log2Fixed`, `logSmallFixed`, `sinCosFixed`,
   `complexLogCircleFixed`, `expFixed`, `twoPow`, `intShiftL`, `roundHalfUp` into unconditional
   `PTM2` machines when given a unary pad `List Bool`), plus `tmReplicateFalse` to remove the pad
   at the top level with explicit polynomial cost in `((ea x).length + padLen x + 1)`.
2. **Signed-integer and padded transcendental `PTM2` primitives**.
3. **Complex fixed-point arithmetic (`IntPair = ℤ × ℤ` at scale `2^B`)**: `cMulFixed`,
   `cScaleFixed`, `cNeg`, `cExpFixed`, `cInvFixed`, `roundWeight`, with certified error bounds
   (including the exact `5/8` coordinate rounding bound matching `matrixChain_driver_tm2`).
4. **Canonical quadrature index bijections & `PolyTM2` flat-index decoders**:
   `PhaseTupleRaw`, `LogTupleRaw`, `QuadTupleRaw`, `phaseTupleEquivIdx`, `logTupleEquivIdx`,
   `quadTupleEquivIdx`, `tmPhaseTupleRawOfIdx`, `tmLogTupleRawOfIdx`, `tmQuadTupleRawOfIdx`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Guarded `PolyTM2.cond`, `tmReplicateFalse`, and Unpadded Cost Bridge -/

lemma boolListBitEnc_len_quad (l : List Bool) : (boolListBitEnc l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [boolListBitEnc, listBitEnc_cons_len, List.length_cons] at ih ⊢
    change 2 * 1 + 2 + _ = _; omega

lemma boolListBitEnc_replicate_false_len (n : ℕ) :
    (boolListBitEnc (List.replicate n false)).length = 4 * n := by
  rw [boolListBitEnc_len_quad, List.length_replicate]

/-- Guarded conditional polynomial certificate: the true branch `M₁` only needs polynomial cost
when `p a = true`. -/
lemma PolyTM2.condGuarded {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    {Mt : TM2Spec ea boolBitEnc p} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea eb g}
    (ht : PolyTM2 Mt)
    (h₁ : ∃ C₁ d₁, ∀ a, p a = true →
      M₁.timeOf a ≤ C₁ * ((ea a).length + 1) ^ d₁ ∧
      M₁.spaceOf a ≤ C₁ * ((ea a).length + 1) ^ d₁)
    (h₂ : PolyTM2 M₂) :
    PolyTM2 (TM2Spec.cond Mt M₁ M₂) := by
  rcases ht with ⟨Ct, dt, hbt⟩
  rcases h₁ with ⟨C₁, d₁, hb₁⟩
  rcases h₂ with ⟨C₂, d₂, hb₂⟩
  set D := max 1 (max dt (max d₁ d₂))
  set K := 10 * (Ct + C₁ + C₂) + 30
  refine ⟨K, D, fun a => ?_⟩
  set L := (ea a).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_D : L ≤ L ^ D := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have htD : L ^ dt ≤ L ^ D := Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have h1D : L ^ d₁ ≤ L ^ D :=
    Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h2D : L ^ d₂ ≤ L ^ D :=
    Nat.pow_le_pow_right hL1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have htt : Mt.timeOf a ≤ Ct * L ^ D := le_trans (hbt a).1 (Nat.mul_le_mul_left _ htD)
  have hts : Mt.spaceOf a ≤ Ct * L ^ D := le_trans (hbt a).2 (Nat.mul_le_mul_left _ htD)
  have h2t : M₂.timeOf a ≤ C₂ * L ^ D := le_trans (hb₂ a).1 (Nat.mul_le_mul_left _ h2D)
  have h2s : M₂.spaceOf a ≤ C₂ * L ^ D := le_trans (hb₂ a).2 (Nat.mul_le_mul_left _ h2D)
  have hbt' : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ C₁ * L ^ D + C₂ * L ^ D := by
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have h1t : M₁.timeOf a ≤ C₁ * L ^ D := le_trans (hb₁ a hp).1 (Nat.mul_le_mul_left _ h1D)
      omega
  have hbs' : (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ C₁ * L ^ D + C₂ * L ^ D := by
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have h1s : M₁.spaceOf a ≤ C₁ * L ^ D := le_trans (hb₁ a hp).2 (Nat.mul_le_mul_left _ h1D)
      omega
  have hout : (eb (if p a then f a else g a)).length ≤ C₁ * L ^ D + C₂ * L ^ D := by
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := tm2Spec_output_length_le_spaceOf M₂ a; omega
    · simp only [↓reduceIte]
      have h1s : M₁.spaceOf a ≤ C₁ * L ^ D := le_trans (hb₁ a hp).2 (Nat.mul_le_mul_left _ h1D)
      have := tm2Spec_output_length_le_spaceOf M₁ a; omega
  have hct := tm2Spec_cond_timeOf Mt M₁ M₂ a
  have hcs := tm2Spec_cond_spaceOf_le Mt M₁ M₂ a
  have hLD1 : 1 ≤ L ^ D := one_le_pow₀ hL1
  have hea_le : (ea a).length ≤ L ^ D := by omega
  have hK : K * L ^ D = 10 * (Ct * L ^ D) + 10 * (C₁ * L ^ D) + 10 * (C₂ * L ^ D) + 30 * L ^ D := by
    dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

noncomputable def PTM2.condGuarded {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (Mt : PTM2 ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : PTM2 ea eb g)
    (h₁ : ∃ C₁ d₁, ∀ a, p a = true →
      M₁.timeOf a ≤ C₁ * ((ea a).length + 1) ^ d₁ ∧
      M₁.spaceOf a ≤ C₁ * ((ea a).length + 1) ^ d₁) :
    PTM2 ea eb (fun a => if p a then f a else g a) :=
  ⟨TM2Spec.cond Mt.spec M₁ M₂.spec, PolyTM2.condGuarded Mt.poly h₁ M₂.poly⟩

private abbrev repStEnc : ℕ × List Bool → List Bool := pairBitEnc natEnc boolListBitEnc

private noncomputable def ptmRepFalseStep :
    PTM2 repStEnc (sumBitEnc repStEnc boolListBitEnc)
      (fun p => if decide (p.1 = 0) then .inr p.2 else .inl (p.1 - 1, false :: p.2)) :=
  let mN := PTM2.fst natEnc boolListBitEnc
  let mL := PTM2.snd natEnc boolListBitEnc
  ((mN.comp PTM2.isZero).cond
    (mL.comp (PTM2.inr repStEnc boolListBitEnc))
    (((mN.comp (PTM2.subConst 1)).pair
      (((PTM2.const repStEnc boolBitEnc false).pair mL).comp (PTM2.listCons boolBitEnc))).comp
      (PTM2.inl repStEnc boolListBitEnc))).weaken (fun _ => rfl)

private noncomputable def tmRepFalseStep := ptmRepFalseStep.spec
private lemma polyTM2_repFalseStep : PolyTM2 tmRepFalseStep := ptmRepFalseStep.poly
attribute [irreducible] tmRepFalseStep

/-- Bundled `tmReplicateFalse` together with its polynomial-in-value cost certificate. -/
private noncomputable def tmReplicateFalsePack :
    Σ' M : TM2Spec natEnc boolListBitEnc (fun n => List.replicate n false),
      ∃ C d : ℕ, ∀ n : ℕ, M.timeOf n ≤ C * (n + 1) ^ d ∧ M.spaceOf n ≤ C * (n + 1) ^ d := by
  let Cm := Classical.choose polyTM2_repFalseStep
  let dm := Classical.choose (Classical.choose_spec polyTM2_repFalseStep)
  have hMb : ∀ q, tmRepFalseStep.timeOf q ≤ Cm * ((repStEnc q).length + 1) ^ dm ∧
      tmRepFalseStep.spaceOf q ≤ Cm * ((repStEnc q).length + 1) ^ dm :=
    Classical.choose_spec (Classical.choose_spec polyTM2_repFalseStep)
  let stepB : ℕ × List Bool → ℕ := fun p0 => (8 * (p0.1 + p0.2.length + 1)) ^ (dm + 1)
  let stepT : ℕ × List Bool → ℕ := fun p0 => (6 * Cm + 20) * stepB p0
  let stepS : ℕ × List Bool → ℕ := fun p0 => (Cm + 2) * stepB p0
  let mLoop : TM2Spec repStEnc boolListBitEnc (fun p : ℕ × List Bool => List.replicate p.1 false ++ p.2) :=
    tmLoopBounded (fun p : ℕ × List Bool => List.replicate p.1 false ++ p.2) tmRepFalseStep
      (fun p0 => (p0.1 + 1) * stepT p0) stepS (fun p0 => by
        refine loopTrace_of_measure_le
          (fun q : ℕ × List Bool =>
            List.replicate q.1 false ++ q.2 = List.replicate p0.1 false ++ p0.2 ∧
            q.1 ≤ p0.1 ∧ q.1 + q.2.length = p0.1 + p0.2.length)
          (fun q => q.1) (fun _ => List.replicate p0.1 false ++ p0.2)
          (p0.1 + 1) (stepT p0) (stepS p0) (fun q ⟨hinv, hq1, hqlen⟩ => ?_) p0
          ⟨rfl, le_rfl, rfl⟩ le_rfl
        have hlen : (repStEnc q).length + 1 ≤ 8 * (p0.1 + p0.2.length + 1) := by
          have h1 := natEnc_length_le_self q.1
          simp only [repStEnc, pairBitEnc_length, boolListBitEnc_len_quad]; omega
        have hW1 : 1 ≤ 8 * (p0.1 + p0.2.length + 1) := by omega
        have hpow : ((repStEnc q).length + 1) ^ dm ≤ stepB p0 :=
          le_trans (Nat.pow_le_pow_left hlen dm) (Nat.pow_le_pow_right hW1 (Nat.le_succ dm))
        have hlenB : (repStEnc q).length + 1 ≤ stepB p0 :=
          le_trans hlen (le_trans (by simp : 8 * (p0.1 + p0.2.length + 1) ≤ (8 * (p0.1 + p0.2.length + 1)) ^ 1)
            (Nat.pow_le_pow_right hW1 (Nat.succ_pos dm)))
        have hMt : tmRepFalseStep.timeOf q ≤ Cm * stepB p0 := le_trans (hMb q).1 (Nat.mul_le_mul_left _ hpow)
        have hMs : tmRepFalseStep.spaceOf q ≤ Cm * stepB p0 := le_trans (hMb q).2 (Nat.mul_le_mul_left _ hpow)
        have hOut := tm2Spec_output_length_le_spaceOf tmRepFalseStep q
        have hstT : stepT p0 = 6 * (Cm * stepB p0) + 20 * stepB p0 := by dsimp only [stepT]; ring
        have hstS : stepS p0 = Cm * stepB p0 + 2 * stepB p0 := by dsimp only [stepS]; ring
        refine ⟨by cases hq : q.1 <;> simp only [hq, decide_true, Nat.succ_ne_zero, decide_false,
            Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons] at hOut ⊢ <;> omega,
          by cases hq : q.1 <;> simp only [hq, decide_true, Nat.succ_ne_zero, decide_false,
            Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons] at hOut ⊢ <;> omega, ?_⟩
        cases hq : q.1 with
        | zero => simp; simpa [hq] using hinv
        | succ k =>
          simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          refine ⟨⟨?_, by omega, by simp; omega⟩, trivial, by omega⟩
          rw [← hinv, hq, List.replicate_succ', List.append_assoc]; rfl)
  let mFull := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc boolBitEnc)) mLoop
  let M : TM2Spec natEnc boolListBitEnc (fun n => List.replicate n false) :=
    mFull.weaken (fun n => by simp) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨M, 20 * (6 * Cm + 20) * 8 ^ (dm + 1) + 400, dm + 2, fun n => ?_⟩
  set D := dm + 2
  set K := 20 * (6 * Cm + 20) * 8 ^ (dm + 1) + 400
  have hnL : (natEnc n).length ≤ n := natEnc_length_le_self n
  have hN1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hND : n + 1 ≤ (n + 1) ^ D := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN1 (show 1 ≤ D by omega)
  have hN1D : (n + 1) ^ (dm + 1) ≤ (n + 1) ^ D := Nat.pow_le_pow_right hN1 (by omega)
  have hB : (8 * (n + 0 + 1)) ^ (dm + 1) = 8 ^ (dm + 1) * (n + 1) ^ (dm + 1) := by
    rw [add_zero, Nat.mul_pow]
  have hTmul : (n + 1) * ((6 * Cm + 20) * (8 * (n + 0 + 1)) ^ (dm + 1)) =
      (6 * Cm + 20) * 8 ^ (dm + 1) * (n + 1) ^ D := by
    rw [hB]; dsimp only [D]; rw [pow_succ']; ring
  have hSmul : (Cm + 2) * (8 * (n + 0 + 1)) ^ (dm + 1) ≤
      (6 * Cm + 20) * 8 ^ (dm + 1) * (n + 1) ^ D := by
    rw [hB]
    have h1 : (Cm + 2) * 8 ^ (dm + 1) ≤ (6 * Cm + 20) * 8 ^ (dm + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    calc (Cm + 2) * (8 ^ (dm + 1) * (n + 1) ^ (dm + 1))
        = ((Cm + 2) * 8 ^ (dm + 1)) * (n + 1) ^ (dm + 1) := by ring
      _ ≤ ((6 * Cm + 20) * 8 ^ (dm + 1)) * (n + 1) ^ D := Nat.mul_le_mul h1 hN1D
  have hOut : (boolListBitEnc (List.replicate n false)).length ≤ 4 * (n + 1) ^ D := by
    rw [boolListBitEnc_replicate_false_len]; omega
  have hKeq : K * (n + 1) ^ D = 20 * ((6 * Cm + 20) * 8 ^ (dm + 1) * (n + 1) ^ D) + 400 * (n + 1) ^ D := by
    dsimp only [K]; ring
  have hpt' : ((TM2Spec.id natEnc).pair (tmListNil natEnc boolBitEnc)).timeOf n ≤ 30 * (natEnc n).length + 80 := by
    rw [tm2Spec_pair_timeOf, tm2Spec_id_timeOf]
    simp only [tmListNil, tm2Spec_const_timeOf, listBitEnc_nil_len]; omega
  have hps' : ((TM2Spec.id natEnc).pair (tmListNil natEnc boolBitEnc)).spaceOf n ≤ 12 * (natEnc n).length + 15 := by
    have h := tm2Spec_pair_spaceOf_le (TM2Spec.id natEnc) (tmListNil natEnc boolBitEnc) n
    rw [tm2Spec_id_spaceOf] at h
    have hc : (tmListNil natEnc boolBitEnc).spaceOf n ≤ 2 * (natEnc n).length + 2 := by
      simp only [tmListNil, tm2Spec_const_spaceOf, listBitEnc_nil_len]; omega
    have hnil : (listBitEnc boolBitEnc []).length = 0 := listBitEnc_nil_len _
    omega
  have hrep : (repStEnc (n, [])).length = 2 * (natEnc n).length + 2 := by
    simp [repStEnc, pairBitEnc_length, boolListBitEnc, listBitEnc_nil_len]
  have hlt : mLoop.timeOf (n, []) = 4 * (repStEnc (n, [])).length +
      (n + 1) * ((6 * Cm + 20) * (8 * (n + 0 + 1)) ^ (dm + 1)) +
      4 * (boolListBitEnc (List.replicate n false)).length + 14 := by
    dsimp only [mLoop, stepT, stepB]; rw [tmLoopBounded_timeOf]; simp [List.append_nil]
  have hls : mLoop.spaceOf (n, []) ≤ (Cm + 2) * (8 * (n + 0 + 1)) ^ (dm + 1) +
      4 * max (repStEnc (n, [])).length (boolListBitEnc (List.replicate n false)).length + 12 := by
    dsimp only [mLoop, stepS, stepB]; rw [tmLoopBounded_spaceOf]; simp only [List.length_nil, List.append_nil]
    omega
  have h1D : 1 ≤ (n + 1) ^ D := one_le_pow₀ hN1
  have hct' : mFull.timeOf n =
      2 * ((TM2Spec.id natEnc).pair (tmListNil natEnc boolBitEnc)).timeOf n + 2 * mLoop.timeOf (n, []) +
      4 * (natEnc n).length + 4 * (repStEnc (n, [])).length +
      4 * (boolListBitEnc (List.replicate n false)).length + 18 := by
    dsimp only [mFull]; rw [tm2Spec_comp_timeOf]; dsimp only; rw [List.append_nil]
  have hcs' : mFull.spaceOf n ≤
      ((TM2Spec.id natEnc).pair (tmListNil natEnc boolBitEnc)).spaceOf n + mLoop.spaceOf (n, []) +
      2 * (natEnc n).length + (repStEnc (n, [])).length +
      2 * (boolListBitEnc (List.replicate n false)).length + 1 := by
    have h := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc boolBitEnc)) mLoop n
    dsimp only [mFull] at h ⊢; rw [List.append_nil] at h; exact h
  change mFull.timeOf n ≤ K * (n + 1) ^ D ∧ mFull.spaceOf n ≤ K * (n + 1) ^ D
  constructor <;> omega


/-- Construct `List.replicate n false` from binary `n : ℕ` in polynomial time and space in `n + 1`. -/
noncomputable def tmReplicateFalse :
    TM2Spec natEnc boolListBitEnc (fun n => List.replicate n false) := tmReplicateFalsePack.1

theorem tmReplicateFalse_poly :
    ∃ C d : ℕ, ∀ n : ℕ,
      tmReplicateFalse.timeOf n ≤ C * (n + 1) ^ d ∧
      tmReplicateFalse.spaceOf n ≤ C * (n + 1) ^ d := tmReplicateFalsePack.2

attribute [irreducible] tmReplicateFalse

/-- Remove the unary pad from any `PolyTM2` padded machine using a `PolyTM2` pad-length machine,
yielding explicit polynomial time and space in `(ea x).length + padLen x + 1`. -/
noncomputable def unpadTM2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {padLen : α → ℕ} {f_pad : α × List Bool → β}
    (mLen : PTM2 ea natEnc padLen)
    (M_pad : PTM2 (pairBitEnc ea boolListBitEnc) eb f_pad) :
    TM2Spec ea eb (fun x => f_pad (x, List.replicate (padLen x) false)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mLen.spec tmReplicateFalse)) M_pad.spec

theorem unpadTM2_cost {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {padLen : α → ℕ} {f_pad : α × List Bool → β}
    (mLen : PTM2 ea natEnc padLen)
    (M_pad : PTM2 (pairBitEnc ea boolListBitEnc) eb f_pad) :
    ∃ C d : ℕ, ∀ x : α,
      (unpadTM2 mLen M_pad).timeOf x ≤ C * ((ea x).length + padLen x + 1) ^ d ∧
      (unpadTM2 mLen M_pad).spaceOf x ≤ C * ((ea x).length + padLen x + 1) ^ d := by
  rcases mLen.poly with ⟨Cl, dl, hL⟩
  rcases tmReplicateFalse_poly with ⟨Cr, dr, hR⟩
  rcases M_pad.poly with ⟨Cm, dm, hM⟩
  set D := max 1 (max dl (max dr dm))
  set K := 40 * (Cl + Cr + Cm * 8 ^ dm + 10)
  refine ⟨K, D, fun x => ?_⟩
  set N := (ea x).length + padLen x + 1
  have hN1 : 1 ≤ N := by omega
  have hND : N ≤ N ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hN1 (le_max_left 1 _)
  have h1D : 1 ≤ N ^ D := one_le_pow₀ hN1
  have hLt : mLen.spec.timeOf x ≤ Cl * N ^ D := by
    have h1 : ((ea x).length + 1) ^ dl ≤ N ^ D :=
      le_trans (Nat.pow_le_pow_left (by omega) dl)
        (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact le_trans (hL x).1 (Nat.mul_le_mul_left _ h1)
  have hLs : mLen.spec.spaceOf x ≤ Cl * N ^ D := by
    have h1 : ((ea x).length + 1) ^ dl ≤ N ^ D :=
      le_trans (Nat.pow_le_pow_left (by omega) dl)
        (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact le_trans (hL x).2 (Nat.mul_le_mul_left _ h1)
  have hLo : (natEnc (padLen x)).length ≤ Cl * N ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf mLen.spec x) hLs
  have hRt : tmReplicateFalse.timeOf (padLen x) ≤ Cr * N ^ D := by
    have h1 : (padLen x + 1) ^ dr ≤ N ^ D :=
      le_trans (Nat.pow_le_pow_left (by omega) dr)
        (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact le_trans (hR (padLen x)).1 (Nat.mul_le_mul_left _ h1)
  have hRs : tmReplicateFalse.spaceOf (padLen x) ≤ Cr * N ^ D := by
    have h1 : (padLen x + 1) ^ dr ≤ N ^ D :=
      le_trans (Nat.pow_le_pow_left (by omega) dr)
        (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact le_trans (hR (padLen x)).2 (Nat.mul_le_mul_left _ h1)
  have hPairLen : (pairBitEnc ea boolListBitEnc (x, List.replicate (padLen x) false)).length + 1 ≤ 8 * N := by
    rw [pairBitEnc_length]; dsimp only; rw [boolListBitEnc_replicate_false_len]; omega
  have hPairPow : ((pairBitEnc ea boolListBitEnc (x, List.replicate (padLen x) false)).length + 1) ^ dm ≤
      8 ^ dm * N ^ D := by
    calc _ ≤ (8 * N) ^ dm := Nat.pow_le_pow_left hPairLen dm
      _ = 8 ^ dm * N ^ dm := Nat.mul_pow 8 N dm
      _ ≤ 8 ^ dm * N ^ D := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hMt : M_pad.spec.timeOf (x, List.replicate (padLen x) false) ≤ Cm * 8 ^ dm * N ^ D := by
    simpa only [mul_assoc] using le_trans (hM _).1 (Nat.mul_le_mul_left _ hPairPow)
  have hMs : M_pad.spec.spaceOf (x, List.replicate (padLen x) false) ≤ Cm * 8 ^ dm * N ^ D := by
    simpa only [mul_assoc] using le_trans (hM _).2 (Nat.mul_le_mul_left _ hPairPow)
  have hMo : (eb (f_pad (x, List.replicate (padLen x) false))).length ≤ Cm * 8 ^ dm * N ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M_pad.spec _) hMs
  have hRepL : (boolListBitEnc (List.replicate (padLen x) false)).length ≤ 4 * N ^ D := by
    rw [boolListBitEnc_replicate_false_len]; omega
  dsimp only [unpadTM2]
  have hct1 := tm2Spec_comp_timeOf (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mLen.spec tmReplicateFalse)) M_pad.spec x
  have hcs1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mLen.spec tmReplicateFalse)) M_pad.spec x
  have hpt := tm2Spec_pair_timeOf (TM2Spec.id ea) (TM2Spec.comp mLen.spec tmReplicateFalse) x
  have hps := tm2Spec_pair_spaceOf_le (TM2Spec.id ea) (TM2Spec.comp mLen.spec tmReplicateFalse) x
  have hct2 := tm2Spec_comp_timeOf mLen.spec tmReplicateFalse x
  have hcs2 := tm2Spec_comp_spaceOf_le mLen.spec tmReplicateFalse x
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf] at hpt hps
  have hKeq : K * N ^ D = 40 * (Cl * N ^ D) + 40 * (Cr * N ^ D) +
      40 * (Cm * 8 ^ dm * N ^ D) + 400 * N ^ D := by dsimp only [K]; ring
  constructor <;> omega

/-- Lift a value-polynomial machine on `α` to `PolySize size` whenever `(ea a).length + val a ≤ c * size a ^ k`. -/
lemma polySize_of_valuePoly {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {size val : α → ℕ} {M : TM2Spec ea eb f}
    (_hSize : ∀ a, 1 ≤ size a)
    (hM : ∃ C d, ∀ a, M.timeOf a ≤ C * ((ea a).length + val a + 1) ^ d ∧
      M.spaceOf a ≤ C * ((ea a).length + val a + 1) ^ d)
    {c k : ℕ} (hVal : ∀ a, (ea a).length + val a + 1 ≤ c * (size a) ^ k) :
    PolySize size M := by
  rcases hM with ⟨C, d, h⟩
  refine ⟨C * c ^ d, k * d, fun a => ?_⟩
  have hpow : ((ea a).length + val a + 1) ^ d ≤ c ^ d * (size a) ^ (k * d) := by
    calc _ ≤ (c * (size a) ^ k) ^ d := Nat.pow_le_pow_left (hVal a) d
      _ = c ^ d * (size a) ^ (k * d) := by rw [Nat.mul_pow, ← pow_mul]
  exact ⟨by simpa only [mul_assoc] using le_trans (h a).1 (Nat.mul_le_mul_left _ hpow),
    by simpa only [mul_assoc] using le_trans (h a).2 (Nat.mul_le_mul_left _ hpow)⟩

/-! ## Section 2: `PTM2` Wrappers for Signed Integer & Padded Transcendental Primitives -/

lemma polyTM2_intIsNeg : PolyTM2 tmIntIsNeg :=
  ⟨20, 1, fun z => by
    have h := tmIntIsNeg_cost z
    simp only [intBitEnc_length, pow_one]; omega⟩

lemma polyTM2_intNatAbs : PolyTM2 tmIntNatAbs :=
  ⟨20, 1, fun z => by
    have h := tmIntNatAbs_cost z
    simp only [intBitEnc_length, pow_one]; omega⟩

lemma polyTM2_natToInt : PolyTM2 tmNatToInt :=
  ⟨20, 1, fun n => by
    have h := tmNatToInt_cost n
    simp only [pow_one]; omega⟩

lemma polyTM2_negNatToInt : PolyTM2 tmNegNatToInt :=
  ⟨20, 1, fun n => by
    have h := tmNegNatToInt_cost n
    simp only [pow_one]; omega⟩

lemma polyTM2_intNeg : PolyTM2 tmIntNeg :=
  ⟨500, 1, fun z => by
    have h := tmIntNeg_cost z
    simp only [intBitEnc_length, pow_one]; omega⟩

lemma polyTM2_intAdd : PolyTM2 tmIntAdd :=
  ⟨3 * 10 ^ 5, 1, fun p => by
    have h := tmIntAdd_cost p
    simp only [int2Enc_length, pow_one]; omega⟩

lemma polyTM2_intSub : PolyTM2 tmIntSub :=
  ⟨6 * 10 ^ 5, 1, fun p => by
    have h := tmIntSub_cost p
    simp only [int2Enc_length, pow_one]; omega⟩

lemma polyTM2_intMul : PolyTM2 tmIntMul :=
  ⟨5 * 10 ^ 7, 2, fun p => by
    have h := tmIntMul_cost p
    set L := (int2Enc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hle : (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1 ≤ L := by
      simp only [L, int2Enc_length]; omega
    have hsq := Nat.pow_le_pow_left hle 2
    exact ⟨by nlinarith only [h.1, hsq, hL1, hLsq], by nlinarith only [h.2, hle, hL1, hLsq]⟩⟩

lemma polyTM2_intDivFloor : PolyTM2 tmIntDivFloor :=
  ⟨5 * 10 ^ 10, 2, fun p => by
    have h := tmIntDivFloor_cost p
    set L := (int2Enc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hle : (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1 ≤ L := by
      simp only [L, int2Enc_length]; omega
    have hsq := Nat.pow_le_pow_left hle 2
    exact ⟨by nlinarith only [h.1, hsq, hL1, hLsq], by nlinarith only [h.2, hle, hL1, hLsq]⟩⟩

lemma polyTM2_intShiftR : PolyTM2 tmIntShiftR :=
  ⟨4 * 10 ^ 6, 2, fun p => by
    have h := tmIntShiftR_cost p
    set L := (pairBitEnc intBitEnc natEnc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h1 : (natEnc p.1.natAbs).length + 1 ≤ L := by
      simp only [L, pairBitEnc_length, intBitEnc_length]; omega
    have h2 : (natEnc p.1.natAbs).length + (natEnc p.2).length + 1 ≤ L := by
      simp only [L, pairBitEnc_length, intBitEnc_length]; omega
    have hmul : ((natEnc p.1.natAbs).length + 1) * ((natEnc p.1.natAbs).length + (natEnc p.2).length + 1) ≤ L ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h1 h2
    exact ⟨by nlinarith only [h.1, hmul, hL1, hLsq], by nlinarith only [h.2, h2, hL1, hLsq]⟩⟩

lemma polyTM2_intScaleMul : PolyTM2 tmIntScaleMul :=
  ⟨5 * 10 ^ 8, 2, fun p => by
    have h := tmIntScaleMul_cost p
    set L := (pairBitEnc int2Enc natEnc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hle : (natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + (natEnc p.2).length + 1 ≤ L := by
      simp only [L, pairBitEnc_length, int2Enc, intBitEnc_length]; omega
    have hsq := Nat.pow_le_pow_left hle 2
    exact ⟨by nlinarith only [h.1, hsq, hL1, hLsq], by nlinarith only [h.2, hle, hL1, hLsq]⟩⟩

noncomputable def PTM2.intIsNeg : PTM2 intBitEnc boolBitEnc (fun z => decide (z < 0)) := ⟨tmIntIsNeg, polyTM2_intIsNeg⟩
noncomputable def PTM2.intNatAbs : PTM2 intBitEnc natEnc Int.natAbs := ⟨tmIntNatAbs, polyTM2_intNatAbs⟩
noncomputable def PTM2.natToInt : PTM2 natEnc intBitEnc (fun n : ℕ => (n : ℤ)) := ⟨tmNatToInt, polyTM2_natToInt⟩
noncomputable def PTM2.negNatToInt : PTM2 natEnc intBitEnc (fun n : ℕ => -(n : ℤ)) := ⟨tmNegNatToInt, polyTM2_negNatToInt⟩
noncomputable def PTM2.intNeg : PTM2 intBitEnc intBitEnc (fun z : ℤ => -z) := ⟨tmIntNeg, polyTM2_intNeg⟩
noncomputable def PTM2.intAdd : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 + p.2) := ⟨tmIntAdd, polyTM2_intAdd⟩
noncomputable def PTM2.intSub : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 - p.2) := ⟨tmIntSub, polyTM2_intSub⟩
noncomputable def PTM2.intMul : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 * p.2) := ⟨tmIntMul, polyTM2_intMul⟩
noncomputable def PTM2.intDivFloor : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => Int.fdiv p.1 p.2) := ⟨tmIntDivFloor, polyTM2_intDivFloor⟩
noncomputable def PTM2.intShiftR : PTM2 (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => Int.fdiv p.1 ((2 ^ p.2 : ℕ) : ℤ)) :=
  ⟨tmIntShiftR, polyTM2_intShiftR⟩
noncomputable def PTM2.intScaleMul : PTM2 (pairBitEnc int2Enc natEnc) intBitEnc
    (fun p : (ℤ × ℤ) × ℕ => Int.fdiv (p.1.1 * p.1.2) ((2 ^ p.2 : ℕ) : ℤ)) :=
  ⟨tmIntScaleMul, polyTM2_intScaleMul⟩

/-- Generic helper: build a guarded padded `PTM2` from a `TM2Spec ea eb f` whose time/space is
bounded by `C * (val a + (ea a).length + 1) ^ d`. -/
private noncomputable def mkPaddedPTM2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {val : α → ℕ}
    (M : TM2Spec ea eb f) (mVal : PTM2 ea natEnc val) (default : β)
    (C d : ℕ) (hCost : ∀ a, M.timeOf a ≤ C * (val a + (ea a).length + 1) ^ d ∧
      M.spaceOf a ≤ C * (val a + (ea a).length + 1) ^ d) :
    PTM2 (pairBitEnc ea boolListBitEnc) eb (fun p => if decide (val p.1 ≤ p.2.length) then f p.1 else default) := by
  let pe := pairBitEnc ea boolListBitEnc
  let mGuard : PTM2 pe boolBitEnc (fun p => decide (val p.1 ≤ p.2.length)) :=
    (((PTM2.fst ea boolListBitEnc).comp mVal).pair
      ((PTM2.snd ea boolListBitEnc).comp (PTM2.listLength boolBitEnc false))).comp PTM2.natLe
  let mTrue : TM2Spec pe eb (fun p => f p.1) := TM2Spec.comp (TM2Spec.fst ea boolListBitEnc) M
  refine PTM2.condGuarded mGuard mTrue (PTM2.const pe eb default) ?_
  set D := max 1 d
  refine ⟨40 * (C + 4), D, fun p hp => ?_⟩
  have hle : val p.1 ≤ p.2.length := of_decide_eq_true hp
  set L := (pe p).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLD : L ≤ L ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hL1 (le_max_left 1 d)
  have h1D : 1 ≤ L ^ D := one_le_pow₀ hL1
  have hN : val p.1 + (ea p.1).length + 1 ≤ L := by
    simp only [L, pe, pairBitEnc_length, boolListBitEnc_len_quad]; omega
  have hNp : (val p.1 + (ea p.1).length + 1) ^ d ≤ L ^ D :=
    le_trans (Nat.pow_le_pow_left hN d) (Nat.pow_le_pow_right hL1 (le_max_right 1 d))
  have hMt : M.timeOf p.1 ≤ C * L ^ D := le_trans (hCost p.1).1 (Nat.mul_le_mul_left _ hNp)
  have hMs : M.spaceOf p.1 ≤ C * L ^ D := le_trans (hCost p.1).2 (Nat.mul_le_mul_left _ hNp)
  have hMo : (eb (f p.1)).length ≤ C * L ^ D := le_trans (tm2Spec_output_length_le_spaceOf M p.1) hMs
  have hct := tm2Spec_comp_timeOf (TM2Spec.fst ea boolListBitEnc) M p
  have hcs := tm2Spec_comp_spaceOf_le (TM2Spec.fst ea boolListBitEnc) M p
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf] at hct hcs
  have hpeL : (pairBitEnc ea boolListBitEnc p).length ≤ L ^ D := by
    change (pe p).length ≤ L ^ D; omega
  have heaL : (ea p.1).length ≤ L ^ D := by
    have : (ea p.1).length ≤ (pairBitEnc ea boolListBitEnc p).length := by simp only [pairBitEnc_length]; omega
    omega
  have hpadL : (boolListBitEnc p.2).length ≤ L ^ D := by
    have : (boolListBitEnc p.2).length ≤ (pairBitEnc ea boolListBitEnc p).length := by simp only [pairBitEnc_length]; omega
    omega
  have hKeq : 40 * (C + 4) * L ^ D = 40 * (C * L ^ D) + 160 * L ^ D := by ring
  dsimp only [mTrue]; constructor <;> [rw [hct]; skip] <;> omega

private noncomputable def ptmTwoPowPadRaw :=
  mkPaddedPTM2 tmTwoPow (PTM2.id natEnc) 0 (2 * 10 ^ 6) 2 (fun n => by
    have h := tmTwoPow_cost n
    set W := n + (natEnc n).length + 1
    have h1 : 1 ≤ W := by omega
    have hn1 : n + 1 ≤ W := by omega
    have hsq : W ≤ W ^ 2 := by nlinarith only [h1]
    have hn : (n + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hn1 2
    change tmTwoPow.timeOf n ≤ 2 * 10 ^ 6 * W ^ 2 ∧ tmTwoPow.spaceOf n ≤ 2 * 10 ^ 6 * W ^ 2
    exact ⟨by nlinarith only [h.1, hn, h1, hsq], by nlinarith only [h.2, hn1, h1, hsq]⟩)

noncomputable def tmTwoPowPad :
    TM2Spec (pairBitEnc natEnc boolListBitEnc) natEnc (fun p => if decide (p.1 ≤ p.2.length) then 2 ^ p.1 else 0) :=
  ptmTwoPowPadRaw.spec
lemma polyTM2_twoPowPad : PolyTM2 tmTwoPowPad := ptmTwoPowPadRaw.poly
attribute [irreducible] tmTwoPowPad
noncomputable def ptmTwoPowPad :
    PTM2 (pairBitEnc natEnc boolListBitEnc) natEnc (fun p => if decide (p.1 ≤ p.2.length) then 2 ^ p.1 else 0) :=
  ⟨tmTwoPowPad, polyTM2_twoPowPad⟩

private noncomputable def ptmIntShiftLPadRaw :=
  mkPaddedPTM2 tmIntShiftL (PTM2.snd intBitEnc natEnc) 0 (2 * 10 ^ 6) 2 (fun p => by
    have h := tmIntShiftL_cost p
    set W := p.2 + (pairBitEnc intBitEnc natEnc p).length + 1
    have h1 : 1 ≤ W := by omega
    have hsq : W ≤ W ^ 2 := by nlinarith only [h1]
    have hw : (natEnc p.1.natAbs).length + p.2 + 1 ≤ W := by
      simp only [W, pairBitEnc_length, intBitEnc_length]; omega
    have hmul : (p.2 + 1) * ((natEnc p.1.natAbs).length + p.2 + 1) ≤ W ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) hw
    exact ⟨by nlinarith only [h.1, hmul, h1, hsq], by nlinarith only [h.2, hw, h1, hsq]⟩)

noncomputable def tmIntShiftLPad :
    TM2Spec (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then p.1.1 * ((2 ^ p.1.2 : ℕ) : ℤ) else 0) :=
  ptmIntShiftLPadRaw.spec
lemma polyTM2_intShiftLPad : PolyTM2 tmIntShiftLPad := ptmIntShiftLPadRaw.poly
attribute [irreducible] tmIntShiftLPad
noncomputable def ptmIntShiftLPad :
    PTM2 (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then p.1.1 * ((2 ^ p.1.2 : ℕ) : ℤ) else 0) :=
  ⟨tmIntShiftLPad, polyTM2_intShiftLPad⟩

private noncomputable def ptmRoundHalfUpPadRaw :=
  mkPaddedPTM2 tmRoundHalfUp (PTM2.snd intBitEnc natEnc) 0 (3 * 10 ^ 8) 2 (fun p => by
    have h := tmRoundHalfUp_cost p
    set W := p.2 + (pairBitEnc intBitEnc natEnc p).length + 1
    have h1 : 1 ≤ W := by omega
    have hsq : W ≤ W ^ 2 := by nlinarith only [h1]
    have hw : (natEnc p.1.natAbs).length + p.2 + 1 ≤ W := by
      simp only [W, pairBitEnc_length, intBitEnc_length]; omega
    have hsqw := Nat.pow_le_pow_left hw 2
    exact ⟨by nlinarith only [h.1, hsqw, h1, hsq], by nlinarith only [h.2, hw, h1, hsq]⟩)

noncomputable def tmRoundHalfUpPad :
    TM2Spec (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then roundHalfUp p.1.1 p.1.2 else 0) :=
  ptmRoundHalfUpPadRaw.spec
lemma polyTM2_roundHalfUpPad : PolyTM2 tmRoundHalfUpPad := ptmRoundHalfUpPadRaw.poly
attribute [irreducible] tmRoundHalfUpPad
noncomputable def ptmRoundHalfUpPad :
    PTM2 (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then roundHalfUp p.1.1 p.1.2 else 0) :=
  ⟨tmRoundHalfUpPad, polyTM2_roundHalfUpPad⟩

private noncomputable def ptmPiFixedPadRaw :=
  mkPaddedPTM2 tmPiFixed (PTM2.id natEnc) 0 (6 * 10 ^ 27) 3 (fun B => by
    have h := tmPiFixed_cost B
    set W := B + (natEnc B).length + 1
    have h1 : 1 ≤ W := by omega
    have hB1 : B + 1 ≤ W := by omega
    have hW3 : W ≤ W ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 3)
    have hB3 : (B + 1) ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hB1 3
    have h13 : 1 ≤ W ^ 3 := one_le_pow₀ h1
    change tmPiFixed.timeOf B ≤ 6 * 10 ^ 27 * W ^ 3 ∧ tmPiFixed.spaceOf B ≤ 6 * 10 ^ 27 * W ^ 3
    exact ⟨by nlinarith only [h.1, hB3, h13], by nlinarith only [h.2, hB1, hW3, h13]⟩)

noncomputable def tmPiFixedPad :
    TM2Spec (pairBitEnc natEnc boolListBitEnc) intBitEnc
      (fun p => if decide (p.1 ≤ p.2.length) then piFixed p.1 else 0) :=
  ptmPiFixedPadRaw.spec
lemma polyTM2_piFixedPad : PolyTM2 tmPiFixedPad := ptmPiFixedPadRaw.poly
attribute [irreducible] tmPiFixedPad
noncomputable def ptmPiFixedPad :
    PTM2 (pairBitEnc natEnc boolListBitEnc) intBitEnc
      (fun p => if decide (p.1 ≤ p.2.length) then piFixed p.1 else 0) :=
  ⟨tmPiFixedPad, polyTM2_piFixedPad⟩

private noncomputable def ptmLog2FixedPadRaw :=
  mkPaddedPTM2 tmLog2Fixed (PTM2.id natEnc) 0 (2 * 10 ^ 25) 3 (fun B => by
    have h := tmLog2Fixed_cost B
    set W := B + (natEnc B).length + 1
    have h1 : 1 ≤ W := by omega
    have hB1 : B + 1 ≤ W := by omega
    have hW3 : W ≤ W ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 3)
    have hB3 : (B + 1) ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hB1 3
    have h13 : 1 ≤ W ^ 3 := one_le_pow₀ h1
    change tmLog2Fixed.timeOf B ≤ 2 * 10 ^ 25 * W ^ 3 ∧ tmLog2Fixed.spaceOf B ≤ 2 * 10 ^ 25 * W ^ 3
    exact ⟨by nlinarith only [h.1, hB3, h13], by nlinarith only [h.2, hB1, hW3, h13]⟩)

noncomputable def tmLog2FixedPad :
    TM2Spec (pairBitEnc natEnc boolListBitEnc) intBitEnc
      (fun p => if decide (p.1 ≤ p.2.length) then log2Fixed p.1 else 0) :=
  ptmLog2FixedPadRaw.spec
lemma polyTM2_log2FixedPad : PolyTM2 tmLog2FixedPad := ptmLog2FixedPadRaw.poly
attribute [irreducible] tmLog2FixedPad
noncomputable def ptmLog2FixedPad :
    PTM2 (pairBitEnc natEnc boolListBitEnc) intBitEnc
      (fun p => if decide (p.1 ≤ p.2.length) then log2Fixed p.1 else 0) :=
  ⟨tmLog2FixedPad, polyTM2_log2FixedPad⟩

private noncomputable def ptmLogSmallFixedPadRaw :=
  mkPaddedPTM2 tmLogSmallFixed (PTM2.snd natEnc natEnc) 0 (10 ^ 26) 3 (fun p => by
    have h := tmLogSmallFixed_cost p
    set W := p.2 + (nat2Enc p).length + 1
    have h1 : 1 ≤ W := by omega
    have hW3 : W ≤ W ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 3)
    have hN : p.2 + (natEnc p.1).length + 1 ≤ W := by simp only [W, nat2Enc_len]; omega
    have hN3 := Nat.pow_le_pow_left hN 3
    have h13 : 1 ≤ W ^ 3 := one_le_pow₀ h1
    exact ⟨by nlinarith only [h.1, hN3, h13], by nlinarith only [h.2, hN, hW3, h13]⟩)

noncomputable def tmLogSmallFixedPad :
    TM2Spec (pairBitEnc nat2Enc boolListBitEnc) intBitEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then logSmallFixed p.1.1 p.1.2 else 0) :=
  ptmLogSmallFixedPadRaw.spec
lemma polyTM2_logSmallFixedPad : PolyTM2 tmLogSmallFixedPad := ptmLogSmallFixedPadRaw.poly
attribute [irreducible] tmLogSmallFixedPad
noncomputable def ptmLogSmallFixedPad :
    PTM2 (pairBitEnc nat2Enc boolListBitEnc) intBitEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then logSmallFixed p.1.1 p.1.2 else 0) :=
  ⟨tmLogSmallFixedPad, polyTM2_logSmallFixedPad⟩

private noncomputable def ptmSinCosFixedPadRaw :=
  mkPaddedPTM2 tmSinCosFixed (PTM2.snd intBitEnc natEnc) (0, 0) (6 * 10 ^ 26) 3 (fun p => by
    have h := tmSinCosFixed_cost p
    set W := p.2 + (pairBitEnc intBitEnc natEnc p).length + 1
    have h1 : 1 ≤ W := by omega
    have hW3 : W ≤ W ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 3)
    have hN : p.2 + (natEnc p.1.natAbs).length + 1 ≤ W := by
      simp only [W, pairBitEnc_length, intBitEnc_length]; omega
    have hN3 := Nat.pow_le_pow_left hN 3
    have h13 : 1 ≤ W ^ 3 := one_le_pow₀ h1
    exact ⟨by nlinarith only [h.1, hN3, h13], by nlinarith only [h.2, hN, hW3, h13]⟩)

noncomputable def tmSinCosFixedPad :
    TM2Spec (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intPairEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then sinCosFixed p.1.1 p.1.2 else (0, 0)) :=
  ptmSinCosFixedPadRaw.spec
lemma polyTM2_sinCosFixedPad : PolyTM2 tmSinCosFixedPad := ptmSinCosFixedPadRaw.poly
attribute [irreducible] tmSinCosFixedPad
noncomputable def ptmSinCosFixedPad :
    PTM2 (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intPairEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then sinCosFixed p.1.1 p.1.2 else (0, 0)) :=
  ⟨tmSinCosFixedPad, polyTM2_sinCosFixedPad⟩

private noncomputable def ptmComplexLogCircleFixedPadRaw :=
  mkPaddedPTM2 tmComplexLogCircleFixed (PTM2.snd intBitEnc natEnc) (0, 0) (6 * 10 ^ 46) 4 (fun p => by
    have h := tmComplexLogCircleFixed_cost p
    set W := p.2 + (pairBitEnc intBitEnc natEnc p).length + 1
    have h1 : 1 ≤ W := by omega
    have hW4 : W ≤ W ^ 4 := by simpa only [pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 4)
    have hN : p.2 + (natEnc p.1.natAbs).length + 1 ≤ W := by
      simp only [W, pairBitEnc_length, intBitEnc_length]; omega
    have hN4 := Nat.pow_le_pow_left hN 4
    have h14 : 1 ≤ W ^ 4 := one_le_pow₀ h1
    exact ⟨by nlinarith only [h.1, hN4, h14], by nlinarith only [h.2, hN, hW4, h14]⟩)

noncomputable def tmComplexLogCircleFixedPad :
    TM2Spec (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intPairEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then complexLogCircleFixed p.1.1 p.1.2 else (0, 0)) :=
  ptmComplexLogCircleFixedPadRaw.spec
lemma polyTM2_complexLogCircleFixedPad : PolyTM2 tmComplexLogCircleFixedPad := ptmComplexLogCircleFixedPadRaw.poly
attribute [irreducible] tmComplexLogCircleFixedPad
noncomputable def ptmComplexLogCircleFixedPad :
    PTM2 (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intPairEnc
      (fun p => if decide (p.1.2 ≤ p.2.length) then complexLogCircleFixed p.1.1 p.1.2 else (0, 0)) :=
  ⟨tmComplexLogCircleFixedPad, polyTM2_complexLogCircleFixedPad⟩

/-- Guarded `expFixed`: computes `expFixed x B` when `B + expM x B ≤ pad.length`, else `0`. -/
def expFixedPad (x : ℤ) (B : ℕ) (pad : List Bool) : ℤ :=
  if B + expM x B ≤ pad.length then expFixed x B else 0

private noncomputable def ptmExpFixedPadRaw :
    PTM2 (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => expFixedPad p.1.1 p.1.2 p.2) := by
  let pe := pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc
  let mIn := PTM2.fst (pairBitEnc intBitEnc natEnc) boolListBitEnc
  let mPad := PTM2.snd (pairBitEnc intBitEnc natEnc) boolListBitEnc
  let mX := mIn.comp (PTM2.fst intBitEnc natEnc)
  let mB := mIn.comp (PTM2.snd intBitEnc natEnc)
  let mPadLen := mPad.comp (PTM2.listLength boolBitEnc false)
  let mBLe := (mB.pair mPadLen).comp PTM2.natLe
  let mExpM := ((((mX.comp PTM2.intNatAbs).comp PTM2.natToInt).pair mB).comp PTM2.intShiftR).comp
    (PTM2.intNatAbs.comp (PTM2.addConst 1))
  let mOk := (mBLe.pair (((mB.pair mExpM).comp PTM2.natAdd).pair mPadLen |>.comp PTM2.natLe)).comp PTM2.boolAnd
  let mTrue : TM2Spec pe intBitEnc (fun p => expFixed p.1.1 p.1.2) :=
    TM2Spec.comp (TM2Spec.fst (pairBitEnc intBitEnc natEnc) boolListBitEnc) tmExpFixed
  refine (PTM2.condGuarded mOk mTrue (PTM2.const pe intBitEnc 0) ?_).weaken (fun p => ?_)
  · refine ⟨10 ^ 28, 3, fun p hp => ?_⟩
    have hOk : p.1.2 ≤ p.2.length ∧ p.1.2 + ((Int.fdiv (p.1.1.natAbs : ℤ) ((2 ^ p.1.2 : ℕ) : ℤ)).natAbs + 1) ≤ p.2.length := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hp
    have hDivEq : (Int.fdiv (p.1.1.natAbs : ℤ) ((2 ^ p.1.2 : ℕ) : ℤ)).natAbs = p.1.1.natAbs / 2 ^ p.1.2 := by
      have hnonneg : (0 : ℤ) ≤ ((2 ^ p.1.2 : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [Int.fdiv_eq_ediv_of_nonneg _ hnonneg]
      exact_mod_cast (Int.natAbs_natCast (p.1.1.natAbs / 2 ^ p.1.2))
    have hBM : p.1.2 + expM p.1.1 p.1.2 ≤ p.2.length := by unfold expM; rw [← hDivEq]; exact hOk.2
    set L := (pe p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL3 : L ≤ L ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by decide : 1 ≤ 3)
    have h13 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have hN : p.1.2 + expM p.1.1 p.1.2 + (natEnc p.1.1.natAbs).length + 1 ≤ L := by
      simp only [L, pe, pairBitEnc_length, boolListBitEnc_len_quad, intBitEnc_length]; omega
    have hN3 := Nat.pow_le_pow_left hN 3
    have hExp := tmExpFixed_cost p.1
    have hMt : tmExpFixed.timeOf p.1 ≤ 6 * 10 ^ 25 * L ^ 3 := by nlinarith only [hExp.1, hN3, h13]
    have hMs : tmExpFixed.spaceOf p.1 ≤ 12 * 10 ^ 10 * L ^ 3 := by nlinarith only [hExp.2, hN, hL3, h13]
    have hMo : (intBitEnc (expFixed p.1.1 p.1.2)).length ≤ 12 * 10 ^ 10 * L ^ 3 :=
      le_trans (tm2Spec_output_length_le_spaceOf tmExpFixed p.1) hMs
    have hct := tm2Spec_comp_timeOf (TM2Spec.fst (pairBitEnc intBitEnc natEnc) boolListBitEnc) tmExpFixed p
    have hcs := tm2Spec_comp_spaceOf_le (TM2Spec.fst (pairBitEnc intBitEnc natEnc) boolListBitEnc) tmExpFixed p
    simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf] at hct hcs
    have hpeL : (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc p).length ≤ L ^ 3 := by
      change (pe p).length ≤ L ^ 3; omega
    have heaL : (pairBitEnc intBitEnc natEnc p.1).length ≤ L ^ 3 := by
      have : (pairBitEnc intBitEnc natEnc p.1).length ≤ (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc p).length := by
        simp only [pairBitEnc_length]; omega
      omega
    have hpadL : (boolListBitEnc p.2).length ≤ L ^ 3 := by
      have : (boolListBitEnc p.2).length ≤ (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc p).length := by
        simp only [pairBitEnc_length]; omega
      omega
    dsimp only [mTrue]; constructor <;> [rw [hct]; skip] <;> omega
  · have hDivEq : (Int.fdiv (p.1.1.natAbs : ℤ) ((2 ^ p.1.2 : ℕ) : ℤ)).natAbs = p.1.1.natAbs / 2 ^ p.1.2 := by
      have hnonneg : (0 : ℤ) ≤ ((2 ^ p.1.2 : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [Int.fdiv_eq_ediv_of_nonneg _ hnonneg]
      exact_mod_cast (Int.natAbs_natCast (p.1.1.natAbs / 2 ^ p.1.2))
    unfold expFixedPad expM
    rw [hDivEq]
    by_cases h : p.1.2 + (p.1.1.natAbs / 2 ^ p.1.2 + 1) ≤ p.2.length
    · have h1 : p.1.2 ≤ p.2.length := by omega
      simp [h, h1]
    · simp [h]

noncomputable def tmExpFixedPad :
    TM2Spec (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => expFixedPad p.1.1 p.1.2 p.2) :=
  ptmExpFixedPadRaw.spec
lemma polyTM2_expFixedPad : PolyTM2 tmExpFixedPad := ptmExpFixedPadRaw.poly
attribute [irreducible] tmExpFixedPad
noncomputable def ptmExpFixedPad :
    PTM2 (pairBitEnc (pairBitEnc intBitEnc natEnc) boolListBitEnc) intBitEnc
      (fun p => expFixedPad p.1.1 p.1.2 p.2) :=
  ⟨tmExpFixedPad, polyTM2_expFixedPad⟩

end PrimeDirichletTM2.TM2.BTNEngine
