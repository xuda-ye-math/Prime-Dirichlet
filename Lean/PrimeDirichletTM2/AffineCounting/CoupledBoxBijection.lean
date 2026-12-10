import PrimeDirichletTM2.AffineCounting.CoupledBoxSpec

/-!
# Exact Witness Bijections, Weighted Sums & Support Bounds (`CoupledBoxBijection`)

Proves the exact semantics, witness bijections, weighted-sum transfer, and support-cardinality
bounds for both Coupled `r`-form BTN circuit families (`CoupledBoxSpec`):
1. Empty subset (`I = ∅`, `Σ_∅`):
   - `coupledEmptySet`, `coupledEmptyCircuitState_extends`, `coupledEmptyCircuitDesc_isIndicator`,
   - `coupledEmptyCircuitDesc_evalWireSum`: `(coupledEmptyCircuitDesc a).evalWireSum.val = (coupledEmptySet a.x a.j).card`.
2. Dyadic-box subset (`I ≠ ∅`, `Σ_I`):
   - `IsCoupledBoxWitness`, `coupledBoxWitnesses`, `coupledBoxCircuitState_extends`,
     `coupledBoxCircuitDesc_isIndicator`,
   - `coupledBox_baseSupport_sum_eq`: exact weighted-sum transfer matching `MertensBoxCircuitTM2`,
   - `coupledBox_bijection_and_support_card`: exact bijection, `|baseSupport| ≤ 2 ^ ((2 * |I| + 1) * M') ≤ 2 ^ (3 * r * M')`,
     and contraction `evalWireSum.val = (coupledBoxWitnesses a).card`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

private lemma mem_baseSupport_iff_gatesSat {D : CircuitDesc} {w : Fin D.nWires → Bool} :
    w ∈ baseSupport D ↔ GatesSat D.gates (extendWire D w) := by
  unfold baseSupport GatesSat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h g hg
    obtain ⟨i, rfl⟩ := List.get_of_mem hg
    have hi := h i
    rwa [CircuitDesc.readGate_eq_map] at hi
  · intro h i
    rw [CircuitDesc.readGate_eq_map]
    exact h (D.gates.get i) (List.get_mem _ _)

private lemma evalWireSum_eq_baseSupport_card {D : CircuitDesc} (hInd : D.IsIndicator) :
    D.evalWireSum = ((baseSupport D).card : ZMod (2 ^ D.P)) := by
  unfold CircuitDesc.evalWireSum baseSupport
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hsat : ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g)
  · rw [ite_eq_left hsat, Nat.cast_one]
    refine Finset.prod_eq_one fun g _ => ?_
    have hgi := hInd _ (List.get_mem _ g)
    rw [evalGate_eq_ite_of_isIndicator hgi, ite_eq_left (hsat g)]
  · rw [ite_eq_right hsat, Nat.cast_zero]
    push Not at hsat; obtain ⟨g, hg⟩ := hsat
    refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
    have hgi := hInd _ (List.get_mem _ g)
    rw [evalGate_eq_ite_of_isIndicator hgi, ite_eq_right hg]

private lemma affineSpec_coeff_lt {r : ℕ} (x : AffineSpec r) {M' : ℕ} (hM'_x : x.M + 1 ≤ M') (i : Fin r) :
    x.a i < 2 ^ M' ∧ (x.b i).natAbs < 2 ^ M' := by
  have hb := x.hbound i
  have hlt : 2 ^ x.M < 2 ^ M' := Nat.pow_lt_pow_right (by decide) (by omega)
  have ha : x.a i ≤ 2 ^ x.M := by
    have hle : x.a i ≤ x.a i * x.N := Nat.le_mul_of_pos_right _ x.hN_pos
    have h2m : (x.a i : ℤ) ≤ (2 ^ x.M : ℤ) := by
      have : (x.a i : ℤ) ≤ (x.a i * x.N : ℤ) := by exact_mod_cast hle
      linarith [abs_nonneg (x.b i)]
    exact_mod_cast h2m
  have hb' : (x.b i).natAbs ≤ 2 ^ x.M := by
    have hle : |x.b i| ≤ (2 ^ x.M : ℤ) := by
      have : (0 : ℤ) ≤ (x.a i * x.N : ℤ) := by positivity
      linarith
    have hcast : ((x.b i).natAbs : ℤ) = |x.b i| := Int.natCast_natAbs _
    have hle' : ((x.b i).natAbs : ℤ) ≤ ((2 ^ x.M : ℕ) : ℤ) := by rw [hcast]; exact_mod_cast hle
    exact_mod_cast hle'
  exact ⟨lt_of_le_of_lt ha hlt, lt_of_le_of_lt hb' hlt⟩

private lemma affineSpec_eval_bounds {r : ℕ} (x : AffineSpec r) {M' n : ℕ}
    (hM'_x : x.M + 1 ≤ M') (hn : n ≤ x.N) (i : Fin r) :
    x.a i * n < 2 ^ M' ∧ x.eval i n ≤ (2 ^ x.M : ℤ) := by
  have hb := x.hbound i
  have hlt : 2 ^ x.M < 2 ^ M' := Nat.pow_lt_pow_right (by decide) (by omega)
  have han : x.a i * n ≤ x.a i * x.N := Nat.mul_le_mul_left _ hn
  have haN : x.a i * x.N ≤ 2 ^ x.M := by
    have : ((x.a i * x.N : ℕ) : ℤ) ≤ ((2 ^ x.M : ℕ) : ℤ) := by
      push_cast; linarith [abs_nonneg (x.b i)]
    exact_mod_cast this
  refine ⟨lt_of_le_of_lt (le_trans han haN) hlt, ?_⟩
  unfold AffineSpec.eval
  have hanZ : (x.a i : ℤ) * (n : ℤ) ≤ (x.a i : ℤ) * (x.N : ℤ) := by exact_mod_cast han
  have hbZ : x.b i ≤ |x.b i| := le_abs_self _
  linarith

private lemma nat_pow_inj_of_pos {j y₁ y₂ : ℕ} (hj : 1 ≤ j) (h : y₁ ^ j = y₂ ^ j) : y₁ = y₂ := by
  rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
  · exact heq
  · exact absurd h.symm (ne_of_lt (Nat.pow_lt_pow_left hgt (by omega)))

private lemma busVal_of_testBit_fn {M' : ℕ} (hMpos : 0 < M') (f : ℕ → ℕ)
    (b : ℕ) (hf : f b < 2 ^ M') :
    busVal (busAt M' b) (fun i => (f (i / M')).testBit (i % M')) = f b := by
  have hmap : (busAt M' b).map (fun i => (f (i / M')).testBit (i % M')) =
      (List.range M').map (fun r => (f b).testBit r) := by
    apply List.ext_getElem (by simp [busAt])
    intro r _ hr2
    have hr : r < M' := by simpa using hr2
    have hd : (b * M' + r) / M' = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add]
    have hm : (b * M' + r) % M' = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    simp only [busAt, List.getElem_map, List.getElem_range, hd, hm]
  unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit M' (f b) hf

/-! ## Section 1: `affineFormsLoop_extends` & Empty-Subset (`I = ∅`) Exact Bijection -/

lemma affineFormsLoop_extends (hL : Model.UnconditionalLinnik5)
    {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) (M' : ℕ)
    (hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M) (hM'_x : x.M + 1 ≤ M')
    (nBus : List ℕ) (yBus : Fin r → List ℕ) (hnL : nBus.length = M') (hyL : ∀ i, (yBus i).length = M')
    (s0 : CircuitState) (hn0 : ∀ w ∈ nBus, w < s0.nWires) (hy0 : ∀ i, ∀ w ∈ yBus i, w < s0.nWires) :
    ∀ (k : ℕ) (hk : k ≤ r),
      ExtendsUniquely s0 (affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k hk).val
        (fun val => ∀ i : Fin r, i.val < k →
          4 ≤ busVal (yBus i) val ∧ busVal (yBus i) val ≤ 2 ^ x.M ∧
          x.a i * busVal nBus val < 2 ^ M' ∧
          ((x.a i * busVal nBus val : ℕ) : ℤ) + x.b i = ((busVal (yBus i) val ^ j i : ℕ) : ℤ) ∧
          busVal (yBus i) val ^ j i < 2 ^ M')
  | 0, _ =>
    ⟨le_rfl, [], by simp [affineFormsLoop], fun _ h => absurd h (List.not_mem_nil),
      fun val => ⟨fun _ => ⟨val, fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩, fun _ _ hi => by omega⟩,
      fun _ _ heq _ _ i hi => heq i hi⟩
  | k + 1, hk => by
    have hprev := affineFormsLoop_extends hL x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k (by omega)
    let i0 : Fin r := ⟨k, hk⟩
    set prev := affineFormsLoop x j M' hj hM'_x nBus yBus hnL hyL s0 hn0 hy0 k (by omega)
    have hc := affineSpec_coeff_lt x hM'_x i0
    have hstep := affineFormStage_extends hL prev.val M' (2 ^ x.M) (x.a i0) (x.b i0) (j i0)
      (hj i0).1 (by have := x.hM_ge; omega) (le_trans (hj i0).2 (by omega)) hc.1 hc.2
      nBus (yBus i0) hnL (hyL i0)
      (fun w hw => lt_of_lt_of_le (hn0 w hw) prev.property)
      (fun w hw => lt_of_lt_of_le (hy0 i0 w hw) prev.property)
    have hcomp := hprev.trans hstep (fun v₁ v₂ heq => by
      rw [busVal_congr (fun w hw => heq w (hn0 w hw)),
          busVal_congr (fun w hw => heq w (hy0 i0 w hw))])
    rcases hcomp with ⟨hw, gs, hgs, hind, hex, huniq⟩
    refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
    rw [← hex val]
    constructor
    · intro hAll
      exact ⟨fun i hi => hAll i (by omega), hAll i0 (by dsimp only [i0]; omega)⟩
    · rintro ⟨hPrev, hCur⟩ i hi
      by_cases hik : i.val = k
      · have hi_eq : i = i0 := Fin.ext hik; subst hi_eq; exact hCur
      · exact hPrev i (by omega)

/-- Exact finite set of indices `n ∈ [1, x.N]` counted by the empty-subset (`I = ∅`) sum `Σ_∅`:
`a_i n + b_i = y_i^{j_i}` with `y_i ≥ 4` for every coordinate `i < r`. -/
noncomputable def coupledEmptySet {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ) : Finset ℕ :=
  (Finset.Icc 1 x.N).filter (fun n => ∀ i : Fin r, ∃ y : ℕ, 4 ≤ y ∧ x.eval i n = ((y ^ j i : ℕ) : ℤ))

theorem coupledEmptyCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (a : CoupledEmptyInstance r M₀) :
    ExtendsUniquely (initBusState (1 + r) a.M') (coupledEmptyCircuitState a) (fun val =>
      1 ≤ busVal (busAt a.M' 0) val ∧ busVal (busAt a.M' 0) val ≤ a.x.N ∧
      ∀ i : Fin r,
        4 ≤ busVal (busAt a.M' (1 + i.val)) val ∧ busVal (busAt a.M' (1 + i.val)) val ≤ 2 ^ a.x.M ∧
        a.x.eval i (busVal (busAt a.M' 0) val) = ((busVal (busAt a.M' (1 + i.val)) val ^ a.j i : ℕ) : ℤ)) := by
  unfold coupledEmptyCircuitState; dsimp only
  set s0 := initBusState (1 + r) a.M'
  have h1 := (rangeGadget_spec s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N).1
  set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  have h2 := affineFormsLoop_extends hL a.x a.j a.M' a.hj a.hM'_x
    (busAt a.M' 0) (fun i => busAt a.M' (1 + i.val)) (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + i.val))
    s1 (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) h1.1)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) h1.1) r le_rfl
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by
    have hb0 : busVal (busAt a.M' 0) v₁ = busVal (busAt a.M' 0) v₂ :=
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 1 + r) (b := 0) (by omega) w hw))
    have hbi : ∀ i : Fin r, busVal (busAt a.M' (1 + i.val)) v₁ = busVal (busAt a.M' (1 + i.val)) v₂ := fun i =>
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 1 + r) (b := 1 + i.val) (by omega) w hw))
    constructor <;> intro h i hi
    · have h' := h i hi; rwa [hb0, hbi i] at h'
    · have h' := h i hi; rwa [← hb0, ← hbi i] at h')
  rcases h02 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]
  have hltM : 2 ^ a.x.M < 2 ^ a.M' := Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega)
  constructor
  · rintro ⟨hn1, hnN, hAll⟩
    refine ⟨⟨hn1, hnN⟩, fun i _ => ?_⟩
    rcases hAll i with ⟨hy4, hyM, heval⟩
    have heb := affineSpec_eval_bounds a.x a.hM'_x hnN i
    have hyj_le : busVal (busAt a.M' (1 + i.val)) val ^ a.j i ≤ 2 ^ a.x.M := by
      have : ((busVal (busAt a.M' (1 + i.val)) val ^ a.j i : ℕ) : ℤ) ≤ ((2 ^ a.x.M : ℕ) : ℤ) := by
        rw [← heval]; exact_mod_cast heb.2
      exact_mod_cast this
    refine ⟨hy4, hyM, heb.1, ?_, lt_of_le_of_lt hyj_le hltM⟩
    simpa [AffineSpec.eval, Nat.cast_mul] using heval
  · rintro ⟨⟨hn1, hnN⟩, hAll⟩
    refine ⟨hn1, hnN, fun i => ?_⟩
    rcases hAll i i.isLt with ⟨hy4, hyM, _, heq, _⟩
    exact ⟨hy4, hyM, by simpa [AffineSpec.eval, Nat.cast_mul] using heq⟩

theorem coupledEmptyCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (a : CoupledEmptyInstance r M₀) :
    (coupledEmptyCircuitDesc a).IsIndicator := by
  rcases coupledEmptyCircuitState_extends hL a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (coupledEmptyCircuitDesc a).gates = gs := by
    change (coupledEmptyCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg; exact hind g hg

/-- Exact contraction of `coupledEmptyCircuitDesc a` equals `(coupledEmptySet a.x a.j).card`. -/
theorem coupledEmptyCircuitDesc_evalWireSum (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀) (a : CoupledEmptyInstance r M₀) :
    (coupledEmptyCircuitDesc a).evalWireSum.val = (coupledEmptySet a.x a.j).card := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hExt := coupledEmptyCircuitState_extends hL a
  have hnw : (1 + r) * a.M' ≤ (coupledEmptyCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (coupledEmptyCircuitDesc a).gates = gs := by
    change (coupledEmptyCircuitState a).gates = gs; rw [hgs]; rfl
  set D := coupledEmptyCircuitDesc a
  have hCardEq : (baseSupport D).card = (coupledEmptySet a.x a.j).card := by
    apply Finset.card_bij (fun w _ => busVal (busAt a.M' 0) (extendWire D w))
    · intro w hw
      rw [mem_baseSupport_iff_gatesSat, hgs_eq] at hw
      rcases (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩ with ⟨hn1, hnN, hAll⟩
      simp only [coupledEmptySet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnN⟩, fun i => ⟨busVal (busAt a.M' (1 + i.val)) (extendWire D w), (hAll i).1, (hAll i).2.2⟩⟩
    · intro w₁ hw₁ w₂ hw₂ hnEq
      rw [mem_baseSupport_iff_gatesSat, hgs_eq] at hw₁ hw₂
      rcases (hex (extendWire D w₁)).mpr ⟨extendWire D w₁, fun _ _ => rfl, hw₁⟩ with ⟨_, _, hAll1⟩
      rcases (hex (extendWire D w₂)).mpr ⟨extendWire D w₂, fun _ _ => rfl, hw₂⟩ with ⟨_, _, hAll2⟩
      have hyEq : ∀ i : Fin r,
          busVal (busAt a.M' (1 + i.val)) (extendWire D w₁) =
          busVal (busAt a.M' (1 + i.val)) (extendWire D w₂) := fun i => by
        have h1 := (hAll1 i).2.2; have h2 := (hAll2 i).2.2
        rw [hnEq] at h1
        have hp : busVal (busAt a.M' (1 + i.val)) (extendWire D w₁) ^ a.j i =
            busVal (busAt a.M' (1 + i.val)) (extendWire D w₂) ^ a.j i := by exact_mod_cast h1.symm.trans h2
        exact nat_pow_inj_of_pos (a.hj i).1 hp
      have heq0 : ∀ i < (1 + r) * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
        let b := i / a.M'; let rem := i % a.M'
        have hb : b < 1 + r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
        have hrem : rem < a.M' := Nat.mod_lt i hMpos
        have hir : b * a.M' + rem = i := by dsimp only [b, rem]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
        have hbus : busVal (busAt a.M' b) (extendWire D w₁) = busVal (busAt a.M' b) (extendWire D w₂) := by
          by_cases hb0 : b = 0
          · rw [hb0]; exact hnEq
          · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
            have hlt : b - 1 < r := by omega
            have hbe : b = 1 + (b - 1) := by omega
            rw [hbe]; exact hyEq ⟨b - 1, hlt⟩
        unfold extendWire at hbus
        rw [busVal_busAt_of_fn hnw hb w₁, busVal_busAt_of_fn hnw hb w₂] at hbus
        have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨rem, hrem⟩
        have hilt : i < D.nWires := lt_of_lt_of_le hi hnw
        have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
        have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
        rw [h1, h2]; exact hbit
      funext ⟨i, hi⟩
      simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq0 hw₁ hw₂ i hi
    · intro n hn
      simp only [coupledEmptySet, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnN⟩, hEx⟩
      choose y hy4 heval using hEx
      have hltM : 2 ^ a.x.M < 2 ^ a.M' := Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega)
      have hn_lt : n < 2 ^ a.M' := lt_of_le_of_lt (le_trans hnN (affineSpec_N_le_two_pow hr a.x)) hltM
      have hy_le : ∀ i : Fin r, y i ≤ 2 ^ a.x.M := fun i => by
        have heb := affineSpec_eval_bounds a.x a.hM'_x hnN i
        have hyj : y i ^ a.j i ≤ 2 ^ a.x.M := by
          have : ((y i ^ a.j i : ℕ) : ℤ) ≤ ((2 ^ a.x.M : ℕ) : ℤ) := by rw [← heval i]; exact_mod_cast heb.2
          exact_mod_cast this
        have hpow : y i ≤ y i ^ a.j i := Nat.le_self_pow (by have := (a.hj i).1; omega) (y i)
        exact le_trans hpow hyj
      let f : ℕ → ℕ := fun b => if b = 0 then n else if h : b - 1 < r then y ⟨b - 1, h⟩ else 0
      let v0 : ℕ → Bool := fun i => (f (i / a.M')).testBit (i % a.M')
      have hn0 : busVal (busAt a.M' 0) v0 = n := by
        have hf0 : f 0 = n := by simp [f]
        simpa [hf0] using busVal_of_testBit_fn hMpos f 0 (by rw [hf0]; exact hn_lt)
      have hy0 : ∀ i : Fin r, busVal (busAt a.M' (1 + i.val)) v0 = y i := fun i => by
        have hf : f (1 + i.val) = y i := by
          dsimp only [f]
          have hsub : 1 + i.val - 1 = i.val := by omega
          simp [hsub, i.isLt]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + i.val) (by rw [hf]; exact lt_of_le_of_lt (hy_le i) hltM)
      obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp ⟨by rw [hn0]; exact hn1, by rw [hn0]; exact hnN,
        fun i => by rw [hn0, hy0 i]; exact ⟨hy4 i, hy_le i, heval i⟩⟩
      let w : Fin D.nWires → Bool := fun i => v' i.val
      have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
      refine ⟨w, ?_, ?_⟩
      · rw [mem_baseSupport_iff_gatesSat, hgs_eq]
        intro g hg
        have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
          List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
        rw [hmap]; exact hv'_sat g hg
      · have hb0 : busVal (busAt a.M' 0) (extendWire D w) = busVal (busAt a.M' 0) v0 :=
          busVal_congr (fun i hi => by
            have hi0 := busAt_bounds (k := 1 + r) (by omega) i hi
            rw [hext_eq i (lt_of_lt_of_le hi0 hnw), hv'_eq i hi0])
        rw [hb0, hn0]
  have hsum := evalWireSum_eq_baseSupport_card (coupledEmptyCircuitDesc_isIndicator hL a)
  have hltP : (coupledEmptySet a.x a.j).card < 2 ^ D.P := by
    have hcard_le : (coupledEmptySet a.x a.j).card ≤ a.x.N := by
      calc (coupledEmptySet a.x a.j).card ≤ (Finset.Icc 1 a.x.N).card := Finset.card_filter_le _ _
        _ = a.x.N := by simp
    have hN_le : a.x.N ≤ 2 ^ a.x.M := affineSpec_N_le_two_pow hr a.x
    have hlt2 : 2 ^ a.x.M < 2 ^ (2 * a.M') := Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega)
    exact lt_of_le_of_lt (le_trans hcard_le hN_le) hlt2
  rw [hsum, hCardEq]
  exact ZMod.val_natCast_of_lt hltP

/-! ## Section 2: Dyadic-Box (`I ≠ ∅`) Exact Bijection, Weighted Sum & Support Bound -/

lemma coordBoxLoop_extends (hL : Model.UnconditionalLinnik5)
    {r : ℕ} (Ymax M' : ℕ) (hM2 : 2 ≤ M') (mask : Fin r → Bool) (ℓd ℓm ℓy : Fin r → ℕ)
    (s0 : CircuitState) (hs0 : (1 + 6 * r) * M' ≤ s0.nWires) :
    ∀ (k : ℕ) (hk : k ≤ r),
      ExtendsUniquely s0 (coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k hk).val (fun val =>
        ∀ i : Fin r, i.val < k →
          let d := busVal (busAt M' (1 + 6 * i.val)) val
          let h := busVal (busAt M' (1 + 6 * i.val + 1)) val
          let m := busVal (busAt M' (1 + 6 * i.val + 2)) val
          let y := busVal (busAt M' (1 + 6 * i.val + 3)) val
          let u := busVal (busAt M' (1 + 6 * i.val + 4)) val
          let v := busVal (busAt M' (1 + 6 * i.val + 5)) val
          if mask i = true then
            2 ≤ d ∧ d ≤ Ymax ∧ 2 ^ ℓd i ≤ d ∧ d < 2 ^ (ℓd i + 1) ∧
            2 ≤ m ∧ m ≤ Ymax ∧ 2 ^ ℓm i ≤ m ∧ m < 2 ^ (ℓm i + 1) ∧
            2 ^ ℓy i ≤ y ∧ y < 2 ^ (ℓy i + 1) ∧ d * m = y ∧
            1 ≤ h ∧ h ≤ Ymax ∧ h < d ∧ 1 ≤ u ∧ u ≤ Ymax ∧ u < d ∧ v < h ∧ u * h = v * d + 1
          else d = 0 ∧ h = 0 ∧ m = 0 ∧ u = 0 ∧ v = 0)
  | 0, _ =>
    ⟨le_rfl, [], by simp [coordBoxLoop], fun _ h => absurd h (List.not_mem_nil),
      fun val => ⟨fun _ => ⟨val, fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩, fun _ _ hi => by omega⟩,
      fun _ _ heq _ _ i hi => heq i hi⟩
  | k + 1, hk => by
    have hprev := coordBoxLoop_extends hL Ymax M' hM2 mask ℓd ℓm ℓy s0 hs0 k (by omega)
    let i0 : Fin r := ⟨k, hk⟩
    set prev := coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k (by omega)
    have hbi0 : ∀ t < 6, ∀ w ∈ busAt M' (1 + 6 * i0.val + t), w < s0.nWires := fun t ht w hw =>
      lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by dsimp only [i0]; omega) w hw) hs0
    have hbi : ∀ t < 6, ∀ w ∈ busAt M' (1 + 6 * i0.val + t), w < prev.val.nWires := fun t ht w hw =>
      lt_of_lt_of_le (hbi0 t ht w hw) prev.property
    dsimp only [coordBoxLoop]
    by_cases hm : mask ⟨k, hk⟩ = true
    · simp only [hm, ↓reduceIte]
      have hstep := coordBoxStage_extends hL prev.val M' Ymax (ℓd i0) (ℓm i0) (ℓy i0) hM2
        (busAt M' (1 + 6 * i0.val)) (busAt M' (1 + 6 * i0.val + 1)) (busAt M' (1 + 6 * i0.val + 2))
        (busAt M' (1 + 6 * i0.val + 3)) (busAt M' (1 + 6 * i0.val + 4)) (busAt M' (1 + 6 * i0.val + 5))
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 3 (by omega)) (hbi 4 (by omega)) (hbi 5 (by omega))
      have hcomp := hprev.trans hstep (fun v₁ v₂ heq => by
        dsimp only
        have hb : ∀ t < 6, busVal (busAt M' (1 + 6 * i0.val + t)) v₁ = busVal (busAt M' (1 + 6 * i0.val + t)) v₂ := fun t ht =>
          busVal_congr (fun w hw => heq w (hbi0 t ht w hw))
        have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega)])
      rcases hcomp with ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
      rw [← hex val]; constructor
      · intro hAll
        refine ⟨fun i hi => hAll i (by omega), ?_⟩
        have h0 := hAll i0 (by dsimp only [i0]; omega); simpa [i0, hm] using h0
      · rintro ⟨hPrev, hCur⟩ i hi
        by_cases hik : i.val = k
        · have hi_eq : i = i0 := Fin.ext hik; subst hi_eq; simpa [i0, hm] using hCur
        · exact hPrev i (by omega)
    · have hmf : mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hstep := coordInactiveStage_extends prev.val
        (busAt M' (1 + 6 * i0.val)) (busAt M' (1 + 6 * i0.val + 1)) (busAt M' (1 + 6 * i0.val + 2))
        (busAt M' (1 + 6 * i0.val + 4)) (busAt M' (1 + 6 * i0.val + 5))
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 4 (by omega)) (hbi 5 (by omega))
      have hcomp := hprev.trans hstep (fun v₁ v₂ heq => by
        have hb : ∀ t < 6, busVal (busAt M' (1 + 6 * i0.val + t)) v₁ = busVal (busAt M' (1 + 6 * i0.val + t)) v₂ := fun t ht =>
          busVal_congr (fun w hw => heq w (hbi0 t ht w hw))
        have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 4 (by omega), hb 5 (by omega)])
      rcases hcomp with ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
      rw [← hex val]; constructor
      · intro hAll
        refine ⟨fun i hi => hAll i (by omega), ?_⟩
        have h0 := hAll i0 (by dsimp only [i0]; omega); simpa [i0, hmf] using h0
      · rintro ⟨hPrev, hCur⟩ i hi
        by_cases hik : i.val = k
        · have hi_eq : i = i0 := Fin.ext hik; subst hi_eq; simpa [i0, hmf] using hCur
        · exact hPrev i (by omega)

/-- Per-coordinate tuple `(d, h, m, y, u, v)` for `CoupledBoxInstance`. -/
abbrev CoordTuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Exact admissible witness predicate for a Coupled `r`-form dyadic box `D_I(ℓ)`. -/
def IsCoupledBoxWitness {r M₀ : ℕ} (a : CoupledBoxInstance r M₀)
    (n : ℕ) (c : Fin r → CoordTuple) : Prop :=
  1 ≤ n ∧ n ≤ a.x.N ∧
  ∀ i : Fin r,
    let d := (c i).1; let h := (c i).2.1; let m := (c i).2.2.1
    let y := (c i).2.2.2.1; let u := (c i).2.2.2.2.1; let v := (c i).2.2.2.2.2
    4 ≤ y ∧ y ≤ 2 ^ a.x.M ∧ a.x.eval i n = ((y ^ a.j i : ℕ) : ℤ) ∧
    (if a.mask i = true then
      2 ≤ d ∧ d ≤ 2 ^ a.x.M ∧ 2 ^ a.ℓd i ≤ d ∧ d < 2 ^ (a.ℓd i + 1) ∧
      2 ≤ m ∧ m ≤ 2 ^ a.x.M ∧ 2 ^ a.ℓm i ≤ m ∧ m < 2 ^ (a.ℓm i + 1) ∧
      2 ^ a.ℓy i ≤ y ∧ y < 2 ^ (a.ℓy i + 1) ∧ d * m = y ∧
      1 ≤ h ∧ h < d ∧ 1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1
    else d = 0 ∧ h = 0 ∧ m = 0 ∧ u = 0 ∧ v = 0)

/-- Finite set of admissible witnesses `(n, (d_i, h_i, m_i, y_i, u_i, v_i)_{i < r})` in the
coupled `r`-form dyadic box `D_I(ℓ)`. -/
noncomputable def coupledBoxWitnesses {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) :
    Finset (ℕ × (Fin r → CoordTuple)) :=
  let R := Finset.range (2 ^ a.M')
  let R6 : Finset CoordTuple := R ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R
  (R ×ˢ Fintype.piFinset (fun _ : Fin r => R6)).filter (fun t => IsCoupledBoxWitness a t.1 t.2)

theorem coupledBoxCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : CoupledBoxInstance r M₀) :
    ExtendsUniquely (initBusState (1 + 6 * r) a.M') (coupledBoxCircuitState a) (fun val =>
      IsCoupledBoxWitness a (busVal (busAt a.M' 0) val) (fun i =>
        (busVal (busAt a.M' (1 + 6 * i.val)) val,
         busVal (busAt a.M' (1 + 6 * i.val + 1)) val,
         busVal (busAt a.M' (1 + 6 * i.val + 2)) val,
         busVal (busAt a.M' (1 + 6 * i.val + 3)) val,
         busVal (busAt a.M' (1 + 6 * i.val + 4)) val,
         busVal (busAt a.M' (1 + 6 * i.val + 5)) val))) := by
  have hM2 : 2 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
  unfold coupledBoxCircuitState; dsimp only
  set s0 := initBusState (1 + 6 * r) a.M'
  have h1 := (rangeGadget_spec s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N).1
  set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  have h2 := affineFormsLoop_extends hL a.x a.j a.M' a.hj a.hM'_x
    (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3))
    (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + 6 * i.val + 3)) s1
    (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h1.1)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) h1.1) r le_rfl
  set p2 := affineFormsLoop a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3)) _ _ s1 _ _ r le_rfl
  have h3 := coordBoxLoop_extends hL (2 ^ a.x.M) a.M' hM2 a.mask a.ℓd a.ℓm a.ℓy p2.val (le_trans h1.1 p2.property) r le_rfl
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by
    have hb0 : busVal (busAt a.M' 0) v₁ = busVal (busAt a.M' 0) v₂ :=
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 1 + 6 * r) (b := 0) (by omega) w hw))
    have hbi : ∀ i : Fin r, busVal (busAt a.M' (1 + 6 * i.val + 3)) v₁ = busVal (busAt a.M' (1 + 6 * i.val + 3)) v₂ := fun i =>
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 1 + 6 * r) (b := 1 + 6 * i.val + 3) (by omega) w hw))
    constructor <;> intro h i hi
    · have h' := h i hi; rwa [hb0, hbi i] at h'
    · have h' := h i hi; rwa [← hb0, ← hbi i] at h')
  have h03 := h02.trans h3 (fun v₁ v₂ heq => by
    have hb : ∀ i : Fin r, ∀ t < 6, busVal (busAt a.M' (1 + 6 * i.val + t)) v₁ =
        busVal (busAt a.M' (1 + 6 * i.val + t)) v₂ := fun i t ht =>
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 1 + 6 * r) (b := 1 + 6 * i.val + t) (by omega) w hw))
    constructor <;> intro h i hi
    · have h0 := h i hi
      have hb0 := hb i 0 (by omega); simp only [Nat.add_zero] at hb0
      simp only [hb0, hb i 1 (by omega), hb i 2 (by omega),
        hb i 3 (by omega), hb i 4 (by omega), hb i 5 (by omega)] at h0; exact h0
    · have h0 := h i hi
      have hb0 := hb i 0 (by omega); simp only [Nat.add_zero] at hb0
      simp only [← hb0, ← hb i 1 (by omega), ← hb i 2 (by omega),
        ← hb i 3 (by omega), ← hb i 4 (by omega), ← hb i 5 (by omega)] at h0; exact h0)
  rcases h03 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  have hltM : 2 ^ a.x.M < 2 ^ a.M' := Nat.pow_lt_pow_right (by decide) (by have := a.hM'_x; omega)
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; unfold IsCoupledBoxWitness; dsimp only
  constructor
  · rintro ⟨hn1, hnN, hAll⟩
    refine ⟨⟨⟨hn1, hnN⟩, fun i _ => ?_⟩, fun i _ => ?_⟩
    · rcases hAll i with ⟨hy4, hyM, heval, _⟩
      have heb := affineSpec_eval_bounds a.x a.hM'_x hnN i
      have hyj_le : busVal (busAt a.M' (1 + 6 * i.val + 3)) val ^ a.j i ≤ 2 ^ a.x.M := by
        have : ((busVal (busAt a.M' (1 + 6 * i.val + 3)) val ^ a.j i : ℕ) : ℤ) ≤ ((2 ^ a.x.M : ℕ) : ℤ) := by
          rw [← heval]; exact_mod_cast heb.2
        exact_mod_cast this
      exact ⟨hy4, hyM, heb.1, by simpa [AffineSpec.eval, Nat.cast_mul] using heval, lt_of_le_of_lt hyj_le hltM⟩
    · have hc := (hAll i).2.2.2
      by_cases hm : a.mask i = true
      · simp only [hm, ↓reduceIte] at hc ⊢
        rcases hc with ⟨hd2, hdM, hld1, hld2, hm2, hmM, hlm1, hlm2, hly1, hly2, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
        exact ⟨hd2, hdM, hld1, hld2, hm2, hmM, hlm1, hlm2, hly1, hly2, hdm, hh1, by omega, hhd, hu1, by omega, hud, hvh, hbz⟩
      · simp only [hm] at hc ⊢; exact hc
  · rintro ⟨⟨⟨hn1, hnN⟩, hForm⟩, hBox⟩
    refine ⟨hn1, hnN, fun i => ?_⟩
    rcases hForm i i.isLt with ⟨hy4, hyM, _, heq, _⟩
    have hb := hBox i i.isLt
    refine ⟨hy4, hyM, by simpa [AffineSpec.eval, Nat.cast_mul] using heq, ?_⟩
    by_cases hm : a.mask i = true
    · simp only [hm, ↓reduceIte] at hb ⊢
      rcases hb with ⟨hd2, hdM, hld1, hld2, hm2, hmM, hlm1, hlm2, hly1, hly2, hdm, hh1, _, hhd, hu1, _, hud, hvh, hbz⟩
      exact ⟨hd2, hdM, hld1, hld2, hm2, hmM, hlm1, hlm2, hly1, hly2, hdm, hh1, hhd, hu1, hud, hvh, hbz⟩
    · simp only [hm] at hb ⊢; exact hb

theorem coupledBoxCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : CoupledBoxInstance r M₀) :
    (coupledBoxCircuitDesc a).IsIndicator := by
  rcases coupledBoxCircuitState_extends hL hM₀ a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (coupledBoxCircuitDesc a).gates = gs := by
    change (coupledBoxCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg; exact hind g hg

/-- Exact weighted-sum transfer between `baseSupport (coupledBoxCircuitDesc a)` and
`coupledBoxWitnesses a` for any complex weight function `F` of `(d_i, h_i, m_i, y_i)_{i < r}`
(matching `MertensBoxCircuitTM2.mertensBox_baseSupport_sum_eq`). -/
theorem coupledBox_baseSupport_sum_eq (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : CoupledBoxInstance r M₀)
    (F : (Fin r → ℕ × ℕ × ℕ × ℕ) → ℂ) :
    ∑ w ∈ baseSupport (coupledBoxCircuitDesc a),
        F (fun i =>
          (busVal (busAt a.M' (1 + 6 * i.val)) (extendWire (coupledBoxCircuitDesc a) w),
           busVal (busAt a.M' (1 + 6 * i.val + 1)) (extendWire (coupledBoxCircuitDesc a) w),
           busVal (busAt a.M' (1 + 6 * i.val + 2)) (extendWire (coupledBoxCircuitDesc a) w),
           busVal (busAt a.M' (1 + 6 * i.val + 3)) (extendWire (coupledBoxCircuitDesc a) w))) =
      ∑ t ∈ coupledBoxWitnesses a,
        F (fun i => ((t.2 i).1, (t.2 i).2.1, (t.2 i).2.2.1, (t.2 i).2.2.2.1)) := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hExt := coupledBoxCircuitState_extends hL hM₀ a
  have hnw : (1 + 6 * r) * a.M' ≤ (coupledBoxCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (coupledBoxCircuitDesc a).gates = gs := by
    change (coupledBoxCircuitState a).gates = gs; rw [hgs]; rfl
  set D := coupledBoxCircuitDesc a
  apply Finset.sum_bij (fun w _ =>
    (busVal (busAt a.M' 0) (extendWire D w), fun i : Fin r =>
      (busVal (busAt a.M' (1 + 6 * i.val)) (extendWire D w),
       busVal (busAt a.M' (1 + 6 * i.val + 1)) (extendWire D w),
       busVal (busAt a.M' (1 + 6 * i.val + 2)) (extendWire D w),
       busVal (busAt a.M' (1 + 6 * i.val + 3)) (extendWire D w),
       busVal (busAt a.M' (1 + 6 * i.val + 4)) (extendWire D w),
       busVal (busAt a.M' (1 + 6 * i.val + 5)) (extendWire D w))))
  · intro w hw
    rw [mem_baseSupport_iff_gatesSat, hgs_eq] at hw
    have hW := (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩
    simp only [coupledBoxWitnesses, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨by simpa [busAt_length] using busVal_lt (busAt a.M' 0) (extendWire D w), fun i =>
      ⟨by simpa [busAt_length] using busVal_lt (busAt a.M' (1 + 6 * i.val)) (extendWire D w),
       by simpa [busAt_length] using busVal_lt (busAt a.M' (1 + 6 * i.val + 1)) (extendWire D w),
       by simpa [busAt_length] using busVal_lt (busAt a.M' (1 + 6 * i.val + 2)) (extendWire D w),
       by simpa [busAt_length] using busVal_lt (busAt a.M' (1 + 6 * i.val + 3)) (extendWire D w),
       by simpa [busAt_length] using busVal_lt (busAt a.M' (1 + 6 * i.val + 4)) (extendWire D w),
       by simpa [busAt_length] using busVal_lt (busAt a.M' (1 + 6 * i.val + 5)) (extendWire D w)⟩⟩, hW⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_baseSupport_iff_gatesSat, hgs_eq] at hw₁ hw₂
    have hnEq := congrArg Prod.fst hEq
    have hcEq := congrArg Prod.snd hEq
    have heq0 : ∀ i < (1 + 6 * r) * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
      let b := i / a.M'; let rem := i % a.M'
      have hb : b < 1 + 6 * r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
      have hrem : rem < a.M' := Nat.mod_lt i hMpos
      have hir : b * a.M' + rem = i := by dsimp only [b, rem]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
      have hbus : busVal (busAt a.M' b) (extendWire D w₁) = busVal (busAt a.M' b) (extendWire D w₂) := by
        by_cases hb0 : b = 0
        · rw [hb0]; exact hnEq
        · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
          let idx : Fin r := ⟨(b - 1) / 6, by omega⟩
          let t := (b - 1) % 6
          have ht : t < 6 := Nat.mod_lt _ (by decide)
          have hidx : 1 + 6 * idx.val + t = b := by dsimp only [idx, t]; omega
          have hci := congrFun hcEq idx
          rw [← hidx]
          rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with ht0 | ht0 | ht0 | ht0 | ht0 | ht0
          · rw [ht0, Nat.add_zero]; exact congrArg Prod.fst hci
          · rw [ht0]; exact congrArg (fun p => p.2.1) hci
          · rw [ht0]; exact congrArg (fun p => p.2.2.1) hci
          · rw [ht0]; exact congrArg (fun p => p.2.2.2.1) hci
          · rw [ht0]; exact congrArg (fun p => p.2.2.2.2.1) hci
          · rw [ht0]; exact congrArg (fun p => p.2.2.2.2.2) hci
      unfold extendWire at hbus
      rw [busVal_busAt_of_fn hnw hb w₁, busVal_busAt_of_fn hnw hb w₂] at hbus
      have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨rem, hrem⟩
      have hilt : i < D.nWires := lt_of_lt_of_le hi hnw
      have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
      have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
      rw [h1, h2]; exact hbit
    funext ⟨i, hi⟩
    simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq0 hw₁ hw₂ i hi
  · rintro ⟨n, c⟩ ht
    simp only [coupledBoxWitnesses, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at ht
    rcases ht with ⟨⟨hnL, hcL⟩, hW⟩
    let f : ℕ → ℕ := fun b =>
      if b = 0 then n
      else if h : (b - 1) / 6 < r then
        let ci := c ⟨(b - 1) / 6, h⟩
        match (b - 1) % 6 with
        | 0 => ci.1 | 1 => ci.2.1 | 2 => ci.2.2.1
        | 3 => ci.2.2.2.1 | 4 => ci.2.2.2.2.1 | _ => ci.2.2.2.2.2
      else 0
    let v0 : ℕ → Bool := fun i => (f (i / a.M')).testBit (i % a.M')
    have hn0 : busVal (busAt a.M' 0) v0 = n := by
      have hf0 : f 0 = n := by simp [f]
      simpa [hf0] using busVal_of_testBit_fn hMpos f 0 (by rw [hf0]; exact hnL)
    have hci_bus : ∀ i : Fin r,
        busVal (busAt a.M' (1 + 6 * i.val)) v0 = (c i).1 ∧
        busVal (busAt a.M' (1 + 6 * i.val + 1)) v0 = (c i).2.1 ∧
        busVal (busAt a.M' (1 + 6 * i.val + 2)) v0 = (c i).2.2.1 ∧
        busVal (busAt a.M' (1 + 6 * i.val + 3)) v0 = (c i).2.2.2.1 ∧
        busVal (busAt a.M' (1 + 6 * i.val + 4)) v0 = (c i).2.2.2.2.1 ∧
        busVal (busAt a.M' (1 + 6 * i.val + 5)) v0 = (c i).2.2.2.2.2 := fun i => by
      have hdiv : ∀ t < 6, (1 + 6 * i.val + t - 1) / 6 = i.val ∧ (1 + 6 * i.val + t - 1) % 6 = t := fun t ht => by
        have h1 : 1 + 6 * i.val + t - 1 = t + i.val * 6 := by omega
        rw [h1, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ht, zero_add,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
        exact ⟨rfl, rfl⟩
      rcases hcL i with ⟨hdL, hhL, hmL, hyL, huL, hvL⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hf : f (1 + 6 * i.val) = (c i).1 := by
          have hd := hdiv 0 (by omega); simp only [Nat.add_zero] at hd
          have hne : 1 + 6 * i.val ≠ 0 := by omega
          simp only [f, hne, ↓reduceIte, hd.1, hd.2, i.isLt, dite_true, Fin.eta]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + 6 * i.val) (by rw [hf]; exact hdL)
      · have hf : f (1 + 6 * i.val + 1) = (c i).2.1 := by
          have hd := hdiv 1 (by omega); have hne : 1 + 6 * i.val + 1 ≠ 0 := by omega
          simp only [f, hne, ↓reduceIte, hd.1, hd.2, i.isLt, dite_true, Fin.eta]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + 6 * i.val + 1) (by rw [hf]; exact hhL)
      · have hf : f (1 + 6 * i.val + 2) = (c i).2.2.1 := by
          have hd := hdiv 2 (by omega); have hne : 1 + 6 * i.val + 2 ≠ 0 := by omega
          simp only [f, hne, ↓reduceIte, hd.1, hd.2, i.isLt, dite_true, Fin.eta]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + 6 * i.val + 2) (by rw [hf]; exact hmL)
      · have hf : f (1 + 6 * i.val + 3) = (c i).2.2.2.1 := by
          have hd := hdiv 3 (by omega); have hne : 1 + 6 * i.val + 3 ≠ 0 := by omega
          simp only [f, hne, ↓reduceIte, hd.1, hd.2, i.isLt, dite_true, Fin.eta]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + 6 * i.val + 3) (by rw [hf]; exact hyL)
      · have hf : f (1 + 6 * i.val + 4) = (c i).2.2.2.2.1 := by
          have hd := hdiv 4 (by omega); have hne : 1 + 6 * i.val + 4 ≠ 0 := by omega
          simp only [f, hne, ↓reduceIte, hd.1, hd.2, i.isLt, dite_true, Fin.eta]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + 6 * i.val + 4) (by rw [hf]; exact huL)
      · have hf : f (1 + 6 * i.val + 5) = (c i).2.2.2.2.2 := by
          have hd := hdiv 5 (by omega); have hne : 1 + 6 * i.val + 5 ≠ 0 := by omega
          simp only [f, hne, ↓reduceIte, hd.1, hd.2, i.isLt, dite_true, Fin.eta]
        simpa [hf] using busVal_of_testBit_fn hMpos f (1 + 6 * i.val + 5) (by rw [hf]; exact hvL)
    have hfunEq : (fun i : Fin r =>
        (busVal (busAt a.M' (1 + 6 * i.val)) v0, busVal (busAt a.M' (1 + 6 * i.val + 1)) v0,
         busVal (busAt a.M' (1 + 6 * i.val + 2)) v0, busVal (busAt a.M' (1 + 6 * i.val + 3)) v0,
         busVal (busAt a.M' (1 + 6 * i.val + 4)) v0, busVal (busAt a.M' (1 + 6 * i.val + 5)) v0)) = c := by
      funext i
      rcases hci_bus i with ⟨h0, h1, h2, h3, h4, h5⟩
      rw [h0, h1, h2, h3, h4, h5]
    obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp (by dsimp only; rw [hn0, hfunEq]; exact hW)
    let w : Fin D.nWires → Bool := fun i => v' i.val
    have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
    refine ⟨w, ?_, ?_⟩
    · rw [mem_baseSupport_iff_gatesSat, hgs_eq]
      intro g hg
      have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
        List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
      rw [hmap]; exact hv'_sat g hg
    · have hbus_w : ∀ b < 1 + 6 * r, busVal (busAt a.M' b) (extendWire D w) = busVal (busAt a.M' b) v0 := fun b hb =>
        busVal_congr (fun i hi => by
          have hi0 := busAt_bounds (k := 1 + 6 * r) hb i hi
          rw [hext_eq i (lt_of_lt_of_le hi0 hnw), hv'_eq i hi0])
      apply Prod.ext
      · simp only [hbus_w 0 (by omega), hn0]
      · funext i
        rcases hci_bus i with ⟨h0, h1, h2, h3, h4, h5⟩
        simp only [hbus_w (1 + 6 * i.val) (by omega), hbus_w (1 + 6 * i.val + 1) (by omega),
          hbus_w (1 + 6 * i.val + 2) (by omega), hbus_w (1 + 6 * i.val + 3) (by omega),
          hbus_w (1 + 6 * i.val + 4) (by omega), hbus_w (1 + 6 * i.val + 5) (by omega),
          h0, h1, h2, h3, h4, h5]
  · intro _ _; rfl

/-- Exact bijection, support cardinality `|D_I(ℓ)| ≤ 2^((2*|I|+1)*M') ≤ 2^(3*r*M')`, and contraction
for `coupledBoxCircuitDesc a`. -/
theorem coupledBox_bijection_and_support_card (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀) (a : CoupledBoxInstance r M₀) :
    (baseSupport (coupledBoxCircuitDesc a)).card = (coupledBoxWitnesses a).card ∧
    (baseSupport (coupledBoxCircuitDesc a)).card ≤
      2 ^ ((2 * ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card + 1) * a.M') ∧
    (baseSupport (coupledBoxCircuitDesc a)).card ≤ 2 ^ (3 * r * a.M') ∧
    (coupledBoxCircuitDesc a).evalWireSum.val = (coupledBoxWitnesses a).card := by
  have hCardEq : (baseSupport (coupledBoxCircuitDesc a)).card = (coupledBoxWitnesses a).card := by
    have h := coupledBox_baseSupport_sum_eq hL hM₀ a (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
    exact h
  let Active := { i : Fin r // a.mask i = true }
  let proj : ℕ × (Fin r → CoordTuple) → ℕ × (Active → ℕ × ℕ) :=
    fun t => (t.1, fun i => ((t.2 i.val).1, (t.2 i.val).2.1))
  let R := Finset.range (2 ^ a.M')
  let Target : Finset (ℕ × (Active → ℕ × ℕ)) := R ×ˢ Fintype.piFinset (fun _ : Active => R ×ˢ R)
  have hCardBound : (coupledBoxWitnesses a).card ≤
      2 ^ ((2 * ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card + 1) * a.M') := by
    have hle : (coupledBoxWitnesses a).card ≤ Target.card := by
      apply Finset.card_le_card_of_injOn proj
      · intro t ht
        simp only [coupledBoxWitnesses, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Fintype.mem_piFinset, Finset.mem_range] at ht
        simp only [Target, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range, proj, R]
        exact ⟨ht.1.1, fun i => ⟨(ht.1.2 i.val).1, (ht.1.2 i.val).2.1⟩⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        simp only [coupledBoxWitnesses, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        rcases ht₁.2 with ⟨_, _, hAll1⟩
        rcases ht₂.2 with ⟨_, _, hAll2⟩
        have hnEq : t₁.1 = t₂.1 := congrArg (fun p : ℕ × (Active → ℕ × ℕ) => p.1) hEq
        have hdhEq : ∀ i : Active, (t₁.2 i.val).1 = (t₂.2 i.val).1 ∧ (t₁.2 i.val).2.1 = (t₂.2 i.val).2.1 := fun i => by
          have hi : ((t₁.2 i.val).1, (t₁.2 i.val).2.1) = ((t₂.2 i.val).1, (t₂.2 i.val).2.1) :=
            congrFun (congrArg (fun p : ℕ × (Active → ℕ × ℕ) => p.2) hEq) i
          exact ⟨congrArg (fun p : ℕ × ℕ => p.1) hi, congrArg (fun p : ℕ × ℕ => p.2) hi⟩
        apply Prod.ext hnEq
        funext i
        rcases hAll1 i with ⟨_, _, heval1, hmask1⟩
        rcases hAll2 i with ⟨_, _, heval2, hmask2⟩
        rw [hnEq] at heval1
        have hyEq : (t₁.2 i).2.2.2.1 = (t₂.2 i).2.2.2.1 :=
          nat_pow_inj_of_pos (a.hj i).1 (by exact_mod_cast heval1.symm.trans heval2)
        by_cases hm : a.mask i = true
        · simp only [hm] at hmask1 hmask2
          rcases hdhEq ⟨i, hm⟩ with ⟨hdEq, hhEq⟩
          rcases hmask1 with ⟨hd2, _, _, _, _, _, _, _, _, _, hdm1, hh1, hhd, hu1, hud, hvh, hbz1⟩
          rcases hmask2 with ⟨_, _, _, _, _, _, _, _, _, _, hdm2, _, _, hu2, hud2, hvh2, hbz2⟩
          have hmEq : (t₁.2 i).2.2.1 = (t₂.2 i).2.2.1 := by
            have hmul : (t₁.2 i).1 * (t₁.2 i).2.2.1 = (t₁.2 i).1 * (t₂.2 i).2.2.1 := by
              rw [hdm1, hyEq, ← hdm2, hdEq]
            exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
          rw [← hdEq] at hud2 hbz2; rw [← hhEq] at hvh2 hbz2
          obtain ⟨huEq, hvEq⟩ := bezout_witness_unique hd2 hh1 hhd hu1 hud hvh hbz1 hu2 hud2 hvh2 hbz2
          exact Prod.ext hdEq (Prod.ext hhEq (Prod.ext hmEq (Prod.ext hyEq (Prod.ext huEq hvEq))))
        · simp only [hm] at hmask1 hmask2
          rcases hmask1 with ⟨hd1, hh1, hm1, hu1, hv1⟩
          rcases hmask2 with ⟨hd2, hh2, hm2, hu2, hv2⟩
          exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext hyEq (Prod.ext (by omega) (by omega)))))
    have hTargetCard : Target.card =
        2 ^ ((2 * ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card + 1) * a.M') := by
      simp only [Target, R, Finset.card_product, Fintype.card_piFinset, Finset.card_range,
        Finset.prod_const, Finset.card_univ]
      have hcardA : Fintype.card Active = ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card := by
        rw [Fintype.card_subtype]
      rw [hcardA, ← pow_add, ← pow_mul, ← pow_add]
      congr 1; ring
    exact hTargetCard ▸ hle
  have hI_le : ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card ≤ r := by
    calc ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card
        ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := by simp
  have hCard3r : (coupledBoxWitnesses a).card ≤ 2 ^ (3 * r * a.M') := by
    refine le_trans hCardBound (Nat.pow_le_pow_right (by decide) ?_)
    have : 2 * ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card + 1 ≤ 3 * r := by omega
    exact Nat.mul_le_mul_right a.M' this
  have hContr : (coupledBoxCircuitDesc a).evalWireSum.val = (coupledBoxWitnesses a).card := by
    have hsum := evalWireSum_eq_baseSupport_card (coupledBoxCircuitDesc_isIndicator hL hM₀ a)
    have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
    have hltP : (coupledBoxWitnesses a).card < 2 ^ (coupledBoxCircuitDesc a).P := by
      have hlt : 2 ^ (3 * r * a.M') < 2 ^ (4 * r * a.M') :=
        Nat.pow_lt_pow_right (by decide) (by nlinarith)
      exact lt_of_le_of_lt hCard3r hlt
    rw [hsum, hCardEq]
    exact ZMod.val_natCast_of_lt hltP
  exact ⟨hCardEq, hCardEq ▸ hCardBound, hCardEq ▸ hCard3r, hContr⟩

end PrimeDirichletTM2.TM2.AffineCounting
