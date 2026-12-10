import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxCircuitTM2
import PrimeDirichletTM2.SubexpLeastPrime.S1CircuitTM2
import PrimeDirichletTM2.SubexpLeastPrime.Alg3CoreTM2
import PrimeDirichletTM2.BTNEngine.QuadratureMachine
import PrimeDirichletTM2.BTNEngine.MatrixChainHelpers
import PrimeDirichletTM2.QuadratureMath.RotatedQuadrature
import PrimeDirichletTM2.QuadratureMath.F30Core

/-!
# Bridge Lemmas for `sigmaBoxCircuitDesc` and Exact Lemma 9 Decomposition (`SigmaBoxBridge`)

Connects `SigmaBoxSpec` / `SigmaBoxBijection` / `SigmaBoxCircuitTM2` with `matrixChain_driver_tm2`,
`QuadratureMachine`, and Paper Lemma 9 (`lem:btn-pi`):

1. Structural circuit exports for `sigmaBoxCircuitDesc`: `IsIndicator`, `maxGateArity ≤ ⌈(M')^(9/10)⌉₊`,
   `nWires + gates.length ≤ 2 * C_edge * M'`, designated-wire bounds, and `baseSupport` cardinality.
2. Weighted sum transport `sigmaBox_baseSupport_sum_eq` and bitwise wire alignment
   `sigmaBox_prod_eq_quad` matching `quadTrueWeight_prod_eq`.
3. Partial-product bound `sigmaBox_quadTrueWeight_prod_norm_le` (`C₂ = 840` for `P_quad = 10 * M'`).
4. Exact Lemma 9 complex identity `piJ_complex_eq_small_add_s1_add_boxes` and certified total
   quadrature + matrix-chain + scalar rounding theorem `piJ_round_eq_exact`.
-/

open scoped Classical BigOperators ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Circuit Structural Bridges (`IsIndicator`, `maxGateArity`, Vertices) -/

private lemma splitWireOnce_maxGateArity_ge (D : CircuitDesc) {w : ℕ} (hw : w < D.nWires) :
    D.maxGateArity ≤ (D.splitWireOnce w hw).maxGateArity := by
  rw [D.maxGateArity_le_iff]
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  have hi' : i < (CircuitDesc.rewriteGatesFromThird w D.nWires D.gates 0).1.length := by
    rwa [CircuitDesc.rewriteGatesFromThird_length]
  have hmem : (CircuitDesc.rewriteGatesFromThird w D.nWires D.gates 0).1[i]'hi' ∈ (D.splitWireOnce w hw).gates :=
    List.mem_append_left _ (List.getElem_mem hi')
  have hlen : ((CircuitDesc.rewriteGatesFromThird w D.nWires D.gates 0).1[i]'hi').wires.length =
      D.gates[i].wires.length := by
    have hmap := congrArg (fun l => l[i]?) (CircuitDesc.rewriteGatesFromThird_map_lengths w D.nWires D.gates 0)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some, Option.some.injEq] at hmap
    exact hmap
  rw [← hlen]
  exact (D.splitWireOnce w hw).gate_length_le_maxGateArity hmem

private lemma maxGateArity_le_normalizeFanout (D : CircuitDesc) :
    D.maxGateArity ≤ D.normalizeFanout.maxGateArity := by
  induction hn : D.totalExcessFanout using Nat.strong_induction_on generalizing D with
  | h d ih =>
    rw [CircuitDesc.normalizeFanout]
    split
    · exact le_rfl
    · rename_i w hw h4 _
      dsimp only
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      exact le_trans (splitWireOnce_maxGateArity_ge D hw) (ih _ (by omega) _ rfl)

theorem maxGateArity_le_normalizeFanout_maxDegree (D : CircuitDesc) :
    D.maxGateArity ≤ (D.normalizeFanout.toConcreteBTN).maxDegree := by
  rw [D.normalizeFanout.maxDegree_toConcreteBTN]
  exact le_trans (maxGateArity_le_normalizeFanout D) (le_max_right _ _)

theorem sigmaBoxCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    (sigmaBoxCircuitDesc a).IsIndicator := by
  rcases sigmaBoxCircuitState_extends hL a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (sigmaBoxCircuitDesc a).gates = gs := by
    change (sigmaBoxCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg
  exact hind g hg

theorem sigmaBoxCircuitDesc_verts_le {M₀ C_edge : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀)
    (hEdge : (sigmaBoxCircuitDesc a).edgeCount ≤ C_edge * a.M') :
    (sigmaBoxCircuitDesc a).nWires + (sigmaBoxCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' := by
  have hGood := sigmaBoxCircuitState_stateGood hM₀ a
  have hnw : (sigmaBoxCircuitDesc a).nWires ≤ (sigmaBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (4 * a.M')
  have hgl : (sigmaBoxCircuitDesc a).gates.length ≤ (sigmaBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (4 * a.M')
  have hring : 2 * (C_edge * a.M') = 2 * C_edge * a.M' := by ring
  omega

theorem sigmaBoxCircuitDesc_maxGateArity_le {M₀ : ℕ} (a : SigmaBoxInstance M₀)
    (hNormDeg : (sigmaBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
      Nat.ceil ((a.M' : ℝ) ^ ((9 : ℝ) / 10))) :
    (sigmaBoxCircuitDesc a).maxGateArity ≤ Nat.ceil ((a.M' : ℝ) ^ ((9 : ℝ) / 10)) :=
  le_trans (maxGateArity_le_normalizeFanout_maxDegree (sigmaBoxCircuitDesc a)) hNormDeg

theorem sigmaBoxDesignatedWires_bounds (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    ∀ w ∈ sigmaBoxDesignatedWires a, w < (sigmaBoxCircuitDesc a).nWires := by
  intro w hw
  simp only [sigmaBoxDesignatedWires, List.mem_range] at hw
  have h6 := sigmaBoxCircuitDesc_nWires_ge hL a
  omega

/-! ## Section 2: Weighted Sum Transport & Bitwise Wire Alignment -/

private lemma mem_baseSupport_iff_gatesSat' {D : CircuitDesc} {w : Fin D.nWires → Bool} :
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

private lemma busVal_sigmaBoxBus_of_fn' {M' nW : ℕ} (h6 : 6 * M' ≤ nW) (b : ℕ) (hb : b < 6)
    (w : Fin nW → Bool) :
    busVal (sigmaBoxBus M' b) (fun i => if h : i < nW then w ⟨i, h⟩ else false) =
      bitsToNat M' (fun i : Fin M' => w ⟨b * M' + i.val, by
        have : (b + 1) * M' ≤ 6 * M' := Nat.mul_le_mul_right M' (by omega)
        nlinarith [i.isLt]⟩) := by
  rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
  refine congrArg bitsToNatList (List.ext_getElem ?_ ?_)
  · simp [sigmaBoxBus_length]
  · intro i hi1 hi2
    have hi : i < M' := by simpa using hi2
    have hlt : b * M' + i < nW := by
      have : (b + 1) * M' ≤ 6 * M' := Nat.mul_le_mul_right M' (by omega)
      nlinarith
    simp [sigmaBoxBus, hlt]

/-- Exact weighted sum bijection between `baseSupport (sigmaBoxCircuitDesc a)` and
`sigmaBoxWitnesses a` for any weight function `F : ℕ → ℕ → ℕ → ℕ → ℂ` of `(d, h, m, n)`. -/
theorem sigmaBox_baseSupport_sum_eq (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ w ∈ baseSupport (sigmaBoxCircuitDesc a),
        F (busVal (sigmaBoxBus a.M' 0) (extendWire (sigmaBoxCircuitDesc a) w))
          (busVal (sigmaBoxBus a.M' 1) (extendWire (sigmaBoxCircuitDesc a) w))
          (busVal (sigmaBoxBus a.M' 2) (extendWire (sigmaBoxCircuitDesc a) w))
          (busVal (sigmaBoxBus a.M' 3) (extendWire (sigmaBoxCircuitDesc a) w)) =
      ∑ t ∈ sigmaBoxWitnesses a, F t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hExt := sigmaBoxCircuitState_extends hL a
  have h6 : 6 * a.M' ≤ (sigmaBoxCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (sigmaBoxCircuitDesc a).gates = gs := by
    change (sigmaBoxCircuitState a).gates = gs; rw [hgs]; rfl
  set D := sigmaBoxCircuitDesc a
  apply Finset.sum_bij (fun w _ =>
    (busVal (sigmaBoxBus a.M' 0) (extendWire D w), busVal (sigmaBoxBus a.M' 1) (extendWire D w),
     busVal (sigmaBoxBus a.M' 2) (extendWire D w), busVal (sigmaBoxBus a.M' 3) (extendWire D w),
     busVal (sigmaBoxBus a.M' 4) (extendWire D w), busVal (sigmaBoxBus a.M' 5) (extendWire D w)))
  · intro w hw
    rw [mem_baseSupport_iff_gatesSat', hgs_eq] at hw
    have hW := (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩
    simp only [sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 0) (extendWire D w),
            by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 1) (extendWire D w),
            by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 2) (extendWire D w),
            by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 3) (extendWire D w),
            by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 4) (extendWire D w),
            by simpa [sigmaBoxBus_length] using busVal_lt (sigmaBoxBus a.M' 5) (extendWire D w)⟩, hW⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_baseSupport_iff_gatesSat', hgs_eq] at hw₁ hw₂
    have heq6 : ∀ i < 6 * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
      let b := i / a.M'; let r := i % a.M'
      have hb : b < 6 := Nat.div_lt_of_lt_mul (by omega)
      have hr : r < a.M' := Nat.mod_lt i hMpos
      have hir : b * a.M' + r = i := by dsimp only [b, r]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
      have hbus : busVal (sigmaBoxBus a.M' b) (extendWire D w₁) = busVal (sigmaBoxBus a.M' b) (extendWire D w₂) := by
        have h1 := congrArg Prod.fst hEq; have h2 := congrArg (fun p => p.2.1) hEq
        have h3 := congrArg (fun p => p.2.2.1) hEq; have h4' := congrArg (fun p => p.2.2.2.1) hEq
        have h5 := congrArg (fun p => p.2.2.2.2.1) hEq; have h6' := congrArg (fun p => p.2.2.2.2.2) hEq
        interval_cases b <;> assumption
      unfold extendWire at hbus
      rw [busVal_sigmaBoxBus_of_fn' h6 b hb w₁, busVal_sigmaBoxBus_of_fn' h6 b hb w₂] at hbus
      have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨r, hr⟩
      have hilt : i < D.nWires := lt_of_lt_of_le hi h6
      have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + r, by omega⟩ := by simp [extendWire, hilt, hir]
      have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + r, by omega⟩ := by simp [extendWire, hilt, hir]
      rw [h1, h2]; exact hbit
    funext ⟨i, hi⟩
    simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq6 hw₁ hw₂ i hi
  · intro t ht
    simp only [sigmaBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨hdL, hhL, hmL, hnL, huL, hvL⟩, hW⟩
    let v0 : ℕ → Bool := fun i =>
      match i / a.M' with
      | 0 => t.1.testBit (i % a.M')
      | 1 => t.2.1.testBit (i % a.M')
      | 2 => t.2.2.1.testBit (i % a.M')
      | 3 => t.2.2.2.1.testBit (i % a.M')
      | 4 => t.2.2.2.2.1.testBit (i % a.M')
      | _ => t.2.2.2.2.2.testBit (i % a.M')
    have hdiv_mod : ∀ b r, r < a.M' → (b * a.M' + r) / a.M' = b ∧ (b * a.M' + r) % a.M' = r := fun b r hr =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
    have hbus_v0 : ∀ b < 6, ∀ x, x < 2 ^ a.M' →
        (∀ r < a.M', v0 (b * a.M' + r) = x.testBit r) → busVal (sigmaBoxBus a.M' b) v0 = x := by
      intro b _ x hx hbit
      have hmap : (sigmaBoxBus a.M' b).map v0 = (List.range a.M').map (fun r => x.testBit r) := by
        apply List.ext_getElem
        · simp [sigmaBoxBus]
        · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
          simp only [sigmaBoxBus, List.getElem_map, List.getElem_range]; exact hbit r hr
      unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' x hx
    have hd0 : busVal (sigmaBoxBus a.M' 0) v0 = t.1 := hbus_v0 0 (by decide) t.1 hdL
      (fun r hr => by have hdm := hdiv_mod 0 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hh0 : busVal (sigmaBoxBus a.M' 1) v0 = t.2.1 := hbus_v0 1 (by decide) t.2.1 hhL
      (fun r hr => by have hdm := hdiv_mod 1 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hm0 : busVal (sigmaBoxBus a.M' 2) v0 = t.2.2.1 := hbus_v0 2 (by decide) t.2.2.1 hmL
      (fun r hr => by have hdm := hdiv_mod 2 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hn0 : busVal (sigmaBoxBus a.M' 3) v0 = t.2.2.2.1 := hbus_v0 3 (by decide) t.2.2.2.1 hnL
      (fun r hr => by have hdm := hdiv_mod 3 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hu0 : busVal (sigmaBoxBus a.M' 4) v0 = t.2.2.2.2.1 := hbus_v0 4 (by decide) t.2.2.2.2.1 huL
      (fun r hr => by have hdm := hdiv_mod 4 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hv0 : busVal (sigmaBoxBus a.M' 5) v0 = t.2.2.2.2.2 := hbus_v0 5 (by decide) t.2.2.2.2.2 hvL
      (fun r hr => by have hdm := hdiv_mod 5 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp (by dsimp only; rw [hd0, hh0, hm0, hn0, hu0, hv0]; exact hW)
    let w : Fin D.nWires → Bool := fun i => v' i.val
    have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
    refine ⟨w, ?_, ?_⟩
    · rw [mem_baseSupport_iff_gatesSat', hgs_eq]
      intro g hg
      have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
        List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
      rw [hmap]; exact hv'_sat g hg
    · have hbus_w : ∀ b < 6, busVal (sigmaBoxBus a.M' b) (extendWire D w) = busVal (sigmaBoxBus a.M' b) v0 := fun b hb =>
        busVal_congr (fun i hi => by
          have hi6 := sigmaBoxBus_bounds a.M' b hb i hi
          rw [hext_eq i (lt_of_lt_of_le hi6 h6), hv'_eq i hi6])
      simp only [hbus_w 0 (by decide), hbus_w 1 (by decide), hbus_w 2 (by decide),
        hbus_w 3 (by decide), hbus_w 4 (by decide), hbus_w 5 (by decide), hd0, hh0, hm0, hn0, hu0, hv0]
  · intro _ _; rfl

theorem sigmaBox_baseSupport_card_eq (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    (baseSupport (sigmaBoxCircuitDesc a)).card = (sigmaBoxWitnesses a).card := by
  have h := sigmaBox_baseSupport_sum_eq hL hM₀ a (fun _ _ _ _ => (1 : ℂ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
  exact h

theorem sigmaBox_baseSupport_card_le (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    (baseSupport (sigmaBoxCircuitDesc a)).card ≤ 2 ^ (3 * a.M') := by
  have hbij := sigmaBox_bijection_and_support_card hL hM₀ a
  rw [sigmaBox_baseSupport_card_eq hL hM₀ a, ← hbij.2.1]
  exact hbij.2.2.1

private lemma bitsToNatList_testBit (bs : List Bool) :
    ∀ r (hr : r < bs.length), (bitsToNatList bs).testBit r = bs[r]'hr := by
  induction bs with
  | nil => intro r hr; simp at hr
  | cons b bs ih =>
    intro r hr
    cases r with
    | zero =>
      simp only [bitsToNatList, List.getElem_cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ r =>
      have hr' : r < bs.length := by simpa using hr
      simp only [bitsToNatList, List.getElem_cons_succ, Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * bitsToNatList bs) / 2 = bitsToNatList bs := by cases b <;> [simp; (simp; omega)]
      rw [hdiv]
      exact ih r hr'

private lemma busVal_sigmaBoxBus_testBit (M' b r : ℕ) (hr : r < M') (val : ℕ → Bool) :
    (busVal (sigmaBoxBus M' b) val).testBit r = val (b * M' + r) := by
  unfold busVal
  have hlen : ((sigmaBoxBus M' b).map val).length = M' := by simp [sigmaBoxBus]
  have h := bitsToNatList_testBit ((sigmaBoxBus M' b).map val) r (by omega)
  simpa [sigmaBoxBus] using h

/-- Bitwise wire-product equality linking `extendWire` on `sigmaBoxDesignatedWires a` to
`W_quad` bitwise products on `(d, h, m, n)`. -/
theorem sigmaBox_prod_eq_quad {M₀ : ℕ} (a : SigmaBoxInstance M₀) (P₁ : ℕ)
    (σ : QuadTuple a.ℓ_d P₁) (w : Fin (sigmaBoxCircuitDesc a).nWires → Bool) :
    let D := sigmaBoxCircuitDesc a
    let ws := sigmaBoxDesignatedWires a
    let d := busVal (sigmaBoxBus a.M' 0) (extendWire D w)
    let h := busVal (sigmaBoxBus a.M' 1) (extendWire D w)
    let m := busVal (sigmaBoxBus a.M' 2) (extendWire D w)
    let n := busVal (sigmaBoxBus a.M' 3) (extendWire D w)
    (∏ t : Fin ws.length,
      if extendWire D w (ws[t.val]'t.isLt) then
        quadTrueWeight a.ℓ_d a.ℓ_m a.ℓ_n a.M' P₁ σ ⟨t.val, by simpa [ws, sigmaBoxDesignatedWires] using t.isLt⟩
      else 1) =
    ∏ j ∈ Finset.range a.M',
      (if d.testBit j then quadFactorD a.ℓ_d P₁ σ j else 1) *
      (if h.testBit j then quadFactorH a.ℓ_d P₁ σ j else 1) *
      (if m.testBit j then quadFactorM a.ℓ_d a.ℓ_m P₁ σ j else 1) *
      (if n.testBit j then quadFactorY a.ℓ_d a.ℓ_n P₁ σ j else 1) := by
  intro D ws d h m n
  rw [← quadTrueWeight_prod_eq a.ℓ_d a.ℓ_m a.ℓ_n a.M' P₁ d h m n σ]
  have hlen : ws.length = 4 * a.M' := List.length_range
  refine Finset.prod_bij (fun (t : Fin ws.length) _ => (⟨t.val, hlen ▸ t.isLt⟩ : Fin (4 * a.M')))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun t _ => ⟨⟨t.val, hlen.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun t _ => ?_)
  have hws : ws[t.val]'t.isLt = t.val := List.getElem_range _
  rw [hws]
  have hbit : extendWire D w t.val = quadBitAt a.M' d h m n t.val := by
    have ht : t.val < 4 * a.M' := hlen ▸ t.isLt
    unfold quadBitAt
    dsimp only [d, h, m, n]
    by_cases h1 : t.val < a.M'
    · simp only [h1, ↓reduceIte, busVal_sigmaBoxBus_testBit a.M' 0 t.val h1, zero_mul, zero_add]
    · by_cases h2 : t.val < 2 * a.M'
      · simp only [h1, h2, ↓reduceIte, busVal_sigmaBoxBus_testBit a.M' 1 (t.val - a.M') (by omega)]
        congr 1; omega
      · by_cases h3 : t.val < 3 * a.M'
        · simp only [h1, h2, h3, ↓reduceIte, busVal_sigmaBoxBus_testBit a.M' 2 (t.val - 2 * a.M') (by omega)]
          congr 1; omega
        · simp only [h1, h2, h3, ↓reduceIte, busVal_sigmaBoxBus_testBit a.M' 3 (t.val - 3 * a.M') (by omega)]
          congr 1; omega
  rw [hbit]

/-- Partial-product bound matching `matrixChain_driver_tm2`'s `hWProd` with `r = 1, C₂ = 840`
at `P_quad = 10 * a.M'`. -/
theorem sigmaBox_quadTrueWeight_prod_norm_le {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀)
    (σ : QuadTuple a.ℓ_d (10 * a.M')) :
    ∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓ_d a.ℓ_m a.ℓ_n a.M' (10 * a.M') σ t‖ ≤
      (2 : ℝ) ^ (840 * 1 ^ 2 * a.M') := by
  have hP16 : 16 ≤ 10 * a.M' := by have := le_trans hM₀ a.hM'; omega
  have h1 : (∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓ_d a.ℓ_m a.ℓ_n a.M' (10 * a.M') σ t‖) =
      ∏ j ∈ Finset.range a.M',
        max 1 ‖quadFactorD a.ℓ_d (10 * a.M') σ j‖ *
        max 1 ‖quadFactorH a.ℓ_d (10 * a.M') σ j‖ *
        max 1 ‖quadFactorM a.ℓ_d a.ℓ_m (10 * a.M') σ j‖ *
        max 1 ‖quadFactorY a.ℓ_d a.ℓ_n (10 * a.M') σ j‖ := by
    have hrange : (∏ t : Fin (4 * a.M'), max 1 ‖quadTrueWeight a.ℓ_d a.ℓ_m a.ℓ_n a.M' (10 * a.M') σ t‖) =
        ∏ k ∈ Finset.range (4 * a.M'),
          max 1 ‖if k < a.M' then quadFactorD a.ℓ_d (10 * a.M') σ k
            else if k < 2 * a.M' then quadFactorH a.ℓ_d (10 * a.M') σ (k - a.M')
            else if k < 3 * a.M' then quadFactorM a.ℓ_d a.ℓ_m (10 * a.M') σ (k - 2 * a.M')
            else quadFactorY a.ℓ_d a.ℓ_n (10 * a.M') σ (k - 3 * a.M')‖ := by
      rw [← Fin.prod_univ_eq_prod_range]; rfl
    rw [hrange, show 4 * a.M' = ((a.M' + a.M') + a.M') + a.M' by omega,
      Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    · refine Finset.prod_congr rfl fun j hj => by have := Finset.mem_range.mp hj; simp [this]
    · refine Finset.prod_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        simp [show ¬(a.M' + j < a.M') by omega, show a.M' + j < 2 * a.M' by omega]
    · refine Finset.prod_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        simp [show ¬(a.M' + a.M' + j < a.M') by omega, show ¬(a.M' + a.M' + j < 2 * a.M') by omega,
          show a.M' + a.M' + j < 3 * a.M' by omega, show a.M' + a.M' + j - 2 * a.M' = j by omega]
    · refine Finset.prod_congr rfl fun j _ => by
        simp [show ¬(a.M' + a.M' + a.M' + j < a.M') by omega, show ¬(a.M' + a.M' + a.M' + j < 2 * a.M') by omega,
          show ¬(a.M' + a.M' + a.M' + j < 3 * a.M') by omega, show a.M' + a.M' + a.M' + j - 3 * a.M' = j by omega]
  rw [h1]
  refine le_trans (rotatedQuadrature_partial_prod_le hP16 σ) ?_
  have hexp_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (42 * ((10 * a.M' : ℕ) : ℝ))
      = (Real.exp 1) ^ (420 * a.M') := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (4 : ℝ) ^ (420 * a.M') := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp_le _
    _ = (2 : ℝ) ^ (840 * 1 ^ 2 * a.M') := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring

/-! ## Section 3: Exact Lemma 9 Decomposition for `PiJInput` -/

/-- Uniform bit-width parameter `M' = |N| + |T| + M₀ + 1 ≥ M₀ + 1` for `q : PiJInput`. -/
def piJ_M' (M₀ : ℕ) (q : PiJInput) : ℕ :=
  (natEnc q.N).length + (natEnc q.T).length + M₀ + 1

/-- Contribution of `n ∈ {2, 3}` to `Π_j(T; N, k)`. -/
def small23Count (q : PiJInput) : ℕ :=
  (if 2 ≤ intRoot q.T q.j ∧ 2 ^ q.j % q.N = q.k % q.N then 1 else 0) +
  (if 3 ≤ intRoot q.T q.j ∧ 3 ^ q.j % q.N = q.k % q.N then 1 else 0)

/-- Exact count `S_1^{(j)}(T; N, k) = #{4 ≤ n ≤ ⌊T^(1/j)⌋ : n^j ≡ k [MOD N]}` for all `1 ≤ N`. -/
noncomputable def s1ValOfPiJ (q : PiJInput) : ℕ :=
  ((Finset.Icc 4 (intRoot q.T q.j)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N])).card

lemma s1ValOfPiJ_eq_of_N_eq_one (q : PiJInput) (hN1 : q.N = 1) :
    s1ValOfPiJ q = if 4 ≤ intRoot q.T q.j then intRoot q.T q.j - 3 else 0 := by
  unfold s1ValOfPiJ
  have hmod : ∀ n, n ^ q.j ≡ q.k [MOD q.N] := fun n => by rw [hN1]; exact Nat.modEq_one
  have hfilt : (Finset.Icc 4 (intRoot q.T q.j)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]) =
      Finset.Icc 4 (intRoot q.T q.j) := Finset.filter_true_of_mem (fun n _ => hmod n)
  rw [hfilt, Nat.card_Icc]
  split_ifs <;> omega

/-- Total number of dyadic boxes `(ℓ_d, ℓ_m, ℓ_n) ∈ [1, M') × [1, M') × [2, M')`. -/
def boxTotalCount (M' : ℕ) : ℕ := (M' - 1) * ((M' - 1) * (M' - 2))

/-- Decode flat box index `bIdx < boxTotalCount M'` into `(ℓ_d, ℓ_m, ℓ_n)`. -/
def boxTriplesOfIdx (M' bIdx : ℕ) : ℕ × (ℕ × ℕ) :=
  let s2 := M' - 2
  let s1 := (M' - 1) * s2
  let ℓ_d := bIdx / s1 + 1
  let rem := bIdx % s1
  (ℓ_d, (rem / s2 + 1, rem % s2 + 2))

/-- Construct a `SigmaBoxInstance M₀` from `q : PiJInput` and dyadic indices `(ℓ_d, ℓ_m, ℓ_n)`. -/
def mkSigmaBoxInst (M₀ : ℕ) (q : PiJInput) (ℓ_d ℓ_m ℓ_n : ℕ)
    (hℓd1 : 1 ≤ ℓ_d) (hℓd2 : ℓ_d < piJ_M' M₀ q)
    (hℓm1 : 1 ≤ ℓ_m) (hℓm2 : ℓ_m < piJ_M' M₀ q)
    (hℓn1 : 2 ≤ ℓ_n) (hℓn2 : ℓ_n < piJ_M' M₀ q) : SigmaBoxInstance M₀ where
  j := q.j
  U := intRoot q.T q.j
  N := q.N
  k := q.k
  M' := piJ_M' M₀ q
  ℓ_d := ℓ_d
  ℓ_m := ℓ_m
  ℓ_n := ℓ_n
  hj1 := Nat.pos_of_dvd_of_pos q.hj (by decide)
  hj30 := Nat.le_of_dvd (by decide) q.hj
  hN1 := q.hN
  hU_lt := lt_of_le_of_lt (intRoot_le_self q.T q.j)
    (lt_of_lt_of_le (lt_two_pow_natEnc_length q.T) (Nat.pow_le_pow_right (by decide) (by unfold piJ_M'; omega)))
  hN_lt := lt_of_lt_of_le (lt_two_pow_natEnc_length q.N) (Nat.pow_le_pow_right (by decide) (by unfold piJ_M'; omega))
  hk_lt := lt_trans q.hk (lt_of_lt_of_le (lt_two_pow_natEnc_length q.N) (Nat.pow_le_pow_right (by decide) (by unfold piJ_M'; omega)))
  hℓd_lo := hℓd1
  hℓd_hi := hℓd2
  hℓm_lo := hℓm1
  hℓm_hi := hℓm2
  hℓn_lo := hℓn1
  hℓn_hi := hℓn2
  hM' := by unfold piJ_M'; omega

/-- Construct a `SigmaBoxInstance M₀` from a flat box index `bIdx : Fin (boxTotalCount (piJ_M' M₀ q))`. -/
def boxOfFlatIdx (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (q : PiJInput)
    (bIdx : Fin (boxTotalCount (piJ_M' M₀ q))) : SigmaBoxInstance M₀ :=
  let M' := piJ_M' M₀ q
  have hM'3 : 3 ≤ M' := by unfold M' piJ_M'; omega
  let s2 := M' - 2
  let s1 := (M' - 1) * s2
  have hs2 : 0 < s2 := by omega
  have hs1 : 0 < s1 := Nat.mul_pos (by omega) hs2
  let t := boxTriplesOfIdx M' bIdx.val
  have hld : bIdx.val / s1 < M' - 1 := (Nat.div_lt_iff_lt_mul hs1).mpr (by simpa [boxTotalCount, s1, s2] using bIdx.isLt)
  have hrem : bIdx.val % s1 < (M' - 1) * s2 := Nat.mod_lt bIdx.val hs1
  have hlm : (bIdx.val % s1) / s2 < M' - 1 := (Nat.div_lt_iff_lt_mul hs2).mpr hrem
  have hln : (bIdx.val % s1) % s2 < s2 := Nat.mod_lt _ hs2
  mkSigmaBoxInst M₀ q t.1 t.2.1 t.2.2
    (Nat.le_add_left 1 _) (by change bIdx.val / s1 + 1 < M'; omega)
    (Nat.le_add_left 1 _) (by change (bIdx.val % s1) / s2 + 1 < M'; omega)
    (Nat.le_add_left 2 _) (by change (bIdx.val % s1) % s2 + 2 < M'; omega)

private lemma box_flat_sum_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (q : PiJInput)
    (f : SigmaBoxInstance M₀ → ℂ) :
    ∑ bIdx : Fin (boxTotalCount (piJ_M' M₀ q)), f (boxOfFlatIdx M₀ hM₀ q bIdx) =
      ∑ p ∈ (Finset.Ico 1 (piJ_M' M₀ q) ×ˢ Finset.Ico 1 (piJ_M' M₀ q) ×ˢ Finset.Ico 2 (piJ_M' M₀ q)).attach,
        f (mkSigmaBoxInst M₀ q p.1.1 p.1.2.1 p.1.2.2
          (Finset.mem_Ico.mp (Finset.mem_product.mp p.2).1).1
          (Finset.mem_Ico.mp (Finset.mem_product.mp p.2).1).2
          (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).2).1).1
          (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).2).1).2
          (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).2).2).1
          (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).2).2).2) := by
  set M' := piJ_M' M₀ q
  have hM'3 : 3 ≤ M' := by unfold M' piJ_M'; omega
  set s2 := M' - 2
  set s1 := (M' - 1) * s2
  have hs2 : 0 < s2 := by omega
  have hs1 : 0 < s1 := Nat.mul_pos (by omega) hs2
  let S := Finset.Ico 1 M' ×ˢ Finset.Ico 1 M' ×ˢ Finset.Ico 2 M'
  refine Finset.sum_bij (fun bIdx _ =>
    ⟨boxTriplesOfIdx M' bIdx.val, by
      have hld : bIdx.val / s1 < M' - 1 := (Nat.div_lt_iff_lt_mul hs1).mpr (by simpa [boxTotalCount, s1, s2] using bIdx.isLt)
      have hrem : bIdx.val % s1 < (M' - 1) * s2 := Nat.mod_lt bIdx.val hs1
      have hlm : (bIdx.val % s1) / s2 < M' - 1 := (Nat.div_lt_iff_lt_mul hs2).mpr hrem
      have hln : (bIdx.val % s1) % s2 < s2 := Nat.mod_lt _ hs2
      simp only [boxTriplesOfIdx, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨Nat.le_add_left 1 _, by change bIdx.val / s1 + 1 < M'; omega⟩,
        ⟨Nat.le_add_left 1 _, by change (bIdx.val % s1) / s2 + 1 < M'; omega⟩,
        ⟨Nat.le_add_left 2 _, by change (bIdx.val % s1) % s2 + 2 < M'; omega⟩⟩⟩)
    (fun _ _ => Finset.mem_attach _ _) ?_ ?_ (fun _ _ => rfl)
  · intro b1 _ b2 _ heq
    have hv := congrArg Subtype.val heq
    simp only [boxTriplesOfIdx] at hv
    rcases Prod.mk.inj hv with ⟨h1, hv2⟩
    rcases Prod.mk.inj hv2 with ⟨h2, h3⟩
    have hd1 : b1.val / s1 = b2.val / s1 := by change b1.val / s1 + 1 = b2.val / s1 + 1 at h1; omega
    have hm1 : (b1.val % s1) / s2 = (b2.val % s1) / s2 := by change (b1.val % s1) / s2 + 1 = (b2.val % s1) / s2 + 1 at h2; omega
    have hm2 : (b1.val % s1) % s2 = (b2.val % s1) % s2 := by change (b1.val % s1) % s2 + 2 = (b2.val % s1) % s2 + 2 at h3; omega
    have hrem : b1.val % s1 = b2.val % s1 := by
      have a := Nat.div_add_mod (b1.val % s1) s2; have b := Nat.div_add_mod (b2.val % s1) s2; nlinarith
    ext; have a := Nat.div_add_mod b1.val s1; have b := Nat.div_add_mod b2.val s1; nlinarith
  · rintro ⟨⟨ℓ_d, ℓ_m, ℓ_n⟩, hp⟩ _
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩
    let idx := (ℓ_d - 1) * s1 + ((ℓ_m - 1) * s2 + (ℓ_n - 2))
    have hrem_lt : (ℓ_m - 1) * s2 + (ℓ_n - 2) < s1 := by
      have h1 : (ℓ_m - 1 + 1) * s2 ≤ (M' - 1) * s2 := Nat.mul_le_mul_right s2 (by omega)
      have h2 : (ℓ_m - 1 + 1) * s2 = (ℓ_m - 1) * s2 + s2 := by ring
      dsimp only [s1]; omega
    have hidx_lt : idx < boxTotalCount M' := by
      have h1 : (ℓ_d - 1 + 1) * s1 ≤ (M' - 1) * s1 := Nat.mul_le_mul_right s1 (by omega)
      have h2 : (ℓ_d - 1 + 1) * s1 = (ℓ_d - 1) * s1 + s1 := by ring
      unfold boxTotalCount; dsimp only [idx, s1, s2] at *; omega
    refine ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    simp only [boxTriplesOfIdx, idx]
    have hd_eq : ((ℓ_d - 1) * s1 + ((ℓ_m - 1) * s2 + (ℓ_n - 2))) / s1 = ℓ_d - 1 := by
      rw [Nat.mul_comm (ℓ_d - 1), Nat.mul_add_div hs1, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hrm_eq : ((ℓ_d - 1) * s1 + ((ℓ_m - 1) * s2 + (ℓ_n - 2))) % s1 = (ℓ_m - 1) * s2 + (ℓ_n - 2) := by
      rw [Nat.mul_comm (ℓ_d - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hm_eq : ((ℓ_m - 1) * s2 + (ℓ_n - 2)) / s2 = ℓ_m - 1 := by
      rw [Nat.mul_comm (ℓ_m - 1), Nat.mul_add_div hs2, Nat.div_eq_of_lt (by dsimp only [s2]; omega), add_zero]
    have hn_eq : ((ℓ_m - 1) * s2 + (ℓ_n - 2)) % s2 = ℓ_n - 2 := by
      rw [Nat.mul_comm (ℓ_m - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [s2]; omega)]
    rw [hd_eq, hrm_eq, hm_eq, hn_eq]
    simp only [Prod.mk.injEq]; omega

/-- Exact Lemma 9 complex decomposition of `Pi_j_rat q.j q.T q.N q.k`. -/
theorem piJ_complex_eq_small_add_s1_add_boxes {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (q : PiJInput) :
    (Pi_j_rat q.j q.T q.N q.k : ℂ) =
      ((small23Count q + s1ValOfPiJ q : ℕ) : ℂ) +
      ∑ bIdx : Fin (boxTotalCount (piJ_M' M₀ q)),
        ∑ t ∈ sigmaBoxWitnesses (boxOfFlatIdx M₀ hM₀ q bIdx),
          W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
  have hj1 : 1 ≤ q.j := Nat.pos_of_dvd_of_pos q.hj (by decide)
  set U := intRoot q.T q.j
  set M' := piJ_M' M₀ q
  have hU_lt : U < 2 ^ M' := lt_of_le_of_lt (intRoot_le_self q.T q.j)
    (lt_of_lt_of_le (lt_two_pow_natEnc_length q.T) (Nat.pow_le_pow_right (by decide) (by unfold M' piJ_M'; omega)))
  -- Step 1: Rewrite `Pi_j_rat` index set using `U = intRoot q.T q.j`.
  have hSetEq : (Finset.Icc 2 q.T).filter (fun n => n ^ q.j ≤ q.T ∧ n ^ q.j ≡ q.k [MOD q.N]) =
      (Finset.Icc 2 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]) := by
    have ⟨hpow_le, hpow_lt⟩ := intRoot_spec q.T q.j hj1
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, _⟩, hpow, hmod⟩
      refine ⟨⟨h2, ?_⟩, hmod⟩
      by_contra hgt; push Not at hgt
      have h1 : (U + 1) ^ q.j ≤ n ^ q.j := Nat.pow_le_pow_left hgt q.j
      have h2 : q.T < (U + 1) ^ q.j := hpow_lt
      omega
    · rintro ⟨⟨h2, hU⟩, hmod⟩
      have hpow : n ^ q.j ≤ q.T := le_trans (Nat.pow_le_pow_left hU q.j) hpow_le
      exact ⟨⟨h2, le_trans (Nat.le_self_pow (by omega) n) hpow⟩, hpow, hmod⟩
  -- Step 2: Split `Icc 2 U` into `{2, 3}` and `Icc 4 U`.
  have hSplit23 : (Finset.Icc 2 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]) =
      ((Finset.Icc 2 (min U 3)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N])) ∪
      ((Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N])) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    exact ⟨fun ⟨⟨h2, hU⟩, hm⟩ => if h3 : n ≤ 3 then Or.inl ⟨⟨h2, hU, h3⟩, hm⟩ else Or.inr ⟨⟨by omega, hU⟩, hm⟩,
      fun h => h.elim (fun ⟨⟨h2, hU, _⟩, hm⟩ => ⟨⟨h2, hU⟩, hm⟩) (fun ⟨⟨h4, hU⟩, hm⟩ => ⟨⟨by omega, hU⟩, hm⟩)⟩
  have hDisj23 : Disjoint
      ((Finset.Icc 2 (min U 3)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]))
      ((Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N])) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff] at h1 h2; omega
  have hSmallEq : (∑ n ∈ (Finset.Icc 2 (min U 3)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]),
      vonMangoldtDivLogRat n) = (small23Count q : ℚ) := by
    have hvm2 : vonMangoldtDivLogRat 2 = 1 := by
      simpa using vonMangoldtDivLogRat_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 1)
    have hvm3 : vonMangoldtDivLogRat 3 = 1 := by
      simpa using vonMangoldtDivLogRat_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 1)
    have h1 : (Finset.Icc 2 (min U 3)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]) =
        ({2, 3} : Finset ℕ).filter (fun n => n ≤ U ∧ n ^ q.j ≡ q.k [MOD q.N]) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, le_min_iff]
      exact ⟨fun ⟨⟨h2, hU, h3⟩, hm⟩ => ⟨by omega, hU, hm⟩, fun ⟨h23, hU, hm⟩ => ⟨⟨by omega, hU, by omega⟩, hm⟩⟩
    rw [h1, Finset.sum_filter, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hvm2, hvm3]
    unfold small23Count Nat.ModEq; push_cast
    by_cases h2 : 2 ≤ U ∧ 2 ^ q.j % q.N = q.k % q.N <;>
    by_cases h3 : 3 ≤ U ∧ 3 ^ q.j % q.N = q.k % q.N <;> simp [U, h2, h3]
  -- Step 3: Expand `Icc 4 U` via `vonMangoldtDivLogRat_eq_one_add_sum`.
  have hCastPi : (Pi_j_rat q.j q.T q.N q.k : ℂ) =
      ((small23Count q + s1ValOfPiJ q : ℕ) : ℂ) +
      ∑ n ∈ (Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]),
        ∑ p ∈ ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter (fun p => p.1 * p.2 = n),
          (ArithmeticFunction.moebius p.1 : ℂ) * (Complex.log (p.2 : ℂ) / Complex.log (n : ℂ)) := by
    have h1 : Pi_j_rat q.j q.T q.N q.k = (small23Count q : ℚ) +
        ∑ n ∈ (Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]), vonMangoldtDivLogRat n := by
      unfold Pi_j_rat; rw [hSetEq, hSplit23, Finset.sum_union hDisj23, hSmallEq]
    rw [h1, Rat.cast_add, Rat.cast_natCast, Rat.cast_sum]
    have hEach : ∀ n ∈ (Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]),
        (vonMangoldtDivLogRat n : ℂ) =
        1 + ∑ p ∈ ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter (fun p => p.1 * p.2 = n),
          (ArithmeticFunction.moebius p.1 : ℂ) * (Complex.log (p.2 : ℂ) / Complex.log (n : ℂ)) := by
      intro n hn
      have hn4 : 4 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hR := vonMangoldtDivLogRat_eq_one_add_sum (by omega : 2 ≤ n)
      have hC := congrArg (Complex.ofReal) hR
      simp only [Complex.ofReal_ratCast, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast] at hC
      rw [hC]; congr 1; refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      rw [Complex.ofReal_log hp2, Complex.ofReal_log hn0]; simp
    rw [Finset.sum_congr rfl hEach, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast [s1ValOfPiJ]; ring
  rw [hCastPi]; congr 1
  -- Step 4: Expand `μ(d)` via `moebius_eq_bezout_sum` and partition by dyadic box `(ℓ_d, ℓ_m, ℓ_n)`.
  rw [box_flat_sum_eq hM₀ q (fun a => ∑ t ∈ sigmaBoxWitnesses a, W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1)]
  have hBez : ∑ n ∈ (Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]),
      ∑ p ∈ ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter (fun p => p.1 * p.2 = n),
        (ArithmeticFunction.moebius p.1 : ℂ) * (Complex.log (p.2 : ℂ) / Complex.log (n : ℂ)) =
      ∑ n ∈ (Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N]),
        ∑ p ∈ ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter (fun p => p.1 * p.2 = n),
          ∑ w ∈ bezoutWitnesses p.1, W_exact p.1 w.1 p.2 n := by
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p hp => ?_
    have hd2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    rw [moebius_eq_bezout_sum hd2, Finset.sum_mul]
    rfl
  rw [hBez]
  -- Biject the nested sigma sum with the dyadic-box disjoint union of `sigmaBoxWitnesses`.
  set S_n := (Finset.Icc 4 U).filter (fun n => n ^ q.j ≡ q.k [MOD q.N])
  set S_box := (Finset.Ico 1 M' ×ˢ Finset.Ico 1 M' ×ˢ Finset.Ico 2 M').attach
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  -- Map `⟨⟨n, (d, m)⟩, (h, u, v)⟩ ↦ ⟨⟨(log₂ d, log₂ m, log₂ n), _⟩, (d, h, m, n, u, v)⟩`.
  refine Finset.sum_bij (fun y hy =>
    let n := y.1.1; let d := y.1.2.1; let m := y.1.2.2; let h := y.2.1; let u := y.2.2.1; let v := y.2.2.2
    ⟨⟨(Nat.log 2 d, Nat.log 2 m, Nat.log 2 n), by
      simp only [Finset.mem_sigma, S_n, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hy
      rcases hy with ⟨⟨⟨⟨hn4, hnU⟩, _⟩, ⟨⟨⟨hd2, hdn⟩, ⟨hm2, hmn⟩⟩, _⟩⟩, _⟩
      have hdlt : d < 2 ^ M' := lt_of_le_of_lt (le_trans hdn hnU) hU_lt
      have hmlt : m < 2 ^ M' := lt_of_le_of_lt (le_trans hmn hnU) hU_lt
      have hnlt : n < 2 ^ M' := lt_of_le_of_lt hnU hU_lt
      have hld1 : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) (by simpa using hd2)
      have hlm1 : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm2)
      have hln1 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn4)
      have hld2 : Nat.log 2 d < M' := Nat.log_lt_of_lt_pow (by omega) hdlt
      have hlm2 : Nat.log 2 m < M' := Nat.log_lt_of_lt_pow (by omega) hmlt
      have hln2 : Nat.log 2 n < M' := Nat.log_lt_of_lt_pow (by omega) hnlt
      simp only [Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨hld1, hld2⟩, ⟨hlm1, hlm2⟩, ⟨hln1, hln2⟩⟩⟩,
     (d, h, m, n, u, v)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨n, d, m⟩, ⟨h, u, v⟩⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hy1, hy2⟩
    simp only [Finset.mem_sigma, S_n, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hy1
    rcases hy1 with ⟨⟨⟨hn4, hnU⟩, hmod⟩, ⟨⟨⟨hd2, hdn⟩, ⟨hm2, hmn⟩⟩, hdm⟩⟩
    rcases mem_bezoutWitnesses.mp hy2 with ⟨hh1, hhd, hu1, hud, hvh, hbez⟩
    have hnlt : n < 2 ^ M' := lt_of_le_of_lt hnU hU_lt
    have hdlt : d < 2 ^ M' := lt_of_le_of_lt hdn hnlt
    have hmlt : m < 2 ^ M' := lt_of_le_of_lt hmn hnlt
    refine Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hdlt, lt_trans hhd hdlt, hmlt, hnlt, lt_trans hud hdlt, lt_trans hvh (lt_trans hhd hdlt)⟩
    · simp only [mkSigmaBoxInst, IsSigmaBoxWitness]
      exact ⟨hn4, hnU, hmod, hdm, hd2, hm2, hh1, hhd, hu1, hud, hvh, hbez,
        Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _,
        Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _,
        Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
  · intro y₁ _ y₂ _ heq
    have hsnd : (y₁.1.2.1, y₁.2.1, y₁.1.2.2, y₁.1.1, y₁.2.2.1, y₁.2.2.2) =
        (y₂.1.2.1, y₂.2.1, y₂.1.2.2, y₂.1.1, y₂.2.2.1, y₂.2.2.2) := by
      have h1 := congrArg Sigma.fst heq
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      exact h2
    rcases y₁ with ⟨⟨n₁, d₁, m₁⟩, ⟨h₁, u₁, v₁⟩⟩
    rcases y₂ with ⟨⟨n₂, d₂, m₂⟩, ⟨h₂, u₂, v₂⟩⟩
    simp only [Prod.mk.injEq] at hsnd
    rcases hsnd with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · rintro ⟨⟨⟨ℓ_d, ℓ_m, ℓ_n⟩, hp⟩, ⟨d, h, m, n, u, v⟩⟩ hz
    have hmem := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2
    simp only [mkSigmaBoxInst, IsSigmaBoxWitness] at hmem
    rcases hmem with ⟨hn4, hnU, hmod, hdm, hd2, hm2, hh1, hhd, hu1, hud, hvh, hbez,
      hld1, hld2, hlm1, hlm2, hln1, hln2⟩
    have hlogEq : ∀ x ℓ, 2 ^ ℓ ≤ x → x < 2 ^ (ℓ + 1) → Nat.log 2 x = ℓ := fun x ℓ h1 h2 => by
      have ha : ℓ ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) h1
      have hb : Nat.log 2 x < ℓ + 1 := Nat.log_lt_of_lt_pow (by have := Nat.one_le_pow ℓ 2 (by decide); omega) h2
      omega
    have hdn : d ≤ n := by nlinarith
    have hmn : m ≤ n := by nlinarith
    refine ⟨⟨⟨n, (d, m)⟩, (h, u, v)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, S_n, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product, mem_bezoutWitnesses]
      exact ⟨⟨⟨⟨hn4, hnU⟩, hmod⟩, ⟨⟨⟨hd2, hdn⟩, ⟨hm2, hmn⟩⟩, hdm⟩⟩, ⟨hh1, hhd, hu1, hud, hvh, hbez⟩⟩
    · refine Sigma.ext (Subtype.ext ?_) (heq_of_eq rfl)
      exact Prod.ext (hlogEq d ℓ_d hld1 hld2) (Prod.ext (hlogEq m ℓ_m hlm1 hlm2) (hlogEq n ℓ_n hln1 hln2))

/-! ## Section 4: Exact Integer Accumulator & Certified Rounding (`piJ_round_eq_exact`) -/

/-- Matrix-chain rounding precision `P₀` for bit-width `M'` (`r = 1, C₁ = 3, C₂ = 840, K = 4*M', P₁ = 20*M'`). -/
def piJ_P0 (M' : ℕ) : ℕ := mcP0 1 3 840 M' (4 * M') (20 * M')

/-- Combined binary shift `E = 4 * M' * P₀ + 865 * M'` of the integer real-part accumulator. -/
def piJ_shiftE (M' : ℕ) : ℕ := 4 * M' * piJ_P0 M' + 865 * M'

/-- Exact signed integer real-part contribution for a single `(box, idx)` pair. -/
noncomputable def sigmaTermInt {M₀ : ℕ} (a : SigmaBoxInstance M₀) (idx : ℕ) : ℤ :=
  let P_quad := 10 * a.M'
  let P₀ := piJ_P0 a.M'
  let σRaw := quadTupleRawOfIdx a.ℓ_d P_quad idx
  let uvs := quadWeightsApprox a.ℓ_d a.ℓ_m a.ℓ_n a.M' P_quad σRaw P₀
  let Z₀ := matrixChainZ0 (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs
  let Z₁ := matrixChainZ1 (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs
  let sc := quadScalarApprox a.ℓ_d a.ℓ_m a.ℓ_n P_quad σRaw (865 * a.M')
  sc.1 * Z₀ - sc.2 * Z₁

/-- Exact integer accumulator over all quadrature indices for one dyadic box `a`. -/
noncomputable def sigmaBoxAccInt {M₀ : ℕ} (a : SigmaBoxInstance M₀) : ℤ :=
  ∑ idx : Fin (quadTupleCard a.ℓ_d (10 * a.M')), sigmaTermInt a idx.val

/-- Exact integer accumulator over all dyadic boxes and all quadrature indices for `q : PiJInput`. -/
noncomputable def sigmaTotalAccInt (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (q : PiJInput) : ℤ :=
  ∑ bIdx : Fin (boxTotalCount (piJ_M' M₀ q)), sigmaBoxAccInt (boxOfFlatIdx M₀ hM₀ q bIdx)

private lemma box_error_bound (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (a : SigmaBoxInstance M₀) :
    let M' := a.M'
    let E := piJ_shiftE M'
    |(sigmaBoxAccInt a : ℝ) / (2 : ℝ) ^ E -
      (∑ t ∈ sigmaBoxWitnesses a, W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1).re| ≤
        (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) := by
  intro M' E
  have hM16 : 16 ≤ M₀ := by omega
  have hM'1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
  set P_quad := 10 * M'
  set P₀ := piJ_P0 M'
  set P_scal := 865 * M'
  have hPq16 : 16 ≤ P_quad := by omega
  have h2Epos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  -- Identify `(sigmaBoxAccInt a : ℝ) / 2^E` as the real part of the complex sum `∑ σ, λ̂_σ * T̂_σ`.
  let T_hat : QuadTuple a.ℓ_d P_quad → ℂ := fun σ =>
    let uvs := quadWeightsApprox a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad (quadTupleToRaw σ) P₀
    ((matrixChainZ0 (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs : ℂ) +
      Complex.I * (matrixChainZ1 (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs : ℂ)) *
      (2 : ℂ) ^ (-(4 * M' * P₀ : ℤ))
  let L_hat : QuadTuple a.ℓ_d P_quad → ℂ := fun σ =>
    roundedWeightOfPair P_scal (quadScalarApprox a.ℓ_d a.ℓ_m a.ℓ_n P_quad (quadTupleToRaw σ) P_scal)
  let T_ex : QuadTuple a.ℓ_d P_quad → ℂ := fun σ =>
    ∑ t ∈ sigmaBoxWitnesses a,
      ∏ j ∈ Finset.range M',
        (if t.1.testBit j then quadFactorD a.ℓ_d P_quad σ j else 1) *
        (if t.2.1.testBit j then quadFactorH a.ℓ_d P_quad σ j else 1) *
        (if t.2.2.1.testBit j then quadFactorM a.ℓ_d a.ℓ_m P_quad σ j else 1) *
        (if t.2.2.2.1.testBit j then quadFactorY a.ℓ_d a.ℓ_n P_quad σ j else 1)
  have hReEq : (sigmaBoxAccInt a : ℝ) / (2 : ℝ) ^ E = (∑ σ : QuadTuple a.ℓ_d P_quad, L_hat σ * T_hat σ).re := by
    unfold sigmaBoxAccInt
    rw [Int.cast_sum, Finset.sum_div, Complex.re_sum]
    refine Fintype.sum_equiv (quadTupleEquivIdx a.ℓ_d P_quad) _ _ (fun idx => ?_)
    set σ := quadTupleEquivIdx a.ℓ_d P_quad idx
    have hraw : quadTupleToRaw σ = quadTupleRawOfIdx a.ℓ_d P_quad idx.val := quadTupleToRaw_ofIdx a.ℓ_d P_quad idx
    dsimp only [sigmaTermInt, L_hat, T_hat]
    rw [← hraw]
    set uvs := quadWeightsApprox a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad (quadTupleToRaw σ) P₀
    set Z₀ := matrixChainZ0 (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs
    set Z₁ := matrixChainZ1 (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs
    set sc := quadScalarApprox a.ℓ_d a.ℓ_m a.ℓ_n P_quad (quadTupleToRaw σ) P_scal
    have h2z : (2 : ℂ) ^ (-(4 * M' * P₀ : ℤ)) = Complex.ofReal (((2 : ℝ) ^ (4 * M' * P₀))⁻¹) := by
      have hexp : -(4 * (M' : ℤ) * (P₀ : ℤ)) = -((4 * M' * P₀ : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
      push_cast; rfl
    rw [h2z]
    have hmul_re : (roundedWeightOfPair P_scal sc *
        (((Z₀ : ℂ) + Complex.I * (Z₁ : ℂ)) * Complex.ofReal (((2 : ℝ) ^ (4 * M' * P₀))⁻¹))).re =
        ((sc.1 * Z₀ - sc.2 * Z₁ : ℤ) : ℝ) / (2 : ℝ) ^ E := by
      rw [Complex.mul_re, roundedWeightOfPair_re, roundedWeightOfPair_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      have hEpow : (2 : ℝ) ^ E = (2 : ℝ) ^ P_scal * (2 : ℝ) ^ (4 * M' * P₀) := by
        dsimp only [E, piJ_shiftE, P_scal, P₀]; rw [← pow_add]; congr 1; omega
      rw [hEpow]; push_cast
      have h1 : (2 : ℝ) ^ P_scal ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ (4 * M' * P₀) ≠ 0 := by positivity
      field_simp [h1, h2]
    exact hmul_re.symm
  -- Step 1: Bound `‖∑ σ, L_hat σ * T_hat σ - ∑ σ, quadScalar σ * T_ex σ‖`.
  have hSwap : ∑ σ : QuadTuple a.ℓ_d P_quad, quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ * T_ex σ =
      ∑ t ∈ sigmaBoxWitnesses a, W_quad a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
    simp only [T_ex, Finset.mul_sum, W_quad]
    exact Finset.sum_comm
  have hTermErr : ∀ σ : QuadTuple a.ℓ_d P_quad,
      ‖L_hat σ * T_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ * T_ex σ‖ ≤
        (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 2) := by
    intro σ
    set uvs := quadWeightsApprox a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad (quadTupleToRaw σ) P₀
    have hWLen : (sigmaBoxDesignatedWires a).length = uvs.length := by
      simp [sigmaBoxDesignatedWires, uvs, quadWeightsApprox_length]; rfl
    have hKpos : 1 ≤ (sigmaBoxDesignatedWires a).length := by simp [sigmaBoxDesignatedWires]; omega
    let wTrue : Fin (sigmaBoxDesignatedWires a).length → ℂ := fun t =>
      quadTrueWeight a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad σ ⟨t.val, by simpa [sigmaBoxDesignatedWires] using t.isLt⟩
    let wHat : Fin (sigmaBoxDesignatedWires a).length → ℂ := fun t =>
      roundedWeightOfPair P₀ (uvs[t.val]'(by omega))
    have hMC_err : ‖T_hat σ - T_ex σ‖ ≤ (2 : ℝ) ^ (-(20 * (M' : ℤ))) := by
      have hcx := matrixChainZ_complex_eq (sigmaBoxCircuitDesc a) P₀ (sigmaBoxDesignatedWires a) uvs hWLen
      have hlen4 : (sigmaBoxDesignatedWires a).length = 4 * M' := by
        dsimp only [M']; exact List.length_range
      have hThat_eq : T_hat σ = ∑ w ∈ baseSupport (sigmaBoxCircuitDesc a),
          ∏ t : Fin (sigmaBoxDesignatedWires a).length,
            if extendWire (sigmaBoxCircuitDesc a) w ((sigmaBoxDesignatedWires a)[t.val]'t.isLt) then wHat t else 1 := by
        dsimp only [T_hat]
        simpa only [hlen4, Nat.cast_mul, Nat.cast_ofNat] using hcx
      have hTex_eq : T_ex σ = ∑ w ∈ baseSupport (sigmaBoxCircuitDesc a),
          ∏ t : Fin (sigmaBoxDesignatedWires a).length,
            if extendWire (sigmaBoxCircuitDesc a) w ((sigmaBoxDesignatedWires a)[t.val]'t.isLt) then wTrue t else 1 := by
        symm
        have h1 := sigmaBox_baseSupport_sum_eq hL hM16 a (fun d h m n =>
          ∏ j ∈ Finset.range M',
            (if d.testBit j then quadFactorD a.ℓ_d P_quad σ j else 1) *
            (if h.testBit j then quadFactorH a.ℓ_d P_quad σ j else 1) *
            (if m.testBit j then quadFactorM a.ℓ_d a.ℓ_m P_quad σ j else 1) *
            (if n.testBit j then quadFactorY a.ℓ_d a.ℓ_n P_quad σ j else 1))
        dsimp only [T_ex]
        rw [← h1]
        refine Finset.sum_congr rfl fun w _ => sigmaBox_prod_eq_quad a P_quad σ w
      have hprod_le : ∏ t : Fin (sigmaBoxDesignatedWires a).length, max 1 ‖wTrue t‖ ≤
          (2 : ℝ) ^ (840 * 1 ^ 2 * M') := by
        refine le_trans (le_of_eq ?_) (sigmaBox_quadTrueWeight_prod_norm_le hM16 a σ)
        refine Finset.prod_bij (fun (t : Fin (sigmaBoxDesignatedWires a).length) _ =>
            (⟨t.val, hlen4 ▸ t.isLt⟩ : Fin (4 * M')))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun t _ => ⟨⟨t.val, hlen4.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      have herr_w : ∀ t : Fin (sigmaBoxDesignatedWires a).length, ‖wHat t - wTrue t‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by
        intro t
        have hr := quadWeightsApprox_hRound (ℓ_d := a.ℓ_d) (ℓ_m := a.ℓ_m) (ℓ_y := a.ℓ_n)
          (M := M') hPq16 σ P₀ ⟨t.val, hlen4 ▸ t.isLt⟩
        exact norm_roundedWeightOfPair_sub_le P₀ _ _ hr.1 hr.2
      have htot := matrix_chain_total_error (baseSupport (sigmaBoxCircuitDesc a))
        (r := 1) (M := M') (C₁ := 3) (C₂ := 840) (P₁ := 20 * M')
        le_rfl (by omega) (by decide) (by decide) hKpos
        (by simpa using sigmaBox_baseSupport_card_le hL hM16 a)
        wTrue wHat (fun w t => extendWire (sigmaBoxCircuitDesc a) w ((sigmaBoxDesignatedWires a)[t.val]'t.isLt))
        hprod_le (by intro t; simpa only [hlen4, P₀, piJ_P0, mcP0] using herr_w t)
      rw [hThat_eq, hTex_eq]
      exact_mod_cast htot.1
    have hL_err : ‖L_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ‖ ≤ (2 : ℝ) ^ (-(865 * (M' : ℤ))) := by
      simpa only [L_hat, P_scal, Nat.cast_mul, Nat.cast_ofNat] using
        quadScalarApprox_err (ℓ_d := a.ℓ_d) (ℓ_m := a.ℓ_m) (ℓ_y := a.ℓ_n) hPq16 a.hℓn_lo σ P_scal
    have hL_bd : ‖quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ‖ ≤ (2 : ℝ) ^ (2 * M') := by
      have h1 := rotatedQuadrature_scalar_le (M := M') hPq16 a.hℓm_hi a.hℓn_lo σ
      have h2 : Real.exp (2 * Real.pi) ≤ 4096 := le_of_lt (by simpa [show (2 : ℝ) ^ 12 = 4096 by norm_num] using exp_two_pi_lt)
      have h3 : (M' : ℝ) + 6 ≤ 2 * (M' : ℝ) := by
        have : (6 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (show 6 ≤ M' by omega)
        linarith
      have h4 : (M' : ℝ) ≤ (2 : ℝ) ^ M' := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M'))
      have h5 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ M' := pow_le_pow_right₀ (by norm_num) (by omega)
      have h24 : (756 : ℝ) * 4096 * 2 ≤ (2 : ℝ) ^ 24 := by norm_num
      calc ‖quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ‖
          ≤ 756 * Real.exp (2 * Real.pi) * ((M' : ℝ) + 6) := h1
        _ ≤ 756 * 4096 * (2 * (M' : ℝ)) := by nlinarith [h2, h3, show (0 : ℝ) ≤ (M' : ℝ) + 6 by positivity]
        _ = (756 * 4096 * 2) * (M' : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ 24 * (2 : ℝ) ^ M' := mul_le_mul h24 h4 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ M' * (2 : ℝ) ^ M' := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = (2 : ℝ) ^ (2 * M') := by rw [← pow_add, two_mul]
    have hLhat_bd : ‖L_hat σ‖ ≤ (2 : ℝ) ^ (2 * M' + 1) := by
      have htri := norm_sub_norm_le (L_hat σ) (quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ)
      have h1le : (2 : ℝ) ^ (-(865 * (M' : ℤ))) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * M') := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    have hTex_bd : ‖T_ex σ‖ ≤ (2 : ℝ) ^ (843 * M') := by
      have hcard : ((sigmaBoxWitnesses a).card : ℝ) ≤ (2 : ℝ) ^ (3 * M') := by
        have hbij := sigmaBox_bijection_and_support_card hL hM16 a
        rw [← hbij.2.1]; exact_mod_cast hbij.2.2.1
      have hterm : ∀ t ∈ sigmaBoxWitnesses a,
          ‖∏ j ∈ Finset.range M',
            (if t.1.testBit j then quadFactorD a.ℓ_d P_quad σ j else 1) *
            (if t.2.1.testBit j then quadFactorH a.ℓ_d P_quad σ j else 1) *
            (if t.2.2.1.testBit j then quadFactorM a.ℓ_d a.ℓ_m P_quad σ j else 1) *
            (if t.2.2.2.1.testBit j then quadFactorY a.ℓ_d a.ℓ_n P_quad σ j else 1)‖ ≤
          (2 : ℝ) ^ (840 * M') := by
        intro t _
        rw [norm_prod]
        have hfac : ∀ j ∈ Finset.range M',
            ‖(if t.1.testBit j then quadFactorD a.ℓ_d P_quad σ j else 1) *
             (if t.2.1.testBit j then quadFactorH a.ℓ_d P_quad σ j else 1) *
             (if t.2.2.1.testBit j then quadFactorM a.ℓ_d a.ℓ_m P_quad σ j else 1) *
             (if t.2.2.2.1.testBit j then quadFactorY a.ℓ_d a.ℓ_n P_quad σ j else 1)‖ ≤
            max 1 ‖quadFactorD a.ℓ_d P_quad σ j‖ *
            max 1 ‖quadFactorH a.ℓ_d P_quad σ j‖ *
            max 1 ‖quadFactorM a.ℓ_d a.ℓ_m P_quad σ j‖ *
            max 1 ‖quadFactorY a.ℓ_d a.ℓ_n P_quad σ j‖ := by
          intro j _
          rw [norm_mul, norm_mul, norm_mul]
          have hite : ∀ (b : Bool) (z : ℂ), ‖if b then z else 1‖ ≤ max 1 ‖z‖ := fun b z => by
            cases b <;> simp
          exact mul_le_mul (mul_le_mul (mul_le_mul (hite _ _) (hite _ _) (norm_nonneg _) (by positivity))
            (hite _ _) (norm_nonneg _) (by positivity)) (hite _ _) (norm_nonneg _) (by positivity)
        have hprod_aux : ∀ (k : ℕ) (f g : ℕ → ℝ), (∀ j < k, 0 ≤ f j ∧ f j ≤ g j) →
            ∏ j ∈ Finset.range k, f j ≤ ∏ j ∈ Finset.range k, g j := by
          intro k f g hfg
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have h1 := ih (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
            have h2 := hfg k (Nat.lt_succ_self k)
            exact mul_le_mul h1 h2.2 h2.1 (Finset.prod_nonneg fun j hj => le_trans (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1 (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).2)
        have hprod_fac : ∏ j ∈ Finset.range M',
            ‖(if t.1.testBit j then quadFactorD a.ℓ_d P_quad σ j else 1) *
             (if t.2.1.testBit j then quadFactorH a.ℓ_d P_quad σ j else 1) *
             (if t.2.2.1.testBit j then quadFactorM a.ℓ_d a.ℓ_m P_quad σ j else 1) *
             (if t.2.2.2.1.testBit j then quadFactorY a.ℓ_d a.ℓ_n P_quad σ j else 1)‖ ≤
            ∏ j ∈ Finset.range M',
              (max 1 ‖quadFactorD a.ℓ_d P_quad σ j‖ *
               max 1 ‖quadFactorH a.ℓ_d P_quad σ j‖ *
               max 1 ‖quadFactorM a.ℓ_d a.ℓ_m P_quad σ j‖ *
               max 1 ‖quadFactorY a.ℓ_d a.ℓ_n P_quad σ j‖) :=
          hprod_aux M' _ _ (fun j hj => ⟨norm_nonneg _, hfac j (Finset.mem_range.mpr hj)⟩)
        refine le_trans hprod_fac ?_
        have h2 := rotatedQuadrature_partial_prod_le (ℓ_d := a.ℓ_d) (ℓ_m := a.ℓ_m) (ℓ_y := a.ℓ_n) (M := M') hPq16 σ
        have hexp_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        refine le_trans h2 ?_
        calc Real.exp (42 * (P_quad : ℝ)) = (Real.exp 1) ^ (420 * M') := by
              rw [← Real.exp_nat_mul]; congr 1; dsimp only [P_quad]; push_cast; ring
          _ ≤ (4 : ℝ) ^ (420 * M') := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp_le _
          _ = (2 : ℝ) ^ (840 * M') := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      calc ‖T_ex σ‖ ≤ ∑ t ∈ sigmaBoxWitnesses a, _ := norm_sum_le _ _
        _ ≤ ∑ _t ∈ sigmaBoxWitnesses a, (2 : ℝ) ^ (840 * M') := Finset.sum_le_sum hterm
        _ = ((sigmaBoxWitnesses a).card : ℝ) * (2 : ℝ) ^ (840 * M') := by simp
        _ ≤ (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (840 * M') := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 : ℝ) ^ (843 * M') := by rw [← pow_add]; congr 1; omega
    have hsplit : L_hat σ * T_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ * T_ex σ =
        L_hat σ * (T_hat σ - T_ex σ) + (L_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ) * T_ex σ := by ring
    rw [hsplit]
    have hA : ‖L_hat σ * (T_hat σ - T_ex σ)‖ ≤ (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) := by
      rw [norm_mul]
      calc ‖L_hat σ‖ * ‖T_hat σ - T_ex σ‖
          ≤ (2 : ℝ) ^ (2 * M' + 1) * (2 : ℝ) ^ (-(20 * (M' : ℤ))) := mul_le_mul hLhat_bd hMC_err (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) := by
            rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
    have hB : ‖(L_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ) * T_ex σ‖ ≤ (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) := by
      rw [norm_mul]
      calc ‖L_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ‖ * ‖T_ex σ‖
          ≤ (2 : ℝ) ^ (-(865 * (M' : ℤ))) * (2 : ℝ) ^ (843 * M') := mul_le_mul hL_err hTex_bd (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-(22 * (M' : ℤ))) := by
            rw [← zpow_natCast (2 : ℝ) (843 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2pow : (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) + (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) =
        (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 2) := by
      calc (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) + (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1)
          = (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 1) * 2 := by ring
        _ = (2 : ℝ) ^ ((-(18 * (M' : ℤ)) + 1) + 1) := (zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) _).symm
        _ = (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 2) := by congr 1; omega
    linarith [norm_add_le (L_hat σ * (T_hat σ - T_ex σ)) ((L_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ) * T_ex σ)]
  -- Step 2: Sum over `QuadTuple` (cardinality `≤ 2^(11 * M')`) and add quadrature truncation error `≤ 2^(-7 * M')`.
  have hCardQ : (Fintype.card (QuadTuple a.ℓ_d P_quad) : ℝ) ≤ (2 : ℝ) ^ (11 * M') := by
    have h1 := rotatedQuadrature_card_le (M := M') a.hℓd_hi (by omega) (P₁ := P_quad)
    have hMlt : M' < 2 ^ M' := Nat.lt_two_pow_self
    have hnat : Fintype.card (QuadTuple a.ℓ_d P_quad) ≤ 2 ^ (11 * M') := by
      calc Fintype.card (QuadTuple a.ℓ_d P_quad)
          ≤ 1769472 * M' * (10 * M') ^ 9 := h1
        _ ≤ 2 ^ 21 * 2 ^ M' * (16 * 2 ^ M') ^ 9 := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (by decide) (le_of_lt hMlt))
              (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) (le_of_lt hMlt)) 9)
        _ = 2 ^ (21 + 36) * 2 ^ (10 * M') := by
            rw [Nat.mul_pow, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]
            ring_nf
        _ ≤ 2 ^ M' * 2 ^ (10 * M') := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (11 * M') := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hnat
  have hPart1 : ‖∑ σ : QuadTuple a.ℓ_d P_quad, L_hat σ * T_hat σ -
      ∑ t ∈ sigmaBoxWitnesses a, W_quad a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad t.1 t.2.1 t.2.2.1 t.2.2.2.1‖ ≤
      (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) := by
    rw [← hSwap, ← Finset.sum_sub_distrib]
    calc ‖∑ σ : QuadTuple a.ℓ_d P_quad, (L_hat σ * T_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ * T_ex σ)‖
        ≤ ∑ σ : QuadTuple a.ℓ_d P_quad, ‖L_hat σ * T_hat σ - quadScalar a.ℓ_d a.ℓ_m a.ℓ_n P_quad σ * T_ex σ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : QuadTuple a.ℓ_d P_quad, (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 2) :=
          Finset.sum_le_sum fun σ _ => hTermErr σ
      _ = (Fintype.card (QuadTuple a.ℓ_d P_quad) : ℝ) * (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 2) := by simp
      _ ≤ (2 : ℝ) ^ (11 * M') * (2 : ℝ) ^ (-(18 * (M' : ℤ)) + 2) :=
          mul_le_mul_of_nonneg_right hCardQ (by positivity)
      _ = (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) := by
          rw [← zpow_natCast (2 : ℝ) (11 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
  have hPart2 : ‖∑ t ∈ sigmaBoxWitnesses a, W_quad a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad t.1 t.2.1 t.2.2.1 t.2.2.2.1 -
      ∑ t ∈ sigmaBoxWitnesses a, W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1‖ ≤ (2 : ℝ) ^ (-(7 * (M' : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    have hcard : ((sigmaBoxWitnesses a).card : ℝ) ≤ (2 : ℝ) ^ (3 * M') := by
      have hbij := sigmaBox_bijection_and_support_card hL hM16 a
      rw [← hbij.2.1]; exact_mod_cast hbij.2.2.1
    calc ‖∑ t ∈ sigmaBoxWitnesses a, _‖ ≤ ∑ t ∈ sigmaBoxWitnesses a,
          ‖W_quad a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad t.1 t.2.1 t.2.2.1 t.2.2.2.1 - W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t ∈ sigmaBoxWitnesses a, (2 : ℝ) ^ (-(P_quad : ℤ)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hmem : IsSigmaBoxWitness a t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 :=
            (Finset.mem_filter.mp ht).2
          rcases hmem with ⟨_, _, _, _, _, _, hh1, hhd, _, _, _, _, hld1, hld2, hlm1, hlm2, hln1, hln2⟩
          exact rotatedQuadrature_error hTW hPq16 a.hℓd_hi a.hℓm_hi (by have := a.hℓm_hi; omega)
            a.hℓn_lo a.hℓn_hi ⟨hld1, hld2, hh1, hhd, hlm1, hlm2, hln1, hln2⟩
      _ = ((sigmaBoxWitnesses a).card : ℝ) * (2 : ℝ) ^ (-(P_quad : ℤ)) := by simp
      _ ≤ (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(10 * (M' : ℤ))) := by
          simpa only [P_quad, Nat.cast_mul, Nat.cast_ofNat] using mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 : ℝ) ^ (-(7 * (M' : ℤ))) := by
          rw [← zpow_natCast (2 : ℝ) (3 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
  have hCplx : ‖∑ σ : QuadTuple a.ℓ_d P_quad, L_hat σ * T_hat σ -
      ∑ t ∈ sigmaBoxWitnesses a, W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1‖ ≤
      (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∑ σ : QuadTuple a.ℓ_d P_quad, L_hat σ * T_hat σ)
      (∑ t ∈ sigmaBoxWitnesses a, W_quad a.ℓ_d a.ℓ_m a.ℓ_n M' P_quad t.1 t.2.1 t.2.2.1 t.2.2.2.1)
      (∑ t ∈ sigmaBoxWitnesses a, W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1)
    have hle : (2 : ℝ) ^ (-(7 * (M' : ℤ))) ≤ (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2pow : (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) + (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) =
        (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) := by
      calc (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) + (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2)
          = (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 2) * 2 := by ring
        _ = (2 : ℝ) ^ ((-(7 * (M' : ℤ)) + 2) + 1) := (zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) _).symm
        _ = (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) := by congr 1; omega
    linarith
  rw [hReEq, ← Complex.sub_re]
  exact le_trans (Complex.abs_re_le_norm _) hCplx

/-- **Master Paper Lemma 9 Rounding Certificate**: for `M₀ ≥ 1024`, rounding
`sigmaTotalAccInt M₀ hM₀ q * L_{M'}` by `piJ_shiftE M'` and adding `L_{M'} * (small23 + S_1)`
recovers `L_{M'} * Π_j(T; N, k)` **exactly** as an integer. -/
theorem piJ_round_eq_exact (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (q : PiJInput) :
    let M' := piJ_M' M₀ q
    let L := L_M M'
    let zTot : ℤ := roundHalfUp (sigmaTotalAccInt M₀ (by omega) q * (L : ℤ)) (piJ_shiftE M') +
      (L : ℤ) * ((small23Count q + s1ValOfPiJ q : ℕ) : ℤ)
    (zTot : ℚ) / (L : ℚ) = Pi_j_rat q.j q.T q.N q.k := by
  intro M' L zTot
  have hM16 : 16 ≤ M₀ := by omega
  have hM'1024 : 1024 ≤ M' := by unfold M' piJ_M'; omega
  have hj1 : 1 ≤ q.j := Nat.pos_of_dvd_of_pos q.hj (by decide)
  have hT_lt : q.T < 2 ^ M' := lt_of_lt_of_le (lt_two_pow_natEnc_length q.T)
    (Nat.pow_le_pow_right (by decide) (by unfold M' piJ_M'; omega))
  obtain ⟨zEx, hzEx⟩ := L_M_mul_Pi_j_rat_isInt (N := q.N) (k := q.k) hj1 hT_lt
  set zSig : ℤ := zEx - (L : ℤ) * ((small23Count q + s1ValOfPiJ q : ℕ) : ℤ)
  have hLpos : 0 < L := L_M_pos M'
  have hLne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (2 * M') := by exact_mod_cast L_M_le_two_pow_two_mul M'
  -- Step 1: Total error on `sigmaTotalAccInt / 2^E` vs `Re(Σ_exact)` is `≤ 2^(-(2 * M' + 3))`.
  set E := piJ_shiftE M'
  have h2Epos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  set S_ex : ℂ := ∑ bIdx : Fin (boxTotalCount M'),
    ∑ t ∈ sigmaBoxWitnesses (boxOfFlatIdx M₀ hM16 q bIdx), W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1
  have hTotErr : |(sigmaTotalAccInt M₀ hM16 q : ℝ) / (2 : ℝ) ^ E - S_ex.re| ≤
      (2 : ℝ) ^ (-((2 * M' + 3 : ℕ) : ℤ)) := by
    have hsplit : (sigmaTotalAccInt M₀ hM16 q : ℝ) / (2 : ℝ) ^ E - S_ex.re =
        ∑ bIdx : Fin (boxTotalCount M'),
          ((sigmaBoxAccInt (boxOfFlatIdx M₀ hM16 q bIdx) : ℝ) / (2 : ℝ) ^ E -
            (∑ t ∈ sigmaBoxWitnesses (boxOfFlatIdx M₀ hM16 q bIdx), W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1).re) := by
      unfold sigmaTotalAccInt S_ex
      rw [Int.cast_sum, Finset.sum_div, Complex.re_sum, ← Finset.sum_sub_distrib]
    rw [hsplit]
    have hBoxCard : (boxTotalCount M' : ℝ) ≤ (2 : ℝ) ^ (3 * M') := by
      have hMlt : M' < 2 ^ M' := Nat.lt_two_pow_self
      have hnat : boxTotalCount M' ≤ 2 ^ (3 * M') := by
        unfold boxTotalCount
        calc (M' - 1) * ((M' - 1) * (M' - 2)) ≤ M' * (M' * M') :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
          _ ≤ 2 ^ M' * (2 ^ M' * 2 ^ M') :=
              Nat.mul_le_mul (le_of_lt hMlt) (Nat.mul_le_mul (le_of_lt hMlt) (le_of_lt hMlt))
          _ = 2 ^ (3 * M') := by rw [← pow_add, ← pow_add]; congr 1; omega
      exact_mod_cast hnat
    calc |∑ bIdx : Fin (boxTotalCount M'), _|
        ≤ ∑ bIdx : Fin (boxTotalCount M'),
            |(sigmaBoxAccInt (boxOfFlatIdx M₀ hM16 q bIdx) : ℝ) / (2 : ℝ) ^ E -
              (∑ t ∈ sigmaBoxWitnesses (boxOfFlatIdx M₀ hM16 q bIdx), W_exact t.1 t.2.1 t.2.2.1 t.2.2.2.1).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _bIdx : Fin (boxTotalCount M'), (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) :=
          Finset.sum_le_sum fun bIdx _ => by
            simpa [E, boxOfFlatIdx, mkSigmaBoxInst] using box_error_bound hL hTW hM₀ (boxOfFlatIdx M₀ hM16 q bIdx)
      _ = (boxTotalCount M' : ℝ) * (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) := by simp
      _ ≤ (2 : ℝ) ^ (3 * M') * (2 : ℝ) ^ (-(7 * (M' : ℤ)) + 3) :=
          mul_le_mul_of_nonneg_right hBoxCard (by positivity)
      _ = (2 : ℝ) ^ (-(4 * (M' : ℤ)) + 3) := by
          rw [← zpow_natCast (2 : ℝ) (3 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-((2 * M' + 3 : ℕ) : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  -- Step 2: `L * Re(S_ex) = zSig`.
  have hSigRe : (L : ℝ) * S_ex.re = (zSig : ℝ) := by
    have hDec : (Pi_j_rat q.j q.T q.N q.k : ℝ) = ((small23Count q + s1ValOfPiJ q : ℕ) : ℝ) + S_ex.re := by
      have h0 := congrArg Complex.re (piJ_complex_eq_small_add_s1_add_boxes hM16 q)
      simpa only [Complex.ratCast_re, Complex.add_re, Complex.natCast_re] using h0
    have hzR : (L : ℝ) * (Pi_j_rat q.j q.T q.N q.k : ℝ) = (zEx : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) hzEx
      simpa [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using this
    rw [hDec] at hzR
    dsimp only [zSig]; push_cast at hzR ⊢; linarith
  -- Step 3: `roundHalfUp (sigmaTotalAccInt * L) E = zSig`.
  have hScaledErr : |((sigmaTotalAccInt M₀ hM16 q * (L : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ E - (zSig : ℝ)| ≤ 1 / 8 := by
    rw [← hSigRe, Int.cast_mul, Int.cast_natCast, mul_div_right_comm, mul_comm _ (L : ℝ), ← mul_sub,
      abs_mul, abs_of_pos (by exact_mod_cast hLpos : (0 : ℝ) < (L : ℝ))]
    calc (L : ℝ) * |(sigmaTotalAccInt M₀ hM16 q : ℝ) / (2 : ℝ) ^ E - S_ex.re|
        ≤ (2 : ℝ) ^ (2 * M') * (2 : ℝ) ^ (-((2 * M' + 3 : ℕ) : ℤ)) :=
          mul_le_mul hL_le hTotErr (abs_nonneg _) (by positivity)
      _ = 1 / 8 := by
          rw [← zpow_natCast (2 : ℝ) (2 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : ((2 * M' : ℕ) : ℤ) + -((2 * M' + 3 : ℕ) : ℤ) = (-3 : ℤ) := by push_cast; ring
          rw [this]; norm_num
  have hRoundEq : roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E = zSig := by
    have hrh := roundHalfUp_abs_sub_le (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E
    have hlt1 : |(roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E : ℝ) - (zSig : ℝ)| < 1 := by
      have htri := abs_sub_le (roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E : ℝ)
        (((sigmaTotalAccInt M₀ hM16 q * (L : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ E) (zSig : ℝ)
      linarith
    have hcast : ((roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E - zSig : ℤ) : ℝ) =
        (roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E : ℝ) - (zSig : ℝ) := by push_cast; rfl
    rw [← hcast, ← Int.cast_abs] at hlt1
    have habs0 : |roundHalfUp (sigmaTotalAccInt M₀ hM16 q * (L : ℤ)) E - zSig| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at habs0
    omega
  have hzTot_eq : zTot = zEx := by
    dsimp only [zTot]; rw [hRoundEq]; dsimp only [zSig]; ring
  rw [hzTot_eq, ← hzEx, mul_div_cancel_left₀ _ hLne]

end PrimeDirichletTM2.TM2.SubexpLeastPrime
