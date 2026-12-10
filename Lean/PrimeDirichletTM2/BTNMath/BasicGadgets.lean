import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import PrimeDirichletTM2.BTNMath.CircuitIR

/-!
# Composable `CircuitState` Builder and Lemma 1 Elementary Gadgets

Sections 1–2 of `BTNMath`: `CircuitState`, `ExtendsUniquely`, `extendsUniquely_contraction_eq_card`,
and Lemma 1 (`clampConstGadget`, `eqBusGadget`, `addCarryGadget`, `addGadget`, `orderGadget`,
`ltGadget`, `leGadget`, `rangeGadget`, `ltConstGadget`, `affineShiftGadget`, `fanoutTreeGadget`).
-/

open Finset BigOperators

namespace PrimeDirichletTM2.BTNMath

/-! ## Section 1: Composable `CircuitState` Builder and `ExtendsUniquely` -/

/-- Mutable-style flat circuit accumulator (independent of the ring precision `P`). -/
structure CircuitState where
  nWires : ℕ
  gates : List GateSpec
  hArity : ∀ g ∈ gates, g.wires.length = g.kind.arity
  hBounds : ∀ g ∈ gates, ∀ w ∈ g.wires, w < nWires

namespace CircuitState

/-- Empty circuit state with `0` wires and `0` gates. -/
def empty : CircuitState where
  nWires := 0
  gates := []
  hArity := by intro _ h; cases h
  hBounds := by intro _ h; cases h

/-- Total number of port-wire incidences (edges). -/
def edgeCount (s : CircuitState) : ℕ :=
  (s.gates.map (fun g => g.wires.length)).sum

/-- Maximum gate arity across all gates in `s`. -/
def maxGateArity (s : CircuitState) : ℕ :=
  s.gates.foldl (fun acc g => max acc g.wires.length) 0

/-- Convert a `CircuitState` to a `CircuitDesc` over `ZMod (2 ^ P)`. -/
def toCircuitDesc (P : ℕ) (s : CircuitState) : CircuitDesc where
  P := P
  nWires := s.nWires
  gates := s.gates
  hArity := s.hArity
  hBounds := s.hBounds

lemma toCircuitDesc_edgeCount (P : ℕ) (s : CircuitState) :
    (s.toCircuitDesc P).edgeCount = s.edgeCount := rfl

lemma toCircuitDesc_maxGateArity (P : ℕ) (s : CircuitState) :
    (s.toCircuitDesc P).maxGateArity = s.maxGateArity := rfl

/-- Allocate a single fresh wire `s.nWires`. -/
def allocWire (s : CircuitState) : ℕ × CircuitState :=
  (s.nWires,
   { nWires := s.nWires + 1
     gates := s.gates
     hArity := s.hArity
     hBounds := fun g hg w hw => Nat.lt_succ_of_lt (s.hBounds g hg w hw) })

/-- Allocate `W` fresh consecutive wires `[s.nWires, ..., s.nWires + W - 1]`. -/
def allocBus (W : ℕ) (s : CircuitState) : List ℕ × CircuitState :=
  ((List.range W).map (fun i => s.nWires + i),
   { nWires := s.nWires + W
     gates := s.gates
     hArity := s.hArity
     hBounds := fun g hg w hw => lt_of_lt_of_le (s.hBounds g hg w hw) (Nat.le_add_right _ _) })

lemma allocBus_length (W : ℕ) (s : CircuitState) :
    (s.allocBus W).1.length = W := by
  simp [allocBus]

lemma allocBus_bounds (W : ℕ) (s : CircuitState) :
    ∀ w ∈ (s.allocBus W).1, s.nWires ≤ w ∧ w < (s.allocBus W).2.nWires := by
  intro w hw
  simp only [allocBus, List.mem_map, List.mem_range] at hw ⊢
  rcases hw with ⟨i, hi, rfl⟩
  omega

lemma allocBus_getElem (W : ℕ) (s : CircuitState) (i : ℕ) (hi : i < W) :
    ((s.allocBus W).1)[i]'(by rw [allocBus_length]; exact hi) = s.nWires + i := by
  simp [allocBus]

/-- Append a single validated gate to `s`. -/
def addGate (s : CircuitState) (g : GateSpec) (hA : g.wires.length = g.kind.arity)
    (hB : ∀ w ∈ g.wires, w < s.nWires) : CircuitState where
  nWires := s.nWires
  gates := s.gates ++ [g]
  hArity := by
    intro g' hg'
    rw [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h1 | rfl
    · exact s.hArity g' h1
    · exact hA
  hBounds := by
    intro g' hg' w hw
    rw [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h1 | rfl
    · exact s.hBounds g' h1 w hw
    · exact hB w hw

/-- Append a list of validated gates to `s`. -/
def addGates (s : CircuitState) (gs : List GateSpec) (hA : ∀ g ∈ gs, g.wires.length = g.kind.arity)
    (hB : ∀ g ∈ gs, ∀ w ∈ g.wires, w < s.nWires) : CircuitState where
  nWires := s.nWires
  gates := s.gates ++ gs
  hArity := by
    intro g' hg'
    rw [List.mem_append] at hg'
    rcases hg' with h1 | h2
    · exact s.hArity g' h1
    · exact hA g' h2
  hBounds := by
    intro g' hg' w hw
    rw [List.mem_append] at hg'
    rcases hg' with h1 | h2
    · exact s.hBounds g' h1 w hw
    · exact hB g' h2 w hw

lemma addGate_edgeCount (s : CircuitState) (g : GateSpec) (hA hB) :
    (s.addGate g hA hB).edgeCount = s.edgeCount + g.wires.length := by
  simp [addGate, edgeCount]

lemma addGates_edgeCount (s : CircuitState) (gs : List GateSpec) (hA hB) :
    (s.addGates gs hA hB).edgeCount = s.edgeCount + (gs.map (fun g => g.wires.length)).sum := by
  simp [addGates, edgeCount, List.map_append, List.sum_append]

/-- Unsigned integer value represented by a wire bus `bus : List ℕ` under assignment `val`. -/
def busVal (bus : List ℕ) (val : ℕ → Bool) : ℕ :=
  bitsToNatList (bus.map val)

lemma busVal_lt (bus : List ℕ) (val : ℕ → Bool) :
    busVal bus val < 2 ^ bus.length := by
  unfold busVal
  simpa using bitsToNatList_lt (bus.map val)

lemma busVal_congr {bus : List ℕ} {v₁ v₂ : ℕ → Bool} (h : ∀ w ∈ bus, v₁ w = v₂ w) :
    busVal bus v₁ = busVal bus v₂ := by
  unfold busVal
  rw [List.map_congr_left h]

lemma busVal_append (xs ys : List ℕ) (val : ℕ → Bool) :
    busVal (xs ++ ys) val = busVal xs val + 2 ^ xs.length * busVal ys val := by
  unfold busVal
  rw [List.map_append, bitsToNatList_append, List.length_map]

lemma busVal_eq_bitsToNat (bus : List ℕ) (val : ℕ → Bool) :
    busVal bus val = bitsToNat bus.length (fun i => val (bus.get i)) := by
  rw [bitsToNat_eq_bitsToNatList]
  unfold busVal
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- Predicate that a wire assignment `val : ℕ → Bool` satisfies every gate in a gate list `gs`. -/
def GatesSat (gs : List GateSpec) (val : ℕ → Bool) : Prop :=
  ∀ g ∈ gs, gatePred g.kind (g.wires.map val)

lemma gatesSat_append {gs₁ gs₂ : List GateSpec} {val : ℕ → Bool} :
    GatesSat (gs₁ ++ gs₂) val ↔ GatesSat gs₁ val ∧ GatesSat gs₂ val := by
  unfold GatesSat
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun g hg => h g (Or.inl hg), fun g hg => h g (Or.inr hg)⟩
  · rintro ⟨h1, h2⟩ g (hg | hg)
    · exact h1 g hg
    · exact h2 g hg

/-- **Unit-multiplicity circuit extension specification**:
`ExtendsUniquely s s' P` means `s'` extends `s` with fresh internal wires `[s.nWires, s'.nWires)`
and indicator gates `newGates` such that:
1. every wire assignment `val` satisfies `P val` iff it extends to `[s.nWires, s'.nWires)`
   satisfying `newGates`, and
2. that extension on `[0, s'.nWires)` is **unique** (unit multiplicity!). -/
def ExtendsUniquely (s s' : CircuitState) (P : (ℕ → Bool) → Prop) : Prop :=
  s.nWires ≤ s'.nWires ∧
  ∃ newGates : List GateSpec,
    s'.gates = s.gates ++ newGates ∧
    (∀ g ∈ newGates, g.kind.isIndicator = true) ∧
    (∀ val : ℕ → Bool,
      P val ↔ ∃ val' : ℕ → Bool,
        (∀ i < s.nWires, val' i = val i) ∧ GatesSat newGates val') ∧
    (∀ val₁ val₂ : ℕ → Bool,
      (∀ i < s.nWires, val₁ i = val₂ i) →
      GatesSat newGates val₁ →
      GatesSat newGates val₂ →
      ∀ i < s'.nWires, val₁ i = val₂ i)

/-- A predicate `P : (ℕ → Bool) → Prop` depends only on wires `< N`. -/
def DependsBelow (N : ℕ) (P : (ℕ → Bool) → Prop) : Prop :=
  ∀ val₁ val₂ : ℕ → Bool, (∀ i < N, val₁ i = val₂ i) → (P val₁ ↔ P val₂)

lemma dependsBelow_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) {P : (ℕ → Bool) → Prop}
    (hP : DependsBelow N₁ P) : DependsBelow N₂ P :=
  fun v₁ v₂ heq => hP v₁ v₂ (fun i hi => heq i (lt_of_lt_of_le hi h))

lemma ExtendsUniquely.refl (s : CircuitState) :
    ExtendsUniquely s s (fun _ => True) := by
  refine ⟨le_rfl, [], by simp, (fun _ h => by cases h), ?_, ?_⟩
  · intro val
    exact ⟨fun _ => ⟨val, fun _ _ => rfl, fun _ h => by cases h⟩, fun _ => trivial⟩
  · intro v₁ v₂ heq _ _ i hi
    exact heq i hi

/-- Sequential composition of two unit-multiplicity extensions when `P₂` depends only on
wires `< s₀.nWires`. -/
theorem ExtendsUniquely.trans {s₀ s₁ s₂ : CircuitState} {P₁ P₂ : (ℕ → Bool) → Prop}
    (h1 : ExtendsUniquely s₀ s₁ P₁)
    (h2 : ExtendsUniquely s₁ s₂ P₂)
    (hdep2 : DependsBelow s₀.nWires P₂) :
    ExtendsUniquely s₀ s₂ (fun val => P₁ val ∧ P₂ val) := by
  rcases h1 with ⟨hw1, g1, hg1, hind1, hex1, huniq1⟩
  rcases h2 with ⟨hw2, g2, hg2, hind2, hex2, huniq2⟩
  refine ⟨le_trans hw1 hw2, g1 ++ g2, ?_, ?_, ?_, ?_⟩
  · rw [hg2, hg1, List.append_assoc]
  · intro g hg
    rw [List.mem_append] at hg
    rcases hg with h | h
    · exact hind1 g h
    · exact hind2 g h
  · intro val
    constructor
    · rintro ⟨hp1, hp2⟩
      obtain ⟨v1, hv1_eq, hv1_sat⟩ := (hex1 val).mp hp1
      have hp2' : P₂ v1 := (hdep2 v1 val hv1_eq).mpr hp2
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex2 v1).mp hp2'
      refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hw1)).trans (hv1_eq i hi), ?_⟩
      rw [gatesSat_append]
      refine ⟨?_, hv2_sat⟩
      intro g hg
      have hmap : g.wires.map v2 = g.wires.map v1 := by
        apply List.map_congr_left
        intro w hw
        have hlt : w < s₁.nWires := by
          apply s₁.hBounds g
          rw [hg1]
          exact List.mem_append_right _ hg
          exact hw
        exact hv2_eq w hlt
      rw [hmap]
      exact hv1_sat g hg
    · rintro ⟨v2, hv2_eq, hsat⟩
      rw [gatesSat_append] at hsat
      have hp1 : P₁ val := (hex1 val).mpr ⟨v2, hv2_eq, hsat.1⟩
      have hp2_v2 : P₂ v2 := (hex2 v2).mpr ⟨v2, fun _ _ => rfl, hsat.2⟩
      exact ⟨hp1, (hdep2 v2 val hv2_eq).mp hp2_v2⟩
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append] at hsat1 hsat2
    have h1eq : ∀ j < s₁.nWires, v₁ j = v₂ j := huniq1 v₁ v₂ heq hsat1.1 hsat2.1
    exact huniq2 v₁ v₂ h1eq hsat1.2 hsat2.2 i hi

/-- Single indicator gate extension on existing wires `< s.nWires`. -/
lemma addGate_extendsUniquely (s : CircuitState) (g : GateSpec)
    (hA : g.wires.length = g.kind.arity)
    (hB : ∀ w ∈ g.wires, w < s.nWires)
    (hInd : g.kind.isIndicator = true) :
    ExtendsUniquely s (s.addGate g hA hB) (fun val => gatePred g.kind (g.wires.map val)) := by
  refine ⟨le_rfl, [g], rfl, fun g' hg' => by rw [List.mem_singleton] at hg'; exact hg' ▸ hInd, ?_, ?_⟩
  · intro val
    constructor
    · intro hp
      exact ⟨val, fun _ _ => rfl, fun g' hg' => by rw [List.mem_singleton] at hg'; exact hg' ▸ hp⟩
    · rintro ⟨v', hv', hsat⟩
      have h1 : gatePred g.kind (g.wires.map v') := hsat g (List.mem_singleton_self g)
      have hmap : g.wires.map v' = g.wires.map val :=
        List.map_congr_left (fun w hw => hv' w (hB w hw))
      rwa [hmap] at h1
  · intro v₁ v₂ heq _ _ i hi
    exact heq i hi

lemma maxGateArity_le_iff (s : CircuitState) (B : ℕ) :
    s.maxGateArity ≤ B ↔ ∀ g ∈ s.gates, g.wires.length ≤ B :=
  (s.toCircuitDesc 1).maxGateArity_le_iff B

/-- Helper: adding a gate of arity `≤ B` preserves `maxGateArity ≤ max s.maxGateArity B`. -/
lemma addGate_maxGateArity_le (s : CircuitState) (g : GateSpec) (hA hB) {B : ℕ}
    (hS : s.maxGateArity ≤ B) (hG : g.wires.length ≤ B) :
    (s.addGate g hA hB).maxGateArity ≤ B := by
  rw [maxGateArity_le_iff]
  intro g' hg'
  change g' ∈ s.gates ++ [g] at hg'
  rw [List.mem_append, List.mem_singleton] at hg'
  rcases hg' with h1 | rfl
  · exact (s.maxGateArity_le_iff B).mp hS g' h1
  · exact hG

lemma addGates_maxGateArity_le (s : CircuitState) (gs : List GateSpec) (hA hB) {B : ℕ}
    (hS : s.maxGateArity ≤ B) (hGs : ∀ g ∈ gs, g.wires.length ≤ B) :
    (s.addGates gs hA hB).maxGateArity ≤ B := by
  rw [maxGateArity_le_iff]
  intro g' hg'
  change g' ∈ s.gates ++ gs at hg'
  rw [List.mem_append] at hg'
  rcases hg' with h1 | h2
  · exact (s.maxGateArity_le_iff B).mp hS g' h1
  · exact hGs g' h2

lemma allocWire_edgeCount (s : CircuitState) : (s.allocWire).2.edgeCount = s.edgeCount := rfl
lemma allocWire_maxGateArity (s : CircuitState) : (s.allocWire).2.maxGateArity = s.maxGateArity := rfl
lemma allocBus_edgeCount (W : ℕ) (s : CircuitState) : (s.allocBus W).2.edgeCount = s.edgeCount := rfl
lemma allocBus_maxGateArity (W : ℕ) (s : CircuitState) : (s.allocBus W).2.maxGateArity = s.maxGateArity := rfl

private lemma mem_gateFilter_iff (D : CircuitDesc) (w : Fin D.nWires → Bool) :
    w ∈ Finset.univ.filter (fun w : Fin D.nWires → Bool =>
      ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g)) ↔
      ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g) := by
  simp

open scoped Classical in
/-- Exact support-cardinality bridge from `ExtendsUniquely` to `CircuitDesc.toConcreteBTN`:
starting from `k` external wires (0 gates), if `ExtendsUniquely s₀ s P` holds and every wire
of `s` is used, then `(s.toCircuitDesc P_mod).toConcreteBTN.contraction` equals the cardinality
of `{w : Fin k → Bool | P (extendZero w)}` modulo `2 ^ P_mod`. -/
theorem extendsUniquely_contraction_eq_card {k P_mod : ℕ} {s : CircuitState}
    {P : (ℕ → Bool) → Prop}
    (hExt : ExtendsUniquely
      ⟨k, [], (fun _ h => by cases h), (fun _ h => by cases h)⟩ s P)
    (hCov : (s.toCircuitDesc P_mod).AllWiresUsed) :
    let extendZero : (Fin k → Bool) → (ℕ → Bool) := fun w i => if h : i < k then w ⟨i, h⟩ else false
    (s.toCircuitDesc P_mod).toConcreteBTN.contraction =
      (((Finset.univ.filter (fun w : Fin k → Bool => P (extendZero w))).card : ℕ) :
        ZMod (2 ^ P_mod)) := by
  intro extendZero
  rcases hExt with ⟨hk_le, newGates, hgates, hind, hex, huniq⟩
  simp only [List.nil_append] at hgates
  set D := s.toCircuitDesc P_mod
  have hInd : D.IsIndicator := by
    intro g hg
    change g ∈ s.gates at hg
    rw [hgates] at hg
    exact hind g hg
  rw [D.contraction_indicator_eq_card hCov hInd]
  congr 1
  -- Bijection between satisfying full assignments `Fin s.nWires → Bool` and external assignments
  -- `Fin k → Bool` satisfying `P (extendZero w)`.
  let restrictExt : (Fin s.nWires → Bool) → (Fin k → Bool) :=
    fun w i => w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
  apply Finset.card_bij (fun w _ => restrictExt w)
  · intro w hw
    replace hw := (mem_gateFilter_iff D w).mp hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hex]
    refine ⟨fun i => if h : i < s.nWires then w ⟨i, h⟩ else false, ?_, ?_⟩
    · intro i hi
      dsimp only [extendZero, restrictExt]
      rw [dite_eq_left (lt_of_lt_of_le hi hk_le), dite_eq_left hi]
    · intro g hg
      rw [← hgates] at hg
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hg
      have h1 := hw idx
      have hm := D.readGate_eq_map w idx
      rwa [hm] at h1
  · intro w₁ hw₁ w₂ hw₂ hEq
    replace hw₁ := (mem_gateFilter_iff D w₁).mp hw₁
    replace hw₂ := (mem_gateFilter_iff D w₂).mp hw₂
    let f₁ : ℕ → Bool := fun i => if h : i < s.nWires then w₁ ⟨i, h⟩ else false
    let f₂ : ℕ → Bool := fun i => if h : i < s.nWires then w₂ ⟨i, h⟩ else false
    have hsat1 : GatesSat newGates f₁ := by
      intro g hg
      rw [← hgates] at hg
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hg
      have h1 := hw₁ idx
      have hm := D.readGate_eq_map w₁ idx
      rwa [hm] at h1
    have hsat2 : GatesSat newGates f₂ := by
      intro g hg
      rw [← hgates] at hg
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hg
      have h2 := hw₂ idx
      have hm := D.readGate_eq_map w₂ idx
      rwa [hm] at h2
    have hagree : ∀ i < k, f₁ i = f₂ i := by
      intro i hi
      dsimp only [f₁, f₂]
      rw [dite_eq_left (lt_of_lt_of_le hi hk_le), dite_eq_left (lt_of_lt_of_le hi hk_le)]
      exact congrFun hEq ⟨i, hi⟩
    have hall := huniq f₁ f₂ hagree hsat1 hsat2
    funext i
    have hi := hall i.val i.isLt
    simpa [f₁, f₂, i.isLt] using hi
  · intro w hw
    replace hw := (Finset.mem_filter.mp hw).2
    obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex (extendZero w)).mp hw
    refine ⟨fun i : Fin D.nWires => v' i.val, ?_, ?_⟩
    · refine (mem_gateFilter_iff D (fun i : Fin D.nWires => v' i.val)).mpr ?_
      intro idx
      rw [D.readGate_eq_map (fun i : Fin D.nWires => v' i.val) idx]
      have hg : s.gates.get idx ∈ newGates := by rw [← hgates]; exact List.get_mem _ _
      have h1 := hv'_sat _ hg
      have hmap : (D.gates.get idx).wires.map (fun i => if h : i < D.nWires then v' i else false) =
          (D.gates.get idx).wires.map v' :=
        List.map_congr_left (fun u hu => dite_eq_left (D.hBounds _ (List.get_mem _ _) u hu))
      change gatePred (D.gates.get idx).kind
        ((D.gates.get idx).wires.map (fun i => if h : i < D.nWires then v' i else false))
      rw [hmap]
      exact h1
    · funext i
      dsimp only [restrictExt]
      rw [hv'_eq i.val i.isLt]
      simp [extendZero, i.isLt]

end CircuitState

open CircuitState

/-! ## Section 2: Lemma 1 (`lem:basic-gadgets`) — Elementary Linear-Edge Circuit Gadgets -/

/-! ### 2.1 Constant Clamping (`clampConstGadget`) -/

/-- Clamp a wire bus `xs` to the binary representation of `a : ℕ` (`a < 2^xs.length`), or emit an
unsatisfiable `constZero` gate if `a ≥ 2^xs.length`. -/
def clampConstGadget (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (a : ℕ) :
    CircuitState :=
  if a < 2 ^ xs.length then
    let gs : List GateSpec :=
      (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
        ⟨.constBit (a.testBit j), [xs[j]'(List.mem_range.mp hj)]⟩)
    s.addGates gs
      (by intro g hg; rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩; rfl)
      (by
        intro g hg w hw
        rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
        rw [List.mem_singleton] at hw; subst hw
        exact hxs _ (List.getElem_mem _))
  else
    let d := s.allocWire.1
    let s1 := s.allocWire.2
    s1.addGate ⟨.constZero, [d]⟩ (by simp [GateKind.arity]) (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)

theorem clampConstGadget_spec (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires)
    (a : ℕ) :
    ExtendsUniquely s (clampConstGadget s xs hxs a) (fun val => busVal xs val = a) ∧
    (clampConstGadget s xs hxs a).edgeCount ≤ s.edgeCount + xs.length + 1 ∧
    (clampConstGadget s xs hxs a).maxGateArity ≤ max s.maxGateArity 1 := by
  unfold clampConstGadget
  by_cases ha : a < 2 ^ xs.length
  · rw [ite_eq_left ha]
    set gs : List GateSpec :=
      (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
        ⟨.constBit (a.testBit j), [xs[j]'(List.mem_range.mp hj)]⟩)
    refine ⟨⟨le_rfl, gs, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
    · intro val
      constructor
      · intro hval
        dsimp only at hval
        refine ⟨val, fun _ _ => rfl, ?_⟩
        intro g hg
        rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
        have hj' : j < xs.length := List.mem_range.mp hj
        simp only [List.map_cons, List.map_nil, gatePred]
        rw [busVal_eq_bitsToNat] at hval
        have hnb := natToBits_bitsToNat xs.length (fun i => val (xs.get i))
        rw [hval] at hnb
        have hbit := congrFun hnb ⟨j, hj'⟩
        simpa [natToBits, List.get_eq_getElem] using hbit.symm
      · rintro ⟨v', hv', hsat⟩
        have hbits : ∀ j (hj : j < xs.length), val xs[j] = a.testBit j := by
          intro j hj
          have hgmem : (⟨.constBit (a.testBit j), [xs[j]]⟩ : GateSpec) ∈ gs :=
            List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩
          have hp := hsat _ hgmem
          simp only [List.map_cons, List.map_nil, gatePred] at hp
          rw [← hv' xs[j] (hxs _ (List.getElem_mem hj))]
          exact hp
        have hmap : xs.map val = (List.range xs.length).map (fun j => a.testBit j) := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_range]
            exact hbits j (by simpa using hj1)
        unfold busVal
        rw [hmap]
        exact bitsToNatList_of_testBit xs.length a ha
    · intro v₁ v₂ heq _ _ i hi; exact heq i hi
    · rw [addGates_edgeCount]
      have hsum : (gs.map (fun g => g.wires.length)).sum = xs.length := by
        have h1 : gs.map (fun g => g.wires.length) = List.replicate xs.length 1 := by
          apply List.ext_getElem
          · simp [gs]
          · intro i hi1 hi2
            simp [gs]
        rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
      change s.edgeCount + (gs.map (fun g => g.wires.length)).sum ≤ s.edgeCount + xs.length + 1
      omega
    · apply addGates_maxGateArity_le _ _ _ _ (le_max_left _ _)
      intro g hg
      rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
      exact le_max_right _ _
  · rw [ite_eq_right ha]
    refine ⟨⟨Nat.le_succ _, [⟨.constZero, [s.nWires]⟩], rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; rfl
    · intro val
      constructor
      · intro hval
        exact absurd (hval ▸ busVal_lt xs val) ha
      · rintro ⟨v', _, hsat⟩
        exact False.elim (hsat ⟨.constZero, [s.nWires]⟩ (List.mem_singleton_self _))
    · intro v₁ _ _ hsat1 _ _ _
      exact False.elim (hsat1 ⟨.constZero, [s.nWires]⟩ (List.mem_singleton_self _))
    · dsimp only
      simp only [addGate, edgeCount, allocWire, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      omega
    · dsimp only
      apply addGate_maxGateArity_le _ _ _ _ (le_max_left _ _) (le_max_right _ _)

/-! ### 2.2 Bus Equality (`eqBusGadget`) -/

/-- Enforce bitwise equality between two equal-length buses `xs` and `ys`. -/
def eqBusGadget (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    CircuitState :=
  let gs : List GateSpec :=
    (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
      ⟨.eq2, [xs[j]'(List.mem_range.mp hj), ys[j]'(hlen ▸ List.mem_range.mp hj)]⟩)
  s.addGates gs
    (by intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)
    (by
      intro g hg w hw
      rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hxs _ (List.getElem_mem _)
      · exact hys _ (List.getElem_mem _))

theorem eqBusGadget_spec (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    ExtendsUniquely s (eqBusGadget s xs ys hlen hxs hys) (fun val => xs.map val = ys.map val) ∧
    (eqBusGadget s xs ys hlen hxs hys).edgeCount = s.edgeCount + 2 * xs.length ∧
    (eqBusGadget s xs ys hlen hxs hys).maxGateArity ≤ max s.maxGateArity 2 := by
  unfold eqBusGadget
  set gs : List GateSpec :=
    (List.range xs.length).attach.map (fun ⟨j, hj⟩ =>
      ⟨.eq2, [xs[j]'(List.mem_range.mp hj), ys[j]'(hlen ▸ List.mem_range.mp hj)]⟩)
  refine ⟨⟨le_rfl, gs, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
  · intro val
    constructor
    · intro hmap
      refine ⟨val, fun _ _ => rfl, ?_⟩
      intro g hg
      rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
      have hj' : j < xs.length := List.mem_range.mp hj
      simp only [List.map_cons, List.map_nil, gatePred]
      have he := congrArg (fun l => l[j]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj',
        List.getElem?_eq_getElem (hlen ▸ hj'), Option.map_some, Option.some.injEq] at he
      exact he
    · rintro ⟨v', hv', hsat⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 hj2
        have hj' : j < xs.length := by simpa using hj1
        have hgmem : (⟨.eq2, [xs[j]'hj', ys[j]'(hlen ▸ hj')]⟩ : GateSpec) ∈ gs :=
          List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj'⟩, List.mem_attach _ _, rfl⟩
        have hp := hsat _ hgmem
        simp only [List.map_cons, List.map_nil, gatePred] at hp
        simp only [List.getElem_map]
        rw [← hv' xs[j] (hxs _ (List.getElem_mem hj')),
            ← hv' ys[j] (hys _ (List.getElem_mem (hlen ▸ hj')))]
        exact hp
  · intro v₁ v₂ heq _ _ i hi; exact heq i hi
  · rw [addGates_edgeCount]
    have hsum : (gs.map (fun g => g.wires.length)).sum = 2 * xs.length := by
      have h1 : gs.map (fun g => g.wires.length) = List.replicate xs.length 2 := by
        apply List.ext_getElem
        · simp [gs]
        · intro i hi1 hi2; simp [gs]
      rw [h1, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hsum]
  · apply addGates_maxGateArity_le _ _ _ _ (le_max_left _ _)
    intro g hg
    rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
    exact le_max_right _ _

/-! ### 2.3 Ripple-Carry Addition (`addCarryGadget`, `addGadget`) -/

/-- Ripple-carry addition with output carry bit `γ`: enforces
`busVal xs val + busVal ys val = busVal zs val + 2 ^ xs.length * (val γ).toNat`. -/
def addCarryGadget (s : CircuitState) (xs ys zs : List ℕ) (γ : ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) (hγ : γ < s.nWires) : CircuitState :=
  let W := xs.length
  let cs := (s.allocBus (W + 1)).1
  let s1 := (s.allocBus (W + 1)).2
  have hcs_len : cs.length = W + 1 := allocBus_length (W + 1) s
  have hcs_lt : ∀ w ∈ cs, w < s1.nWires := fun w hw => (allocBus_bounds (W + 1) s w hw).2
  let addGatesList : List GateSpec :=
    (List.range W).attach.map (fun ⟨j, hj⟩ =>
      have hjW : j < W := List.mem_range.mp hj
      ⟨.fullAdder, [xs[j]'hjW, ys[j]'(hxy ▸ hjW), cs[j]'(by omega), zs[j]'(hxz ▸ hjW), cs[j + 1]'(by omega)]⟩)
  let bndGates : List GateSpec :=
    [⟨.constBit false, [cs[0]'(by omega)]⟩, ⟨.eq2, [cs[W]'(by omega), γ]⟩]
  s1.addGates (bndGates ++ addGatesList)
    (by
      intro g hg
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> rfl
      · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl)
    (by
      intro g hg w hw
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · rw [List.mem_singleton] at hw; subst hw; exact hcs_lt _ (List.getElem_mem _)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hcs_lt _ (List.getElem_mem _)
          · exact lt_of_lt_of_le hγ (Nat.le_add_right _ _)
      · rcases List.mem_map.mp h2 with ⟨⟨j, hj⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact lt_of_lt_of_le (hxs _ (List.getElem_mem _)) (Nat.le_add_right _ _)
        · exact lt_of_lt_of_le (hys _ (List.getElem_mem _)) (Nat.le_add_right _ _)
        · exact hcs_lt _ (List.getElem_mem _)
        · exact lt_of_lt_of_le (hzs _ (List.getElem_mem _)) (Nat.le_add_right _ _)
        · exact hcs_lt _ (List.getElem_mem _))

/-- Pure arithmetic induction for ripple-carry addition. -/
private lemma ripple_carry_arith :
    ∀ (W : ℕ) (x y z : Fin W → Bool) (c : Fin (W + 1) → Bool),
      c 0 = false →
      (∀ j : Fin W, (x j).toNat + (y j).toNat + (c j.castSucc).toNat =
        (z j).toNat + 2 * (c j.succ).toNat) →
      bitsToNat W x + bitsToNat W y = bitsToNat W z + 2 ^ W * (c (Fin.last W)).toNat := by
  intro W
  induction W with
  | zero =>
    intro x y z c hc0 _
    simp [bitsToNat, hc0]
  | succ W ih =>
    intro x y z c hc0 hstep
    have hprev := ih (fun j => x j.castSucc) (fun j => y j.castSucc) (fun j => z j.castSucc)
      (fun j => c j.castSucc) hc0 (fun j => hstep j.castSucc)
    have hlast := hstep (Fin.last W)
    unfold bitsToNat at hprev ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at hprev hlast ⊢
    have hcast : (Fin.last W).castSucc = (Fin.last W).castSucc := rfl
    have hsucc : (Fin.last W).succ = Fin.last (W + 1) := rfl
    rw [hsucc] at hlast
    rw [pow_succ']
    -- Multiply `hlast` by `2 ^ W` and combine with `hprev`.
    have hmul : ((x (Fin.last W)).toNat + (y (Fin.last W)).toNat +
        (c (Fin.last W).castSucc).toNat) * 2 ^ W =
        ((z (Fin.last W)).toNat + 2 * (c (Fin.last (W + 1))).toNat) * 2 ^ W :=
      congrArg (· * 2 ^ W) hlast
    have heq_last : (Fin.last W).castSucc = Fin.castSucc (Fin.last W) := rfl
    linarith

/-- Explicit recursive carry computation for `(x, y)` of length `W`. -/
private def computeCarry (x y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 =>
    let s := (x j).toNat + (y j).toNat + (computeCarry x y j).toNat
    decide (2 ≤ s)

private lemma computeCarry_step (x y : ℕ → Bool) (j : ℕ) :
    let s := (x j).toNat + (y j).toNat + (computeCarry x y j).toNat
    s = (decide (s % 2 = 1)).toNat + 2 * (computeCarry x y (j + 1)).toNat := by
  dsimp only [computeCarry]
  cases x j <;> cases y j <;> cases computeCarry x y j <;> decide

theorem addCarryGadget_spec (s : CircuitState) (xs ys zs : List ℕ) (γ : ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) (hγ : γ < s.nWires) :
    ExtendsUniquely s (addCarryGadget s xs ys zs γ hxy hxz hxs hys hzs hγ)
      (fun val => busVal xs val + busVal ys val = busVal zs val + 2 ^ xs.length * (val γ).toNat) ∧
    (addCarryGadget s xs ys zs γ hxy hxz hxs hys hzs hγ).edgeCount = s.edgeCount + 5 * xs.length + 3 ∧
    (addCarryGadget s xs ys zs γ hxy hxz hxs hys hzs hγ).maxGateArity ≤ max s.maxGateArity 5 := by
  set W := xs.length
  unfold addCarryGadget
  dsimp only
  set cs := (s.allocBus (W + 1)).1
  set s1 := (s.allocBus (W + 1)).2
  have hcs_len : cs.length = W + 1 := allocBus_length (W + 1) s
  set addGatesList : List GateSpec :=
    (List.range W).attach.map (fun ⟨j, hj⟩ =>
      have hjW : j < W := List.mem_range.mp hj
      ⟨.fullAdder, [xs[j]'hjW, ys[j]'(hxy ▸ hjW), cs[j]'(by omega), zs[j]'(hxz ▸ hjW), cs[j + 1]'(by omega)]⟩)
  set bndGates : List GateSpec :=
    [⟨.constBit false, [cs[0]'(by omega)]⟩, ⟨.eq2, [cs[W]'(by omega), γ]⟩]
  refine ⟨⟨Nat.le_add_right s.nWires (W + 1), bndGates ++ addGatesList, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> rfl
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl
  · intro val
    let xF : ℕ → Bool := fun j => if h : j < W then val (xs[j]'h) else false
    let yF : ℕ → Bool := fun j => if h : j < W then val (ys[j]'(hxy ▸ h)) else false
    let zF : ℕ → Bool := fun j => if h : j < W then val (zs[j]'(hxz ▸ h)) else false
    constructor
    · intro hsum
      -- Construct `val'` agreeing with `val` on `< s.nWires` and setting `cs[j] := computeCarry xF yF j`.
      let val' : ℕ → Bool := fun i =>
        if i < s.nWires then val i
        else computeCarry xF yF (i - s.nWires)
      have hval'_old : ∀ i < s.nWires, val' i = val i := fun i hi => by simp [val', hi]
      have hval'_cs : ∀ (j : ℕ) (hj : j < W + 1), val' (cs[j]'(by omega)) = computeCarry xF yF j := by
        intro j hj
        have hidx : cs[j]'(by omega) = s.nWires + j := allocBus_getElem (W + 1) s j hj
        rw [hidx]
        simp only [val', show ¬ (s.nWires + j < s.nWires) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      -- First prove `zF` and `computeCarry xF yF W` match `zs` and `γ` using `ripple_carry_arith`.
      let zCalc : Fin W → Bool := fun j =>
        decide (((xF j.val).toNat + (yF j.val).toNat + (computeCarry xF yF j.val).toNat) % 2 = 1)
      have hcalc := ripple_carry_arith W (fun j => xF j.val) (fun j => yF j.val) zCalc
        (fun j => computeCarry xF yF j.val) rfl (fun j => computeCarry_step xF yF j.val)
      have hx_eq : bitsToNat W (fun j => xF j.val) = busVal xs val := by
        rw [busVal_eq_bitsToNat]; congr 1; funext j; simp [xF, j.isLt]
      have hy_eq : bitsToNat W (fun j => yF j.val) = busVal ys val := by
        rw [busVal_eq_bitsToNat]
        have h1 : bitsToNat ys.length (fun j => val (ys.get j)) =
            bitsToNat W (fun j => yF j.val) := by
          unfold bitsToNat
          refine Finset.sum_bij (fun i _ => i.cast hxy.symm) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨j.cast hxy, Finset.mem_univ _, Fin.ext rfl⟩
          · intro i _
            have hiW : i.val < W := by have := i.isLt; omega
            simp only [yF, hiW, ↓reduceDIte, List.get_eq_getElem, Fin.val_cast]
        exact h1.symm
      have hz_eq : bitsToNat W (fun j => zF j.val) = busVal zs val := by
        rw [busVal_eq_bitsToNat]
        have h1 : bitsToNat zs.length (fun j => val (zs.get j)) =
            bitsToNat W (fun j => zF j.val) := by
          unfold bitsToNat
          refine Finset.sum_bij (fun i _ => i.cast hxz.symm) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨j.cast hxz, Finset.mem_univ _, Fin.ext rfl⟩
          · intro i _
            have hiW : i.val < W := by have := i.isLt; omega
            simp only [zF, hiW, ↓reduceDIte, List.get_eq_getElem, Fin.val_cast]
        exact h1.symm
      rw [hx_eq, hy_eq] at hcalc
      have hcomb : bitsToNat W zCalc + 2 ^ W * (computeCarry xF yF W).toNat =
          bitsToNat W (fun j => zF j.val) + 2 ^ W * (val γ).toNat := by
        rw [hz_eq, ← hsum]; simpa using hcalc.symm
      have hlt1 : bitsToNat W zCalc < 2 ^ W := bitsToNat_lt W zCalc
      have hlt2 : bitsToNat W (fun j => zF j.val) < 2 ^ W := bitsToNat_lt W (fun j => zF j.val)
      have hcarry_eq : computeCarry xF yF W = val γ := by
        have hnat : (computeCarry xF yF W).toNat = (val γ).toNat := by
          have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
          have hdiv := congrArg (· / 2 ^ W) hcomb
          rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, zero_add, zero_add] at hdiv
          exact hdiv
        cases h1 : computeCarry xF yF W <;> cases h2 : val γ <;> simp [h1, h2] at hnat ⊢
      have hz_bits : zCalc = (fun j : Fin W => zF j.val) := by
        apply bitsToNat_injective W
        rw [hcarry_eq] at hcomb
        omega
      refine ⟨val', hval'_old, ?_⟩
      rw [gatesSat_append]
      constructor
      · intro g hg
        simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · simp only [List.map_cons, List.map_nil, gatePred]
          exact hval'_cs 0 (Nat.zero_lt_succ W)
        · simp only [List.map_cons, List.map_nil, gatePred]
          rw [hval'_cs W (Nat.lt_succ_self W), hval'_old γ hγ]
          exact hcarry_eq
      · intro g hg
        rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
        have hjW : j < W := List.mem_range.mp hj
        simp only [List.map_cons, List.map_nil, gatePred]
        rw [hval'_old _ (hxs _ (List.getElem_mem hjW)),
            hval'_old _ (hys _ (List.getElem_mem (hxy ▸ hjW))),
            hval'_old _ (hzs _ (List.getElem_mem (hxz ▸ hjW))),
            hval'_cs j (by omega), hval'_cs (j + 1) (by omega)]
        have hzj : val (zs[j]'(hxz ▸ hjW)) = zCalc ⟨j, hjW⟩ := by
          have := congrFun hz_bits ⟨j, hjW⟩
          simpa [zF, hjW] using this.symm
        rw [hzj]
        have hst := computeCarry_step xF yF j
        simpa [xF, yF, zCalc, hjW] using hst
    · rintro ⟨val', hval'_old, hsat⟩
      rw [gatesSat_append] at hsat
      have hc0 : val' (cs[0]'(by omega)) = false := by
        have h := hsat.1 ⟨.constBit false, [cs[0]'(by omega)]⟩ (List.mem_cons_self ..)
        simpa [gatePred] using h
      have hcW : val' (cs[W]'(by omega)) = val γ := by
        have h := hsat.1 ⟨.eq2, [cs[W]'(by omega), γ]⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [List.map_cons, List.map_nil, gatePred] at h
        rwa [hval'_old γ hγ] at h
      have hstep : ∀ j : Fin W,
          (val (xs[j.val]'j.isLt)).toNat + (val (ys[j.val]'(hxy ▸ j.isLt))).toNat +
            (val' (cs[j.val]'(by omega))).toNat =
          (val (zs[j.val]'(hxz ▸ j.isLt))).toNat + 2 * (val' (cs[j.val + 1]'(by omega))).toNat := by
        intro j
        have hgmem : (⟨.fullAdder, [xs[j.val]'j.isLt, ys[j.val]'(hxy ▸ j.isLt),
            cs[j.val]'(by omega), zs[j.val]'(hxz ▸ j.isLt), cs[j.val + 1]'(by omega)]⟩ : GateSpec) ∈
            addGatesList :=
          List.mem_map.mpr ⟨⟨j.val, List.mem_range.mpr j.isLt⟩, List.mem_attach _ _, rfl⟩
        have h := hsat.2 _ hgmem
        simp only [List.map_cons, List.map_nil, gatePred] at h
        rw [hval'_old _ (hxs _ (List.getElem_mem j.isLt)),
            hval'_old _ (hys _ (List.getElem_mem (hxy ▸ j.isLt))),
            hval'_old _ (hzs _ (List.getElem_mem (hxz ▸ j.isLt)))] at h
        exact h
      have harith := ripple_carry_arith W
        (fun j => val (xs[j.val]'j.isLt))
        (fun j => val (ys[j.val]'(hxy ▸ j.isLt)))
        (fun j => val (zs[j.val]'(hxz ▸ j.isLt)))
        (fun j => val' (cs[j.val]'(by omega))) hc0 hstep
      have hx_eq : bitsToNat W (fun j => val (xs[j.val]'j.isLt)) = busVal xs val := by
        rw [busVal_eq_bitsToNat]; rfl
      have hy_eq : bitsToNat W (fun j => val (ys[j.val]'(hxy ▸ j.isLt))) = busVal ys val := by
        rw [busVal_eq_bitsToNat]
        unfold bitsToNat
        refine Finset.sum_bij (fun i _ => i.cast hxy) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨j.cast hxy.symm, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp
      have hz_eq : bitsToNat W (fun j => val (zs[j.val]'(hxz ▸ j.isLt))) = busVal zs val := by
        rw [busVal_eq_bitsToNat]
        unfold bitsToNat
        refine Finset.sum_bij (fun i _ => i.cast hxz) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨j.cast hxz.symm, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp
      rw [hx_eq, hy_eq, hz_eq] at harith
      simpa [hcW] using harith
  · -- Uniqueness of carry wires `cs[0..W]` by induction on `j`.
    intro v₁ v₂ heq hsat1 hsat2 i hi
    by_cases hilt : i < s.nWires
    · exact heq i hilt
    · have hj : i - s.nWires < W + 1 := by change i < s.nWires + (W + 1) at hi; omega
      have hi_eq : i = cs[i - s.nWires]'(by omega) := by
        rw [allocBus_getElem (W + 1) s (i - s.nWires) hj]; omega
      rw [hi_eq]
      rw [gatesSat_append] at hsat1 hsat2
      suffices hcarry : ∀ (j : ℕ) (hj' : j < W + 1), v₁ (cs[j]'(by omega)) = v₂ (cs[j]'(by omega)) by
        exact hcarry (i - s.nWires) hj
      intro j
      induction j with
      | zero =>
        intro _
        have h1 : v₁ (cs[0]'(by omega)) = false := by
          simpa [gatePred] using hsat1.1 ⟨.constBit false, [cs[0]'(by omega)]⟩ (List.mem_cons_self ..)
        have h2 : v₂ (cs[0]'(by omega)) = false := by
          simpa [gatePred] using hsat2.1 ⟨.constBit false, [cs[0]'(by omega)]⟩ (List.mem_cons_self ..)
        exact h1.trans h2.symm
      | succ j ih =>
        intro hj'
        have hjW : j < W := by omega
        have hprev := ih (by omega)
        have hgmem : (⟨.fullAdder, [xs[j]'hjW, ys[j]'(hxy ▸ hjW),
            cs[j]'(by omega), zs[j]'(hxz ▸ hjW), cs[j + 1]'(by omega)]⟩ : GateSpec) ∈
            addGatesList :=
          List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩
        have h1 := hsat1.2 _ hgmem
        have h2 := hsat2.2 _ hgmem
        simp only [List.map_cons, List.map_nil, gatePred] at h1 h2
        rw [heq _ (hxs _ (List.getElem_mem hjW)), heq _ (hys _ (List.getElem_mem (hxy ▸ hjW))),
            heq _ (hzs _ (List.getElem_mem (hxz ▸ hjW))), hprev] at h1
        have hnat : (v₁ (cs[j + 1]'(by omega))).toNat = (v₂ (cs[j + 1]'(by omega))).toNat := by omega
        cases h1' : v₁ (cs[j + 1]'(by omega)) <;> cases h2' : v₂ (cs[j + 1]'(by omega)) <;>
          simp [h1', h2'] at hnat ⊢
  · rw [addGates_edgeCount, allocBus_edgeCount, List.map_append, List.sum_append]
    have h1 : (bndGates.map (fun g => g.wires.length)).sum = 3 := by rfl
    have h2 : (addGatesList.map (fun g => g.wires.length)).sum = 5 * W := by
      have hr : addGatesList.map (fun g => g.wires.length) = List.replicate W 5 := by
        apply List.ext_getElem
        · simp [addGatesList]
        · intro i hi1 hi2; simp [addGatesList]
      rw [hr, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [h1, h2]; omega
  · apply addGates_maxGateArity_le _ _ _ _ (by rw [allocBus_maxGateArity]; exact le_max_left _ _)
    intro g hg
    rw [List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact le_trans (by norm_num) (le_max_right _ _)
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩
      exact le_max_right _ _

/-- Overflow-free addition gadget: enforces `busVal xs val + busVal ys val = busVal zs val`. -/
def addGadget (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) : CircuitState :=
  let γ := s.allocWire.1
  let s1 := s.allocWire.2
  let s2 := s1.addGate ⟨.constBit false, [γ]⟩ (by simp [GateKind.arity])
    (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)
  addCarryGadget s2 xs ys zs γ hxy hxz
    (fun w hw => Nat.lt_succ_of_lt (hxs w hw))
    (fun w hw => Nat.lt_succ_of_lt (hys w hw))
    (fun w hw => Nat.lt_succ_of_lt (hzs w hw))
    (Nat.lt_succ_self _)

theorem addGadget_spec (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    ExtendsUniquely s (addGadget s xs ys zs hxy hxz hxs hys hzs)
      (fun val => busVal xs val + busVal ys val = busVal zs val) ∧
    (addGadget s xs ys zs hxy hxz hxs hys hzs).edgeCount = s.edgeCount + 5 * xs.length + 4 ∧
    (addGadget s xs ys zs hxy hxz hxs hys hzs).maxGateArity ≤ max s.maxGateArity 5 := by
  unfold addGadget
  dsimp only
  set s1 := s.allocWire.2
  set γ := s.allocWire.1
  set s2 := s1.addGate ⟨.constBit false, [γ]⟩ (by simp [GateKind.arity])
    (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)
  have hspec := addCarryGadget_spec s2 xs ys zs γ hxy hxz
    (fun w hw => Nat.lt_succ_of_lt (hxs w hw))
    (fun w hw => Nat.lt_succ_of_lt (hys w hw))
    (fun w hw => Nat.lt_succ_of_lt (hzs w hw))
    (Nat.lt_succ_self _)
  rcases hspec.1 with ⟨hw2, g2, hg2, hind2, hex2, huniq2⟩
  refine ⟨⟨le_trans (Nat.le_succ _) hw2, ⟨.constBit false, [γ]⟩ :: g2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hg2]; change s.gates ++ [⟨.constBit false, [γ]⟩] ++ g2 = _; simp
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · rfl
    · exact hind2 g hrest
  · intro val
    constructor
    · intro hsum
      let v1 : ℕ → Bool := fun i => if i < s.nWires then val i else false
      have hv1_old : ∀ i < s.nWires, v1 i = val i := fun i hi => by simp [v1, hi]
      have hv1_γ : v1 γ = false := by simp [v1, γ, allocWire]
      have hsum1 : busVal xs v1 + busVal ys v1 = busVal zs v1 + 2 ^ xs.length * (v1 γ).toNat := by
        rw [busVal_congr (fun w hw => hv1_old w (hxs w hw)),
            busVal_congr (fun w hw => hv1_old w (hys w hw)),
            busVal_congr (fun w hw => hv1_old w (hzs w hw)), hv1_γ]
        simpa using hsum
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex2 v1).mp hsum1
      refine ⟨v2, fun i hi => (hv2_eq i (Nat.lt_succ_of_lt hi)).trans (hv1_old i hi), ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hrest
      · simp only [List.map_cons, List.map_nil, gatePred]
        rw [hv2_eq γ (Nat.lt_succ_self _), hv1_γ]
      · exact hv2_sat g hrest
    · rintro ⟨v2, hv2_eq, hsat⟩
      have hγ0 : v2 γ = false := by
        simpa [gatePred] using hsat ⟨.constBit false, [γ]⟩ (List.mem_cons_self ..)
      have hsum2 : busVal xs v2 + busVal ys v2 = busVal zs v2 + 2 ^ xs.length * (v2 γ).toNat :=
        (hex2 v2).mpr ⟨v2, fun _ _ => rfl, fun g hg => hsat g (List.mem_cons_of_mem _ hg)⟩
      rw [hγ0, Bool.toNat_false, mul_zero, add_zero,
          busVal_congr (fun w hw => hv2_eq w (hxs w hw)),
          busVal_congr (fun w hw => hv2_eq w (hys w hw)),
          busVal_congr (fun w hw => hv2_eq w (hzs w hw))] at hsum2
      exact hsum2
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    have hγ1 : v₁ γ = false := by
      simpa [gatePred] using hsat1 ⟨.constBit false, [γ]⟩ (List.mem_cons_self ..)
    have hγ2 : v₂ γ = false := by
      simpa [gatePred] using hsat2 ⟨.constBit false, [γ]⟩ (List.mem_cons_self ..)
    have heq1 : ∀ j < s2.nWires, v₁ j = v₂ j := by
      intro j hj
      change j < s.nWires + 1 at hj
      by_cases hlt : j < s.nWires
      · exact heq j hlt
      · have hjγ : j = γ := by dsimp [γ, allocWire]; omega
        rw [hjγ, hγ1, hγ2]
    exact huniq2 v₁ v₂ heq1
      (fun g hg => hsat1 g (List.mem_cons_of_mem _ hg))
      (fun g hg => hsat2 g (List.mem_cons_of_mem _ hg)) i hi
  · rw [hspec.2.1]
    simp only [s2, addGate, edgeCount, s1, allocWire, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  · have h2 := hspec.2.2
    have hs2 : s2.maxGateArity ≤ max s.maxGateArity 5 :=
      addGate_maxGateArity_le _ _ _ _ (by rw [allocWire_maxGateArity]; exact le_max_left _ _)
        (le_trans (by decide : 1 ≤ 5) (le_max_right _ _))
    exact le_trans h2 (max_le hs2 (le_max_right _ _))

/-! ### 2.4 MSB-to-LSB Order Comparison (`orderGadget`, `ltGadget`, `leGadget`, `rangeGadget`) -/

/-- MSB-to-LSB order automaton gadget:
- `strict = true`: enforces `busVal xs val < busVal ys val` (`ltGadget`),
- `strict = false`: enforces `busVal xs val ≤ busVal ys val` (`leGadget`). -/
def orderGadget (strict : Bool) (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    CircuitState :=
  let W := xs.length
  let es := (s.allocBus (W + 1)).1
  let s1 := (s.allocBus (W + 1)).2
  let ls := (s1.allocBus (W + 1)).1
  let s2 := (s1.allocBus (W + 1)).2
  have hes_len : es.length = W + 1 := allocBus_length (W + 1) s
  have hls_len : ls.length = W + 1 := allocBus_length (W + 1) s1
  have hes_lt : ∀ w ∈ es, w < s2.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds (W + 1) s w hw).2 (Nat.le_add_right _ _)
  have hls_lt : ∀ w ∈ ls, w < s2.nWires := fun w hw =>
    (allocBus_bounds (W + 1) s1 w hw).2
  let stepGates : List GateSpec :=
    (List.range W).attach.map (fun ⟨j, hj⟩ =>
      have hjW : j < W := List.mem_range.mp hj
      ⟨.orderStep strict,
        [xs[j]'hjW, ys[j]'(hlen ▸ hjW), es[j + 1]'(by omega), ls[j + 1]'(by omega),
         es[j]'(by omega), ls[j]'(by omega)]⟩)
  let bndGates : List GateSpec :=
    [⟨.constBit true, [es[W]'(by omega)]⟩,
     ⟨.constBit (!strict), [ls[W]'(by omega)]⟩,
     ⟨.constBit true, [ls[0]'(by omega)]⟩]
  s2.addGates (bndGates ++ stepGates)
    (by
      intro g hg
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> rfl
      · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl)
    (by
      intro g hg w hw
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;>
          (rw [List.mem_singleton] at hw; subst hw)
        · exact hes_lt _ (List.getElem_mem _)
        · exact hls_lt _ (List.getElem_mem _)
        · exact hls_lt _ (List.getElem_mem _)
      · rcases List.mem_map.mp h2 with ⟨⟨j, hj⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact lt_of_lt_of_le (hxs _ (List.getElem_mem _)) (by change s.nWires ≤ s.nWires + (W + 1) + (W + 1); omega)
        · exact lt_of_lt_of_le (hys _ (List.getElem_mem _)) (by change s.nWires ≤ s.nWires + (W + 1) + (W + 1); omega)
        · exact hes_lt _ (List.getElem_mem _)
        · exact hls_lt _ (List.getElem_mem _)
        · exact hes_lt _ (List.getElem_mem _)
        · exact hls_lt _ (List.getElem_mem _))

/-- Strict less-than gadget (`x < y`). -/
abbrev ltGadget := orderGadget true

/-- Non-strict less-than-or-equal gadget (`x ≤ y`). -/
abbrev leGadget := orderGadget false

/-- Pure MSB-to-LSB order automaton correctness over `Fin W → Bool`. -/
private lemma orderAutomaton_arith (strict : Bool) :
    ∀ (W : ℕ) (x y : Fin W → Bool) (e l : Fin (W + 1) → Bool),
      e (Fin.last W) = true →
      l (Fin.last W) = !strict →
      (∀ j : Fin W,
        e j.castSucc = (e j.succ && (x j == y j)) ∧
        l j.castSucc = (if e j.succ then (if strict then (!x j && y j) else (!x j || y j)) else l j.succ)) →
      (e 0 = decide (bitsToNat W x = bitsToNat W y)) ∧
      (l 0 = if strict then decide (bitsToNat W x < bitsToNat W y)
             else decide (bitsToNat W x ≤ bitsToNat W y)) := by
  intro W
  induction W with
  | zero =>
    intro x y e l he hl _
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, he, hl]
    cases strict <;> simp [bitsToNat]
  | succ W ih =>
    intro x y e l he hl hstep
    -- Apply IH to the top `W` bits (indices `1..W`).
    have htop := ih (fun j => x j.succ) (fun j => y j.succ)
      (fun j => e j.succ) (fun j => l j.succ) he hl (fun j => hstep j.succ)
    have hbot := hstep 0
    have hx_split : bitsToNat (W + 1) x = (x 0).toNat + 2 * bitsToNat W (fun j => x j.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    have hy_split : bitsToNat (W + 1) y = (y 0).toNat + 2 * bitsToNat W (fun j => y j.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    have he0 : e 0 = (e 1 && (x 0 == y 0)) := hbot.1
    have hl0 : l 0 = (if e 1 then (if strict then (!x 0 && y 0) else (!x 0 || y 0)) else l 1) := hbot.2
    have he1 : e 1 = decide (bitsToNat W (fun j => x j.succ) = bitsToNat W (fun j => y j.succ)) := htop.1
    have hl1 : l 1 = if strict then decide (bitsToNat W (fun j => x j.succ) < bitsToNat W (fun j => y j.succ))
        else decide (bitsToNat W (fun j => x j.succ) ≤ bitsToNat W (fun j => y j.succ)) := htop.2
    rw [hx_split, hy_split, he0, hl0, he1, hl1]
    set X := bitsToNat W (fun j => x j.succ)
    set Y := bitsToNat W (fun j => y j.succ)
    constructor
    · cases x 0 <;> cases y 0 <;> by_cases hXY : X = Y <;> simp [hXY] <;> omega
    · cases strict <;> cases x 0 <;> cases y 0 <;> by_cases hXY : X = Y <;>
        by_cases hlt : X < Y <;> simp [hXY, hlt] <;> omega

/-- Explicit recursive MSB-to-LSB automaton state `(e_j, l_j)` from top bit `W` down to `j`. -/
private def computeOrderState (strict : Bool) (W : ℕ) (x y : ℕ → Bool) : ℕ → Bool × Bool
  | 0 => (true, !strict) -- corresponds to index `W` (distance `0` from MSB)
  | d + 1 =>
    let (ep, lp) := computeOrderState strict W x y d
    let j := W - (d + 1)
    (ep && (x j == y j),
     if ep then (if strict then (!x j && y j) else (!x j || y j)) else lp)

theorem orderGadget_spec (strict : Bool) (s : CircuitState) (xs ys : List ℕ)
    (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    ExtendsUniquely s (orderGadget strict s xs ys hlen hxs hys)
      (fun val => if strict then busVal xs val < busVal ys val else busVal xs val ≤ busVal ys val) ∧
    (orderGadget strict s xs ys hlen hxs hys).edgeCount = s.edgeCount + 6 * xs.length + 3 ∧
    (orderGadget strict s xs ys hlen hxs hys).maxGateArity ≤ max s.maxGateArity 6 := by
  set W := xs.length
  unfold orderGadget
  dsimp only
  set es := (s.allocBus (W + 1)).1
  set s1 := (s.allocBus (W + 1)).2
  set ls := (s1.allocBus (W + 1)).1
  set s2 := (s1.allocBus (W + 1)).2
  have hes_len : es.length = W + 1 := allocBus_length (W + 1) s
  have hls_len : ls.length = W + 1 := allocBus_length (W + 1) s1
  set stepGates : List GateSpec :=
    (List.range W).attach.map (fun ⟨j, hj⟩ =>
      have hjW : j < W := List.mem_range.mp hj
      ⟨.orderStep strict,
        [xs[j]'hjW, ys[j]'(hlen ▸ hjW), es[j + 1]'(by omega), ls[j + 1]'(by omega),
         es[j]'(by omega), ls[j]'(by omega)]⟩)
  set bndGates : List GateSpec :=
    [⟨.constBit true, [es[W]'(by omega)]⟩,
     ⟨.constBit (!strict), [ls[W]'(by omega)]⟩,
     ⟨.constBit true, [ls[0]'(by omega)]⟩]
  refine ⟨⟨by change s.nWires ≤ s.nWires + (W + 1) + (W + 1); omega, bndGates ++ stepGates, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;> rfl
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl
  · intro val
    let xF : ℕ → Bool := fun j => if h : j < W then val (xs[j]'h) else false
    let yF : ℕ → Bool := fun j => if h : j < W then val (ys[j]'(hlen ▸ h)) else false
    have hx_eq : bitsToNat W (fun j => xF j.val) = busVal xs val := by
      rw [busVal_eq_bitsToNat]; congr 1; funext j; simp [xF, j.isLt]
    have hy_eq : bitsToNat W (fun j => yF j.val) = busVal ys val := by
      rw [busVal_eq_bitsToNat]
      unfold bitsToNat
      refine Finset.sum_bij (fun i _ => i.cast hlen) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨j.cast hlen.symm, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; simp [yF, i.isLt]
    constructor
    · intro hrel
      let val' : ℕ → Bool := fun i =>
        if i < s.nWires then val i
        else if i < s.nWires + (W + 1) then
          (computeOrderState strict W xF yF (W - (i - s.nWires))).1
        else
          (computeOrderState strict W xF yF (W - (i - (s.nWires + (W + 1))))).2
      have hval'_old : ∀ i < s.nWires, val' i = val i := fun i hi => by simp [val', hi]
      have hval'_es : ∀ (j : ℕ) (hj : j < W + 1),
          val' (es[j]'(by omega)) = (computeOrderState strict W xF yF (W - j)).1 := by
        intro j hj
        rw [allocBus_getElem (W + 1) s j hj]
        simp only [val', show ¬ (s.nWires + j < s.nWires) by omega,
          show s.nWires + j < s.nWires + (W + 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      have hval'_ls : ∀ (j : ℕ) (hj : j < W + 1),
          val' (ls[j]'(by omega)) = (computeOrderState strict W xF yF (W - j)).2 := by
        intro j hj
        have hidx : ls[j]'(by omega) = s.nWires + (W + 1) + j := allocBus_getElem (W + 1) s1 j hj
        rw [hidx]
        simp only [val', show ¬ (s.nWires + (W + 1) + j < s.nWires) by omega,
          show ¬ (s.nWires + (W + 1) + j < s.nWires + (W + 1)) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
      have hstep_calc : ∀ j : Fin W,
          val' (es[j.val]'(by omega)) = (val' (es[j.val + 1]'(by omega)) && (xF j.val == yF j.val)) ∧
          val' (ls[j.val]'(by omega)) =
            (if val' (es[j.val + 1]'(by omega)) then
              (if strict then (!xF j.val && yF j.val) else (!xF j.val || yF j.val))
            else val' (ls[j.val + 1]'(by omega))) := by
        intro j
        rw [hval'_es j.val (by omega), hval'_es (j.val + 1) (by omega),
            hval'_ls j.val (by omega), hval'_ls (j.val + 1) (by omega)]
        have hsub : W - j.val = (W - (j.val + 1)) + 1 := by omega
        have hback : W - ((W - (j.val + 1)) + 1) = j.val := by omega
        rw [hsub]
        simp only [computeOrderState, hback, true_and]
      have harith := orderAutomaton_arith strict W (fun j => xF j.val) (fun j => yF j.val)
        (fun j => val' (es[j.val]'(by omega))) (fun j => val' (ls[j.val]'(by omega)))
        (by
          change val' (es[W]'(by omega)) = true
          rw [hval'_es W (Nat.lt_succ_self W)]; simp [computeOrderState])
        (by
          change val' (ls[W]'(by omega)) = !strict
          rw [hval'_ls W (Nat.lt_succ_self W)]; simp [computeOrderState])
        hstep_calc
      have hl0_true : val' (ls[0]'(by omega)) = true := by
        have h := harith.2
        rw [hx_eq, hy_eq] at h
        cases strict <;> simp at hrel h ⊢ <;> rw [h] <;> simp [hrel]
      refine ⟨val', hval'_old, ?_⟩
      rw [gatesSat_append]
      constructor
      · intro g hg
        simp only [bndGates, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · simp only [List.map_cons, List.map_nil, gatePred]
          rw [hval'_es W (Nat.lt_succ_self W)]; simp [computeOrderState]
        · simp only [List.map_cons, List.map_nil, gatePred]
          rw [hval'_ls W (Nat.lt_succ_self W)]; simp [computeOrderState]
        · simp only [List.map_cons, List.map_nil, gatePred]; exact hl0_true
      · intro g hg
        rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
        have hjW : j < W := List.mem_range.mp hj
        simp only [List.map_cons, List.map_nil, gatePred]
        rw [hval'_old _ (hxs _ (List.getElem_mem hjW)),
            hval'_old _ (hys _ (List.getElem_mem (hlen ▸ hjW)))]
        simpa [xF, yF, hjW] using hstep_calc ⟨j, hjW⟩
    · rintro ⟨val', hval'_old, hsat⟩
      rw [gatesSat_append] at hsat
      have heW : val' (es[W]'(by omega)) = true := by
        simpa [gatePred] using hsat.1 ⟨.constBit true, [es[W]'(by omega)]⟩ (List.mem_cons_self ..)
      have hlW : val' (ls[W]'(by omega)) = !strict := by
        simpa [gatePred] using hsat.1 ⟨.constBit (!strict), [ls[W]'(by omega)]⟩
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hl0 : val' (ls[0]'(by omega)) = true := by
        simpa [gatePred] using hsat.1 ⟨.constBit true, [ls[0]'(by omega)]⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hstep : ∀ j : Fin W,
          val' (es[j.val]'(by omega)) = (val' (es[j.val + 1]'(by omega)) && (xF j.val == yF j.val)) ∧
          val' (ls[j.val]'(by omega)) =
            (if val' (es[j.val + 1]'(by omega)) then
              (if strict then (!xF j.val && yF j.val) else (!xF j.val || yF j.val))
            else val' (ls[j.val + 1]'(by omega))) := by
        intro j
        have hgmem : (⟨.orderStep strict,
            [xs[j.val]'j.isLt, ys[j.val]'(hlen ▸ j.isLt), es[j.val + 1]'(by omega),
             ls[j.val + 1]'(by omega), es[j.val]'(by omega), ls[j.val]'(by omega)]⟩ : GateSpec) ∈
            stepGates :=
          List.mem_map.mpr ⟨⟨j.val, List.mem_range.mpr j.isLt⟩, List.mem_attach _ _, rfl⟩
        have h := hsat.2 _ hgmem
        simp only [List.map_cons, List.map_nil, gatePred] at h
        rw [hval'_old _ (hxs _ (List.getElem_mem j.isLt)),
            hval'_old _ (hys _ (List.getElem_mem (hlen ▸ j.isLt)))] at h
        simpa [xF, yF, j.isLt] using h
      have harith := orderAutomaton_arith strict W (fun j => xF j.val) (fun j => yF j.val)
        (fun j => val' (es[j.val]'(by omega))) (fun j => val' (ls[j.val]'(by omega))) heW hlW hstep
      have h := harith.2
      rw [hx_eq, hy_eq] at h
      change val' (ls[0]'(by omega)) = _ at h
      rw [hl0] at h
      cases strict <;> simp at h ⊢ <;> exact h
  · -- Uniqueness of `(es[j], ls[j])` by downward induction from `j = W` to `0`.
    intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append] at hsat1 hsat2
    have hdown : ∀ (d : ℕ) (hd : d ≤ W),
        v₁ (es[W - d]'(by omega)) = v₂ (es[W - d]'(by omega)) ∧
        v₁ (ls[W - d]'(by omega)) = v₂ (ls[W - d]'(by omega)) := by
      intro d
      induction d with
      | zero =>
        intro _
        have he1 : v₁ (es[W]'(by omega)) = true := by
          simpa [gatePred] using hsat1.1 ⟨.constBit true, [es[W]'(by omega)]⟩ (List.mem_cons_self ..)
        have he2 : v₂ (es[W]'(by omega)) = true := by
          simpa [gatePred] using hsat2.1 ⟨.constBit true, [es[W]'(by omega)]⟩ (List.mem_cons_self ..)
        have hl1 : v₁ (ls[W]'(by omega)) = !strict := by
          simpa [gatePred] using hsat1.1 ⟨.constBit (!strict), [ls[W]'(by omega)]⟩
            (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hl2 : v₂ (ls[W]'(by omega)) = !strict := by
          simpa [gatePred] using hsat2.1 ⟨.constBit (!strict), [ls[W]'(by omega)]⟩
            (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simpa using And.intro (he1.trans he2.symm) (hl1.trans hl2.symm)
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set j := W - (d + 1)
        have hjW : j < W := by omega
        have hj1 : j + 1 = W - d := by omega
        have hgmem : (⟨.orderStep strict,
            [xs[j]'hjW, ys[j]'(hlen ▸ hjW), es[j + 1]'(by omega),
             ls[j + 1]'(by omega), es[j]'(by omega), ls[j]'(by omega)]⟩ : GateSpec) ∈
            stepGates :=
          List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hjW⟩, List.mem_attach _ _, rfl⟩
        have h1 := hsat1.2 _ hgmem
        have h2 := hsat2.2 _ hgmem
        simp only [List.map_cons, List.map_nil, gatePred] at h1 h2
        rw [heq _ (hxs _ (List.getElem_mem hjW)), heq _ (hys _ (List.getElem_mem (hlen ▸ hjW)))] at h1
        have hep : v₁ (es[j + 1]'(by omega)) = v₂ (es[j + 1]'(by omega)) := by
          simpa [hj1] using hprev.1
        have hlp : v₁ (ls[j + 1]'(by omega)) = v₂ (ls[j + 1]'(by omega)) := by
          simpa [hj1] using hprev.2
        rw [hep, hlp] at h1
        exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    by_cases h1 : i < s.nWires
    · exact heq i h1
    · by_cases h2 : i < s.nWires + (W + 1)
      · set j := i - s.nWires
        have hj : j < W + 1 := by omega
        have hi_eq : i = es[j]'(by omega) := by rw [allocBus_getElem (W + 1) s j hj]; omega
        rw [hi_eq]
        have := (hdown (W - j) (by omega)).1
        simpa [show W - (W - j) = j by omega] using this
      · set j := i - (s.nWires + (W + 1))
        have hj : j < W + 1 := by change i < s.nWires + (W + 1) + (W + 1) at hi; omega
        have hi_eq : i = ls[j]'(by omega) := by
          rw [allocBus_getElem (W + 1) s1 j hj]
          change i = s.nWires + (W + 1) + j
          omega
        rw [hi_eq]
        have := (hdown (W - j) (by omega)).2
        simpa [show W - (W - j) = j by omega] using this
  · rw [addGates_edgeCount, allocBus_edgeCount, allocBus_edgeCount, List.map_append, List.sum_append]
    have h1 : (bndGates.map (fun g => g.wires.length)).sum = 3 := rfl
    have h2 : (stepGates.map (fun g => g.wires.length)).sum = 6 * W := by
      have hr : stepGates.map (fun g => g.wires.length) = List.replicate W 6 := by
        apply List.ext_getElem
        · simp [stepGates]
        · intro i hi1 hi2; simp [stepGates]
      rw [hr, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [h1, h2]; omega
  · apply addGates_maxGateArity_le _ _ _ _
      (by rw [allocBus_maxGateArity, allocBus_maxGateArity]; exact le_max_left _ _)
    intro g hg
    rw [List.mem_append] at hg
    rcases hg with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;> exact le_trans (by norm_num) (le_max_right _ _)
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩
      exact le_max_right _ _

/-- Range membership gadget: enforces `A ≤ busVal xs val ∧ busVal xs val ≤ B`. -/
def rangeGadget (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (A B : ℕ) :
    CircuitState :=
  let W := xs.length
  if hAB : A ≤ B ∧ A < 2 ^ W then
    let aBus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    have ha_len : aBus.length = W := allocBus_length W s
    have ha_lt : ∀ w ∈ aBus, w < s1.nWires := fun w hw => (allocBus_bounds W s w hw).2
    let s2 := clampConstGadget s1 aBus ha_lt A
    have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 aBus ha_lt A).1.1
    let s3 := leGadget s2 aBus xs ha_len
      (fun w hw => lt_of_lt_of_le (ha_lt w hw) hs12)
      (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
    if hB : B < 2 ^ W then
      have hs13 : s1.nWires ≤ s3.nWires :=
        le_trans hs12 (orderGadget_spec false s2 _ _ _ _ _).1.1
      let bBus := (s3.allocBus W).1
      let s4 := (s3.allocBus W).2
      have hb_len : bBus.length = W := allocBus_length W s3
      have hb_lt : ∀ w ∈ bBus, w < s4.nWires := fun w hw => (allocBus_bounds W s3 w hw).2
      let s5 := clampConstGadget s4 bBus hb_lt B
      have hs45 : s4.nWires ≤ s5.nWires := (clampConstGadget_spec s4 bBus hb_lt B).1.1
      leGadget s5 xs bBus hb_len.symm
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs13) (le_trans (Nat.le_add_right _ _) hs45))
        (fun w hw => lt_of_lt_of_le (hb_lt w hw) hs45)
    else s3
  else
    let d := s.allocWire.1
    let s1 := s.allocWire.2
    s1.addGate ⟨.constZero, [d]⟩ (by simp [GateKind.arity]) (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)

/-- Constant upper-bound helper: `busVal xs val < p` via allocating a constant bus for `p`. -/
def ltConstGadget (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (p : ℕ) :
    CircuitState :=
  if p = 0 then
    let d := s.allocWire.1
    let s1 := s.allocWire.2
    s1.addGate ⟨.constZero, [d]⟩ (by simp [GateKind.arity]) (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)
  else
    rangeGadget s xs hxs 0 (p - 1)

/-- Helper combining `allocBus W` + `clampConstGadget` into a single `ExtendsUniquely` step
binding a fresh constant bus to `a < 2^W`. -/
private lemma allocClamp_extends (s : CircuitState) (W a : ℕ) (ha : a < 2 ^ W) :
    let bus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    let s2 := clampConstGadget s1 bus (fun w hw => (allocBus_bounds W s w hw).2) a
    s.nWires ≤ s2.nWires ∧
    ∃ gs, s2.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ busVal bus val' = a ∧ GatesSat gs val') ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < s2.nWires, v₁ i = v₂ i) ∧
      (∀ v, GatesSat gs v → busVal bus v = a) := by
  dsimp only
  set bus := (s.allocBus W).1
  set s1 := (s.allocBus W).2
  have hlen : bus.length = W := allocBus_length W s
  have hspec := clampConstGadget_spec s1 bus (fun w hw => (allocBus_bounds W s w hw).2) a
  rcases hspec.1 with ⟨hw12, gs, hgs, hind, hex, huniq⟩
  refine ⟨le_trans (Nat.le_add_right s.nWires W) hw12, gs, hgs, hind, ?_, ?_, ?_⟩
  · intro val
    let v1 : ℕ → Bool := fun i => if i < s.nWires then val i else a.testBit (i - s.nWires)
    have hv1_old : ∀ i < s.nWires, v1 i = val i := fun i hi => by simp [v1, hi]
    have hv1_bus : busVal bus v1 = a := by
      have hmap : bus.map v1 = (List.range W).map (fun j => a.testBit j) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro j hj1 hj2
          have hjW : j < W := by simpa [hlen] using hj1
          simp only [List.getElem_map, List.getElem_range]
          rw [allocBus_getElem W s j hjW]
          simp [v1]
      unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit W a ha
    obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex v1).mp hv1_bus
    refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv1_old i hi), ?_, hv2_sat⟩
    rw [busVal_congr (fun w hw => hv2_eq w (allocBus_bounds W s w hw).2)]
    exact hv1_bus
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    have hb1 : busVal bus v₁ = a := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
    have hb2 : busVal bus v₂ = a := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
    have h12 : ∀ j < s1.nWires, v₁ j = v₂ j := by
      intro j hj
      by_cases hj0 : j < s.nWires
      · exact heq j hj0
      · have hjW : j - s.nWires < W := by change j < s.nWires + W at hj; omega
        have hj_eq : j = bus[j - s.nWires]'(by omega) := by
          rw [allocBus_getElem W s (j - s.nWires) hjW]; omega
        rw [hj_eq]
        rw [busVal_eq_bitsToNat] at hb1 hb2
        have hbits := bitsToNat_injective bus.length (hb1.trans hb2.symm)
        have hbit := congrFun hbits ⟨j - s.nWires, by omega⟩
        simpa [List.get_eq_getElem] using hbit
    exact huniq v₁ v₂ h12 hsat1 hsat2 i hi
  · intro v hsat
    exact (hex v).mpr ⟨v, fun _ _ => rfl, hsat⟩

/-- Helper combining `allocBus W` + `clampConstGadget` + `leGadget` (`A ≤ x` or `x ≤ B`) into a
single `ExtendsUniquely` step. -/
private lemma allocClampLe_extends (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires)
    (c : ℕ) (hc : c < 2 ^ xs.length) (isLower : Bool) :
    let W := xs.length
    let cBus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    have hc_len : cBus.length = W := allocBus_length W s
    have hc_lt : ∀ w ∈ cBus, w < s1.nWires := fun w hw => (allocBus_bounds W s w hw).2
    let s2 := clampConstGadget s1 cBus hc_lt c
    have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 cBus hc_lt c).1.1
    let s3 := if isLower then
      leGadget s2 cBus xs hc_len
        (fun w hw => lt_of_lt_of_le (hc_lt w hw) hs12)
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
    else
      leGadget s2 xs cBus hc_len.symm
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
        (fun w hw => lt_of_lt_of_le (hc_lt w hw) hs12)
    ExtendsUniquely s s3 (fun val => if isLower then c ≤ busVal xs val else busVal xs val ≤ c) ∧
    s3.edgeCount ≤ s.edgeCount + 7 * W + 4 ∧
    s3.maxGateArity ≤ max s.maxGateArity 6 := by
  dsimp only
  set W := xs.length
  set cBus := (s.allocBus W).1
  set s1 := (s.allocBus W).2
  have hc_len : cBus.length = W := allocBus_length W s
  have hc_lt : ∀ w ∈ cBus, w < s1.nWires := fun w hw => (allocBus_bounds W s w hw).2
  set s2 := clampConstGadget s1 cBus hc_lt c
  have hcl := allocClamp_extends s W c hc
  have hcl_spec := clampConstGadget_spec s1 cBus hc_lt c
  rcases hcl with ⟨hw12, g1, hg1, hind1, hex1, huniq1, hval1⟩
  cases isLower
  · -- `isLower = false`: `x ≤ c`
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle := orderGadget_spec false s2 xs cBus hc_len.symm
      (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hcl_spec.1.1)
      (fun w hw => lt_of_lt_of_le (hc_lt w hw) hcl_spec.1.1)
    rcases hle.1 with ⟨hw23, g2, hg2, hind2, hex2, huniq2⟩
    refine ⟨⟨le_trans hw12 hw23, g1 ++ g2, by rw [hg2, hg1, List.append_assoc], ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
    · intro val
      constructor
      · intro hxc
        obtain ⟨v1, hv1_eq, hv1_c, hv1_sat⟩ := hex1 val
        have hxc1 : busVal xs v1 ≤ busVal cBus v1 := by
          rw [hv1_c, busVal_congr (fun w hw => hv1_eq w (hxs w hw))]; exact hxc
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex2 v1).mp (by simpa using hxc1)
        refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hw12)).trans (hv1_eq i hi), ?_⟩
        rw [gatesSat_append]
        refine ⟨fun g hg => ?_, hv2_sat⟩
        have hmap : g.wires.map v2 = g.wires.map v1 :=
          List.map_congr_left (fun w hw => hv2_eq w (s2.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) w hw))
        rw [hmap]; exact hv1_sat g hg
      · rintro ⟨v2, hv2_eq, hsat⟩
        rw [gatesSat_append] at hsat
        have hc2 := hval1 v2 hsat.1
        have hle2 : busVal xs v2 ≤ busVal cBus v2 := by
          simpa using (hex2 v2).mpr ⟨v2, fun _ _ => rfl, hsat.2⟩
        rw [hc2, busVal_congr (fun w hw => hv2_eq w (hxs w hw))] at hle2
        exact hle2
    · intro v₁ v₂ heq hsat1 hsat2 i hi
      rw [gatesSat_append] at hsat1 hsat2
      have h12 := huniq1 v₁ v₂ heq hsat1.1 hsat2.1
      exact huniq2 v₁ v₂ h12 hsat1.2 hsat2.2 i hi
    · have h1 := hle.2.1
      have h2 : s2.edgeCount ≤ s.edgeCount + W + 1 := by
        simpa [s2, s1, allocBus_edgeCount, hc_len] using hcl_spec.2.1
      change (orderGadget false s2 xs cBus hc_len.symm _ _).edgeCount ≤ s.edgeCount + 7 * W + 4
      rw [h1]; omega
    · have h1 := hle.2.2
      have h2 : s2.maxGateArity ≤ max s.maxGateArity 1 := by
        simpa [s2, s1, allocBus_maxGateArity] using hcl_spec.2.2
      exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _) (le_trans (by decide : 1 ≤ 6) (le_max_right _ _)))) (le_max_right _ _))
  · -- `isLower = true`: `c ≤ x`
    simp only [↓reduceIte]
    have hle := orderGadget_spec false s2 cBus xs hc_len
      (fun w hw => lt_of_lt_of_le (hc_lt w hw) hcl_spec.1.1)
      (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hcl_spec.1.1)
    rcases hle.1 with ⟨hw23, g2, hg2, hind2, hex2, huniq2⟩
    refine ⟨⟨le_trans hw12 hw23, g1 ++ g2, by rw [hg2, hg1, List.append_assoc], ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
    · intro val
      constructor
      · intro hcx
        obtain ⟨v1, hv1_eq, hv1_c, hv1_sat⟩ := hex1 val
        have hcx1 : busVal cBus v1 ≤ busVal xs v1 := by
          rw [hv1_c, busVal_congr (fun w hw => hv1_eq w (hxs w hw))]; exact hcx
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex2 v1).mp (by simpa using hcx1)
        refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hw12)).trans (hv1_eq i hi), ?_⟩
        rw [gatesSat_append]
        refine ⟨fun g hg => ?_, hv2_sat⟩
        have hmap : g.wires.map v2 = g.wires.map v1 :=
          List.map_congr_left (fun w hw => hv2_eq w (s2.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) w hw))
        rw [hmap]; exact hv1_sat g hg
      · rintro ⟨v2, hv2_eq, hsat⟩
        rw [gatesSat_append] at hsat
        have hc2 := hval1 v2 hsat.1
        have hle2 : busVal cBus v2 ≤ busVal xs v2 := by
          simpa using (hex2 v2).mpr ⟨v2, fun _ _ => rfl, hsat.2⟩
        rw [hc2, busVal_congr (fun w hw => hv2_eq w (hxs w hw))] at hle2
        exact hle2
    · intro v₁ v₂ heq hsat1 hsat2 i hi
      rw [gatesSat_append] at hsat1 hsat2
      have h12 := huniq1 v₁ v₂ heq hsat1.1 hsat2.1
      exact huniq2 v₁ v₂ h12 hsat1.2 hsat2.2 i hi
    · have h1 := hle.2.1
      have h2 : s2.edgeCount ≤ s.edgeCount + W + 1 := by
        simpa [s2, s1, allocBus_edgeCount, hc_len] using hcl_spec.2.1
      change (orderGadget false s2 cBus xs hc_len _ _).edgeCount ≤ s.edgeCount + 7 * W + 4
      rw [h1, hc_len]; omega
    · have h1 := hle.2.2
      have h2 : s2.maxGateArity ≤ max s.maxGateArity 1 := by
        simpa [s2, s1, allocBus_maxGateArity] using hcl_spec.2.2
      exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _) (le_trans (by decide : 1 ≤ 6) (le_max_right _ _)))) (le_max_right _ _))

theorem rangeGadget_spec (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (A B : ℕ) :
    ExtendsUniquely s (rangeGadget s xs hxs A B)
      (fun val => A ≤ busVal xs val ∧ busVal xs val ≤ B) ∧
    (rangeGadget s xs hxs A B).edgeCount ≤ s.edgeCount + 14 * xs.length + 8 ∧
    (rangeGadget s xs hxs A B).maxGateArity ≤ max s.maxGateArity 6 := by
  unfold rangeGadget
  dsimp only
  by_cases hAB : A ≤ B ∧ A < 2 ^ xs.length
  · rw [dite_eq_left hAB]
    have hlo := allocClampLe_extends s xs hxs A hAB.2 true
    dsimp only [↓reduceIte] at hlo
    set s3 := leGadget
      (clampConstGadget (s.allocBus xs.length).2 (s.allocBus xs.length).1
        (fun w hw => (allocBus_bounds xs.length s w hw).2) A)
      (s.allocBus xs.length).1 xs (allocBus_length xs.length s)
      (fun w hw => lt_of_lt_of_le (allocBus_bounds xs.length s w hw).2
        (clampConstGadget_spec (s.allocBus xs.length).2 (s.allocBus xs.length).1
          (fun w hw => (allocBus_bounds xs.length s w hw).2) A).1.1)
      (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _))
        (clampConstGadget_spec (s.allocBus xs.length).2 (s.allocBus xs.length).1
          (fun w hw => (allocBus_bounds xs.length s w hw).2) A).1.1)
    by_cases hB : B < 2 ^ xs.length
    · rw [dite_eq_left hB]
      have hxs3 : ∀ w ∈ xs, w < s3.nWires := fun w hw => lt_of_lt_of_le (hxs w hw) hlo.1.1
      have hhi := allocClampLe_extends s3 xs hxs3 B hB false
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hhi
      have hdep : DependsBelow s.nWires (fun val => busVal xs val ≤ B) :=
        fun v₁ v₂ heq => by dsimp only; rw [busVal_congr (fun w hw => heq w (hxs w hw))]
      refine ⟨hlo.1.trans hhi.1 hdep, ?_, ?_⟩
      · have h1 : s3.edgeCount ≤ s.edgeCount + 7 * xs.length + 4 := hlo.2.1
        have h2 := hhi.2.1
        exact le_trans h2 (by omega)
      · have h1 : s3.maxGateArity ≤ max s.maxGateArity 6 := hlo.2.2
        have h2 := hhi.2.2; exact le_trans h2 (max_le h1 (le_max_right _ _))
    · rw [dite_eq_right hB]
      have hequiv : (fun val => A ≤ busVal xs val) = (fun val => A ≤ busVal xs val ∧ busVal xs val ≤ B) := by
        funext val
        exact propext ⟨fun h => ⟨h, le_of_lt (lt_of_lt_of_le (busVal_lt xs val) (by omega))⟩, And.left⟩
      rw [← hequiv]
      exact ⟨hlo.1, le_trans hlo.2.1 (by omega), hlo.2.2⟩
  · rw [dite_eq_right hAB]
    refine ⟨⟨Nat.le_succ _, [⟨.constZero, [s.nWires]⟩], rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; rfl
    · intro val
      constructor
      · rintro ⟨h1, h2⟩
        have hlt := busVal_lt xs val
        omega
      · rintro ⟨_, _, hsat⟩
        exact False.elim (hsat ⟨.constZero, [s.nWires]⟩ (List.mem_singleton_self _))
    · intro _ _ _ hsat1 _ _ _
      exact False.elim (hsat1 ⟨.constZero, [s.nWires]⟩ (List.mem_singleton_self _))
    · simp only [addGate, edgeCount, allocWire, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      omega
    · apply addGate_maxGateArity_le _ _ _ _ (by rw [allocWire_maxGateArity]; exact le_max_left _ _)
        (le_trans (by decide : 1 ≤ 6) (le_max_right _ _))

/-! ### 2.5 Arbitrary Integer Affine Shift (`affineShiftGadget`) -/

/-- Affine shift gadget: enforces `(busVal ys val : ℤ) = (busVal xs val : ℤ) + b` for any `b : ℤ`. -/
def affineShiftGadget (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (b : ℤ) : CircuitState :=
  let W := xs.length
  if hb : b.natAbs < 2 ^ W then
    let bBus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    have hb_len : bBus.length = W := allocBus_length W s
    have hb_lt : ∀ w ∈ bBus, w < s1.nWires := fun w hw => (allocBus_bounds W s w hw).2
    let s2 := clampConstGadget s1 bBus hb_lt b.natAbs
    have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 bBus hb_lt b.natAbs).1.1
    if 0 ≤ b then
      addGadget s2 xs bBus ys hb_len.symm hlen
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
        (fun w hw => lt_of_lt_of_le (hb_lt w hw) hs12)
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hys w hw) (Nat.le_add_right _ _)) hs12)
    else
      addGadget s2 ys bBus xs (hlen.symm.trans hb_len.symm) hlen.symm
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hys w hw) (Nat.le_add_right _ _)) hs12)
        (fun w hw => lt_of_lt_of_le (hb_lt w hw) hs12)
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
  else
    let d := s.allocWire.1
    let s1 := s.allocWire.2
    s1.addGate ⟨.constZero, [d]⟩ (by simp [GateKind.arity]) (by intro w hw; rw [List.mem_singleton] at hw; subst hw; exact Nat.lt_succ_self _)

theorem affineShiftGadget_spec (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) (b : ℤ) :
    ExtendsUniquely s (affineShiftGadget s xs ys hlen hxs hys b)
      (fun val => (busVal ys val : ℤ) = (busVal xs val : ℤ) + b) ∧
    (affineShiftGadget s xs ys hlen hxs hys b).edgeCount ≤ s.edgeCount + 6 * xs.length + 5 ∧
    (affineShiftGadget s xs ys hlen hxs hys b).maxGateArity ≤ max s.maxGateArity 5 := by
  unfold affineShiftGadget
  dsimp only
  set W := xs.length
  by_cases hb : b.natAbs < 2 ^ W
  · rw [dite_eq_left hb]
    set bBus := (s.allocBus W).1
    set s1 := (s.allocBus W).2
    have hb_len : bBus.length = W := allocBus_length W s
    have hb_lt : ∀ w ∈ bBus, w < s1.nWires := fun w hw => (allocBus_bounds W s w hw).2
    set s2 := clampConstGadget s1 bBus hb_lt b.natAbs
    have hcl := allocClamp_extends s W b.natAbs hb
    have hcl_spec := clampConstGadget_spec s1 bBus hb_lt b.natAbs
    rcases hcl with ⟨hw12, g1, hg1, hind1, hex1, huniq1, hval1⟩
    by_cases hsign : 0 ≤ b
    · rw [ite_eq_left hsign]
      have hadd := addGadget_spec s2 xs bBus ys hb_len.symm hlen
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hcl_spec.1.1)
        (fun w hw => lt_of_lt_of_le (hb_lt w hw) hcl_spec.1.1)
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hys w hw) (Nat.le_add_right _ _)) hcl_spec.1.1)
      rcases hadd.1 with ⟨hw23, g2, hg2, hind2, hex2, huniq2⟩
      refine ⟨⟨le_trans hw12 hw23, g1 ++ g2, by rw [hg2, hg1, List.append_assoc], ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
      · intro val
        constructor
        · intro heq
          obtain ⟨v1, hv1_eq, hv1_b, hv1_sat⟩ := hex1 val
          have hnat : busVal xs v1 + busVal bBus v1 = busVal ys v1 := by
            rw [hv1_b, busVal_congr (fun w hw => hv1_eq w (hxs w hw)),
                busVal_congr (fun w hw => hv1_eq w (hys w hw))]
            omega
          obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex2 v1).mp hnat
          refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hw12)).trans (hv1_eq i hi), ?_⟩
          rw [gatesSat_append]
          refine ⟨fun g hg => ?_, hv2_sat⟩
          have hmap : g.wires.map v2 = g.wires.map v1 :=
            List.map_congr_left (fun w hw => hv2_eq w (s2.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) w hw))
          rw [hmap]; exact hv1_sat g hg
        · rintro ⟨v2, hv2_eq, hsat⟩
          rw [gatesSat_append] at hsat
          have hb2 := hval1 v2 hsat.1
          have hnat : busVal xs v2 + busVal bBus v2 = busVal ys v2 :=
            (hex2 v2).mpr ⟨v2, fun _ _ => rfl, hsat.2⟩
          rw [hb2, busVal_congr (fun w hw => hv2_eq w (hxs w hw)),
              busVal_congr (fun w hw => hv2_eq w (hys w hw))] at hnat
          omega
      · intro v₁ v₂ heq hsat1 hsat2 i hi
        rw [gatesSat_append] at hsat1 hsat2
        exact huniq2 v₁ v₂ (huniq1 v₁ v₂ heq hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi
      · have h1 := hadd.2.1
        have h2 : s2.edgeCount ≤ s.edgeCount + W + 1 := by
          simpa [s2, s1, allocBus_edgeCount, hb_len] using hcl_spec.2.1
        change (addGadget s2 xs bBus ys hb_len.symm hlen _ _ _).edgeCount ≤ s.edgeCount + 6 * W + 5
        rw [h1]; omega
      · have h1 := hadd.2.2
        have h2 : s2.maxGateArity ≤ max s.maxGateArity 1 := by
          simpa [s2, s1, allocBus_maxGateArity] using hcl_spec.2.2
        exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _) (le_trans (by decide : 1 ≤ 5) (le_max_right _ _)))) (le_max_right _ _))
    · rw [ite_eq_right hsign]
      have hadd := addGadget_spec s2 ys bBus xs (hlen.symm.trans hb_len.symm) hlen.symm
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hys w hw) (Nat.le_add_right _ _)) hcl_spec.1.1)
        (fun w hw => lt_of_lt_of_le (hb_lt w hw) hcl_spec.1.1)
        (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hcl_spec.1.1)
      rcases hadd.1 with ⟨hw23, g2, hg2, hind2, hex2, huniq2⟩
      refine ⟨⟨le_trans hw12 hw23, g1 ++ g2, by rw [hg2, hg1, List.append_assoc], ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
      · intro val
        constructor
        · intro heq
          obtain ⟨v1, hv1_eq, hv1_b, hv1_sat⟩ := hex1 val
          have hnat : busVal ys v1 + busVal bBus v1 = busVal xs v1 := by
            rw [hv1_b, busVal_congr (fun w hw => hv1_eq w (hxs w hw)),
                busVal_congr (fun w hw => hv1_eq w (hys w hw))]
            omega
          obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex2 v1).mp hnat
          refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hw12)).trans (hv1_eq i hi), ?_⟩
          rw [gatesSat_append]
          refine ⟨fun g hg => ?_, hv2_sat⟩
          have hmap : g.wires.map v2 = g.wires.map v1 :=
            List.map_congr_left (fun w hw => hv2_eq w (s2.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) w hw))
          rw [hmap]; exact hv1_sat g hg
        · rintro ⟨v2, hv2_eq, hsat⟩
          rw [gatesSat_append] at hsat
          have hb2 := hval1 v2 hsat.1
          have hnat : busVal ys v2 + busVal bBus v2 = busVal xs v2 :=
            (hex2 v2).mpr ⟨v2, fun _ _ => rfl, hsat.2⟩
          rw [hb2, busVal_congr (fun w hw => hv2_eq w (hxs w hw)),
              busVal_congr (fun w hw => hv2_eq w (hys w hw))] at hnat
          omega
      · intro v₁ v₂ heq hsat1 hsat2 i hi
        rw [gatesSat_append] at hsat1 hsat2
        exact huniq2 v₁ v₂ (huniq1 v₁ v₂ heq hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi
      · have h1 := hadd.2.1
        have h2 : s2.edgeCount ≤ s.edgeCount + W + 1 := by
          simpa [s2, s1, allocBus_edgeCount, hb_len] using hcl_spec.2.1
        change (addGadget s2 ys bBus xs (hlen.symm.trans hb_len.symm) hlen.symm _ _ _).edgeCount ≤
          s.edgeCount + 6 * W + 5
        rw [h1, ← hlen]; omega
      · have h1 := hadd.2.2
        have h2 : s2.maxGateArity ≤ max s.maxGateArity 1 := by
          simpa [s2, s1, allocBus_maxGateArity] using hcl_spec.2.2
        exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _) (le_trans (by decide : 1 ≤ 5) (le_max_right _ _)))) (le_max_right _ _))
  · rw [dite_eq_right hb]
    refine ⟨⟨Nat.le_succ _, [⟨.constZero, [s.nWires]⟩], rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; rfl
    · intro val
      constructor
      · intro heq
        dsimp only at heq
        have hlt1 : (busVal xs val : ℤ) < (2 ^ W : ℕ) := by exact_mod_cast busVal_lt xs val
        have hlt2 : (busVal ys val : ℤ) < (2 ^ W : ℕ) := by
          have := busVal_lt ys val; rw [← hlen] at this; exact_mod_cast this
        have hge : ((2 ^ W : ℕ) : ℤ) ≤ (b.natAbs : ℤ) := by exact_mod_cast (show 2 ^ W ≤ b.natAbs by omega)
        rcases Int.natAbs_eq b with hb' | hb' <;> omega
      · rintro ⟨_, _, hsat⟩
        exact False.elim (hsat ⟨.constZero, [s.nWires]⟩ (List.mem_singleton_self _))
    · intro _ _ _ hsat1 _ _ _
      exact False.elim (hsat1 ⟨.constZero, [s.nWires]⟩ (List.mem_singleton_self _))
    · simp only [addGate, edgeCount, allocWire, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      omega
    · apply addGate_maxGateArity_le _ _ _ _ (by rw [allocWire_maxGateArity]; exact le_max_left _ _)
        (le_trans (by decide : 1 ≤ 5) (le_max_right _ _))

/-! ### 2.6 Degree-3 Binary Fanout Tree (`fanoutTreeGadget`) -/

/-- Replicate a `W`-bit bus `xs` into `c` fresh `W`-bit buses using a binary tree of `eq3` gates
(and `eq2` for `c = 1`), keeping internal wire fanout `≤ 2` and gate arity `≤ 3`. -/
def fanoutTreeGadget :
    (c : ℕ) → (s : CircuitState) → (xs : List ℕ) → (∀ w ∈ xs, w < s.nWires) →
    (List (List ℕ) × CircuitState)
  | 0, s, _, _ => ([], s)
  | 1, s, xs, hxs =>
    let ys := (s.allocBus xs.length).1
    let s1 := (s.allocBus xs.length).2
    have hlen : xs.length = ys.length := (allocBus_length xs.length s).symm
    let s2 := eqBusGadget s1 xs ys hlen
      (fun w hw => lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _))
      (fun w hw => (allocBus_bounds xs.length s w hw).2)
    ([ys], s2)
  | c + 2, s, xs, hxs =>
    let W := xs.length
    let leftBus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    let rightBus := (s1.allocBus W).1
    let s2 := (s1.allocBus W).2
    have hl_len : leftBus.length = W := allocBus_length W s
    have hr_len : rightBus.length = W := allocBus_length W s1
    have hl_lt : ∀ w ∈ leftBus, w < s2.nWires := fun w hw =>
      lt_of_lt_of_le (allocBus_bounds W s w hw).2 (Nat.le_add_right _ _)
    have hr_lt : ∀ w ∈ rightBus, w < s2.nWires := fun w hw =>
      (allocBus_bounds W s1 w hw).2
    let splitGates : List GateSpec :=
      (List.range W).attach.map (fun ⟨j, hj⟩ =>
        ⟨.eq3, [xs[j]'(List.mem_range.mp hj), leftBus[j]'(hl_len.symm ▸ List.mem_range.mp hj),
          rightBus[j]'(hr_len.symm ▸ List.mem_range.mp hj)]⟩)
    let s3 := s2.addGates splitGates
      (by intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)
      (by
        intro g hg w hw
        rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact lt_of_lt_of_le (hxs _ (List.getElem_mem _)) (by change s.nWires ≤ s.nWires + W + W; omega)
        · exact hl_lt _ (List.getElem_mem _)
        · exact hr_lt _ (List.getElem_mem _))
    let tail := fanoutTreeGadget (c + 1) s3 rightBus hr_lt
    (leftBus :: tail.1, tail.2)

theorem fanoutTreeGadget_spec :
    ∀ (c : ℕ) (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires),
      let res := fanoutTreeGadget c s xs hxs
      res.1.length = c ∧
      (∀ ys ∈ res.1, ys.length = xs.length ∧ ∀ w ∈ ys, w < res.2.nWires) ∧
      res.2.edgeCount ≤ s.edgeCount + 3 * c * xs.length ∧
      res.2.maxGateArity ≤ max s.maxGateArity 3 ∧
      s.nWires ≤ res.2.nWires ∧
      ∃ gs, res.2.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val → ∀ ys ∈ res.1, ys.map val = xs.map val) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.2.nWires, v₁ i = v₂ i) := by
  intro c
  induction c with
  | zero =>
    intro s xs hxs
    refine ⟨rfl, (fun _ h => by cases h), by simp [fanoutTreeGadget],
      by simp [fanoutTreeGadget], le_rfl, [], by simp [fanoutTreeGadget],
      (fun _ h => by cases h), (fun val => ⟨val, fun _ _ => rfl, fun _ h => by cases h⟩),
      (fun _ _ _ h => by cases h), (fun v₁ v₂ heq _ _ i hi => heq i hi)⟩
  | succ c ih =>
    cases c with
    | zero =>
      intro s xs hxs
      dsimp only [fanoutTreeGadget]
      set ys := (s.allocBus xs.length).1
      set s1 := (s.allocBus xs.length).2
      have hlen : xs.length = ys.length := (allocBus_length xs.length s).symm
      have heq := eqBusGadget_spec s1 xs ys hlen
        (fun w hw => lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _))
        (fun w hw => (allocBus_bounds xs.length s w hw).2)
      rcases heq.1 with ⟨hw12, gs, hgs, hind, hex, huniq⟩
      refine ⟨rfl, ?_, ?_, ?_, le_trans (Nat.le_add_right _ _) hw12, gs, hgs, hind, ?_, ?_, ?_⟩
      · intro b hb; rw [List.mem_singleton] at hb; subst hb
        exact ⟨hlen.symm, fun w hw => lt_of_lt_of_le (allocBus_bounds xs.length s w hw).2 hw12⟩
      · rw [heq.2.1, allocBus_edgeCount]; omega
      · have := heq.2.2; rw [allocBus_maxGateArity] at this
        exact le_trans this (max_le (le_max_left _ _) (le_trans (by decide : 2 ≤ 3) (le_max_right _ _)))
      · intro val
        let v1 : ℕ → Bool := fun i =>
          if i < s.nWires then val i
          else if h : i - s.nWires < xs.length then val (xs[i - s.nWires]'h) else false
        have hv1_old : ∀ i < s.nWires, v1 i = val i := fun i hi => by simp [v1, hi]
        have hmap : xs.map v1 = ys.map v1 := by
          apply List.ext_getElem
          · simp [hlen]
          · intro j hj1 hj2
            have hjW : j < xs.length := by simpa using hj1
            simp only [List.getElem_map]
            rw [hv1_old _ (hxs _ (List.getElem_mem hjW)), allocBus_getElem xs.length s j hjW]
            simp [v1, hjW]
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex v1).mp hmap
        exact ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv1_old i hi), hv2_sat⟩
      · intro val hsat b hb
        rw [List.mem_singleton] at hb; subst hb
        exact ((hex val).mpr ⟨val, fun _ _ => rfl, hsat⟩).symm
      · intro v₁ v₂ heq' hsat1 hsat2 i hi
        have h1 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
        have h2 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
        have h12 : ∀ j < s1.nWires, v₁ j = v₂ j := by
          intro j hj
          by_cases hj0 : j < s.nWires
          · exact heq' j hj0
          · have hjW : j - s.nWires < xs.length := by change j < s.nWires + xs.length at hj; omega
            have hj_eq : j = ys[j - s.nWires]'(by omega) := by
              rw [allocBus_getElem xs.length s (j - s.nWires) hjW]; omega
            rw [hj_eq]
            have hm1 := congrArg (fun l => l[j - s.nWires]?) h1
            have hm2 := congrArg (fun l => l[j - s.nWires]?) h2
            simp only [List.getElem?_map, List.getElem?_eq_getElem hjW,
              List.getElem?_eq_getElem (hlen ▸ hjW), Option.map_some, Option.some.injEq] at hm1 hm2
            rw [← hm1, ← hm2, heq' _ (hxs _ (List.getElem_mem hjW))]
        exact huniq v₁ v₂ h12 hsat1 hsat2 i hi
    | succ c =>
      intro s xs hxs
      dsimp only [fanoutTreeGadget]
      set W := xs.length
      set leftBus := (s.allocBus W).1
      set s1 := (s.allocBus W).2
      set rightBus := (s1.allocBus W).1
      set s2 := (s1.allocBus W).2
      have hl_len : leftBus.length = W := allocBus_length W s
      have hr_len : rightBus.length = W := allocBus_length W s1
      have hl_lt : ∀ w ∈ leftBus, w < s2.nWires := fun w hw =>
        lt_of_lt_of_le (allocBus_bounds W s w hw).2 (Nat.le_add_right _ _)
      have hr_lt : ∀ w ∈ rightBus, w < s2.nWires := fun w hw =>
        (allocBus_bounds W s1 w hw).2
      set splitGates : List GateSpec :=
        (List.range W).attach.map (fun ⟨j, hj⟩ =>
          ⟨.eq3, [xs[j]'(List.mem_range.mp hj), leftBus[j]'(hl_len.symm ▸ List.mem_range.mp hj),
            rightBus[j]'(hr_len.symm ▸ List.mem_range.mp hj)]⟩)
      set s3 := s2.addGates splitGates
        (by intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)
        (by
          intro g hg w hw
          rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact lt_of_lt_of_le (hxs _ (List.getElem_mem _)) (by change s.nWires ≤ s.nWires + W + W; omega)
          · exact hl_lt _ (List.getElem_mem _)
          · exact hr_lt _ (List.getElem_mem _))
      have hrec := ih s3 rightBus hr_lt
      rcases hrec with ⟨hlen_rec, hmem_rec, hedge_rec, harity_rec, hw_rec, g2, hg2, hind2, hex2, heq2, huniq2⟩
      have hsplit_len : (splitGates.map (fun g => g.wires.length)).sum = 3 * W := by
        have hr : splitGates.map (fun g => g.wires.length) = List.replicate W 3 := by
          apply List.ext_getElem
          · simp [splitGates]
          · intro i hi1 hi2; simp [splitGates]
        rw [hr, List.sum_replicate, smul_eq_mul, mul_comm]
      have hsplit_sat_iff : ∀ val, GatesSat splitGates val ↔
          leftBus.map val = xs.map val ∧ rightBus.map val = xs.map val := by
        intro val
        constructor
        · intro hsat
          have hbit : ∀ (j : ℕ) (hj : j < W),
              val (leftBus[j]'(by omega)) = val (xs[j]'hj) ∧
              val (rightBus[j]'(by omega)) = val (xs[j]'hj) := by
            intro j hj
            have h := hsat _ (List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩)
            simp only [List.map_cons, List.map_nil, gatePred] at h
            exact ⟨h.1.symm, (h.1.trans h.2).symm⟩
          constructor <;> (apply List.ext_getElem; · simp [hl_len, hr_len, W])
          · intro j hj1 hj2; simp only [List.getElem_map]; exact (hbit j (by simpa [hl_len] using hj1)).1
          · intro j hj1 hj2; simp only [List.getElem_map]; exact (hbit j (by simpa [hr_len] using hj1)).2
        · rintro ⟨hl, hr⟩ g hg
          rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
          have hjW : j < W := List.mem_range.mp hj
          simp only [List.map_cons, List.map_nil, gatePred]
          have h1 := congrArg (fun l => l[j]?) hl
          have h2 := congrArg (fun l => l[j]?) hr
          simp only [List.getElem?_map, List.getElem?_eq_getElem hjW,
            List.getElem?_eq_getElem (show j < leftBus.length by omega),
            List.getElem?_eq_getElem (show j < rightBus.length by omega),
            Option.map_some, Option.some.injEq] at h1 h2
          exact ⟨h1.symm, h1.trans h2.symm⟩
      refine ⟨by exact congrArg (· + 1) hlen_rec, ?_, ?_, ?_, le_trans (by change s.nWires ≤ s.nWires + W + W; omega) hw_rec,
        splitGates ++ g2, by rw [hg2]; simp [s3, addGates, s2, s1, allocBus, List.append_assoc], ?_, ?_, ?_, ?_⟩
      · intro ys hys
        rcases List.mem_cons.mp hys with rfl | htail
        · exact ⟨hl_len, fun w hw => lt_of_lt_of_le (hl_lt w hw) hw_rec⟩
        · have := hmem_rec ys htail
          exact ⟨this.1.trans hr_len, this.2⟩
      · have hs3e : s3.edgeCount = s.edgeCount + 3 * W := by
          simp [s3, addGates_edgeCount, s2, s1, allocBus_edgeCount, hsplit_len]
        rw [hs3e, hr_len] at hedge_rec
        linarith
      · have hs3a : s3.maxGateArity ≤ max s.maxGateArity 3 := by
          apply addGates_maxGateArity_le _ _ _ _
            (by rw [allocBus_maxGateArity, allocBus_maxGateArity]; exact le_max_left _ _)
          intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; exact le_max_right _ _
        exact le_trans harity_rec (max_le hs3a (le_max_right _ _))
      · intro g hg
        rw [List.mem_append] at hg
        rcases hg with h | h
        · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; rfl
        · exact hind2 g h
      · intro val
        let v1 : ℕ → Bool := fun i =>
          if i < s.nWires then val i
          else if i < s.nWires + W then
            if h : i - s.nWires < W then val (xs[i - s.nWires]'h) else false
          else
            if h : i - (s.nWires + W) < W then val (xs[i - (s.nWires + W)]'h) else false
        have hv1_old : ∀ i < s.nWires, v1 i = val i := fun i hi => by simp [v1, hi]
        have hv1_split : GatesSat splitGates v1 := by
          rw [hsplit_sat_iff]
          constructor <;> (apply List.ext_getElem; · simp [hl_len, hr_len, W])
          · intro j hj1 hj2
            have hjW : j < W := by simpa [hl_len] using hj1
            simp only [List.getElem_map]
            rw [hv1_old _ (hxs _ (List.getElem_mem hjW)), allocBus_getElem W s j hjW]
            simp [v1, hjW]
          · intro j hj1 hj2
            have hjW : j < W := by simpa [hr_len] using hj1
            simp only [List.getElem_map]
            have hidx : rightBus[j]'(by omega) = s.nWires + W + j := allocBus_getElem W s1 j hjW
            rw [hv1_old _ (hxs _ (List.getElem_mem hjW)), hidx]
            simp [v1, show ¬ (s.nWires + W + j < s.nWires) by omega,
              show ¬ (s.nWires + W + j < s.nWires + W) by omega, hjW]
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := hex2 v1
        refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi (by change s.nWires ≤ s.nWires + W + W; omega))).trans (hv1_old i hi), ?_⟩
        rw [gatesSat_append]
        refine ⟨fun g hg => ?_, hv2_sat⟩
        have hmap : g.wires.map v2 = g.wires.map v1 :=
          List.map_congr_left (fun w hw => hv2_eq w (s3.hBounds g (by change g ∈ s2.gates ++ splitGates; exact List.mem_append_right _ hg) w hw))
        rw [hmap]; exact hv1_split g hg
      · intro val hsat ys hys
        rw [gatesSat_append] at hsat
        have hlr := (hsplit_sat_iff val).mp hsat.1
        rcases List.mem_cons.mp hys with rfl | htail
        · exact hlr.1
        · exact (heq2 val hsat.2 ys htail).trans hlr.2
      · intro v₁ v₂ heq' hsat1 hsat2 i hi
        rw [gatesSat_append] at hsat1 hsat2
        have hlr1 := (hsplit_sat_iff v₁).mp hsat1.1
        have hlr2 := (hsplit_sat_iff v₂).mp hsat2.1
        have h13 : ∀ j < s3.nWires, v₁ j = v₂ j := by
          intro j hj
          change j < s.nWires + W + W at hj
          by_cases h1 : j < s.nWires
          · exact heq' j h1
          · by_cases h2 : j < s.nWires + W
            · have hjW : j - s.nWires < W := by omega
              have hjeq : j = leftBus[j - s.nWires]'(by omega) := by
                rw [allocBus_getElem W s (j - s.nWires) hjW]; omega
              rw [hjeq]
              have hm1 := congrArg (fun l => l[j - s.nWires]?) hlr1.1
              have hm2 := congrArg (fun l => l[j - s.nWires]?) hlr2.1
              simp only [List.getElem?_map, List.getElem?_eq_getElem hjW,
                List.getElem?_eq_getElem (show j - s.nWires < leftBus.length by omega),
                Option.map_some, Option.some.injEq] at hm1 hm2
              rw [hm1, hm2, heq' _ (hxs _ (List.getElem_mem hjW))]
            · have hjW : j - (s.nWires + W) < W := by omega
              have hjeq : j = rightBus[j - (s.nWires + W)]'(by omega) := by
                rw [allocBus_getElem W s1 (j - (s.nWires + W)) hjW]
                change j = s.nWires + W + (j - (s.nWires + W))
                omega
              rw [hjeq]
              have hm1 := congrArg (fun l => l[j - (s.nWires + W)]?) hlr1.2
              have hm2 := congrArg (fun l => l[j - (s.nWires + W)]?) hlr2.2
              simp only [List.getElem?_map, List.getElem?_eq_getElem hjW,
                List.getElem?_eq_getElem (show j - (s.nWires + W) < rightBus.length by omega),
                Option.map_some, Option.some.injEq] at hm1 hm2
              rw [hm1, hm2, heq' _ (hxs _ (List.getElem_mem hjW))]
        exact huniq2 v₁ v₂ h13 hsat1.2 hsat2.2 i hi


end PrimeDirichletTM2.BTNMath
