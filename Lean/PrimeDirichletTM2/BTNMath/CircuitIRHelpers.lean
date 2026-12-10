import PrimeDirichletTM2.BTNMath.CircuitIR

/-!
# `CircuitDesc` Vertex-Count, Nonemptiness, and Unused-Wire Coverage Helpers

Lightweight helpers bridging `CircuitIR` into `Model.UniformPolyTimeBTNFamTM2`:
- `nWires_le_edgeCount`, `gates_length_le_edgeCount`;
- `normalizeFanout_nWires_le`, `normalizeFanout_gates_length_le`, `normalizeFanout_nonempty`;
- `coverUnusedWires` (appending `⟨.eq2, [w, w]⟩` for any zero-fanout wire `w < D.nWires`,
  preserving `evalWireSum` identically while certifying `AllWiresUsed`).
-/

namespace PrimeDirichletTM2.BTNMath

namespace CircuitDesc

theorem nWires_le_edgeCount (D : CircuitDesc) (hCov : D.AllWiresUsed) :
    D.nWires ≤ D.edgeCount := by
  rw [← D.sum_wireFanout_eq_edgeCount]
  have h1 : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ x ∈ l, 1 ≤ f x) → l.length ≤ (l.map f).sum := by
    intro l f h
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have ha := h a (List.mem_cons_self ..)
      have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
  simpa [List.length_range] using h1 (List.range D.nWires) D.wireFanout
    (fun w hw => hCov w (List.mem_range.mp hw))

theorem gates_length_le_edgeCount (D : CircuitDesc) (hPos : ∀ g ∈ D.gates, 1 ≤ g.wires.length) :
    D.gates.length ≤ D.edgeCount := by
  unfold edgeCount
  have haux : ∀ (gs : List GateSpec), (∀ g ∈ gs, 1 ≤ g.wires.length) →
      gs.length ≤ (gs.map (fun g => g.wires.length)).sum := by
    intro gs h
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hg := h g (List.mem_cons_self ..)
      have hgs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
  exact haux D.gates hPos

theorem normalizeFanout_nWires_eq (D : CircuitDesc) :
    D.normalizeFanout.nWires = D.nWires + D.totalExcessFanout := by
  generalize h : D.totalExcessFanout = d
  induction d using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · rename_i hnone
      have hle := D.findHighFanoutWire_none_iff hnone
      have h0 : D.totalExcessFanout = 0 := by
        unfold totalExcessFanout
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have := (D.maxWireFanout_le_iff 3).mp hle w (List.mem_range.mp hw)
        omega
      omega
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      have h1 := ih _ (by omega) (D.splitWireOnce w hw) rfl
      rw [h1]
      change D.nWires + 1 + (D.splitWireOnce w hw).totalExcessFanout = _
      omega

theorem normalizeFanout_gates_length_eq (D : CircuitDesc) :
    D.normalizeFanout.gates.length = D.gates.length + D.totalExcessFanout := by
  generalize h : D.totalExcessFanout = d
  induction d using Nat.strong_induction_on generalizing D with
  | h d ih =>
    unfold normalizeFanout
    split
    · rename_i hnone
      have hle := D.findHighFanoutWire_none_iff hnone
      have h0 : D.totalExcessFanout = 0 := by
        unfold totalExcessFanout
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have := (D.maxWireFanout_le_iff 3).mp hle w (List.mem_range.mp hw)
        omega
      omega
    · rename_i w hw h4 _
      have hdec := D.splitWireOnce_totalExcessFanout hw h4
      have h1 := ih _ (by omega) (D.splitWireOnce w hw) rfl
      rw [h1]
      have hgl : (D.splitWireOnce w hw).gates.length = D.gates.length + 1 := by
        simp [splitWireOnce, rewriteGatesFromThird_length]
      rw [hgl]
      omega

theorem totalExcessFanout_le_edgeCount (D : CircuitDesc) :
    D.totalExcessFanout ≤ D.edgeCount := by
  have h1 := D.normalizeFanout_edgeCount_eq
  have h2 := D.normalizeFanout_edgeCount_le
  omega

theorem normalizeFanout_nWires_le (D : CircuitDesc) :
    D.normalizeFanout.nWires ≤ D.nWires + D.edgeCount := by
  rw [D.normalizeFanout_nWires_eq]
  have := D.totalExcessFanout_le_edgeCount
  omega

theorem normalizeFanout_gates_length_le (D : CircuitDesc) :
    D.normalizeFanout.gates.length ≤ D.gates.length + D.edgeCount := by
  rw [D.normalizeFanout_gates_length_eq]
  have := D.totalExcessFanout_le_edgeCount
  omega

theorem normalizeFanout_nonempty (D : CircuitDesc) (h : 0 < D.nWires ∨ 0 < D.gates.length) :
    0 < (D.normalizeFanout.toConcreteBTN).nL + (D.normalizeFanout.toConcreteBTN).nR := by
  change 0 < D.normalizeFanout.nWires + D.normalizeFanout.gates.length
  rw [D.normalizeFanout_nWires_eq, D.normalizeFanout_gates_length_eq]
  omega

/-- Append a trivial self-equality gate `⟨.eq2, [w, w]⟩` for every wire `w < D.nWires` with zero
fanout, guaranteeing `AllWiresUsed` while preserving `evalWireSum` identically. -/
def coverUnusedWires (D : CircuitDesc) : CircuitDesc where
  P := D.P
  nWires := D.nWires
  gates := D.gates ++
    ((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).map
      (fun w => ⟨.eq2, [w, w]⟩)
  hArity := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact D.hArity g hg
    · rcases List.mem_map.mp hg with ⟨w, _, rfl⟩
      rfl
  hBounds := by
    intro g hg w hw
    rcases List.mem_append.mp hg with hg | hg
    · exact D.hBounds g hg w hw
    · rcases List.mem_map.mp hg with ⟨u, hu, rfl⟩
      have hu' : u < D.nWires := List.mem_range.mp (List.mem_filter.mp hu).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact hu'

theorem coverUnusedWires_allWiresUsed (D : CircuitDesc) :
    (D.coverUnusedWires).AllWiresUsed := by
  intro w hw
  unfold wireFanout coverUnusedWires
  rw [List.map_append, List.sum_append]
  by_cases h0 : D.wireFanout w = 0
  · have hmem : (⟨.eq2, [w, w]⟩ : GateSpec) ∈
        ((List.range D.nWires).filter (fun u => decide (D.wireFanout u = 0))).map
          (fun u => ⟨.eq2, [u, u]⟩) :=
      List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, decide_eq_true h0⟩, rfl⟩
    have hle : ([w, w].count w) ≤
        ((((List.range D.nWires).filter (fun u => decide (D.wireFanout u = 0))).map
          (fun u => GateSpec.mk .eq2 [u, u])).map (fun g => g.wires.count w)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨GateSpec.mk .eq2 [w, w], hmem, rfl⟩)
    have hcnt : ([w, w] : List ℕ).count w = 2 := by simp
    omega
  · change 1 ≤ D.wireFanout w + _
    omega

theorem coverUnusedWires_evalWireSum (D : CircuitDesc) :
    (D.coverUnusedWires).evalWireSum = D.evalWireSum := by
  unfold evalWireSum
  apply Finset.sum_congr rfl
  intro x _
  let extra : List GateSpec :=
    ((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).map
      (fun w => GateSpec.mk .eq2 [w, w])
  have hgates : D.coverUnusedWires.gates = D.gates ++ extra := rfl
  have hlen : D.coverUnusedWires.gates.length = D.gates.length + extra.length := by
    rw [hgates, List.length_append]
  let lhsF : Fin (D.gates.length + extra.length) → ZMod (2 ^ D.P) := fun i =>
    evalGate D.P
      (D.coverUnusedWires.gates.get (i.cast hlen.symm)).kind
      (D.coverUnusedWires.readGate x (i.cast hlen.symm))
  have hcast :
      (∏ g : Fin D.coverUnusedWires.gates.length,
        evalGate D.coverUnusedWires.P (D.coverUnusedWires.gates.get g).kind
          (D.coverUnusedWires.readGate x g)) = ∏ i : Fin (D.gates.length + extra.length), lhsF i := by
    refine Fintype.prod_equiv (finCongr hlen) _ _ (fun g => ?_)
    rfl
  rw [hcast, Fin.prod_univ_add]
  have hL :
      (∏ i : Fin D.gates.length, lhsF (Fin.castAdd extra.length i)) =
      ∏ g : Fin D.gates.length, evalGate D.P (D.gates.get g).kind (D.readGate x g) := by
    apply Finset.prod_congr rfl
    intro i _
    have hget : D.coverUnusedWires.gates.get ((Fin.castAdd extra.length i).cast hlen.symm) =
        D.gates.get i := by
      simp only [List.get_eq_getElem]
      exact List.getElem_append_left i.isLt
    have haux : ∀ (g₁ g₂ : GateSpec)
        (hb₁ : ∀ u ∈ g₁.wires, u < D.coverUnusedWires.nWires)
        (hb₂ : ∀ u ∈ g₂.wires, u < D.nWires),
        g₁ = g₂ →
        evalGate D.P g₁.kind (g₁.wires.attach.map (fun u => x ⟨u.1, hb₁ u.1 u.2⟩)) =
        evalGate D.P g₂.kind (g₂.wires.attach.map (fun u => x ⟨u.1, hb₂ u.1 u.2⟩)) := by
      rintro _ g₂ hb₁ hb₂ rfl; rfl
    exact haux _ _ (D.coverUnusedWires.hBounds _ (List.get_mem _ _))
      (D.hBounds _ (List.get_mem _ _)) hget
  have hR : (∏ j : Fin extra.length, lhsF (Fin.natAdd D.gates.length j)) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    have hget : D.coverUnusedWires.gates.get ((Fin.natAdd D.gates.length j).cast hlen.symm) =
        extra.get j := by
      simp only [List.get_eq_getElem]
      have hge : D.gates.length ≤ D.gates.length + j.val := Nat.le_add_right _ _
      have h1 : (D.gates ++ extra)[D.gates.length + j.val]'(by rw [List.length_append]; omega) =
          extra[j.val] := by
        rw [List.getElem_append_right hge]
        simp
      exact h1
    have hmem : extra.get j ∈ extra := List.get_mem extra j
    rcases List.mem_map.mp hmem with ⟨w, _, hw⟩
    have hg : D.coverUnusedWires.gates.get ((Fin.natAdd D.gates.length j).cast hlen.symm) =
        GateSpec.mk .eq2 [w, w] := hget.trans hw.symm
    have haux : ∀ (g : GateSpec) (hb : ∀ u ∈ g.wires, u < D.coverUnusedWires.nWires),
        g = GateSpec.mk .eq2 [w, w] →
        evalGate D.P g.kind (g.wires.attach.map (fun u => x ⟨u.1, hb u.1 u.2⟩)) = 1 := by
      rintro _ hb rfl
      simp [evalGate]
    exact haux _ (D.coverUnusedWires.hBounds _ (List.get_mem _ _)) hg
  rw [hL, hR, mul_one]

theorem coverUnusedWires_edgeCount_le (D : CircuitDesc) :
    (D.coverUnusedWires).edgeCount ≤ D.edgeCount + 2 * D.nWires := by
  unfold edgeCount coverUnusedWires
  rw [List.map_append, List.sum_append]
  have hlen : (((((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).map
      (fun w => GateSpec.mk .eq2 [w, w])).map (fun g => g.wires.length))).sum =
      2 * ((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).length := by
    rw [List.map_map]
    have hconst : ∀ (l : List ℕ), (l.map (fun _ => 2)).sum = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp; omega
    exact hconst _
  have hfilt : ((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).length ≤ D.nWires :=
    le_trans (List.length_filter_le _ _) (by simp)
  change D.edgeCount + (((((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).map
      (fun w => GateSpec.mk .eq2 [w, w])).map (fun g => g.wires.length))).sum ≤ D.edgeCount + 2 * D.nWires
  omega

theorem coverUnusedWires_gates_length_le (D : CircuitDesc) :
    (D.coverUnusedWires).gates.length ≤ D.gates.length + D.nWires := by
  simp only [coverUnusedWires, List.length_append, List.length_map]
  have hfilt : ((List.range D.nWires).filter (fun w => decide (D.wireFanout w = 0))).length ≤ D.nWires :=
    le_trans (List.length_filter_le _ _) (by simp)
  omega

theorem coverUnusedWires_maxGateArity_le (D : CircuitDesc) :
    (D.coverUnusedWires).maxGateArity ≤ max 2 D.maxGateArity := by
  unfold maxGateArity coverUnusedWires
  rw [List.foldl_append]
  have hstep : ∀ (l : List GateSpec) (acc : ℕ),
      (∀ g ∈ l, g.wires.length ≤ 2) →
      l.foldl (fun a g => max a g.wires.length) acc ≤ max 2 acc := by
    intro l acc hl
    induction l generalizing acc with
    | nil => exact le_max_right _ _
    | cons g gs ih =>
      simp only [List.foldl_cons]
      have hg := hl g (List.mem_cons_self ..)
      have hrest := ih (max acc g.wires.length) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  exact hstep _ _ (fun g hg => by rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; simp)

end CircuitDesc

end PrimeDirichletTM2.BTNMath
