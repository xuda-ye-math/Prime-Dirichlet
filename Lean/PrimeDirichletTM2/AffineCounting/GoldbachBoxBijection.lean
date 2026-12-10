import PrimeDirichletTM2.AffineCounting.GoldbachBoxSpec
import PrimeDirichletTM2.AffineCounting.CoupledBoxBijection

/-!
# Goldbach `r = 2` Exact Bijections, Weighted-Sum Transfer & Support Bounds (`GoldbachBoxBijection`)

Proves the exact witness bijections, indicator certificates, weighted-sum transfers, and support
cardinality bounds for both Goldbach `r = 2` BTN circuit families from `GoldbachBoxSpec`:
1. Empty-subset (`I = ∅`, `Σ_∅`):
   - `goldbachEmptyCircuitState_extends`, `goldbachEmptyCircuitDesc_isIndicator`,
   - `goldbachEmptySet` and `goldbachEmptyCircuitDesc_evalWireSum`.
2. Non-empty dyadic-box (`I ≠ ∅`, `Σ_I`):
   - `IsGoldbachCoordBox`, `IsGoldbachBoxWitness`, `goldbachBoxWitnesses`,
   - `goldbachBoxCircuitState_extends`, `goldbachBoxCircuitDesc_isIndicator`,
   - **`goldbachBox_baseSupport_sum_eq`** (matching `MertensBoxCircuitTM2.mertensBox_baseSupport_sum_eq`),
   - **`goldbachBox_bijection_and_support_card`**:
     `|baseSupport| = |goldbachBoxWitnesses a| ≤ 2^((2 * |I| + 1) * M') ≤ 2^(5 * M') ≤ 2^(6 * M')`
     and `(goldbachBoxCircuitDesc a).evalWireSum.val = (goldbachBoxWitnesses a).card`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

private lemma mem_baseSupport_iff_gatesSat_g {D : CircuitDesc} {w : Fin D.nWires → Bool} :
    w ∈ baseSupport D ↔ GatesSat D.gates (extendWire D w) := by
  unfold baseSupport GatesSat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h g hg
    obtain ⟨i, rfl⟩ := List.get_of_mem hg
    have hi := h i; rwa [CircuitDesc.readGate_eq_map] at hi
  · intro h i
    rw [CircuitDesc.readGate_eq_map]; exact h (D.gates.get i) (List.get_mem _ _)

private lemma evalWireSum_eq_baseSupport_card_g {D : CircuitDesc} (hInd : D.IsIndicator) :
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

private lemma nat_pow_inj_of_pos_g {j y₁ y₂ : ℕ} (hj : 1 ≤ j) (h : y₁ ^ j = y₂ ^ j) : y₁ = y₂ := by
  rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
  · exact heq
  · exact absurd h.symm (ne_of_lt (Nat.pow_lt_pow_left hgt (by omega)))

private lemma busVal_of_testBit_fn_g {M' : ℕ} (hMpos : 0 < M') (f : ℕ → ℕ)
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

/-! ## Section 1: Goldbach Empty-Subset (`I = ∅`, `Σ_∅`) Exact Bijection & Contraction -/

/-- Exact set counted by Goldbach `Σ_∅`: `n₁ ∈ [2, x.N₀]` with `n₁ = y₁^{j₁}` and `x.N - n₁ = y₂^{j₂}`
for some `y₁, y₂ ≥ 4`. -/
noncomputable def goldbachEmptySet (x : GoldbachPrefixInput) (j₁ j₂ : ℕ) : Finset ℕ :=
  (Finset.Icc 2 x.N₀).filter (fun n₁ =>
    (∃ y₁ : ℕ, 4 ≤ y₁ ∧ n₁ = y₁ ^ j₁) ∧ (∃ y₂ : ℕ, 4 ≤ y₂ ∧ x.N - n₁ = y₂ ^ j₂))

theorem goldbachEmptyCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) :
    ExtendsUniquely (initBusState 4 a.M') (goldbachEmptyCircuitState a) (fun val =>
      2 ≤ busVal (busAt a.M' 0) val ∧ busVal (busAt a.M' 0) val ≤ a.x.N₀ ∧
      busVal (busAt a.M' 0) val + busVal (busAt a.M' 1) val = a.x.N ∧
      4 ≤ busVal (busAt a.M' 2) val ∧ busVal (busAt a.M' 2) val ≤ a.x.N ∧
      4 ≤ busVal (busAt a.M' 3) val ∧ busVal (busAt a.M' 3) val ≤ a.x.N ∧
      busVal (busAt a.M' 2) val ^ a.j₁ = busVal (busAt a.M' 0) val ∧
      busVal (busAt a.M' 3) val ^ a.j₂ = busVal (busAt a.M' 1) val) := by
  have hNlt : a.x.N < 2 ^ a.M' :=
    lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow a.x)
      (Nat.pow_le_pow_right (by decide) (by have := a.hM'_x; omega))
  exact goldbachBaseStage_extends hL (initBusState 4 a.M') a.x.N a.x.N₀ a.j₁ a.j₂ a.M' hNlt
    a.hj1_lo a.hj2_lo (by have := goldbachPrefixInput_M_ge_3 a.x; have := a.hM'_x; omega)
    (by have := a.hj1_hi; have := a.hM'_x; omega) (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))

lemma goldbachEmptyCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) :
    (goldbachEmptyCircuitDesc a).IsIndicator := by
  rcases goldbachEmptyCircuitState_extends hL a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (goldbachEmptyCircuitDesc a).gates = gs := by
    change (goldbachEmptyCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg; exact hind g hg

/-- Exact contraction identity for Goldbach `Σ_∅`:
`(goldbachEmptyCircuitDesc a).evalWireSum.val = (goldbachEmptySet a.x a.j₁ a.j₂).card`. -/
theorem goldbachEmptyCircuitDesc_evalWireSum (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachEmptyInstance M₀) :
    (goldbachEmptyCircuitDesc a).evalWireSum.val = (goldbachEmptySet a.x a.j₁ a.j₂).card := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hNlt : a.x.N < 2 ^ a.M' :=
    lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow a.x)
      (Nat.pow_le_pow_right (by decide) (by have := a.hM'_x; omega))
  have hExt := goldbachEmptyCircuitState_extends hL a
  have hnw : 4 * a.M' ≤ (goldbachEmptyCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (goldbachEmptyCircuitDesc a).gates = gs := by
    change (goldbachEmptyCircuitState a).gates = gs; rw [hgs]; rfl
  set D := goldbachEmptyCircuitDesc a
  have hCardEq : (baseSupport D).card = (goldbachEmptySet a.x a.j₁ a.j₂).card := by
    apply Finset.card_bij (fun w _ => busVal (busAt a.M' 0) (extendWire D w))
    · intro w hw
      rw [mem_baseSupport_iff_gatesSat_g, hgs_eq] at hw
      rcases (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩ with
        ⟨hn1_lo, hn1_hi, hsum, hy1_lo, _, hy2_lo, _, hp1, hp2⟩
      simp only [goldbachEmptySet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1_lo, hn1_hi⟩, ⟨busVal (busAt a.M' 2) (extendWire D w), hy1_lo, hp1.symm⟩,
        ⟨busVal (busAt a.M' 3) (extendWire D w), hy2_lo, by omega⟩⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      rw [mem_baseSupport_iff_gatesSat_g, hgs_eq] at hw₁ hw₂
      rcases (hex (extendWire D w₁)).mpr ⟨extendWire D w₁, fun _ _ => rfl, hw₁⟩ with
        ⟨_, _, hsum1, _, _, _, _, hp1_1, hp2_1⟩
      rcases (hex (extendWire D w₂)).mpr ⟨extendWire D w₂, fun _ _ => rfl, hw₂⟩ with
        ⟨_, _, hsum2, _, _, _, _, hp1_2, hp2_2⟩
      have hn2Eq : busVal (busAt a.M' 1) (extendWire D w₁) = busVal (busAt a.M' 1) (extendWire D w₂) := by omega
      have hy1Eq : busVal (busAt a.M' 2) (extendWire D w₁) = busVal (busAt a.M' 2) (extendWire D w₂) :=
        nat_pow_inj_of_pos_g a.hj1_lo (by rw [hp1_1, hp1_2, hEq])
      have hy2Eq : busVal (busAt a.M' 3) (extendWire D w₁) = busVal (busAt a.M' 3) (extendWire D w₂) :=
        nat_pow_inj_of_pos_g a.hj2_lo (by rw [hp2_1, hp2_2, hn2Eq])
      have heq0 : ∀ i < 4 * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
        let b := i / a.M'; let rem := i % a.M'
        have hb : b < 4 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
        have hrem : rem < a.M' := Nat.mod_lt i hMpos
        have hir : b * a.M' + rem = i := by dsimp only [b, rem]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
        have hbus : busVal (busAt a.M' b) (extendWire D w₁) = busVal (busAt a.M' b) (extendWire D w₂) := by
          match b with
          | 0 => exact hEq
          | 1 => exact hn2Eq
          | 2 => exact hy1Eq
          | 3 => exact hy2Eq
          | n + 4 => omega
        unfold extendWire at hbus
        rw [busVal_busAt_of_fn hnw hb w₁, busVal_busAt_of_fn hnw hb w₂] at hbus
        have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨rem, hrem⟩
        have hilt : i < D.nWires := lt_of_lt_of_le hi hnw
        have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
        have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
        rw [h1, h2]; exact hbit
      funext ⟨i, hi⟩
      simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq0 hw₁ hw₂ i hi
    · intro n₁ hn₁
      simp only [goldbachEmptySet, Finset.mem_filter, Finset.mem_Icc] at hn₁
      rcases hn₁ with ⟨⟨hn1_lo, hn1_hi⟩, ⟨y₁, hy1_4, hy1_eq⟩, ⟨y₂, hy2_4, hy2_eq⟩⟩
      have hN0_le : a.x.N₀ ≤ a.x.N := le_trans a.x.hN₀_hi (Nat.div_le_self a.x.N 2)
      have hn1_lt : n₁ < 2 ^ a.M' := lt_of_le_of_lt (le_trans hn1_hi hN0_le) hNlt
      have hn2_lt : a.x.N - n₁ < 2 ^ a.M' := lt_of_le_of_lt (Nat.sub_le _ _) hNlt
      have hy1_leN : y₁ ≤ a.x.N :=
        le_trans (le_trans (Nat.le_self_pow (n := a.j₁) (by have := a.hj1_lo; omega) y₁) (le_of_eq hy1_eq.symm))
          (le_trans hn1_hi hN0_le)
      have hy2_leN : y₂ ≤ a.x.N :=
        le_trans (le_trans (Nat.le_self_pow (n := a.j₂) (by have := a.hj2_lo; omega) y₂) (le_of_eq hy2_eq.symm))
          (Nat.sub_le _ _)
      let f : ℕ → ℕ := fun b => match b with | 0 => n₁ | 1 => a.x.N - n₁ | 2 => y₁ | 3 => y₂ | _ => 0
      let v0 : ℕ → Bool := fun i => (f (i / a.M')).testBit (i % a.M')
      have hb0 : busVal (busAt a.M' 0) v0 = n₁ := busVal_of_testBit_fn_g hMpos f 0 hn1_lt
      have hb1 : busVal (busAt a.M' 1) v0 = a.x.N - n₁ := busVal_of_testBit_fn_g hMpos f 1 hn2_lt
      have hb2 : busVal (busAt a.M' 2) v0 = y₁ := busVal_of_testBit_fn_g hMpos f 2 (lt_of_le_of_lt hy1_leN hNlt)
      have hb3 : busVal (busAt a.M' 3) v0 = y₂ := busVal_of_testBit_fn_g hMpos f 3 (lt_of_le_of_lt hy2_leN hNlt)
      obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp (by
        dsimp only; rw [hb0, hb1, hb2, hb3]
        exact ⟨hn1_lo, hn1_hi, by omega, hy1_4, hy1_leN, hy2_4, hy2_leN, hy1_eq.symm, hy2_eq.symm⟩)
      let w : Fin D.nWires → Bool := fun i => v' i.val
      have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
      refine ⟨w, ?_, ?_⟩
      · rw [mem_baseSupport_iff_gatesSat_g, hgs_eq]
        intro g hg
        have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
          List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
        rw [hmap]; exact hv'_sat g hg
      · have hbus0 : busVal (busAt a.M' 0) (extendWire D w) = busVal (busAt a.M' 0) v0 :=
          busVal_congr (fun i hi => by
            have hi0 := busAt_bounds (k := 4) (b := 0) (by decide) i hi
            rw [hext_eq i (lt_of_lt_of_le hi0 hnw), hv'_eq i hi0])
        rw [hbus0, hb0]
  have hsum := evalWireSum_eq_baseSupport_card_g (goldbachEmptyCircuitDesc_isIndicator hL a)
  have hltP : (goldbachEmptySet a.x a.j₁ a.j₂).card < 2 ^ D.P := by
    have hcard_le : (goldbachEmptySet a.x a.j₁ a.j₂).card ≤ a.x.N := by
      calc _ ≤ (Finset.Icc 2 a.x.N₀).card := Finset.card_filter_le _ _
        _ ≤ a.x.N₀ := by rw [Nat.card_Icc]; omega
        _ ≤ a.x.N := le_trans a.x.hN₀_hi (Nat.div_le_self a.x.N 2)
    have hlt2 : 2 ^ a.M' < 2 ^ (2 * a.M') := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_trans (lt_of_le_of_lt hcard_le hNlt) hlt2
  rw [hsum, hCardEq]
  exact ZMod.val_natCast_of_lt hltP

/-! ## Section 2: Goldbach Dyadic-Box (`I ≠ ∅`, `Σ_I`) Bijection, Weighted Sum & Support Bound -/

/-- Per-coordinate box admissibility predicate for Goldbach `r = 2`. -/
def IsGoldbachCoordBox (N : ℕ) (mask : Bool) (ℓd ℓm ℓy : ℕ) (c : CoordTuple) : Prop :=
  let d := c.1; let h := c.2.1; let m := c.2.2.1
  let y := c.2.2.2.1; let u := c.2.2.2.2.1; let v := c.2.2.2.2.2
  if mask = true then
    2 ≤ d ∧ d ≤ N ∧ 2 ^ ℓd ≤ d ∧ d < 2 ^ (ℓd + 1) ∧
    2 ≤ m ∧ m ≤ N ∧ 2 ^ ℓm ≤ m ∧ m < 2 ^ (ℓm + 1) ∧
    2 ^ ℓy ≤ y ∧ y < 2 ^ (ℓy + 1) ∧ d * m = y ∧
    1 ≤ h ∧ h < d ∧ 1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1
  else d = 0 ∧ h = 0 ∧ m = 0 ∧ u = 0 ∧ v = 0

/-- Exact admissible witness predicate for a Goldbach dyadic box `D_I(ℓ)`. -/
def IsGoldbachBoxWitness {M₀ : ℕ} (a : GoldbachBoxInstance M₀)
    (n₁ n₂ : ℕ) (c₁ c₂ : CoordTuple) : Prop :=
  2 ≤ n₁ ∧ n₁ ≤ a.x.N₀ ∧ n₁ + n₂ = a.x.N ∧
  4 ≤ c₁.2.2.2.1 ∧ c₁.2.2.2.1 ≤ a.x.N ∧ c₁.2.2.2.1 ^ a.j₁ = n₁ ∧
  4 ≤ c₂.2.2.2.1 ∧ c₂.2.2.2.1 ≤ a.x.N ∧ c₂.2.2.2.1 ^ a.j₂ = n₂ ∧
  IsGoldbachCoordBox a.x.N a.mask₁ a.ℓd₁ a.ℓm₁ a.ℓy₁ c₁ ∧
  IsGoldbachCoordBox a.x.N a.mask₂ a.ℓd₂ a.ℓm₂ a.ℓy₂ c₂

/-- Finite set of admissible witnesses `((n₁, n₂), (c₁, c₂))` in the Goldbach dyadic box `D_I(ℓ)`. -/
noncomputable def goldbachBoxWitnesses {M₀ : ℕ} (a : GoldbachBoxInstance M₀) :
    Finset ((ℕ × ℕ) × (CoordTuple × CoordTuple)) :=
  let R := Finset.range (2 ^ a.M')
  let R6 : Finset CoordTuple := R ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R
  ((R ×ˢ R) ×ˢ (R6 ×ˢ R6)).filter (fun t => IsGoldbachBoxWitness a t.1.1 t.1.2 t.2.1 t.2.2)

theorem goldbachBoxCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    ExtendsUniquely (initBusState 14 a.M') (goldbachBoxCircuitState a) (fun val =>
      IsGoldbachBoxWitness a (busVal (busAt a.M' 0) val) (busVal (busAt a.M' 1) val)
        (busVal (busAt a.M' 2) val, busVal (busAt a.M' 3) val, busVal (busAt a.M' 4) val,
         busVal (busAt a.M' 5) val, busVal (busAt a.M' 6) val, busVal (busAt a.M' 7) val)
        (busVal (busAt a.M' 8) val, busVal (busAt a.M' 9) val, busVal (busAt a.M' 10) val,
         busVal (busAt a.M' 11) val, busVal (busAt a.M' 12) val, busVal (busAt a.M' 13) val)) := by
  have hM2 : 2 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
  have hNlt : a.x.N < 2 ^ a.M' :=
    lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow a.x)
      (Nat.pow_le_pow_right (by decide) (by have := a.hM'_x; omega))
  unfold goldbachBoxCircuitState; dsimp only
  set s0 := initBusState 14 a.M'
  have h01 := goldbachBaseStage_extends hL s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' hNlt
    a.hj1_lo a.hj2_lo hM2 (by have := a.hj1_hi; have := a.hM'_x; omega)
    (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 5) (busAt a.M' 11)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 5) (busAt_length a.M' 11)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  set s1 := goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hb1 : ∀ b < 14, ∀ w ∈ busAt a.M' b, w < s1.nWires := fun b hb w hw =>
    lt_of_lt_of_le (busAt_bounds (k := 14) hb w hw) h01.1
  set s2 := if a.mask₁ then
      coordBoxStage s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
        (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
    else
      coordInactiveStage s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
  have h12 : ExtendsUniquely s1 s2 (fun val =>
      IsGoldbachCoordBox a.x.N a.mask₁ a.ℓd₁ a.ℓm₁ a.ℓy₁
        (busVal (busAt a.M' 2) val, busVal (busAt a.M' 3) val, busVal (busAt a.M' 4) val,
         busVal (busAt a.M' 5) val, busVal (busAt a.M' 6) val, busVal (busAt a.M' 7) val)) := by
    dsimp only [s2]; by_cases hm : a.mask₁ = true
    · simp only [hm, ↓reduceIte]
      rcases coordBoxStage_extends hL s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ hM2
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
        (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide)) with
        ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
      rw [← hex val]; unfold IsGoldbachCoordBox; simp only [↓reduceIte]; constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by omega, h13, h14, by omega, h15, h16, h17⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h13, h14, _, h15, h16, h17⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    · have hmf : a.mask₁ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      rcases coordInactiveStage_extends s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide)) with
        ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
      rw [← hex val]; unfold IsGoldbachCoordBox; simp only [Bool.false_eq_true, ↓reduceIte]
  have h02 := h01.trans h12 (fun v₁ v₂ heq => by
    have hb : ∀ b < 14, busVal (busAt a.M' b) v₁ = busVal (busAt a.M' b) v₂ := fun b hb =>
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 14) hb w hw))
    rw [hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)])
  have hb2 : ∀ b < 14, ∀ w ∈ busAt a.M' b, w < s2.nWires := fun b hb w hw =>
    lt_of_lt_of_le (busAt_bounds (k := 14) hb w hw) h02.1
  have h23 : ExtendsUniquely s2
      (if a.mask₂ then
        coordBoxStage s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂
          (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
          (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
          (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
          (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide))
          (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
      else
        coordInactiveStage s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
          (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide)))
      (fun val =>
        IsGoldbachCoordBox a.x.N a.mask₂ a.ℓd₂ a.ℓm₂ a.ℓy₂
          (busVal (busAt a.M' 8) val, busVal (busAt a.M' 9) val, busVal (busAt a.M' 10) val,
           busVal (busAt a.M' 11) val, busVal (busAt a.M' 12) val, busVal (busAt a.M' 13) val)) := by
    by_cases hm : a.mask₂ = true
    · simp only [hm, ↓reduceIte]
      rcases coordBoxStage_extends hL s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂ hM2
        (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
        (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
        (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide))
        (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide)) with
        ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
      rw [← hex val]; unfold IsGoldbachCoordBox; simp only [↓reduceIte]; constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by omega, h13, h14, by omega, h15, h16, h17⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h13, h14, _, h15, h16, h17⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    · have hmf : a.mask₂ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      rcases coordInactiveStage_extends s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide)) with
        ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
      rw [← hex val]; unfold IsGoldbachCoordBox; simp only [Bool.false_eq_true, ↓reduceIte]
  have h03 := h02.trans h23 (fun v₁ v₂ heq => by
    have hb : ∀ b < 14, busVal (busAt a.M' b) v₁ = busVal (busAt a.M' b) v₂ := fun b hb =>
      busVal_congr (fun w hw => heq w (busAt_bounds (k := 14) hb w hw))
    rw [hb 8 (by omega), hb 9 (by omega), hb 10 (by omega), hb 11 (by omega), hb 12 (by omega), hb 13 (by omega)])
  rcases h03 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; unfold IsGoldbachBoxWitness; dsimp only; tauto

lemma goldbachBoxCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    (goldbachBoxCircuitDesc a).IsIndicator := by
  rcases goldbachBoxCircuitState_extends hL hM₀ a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (goldbachBoxCircuitDesc a).gates = gs := by
    change (goldbachBoxCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg; exact hind g hg

/-- Exact weighted-sum transfer between `baseSupport (goldbachBoxCircuitDesc a)` and
`goldbachBoxWitnesses a` for any complex weight function `F` of `(d₁, h₁, m₁, y₁)` and `(d₂, h₂, m₂, y₂)`
(matching `MertensBoxCircuitTM2.mertensBox_baseSupport_sum_eq`). -/
theorem goldbachBox_baseSupport_sum_eq (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀)
    (F : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → ℂ) :
    ∑ w ∈ baseSupport (goldbachBoxCircuitDesc a),
        F (busVal (busAt a.M' 2) (extendWire (goldbachBoxCircuitDesc a) w),
           busVal (busAt a.M' 3) (extendWire (goldbachBoxCircuitDesc a) w),
           busVal (busAt a.M' 4) (extendWire (goldbachBoxCircuitDesc a) w),
           busVal (busAt a.M' 5) (extendWire (goldbachBoxCircuitDesc a) w))
          (busVal (busAt a.M' 8) (extendWire (goldbachBoxCircuitDesc a) w),
           busVal (busAt a.M' 9) (extendWire (goldbachBoxCircuitDesc a) w),
           busVal (busAt a.M' 10) (extendWire (goldbachBoxCircuitDesc a) w),
           busVal (busAt a.M' 11) (extendWire (goldbachBoxCircuitDesc a) w)) =
      ∑ t ∈ goldbachBoxWitnesses a,
        F (t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2.1)
          (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1) := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hExt := goldbachBoxCircuitState_extends hL hM₀ a
  have hnw : 14 * a.M' ≤ (goldbachBoxCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (goldbachBoxCircuitDesc a).gates = gs := by
    change (goldbachBoxCircuitState a).gates = gs; rw [hgs]; rfl
  set D := goldbachBoxCircuitDesc a
  apply Finset.sum_bij (fun w _ =>
    ((busVal (busAt a.M' 0) (extendWire D w), busVal (busAt a.M' 1) (extendWire D w)),
     ((busVal (busAt a.M' 2) (extendWire D w), busVal (busAt a.M' 3) (extendWire D w),
       busVal (busAt a.M' 4) (extendWire D w), busVal (busAt a.M' 5) (extendWire D w),
       busVal (busAt a.M' 6) (extendWire D w), busVal (busAt a.M' 7) (extendWire D w)),
      (busVal (busAt a.M' 8) (extendWire D w), busVal (busAt a.M' 9) (extendWire D w),
       busVal (busAt a.M' 10) (extendWire D w), busVal (busAt a.M' 11) (extendWire D w),
       busVal (busAt a.M' 12) (extendWire D w), busVal (busAt a.M' 13) (extendWire D w)))))
  · intro w hw
    rw [mem_baseSupport_iff_gatesSat_g, hgs_eq] at hw
    have hW := (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩
    simp only [goldbachBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hlt : ∀ b, busVal (busAt a.M' b) (extendWire D w) < 2 ^ a.M' := fun b => by
      simpa [busAt_length] using busVal_lt (busAt a.M' b) (extendWire D w)
    exact ⟨⟨⟨hlt 0, hlt 1⟩, ⟨⟨hlt 2, hlt 3, hlt 4, hlt 5, hlt 6, hlt 7⟩,
      ⟨hlt 8, hlt 9, hlt 10, hlt 11, hlt 12, hlt 13⟩⟩⟩, hW⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_baseSupport_iff_gatesSat_g, hgs_eq] at hw₁ hw₂
    have heq0 : ∀ i < 14 * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
      let b := i / a.M'; let rem := i % a.M'
      have hb : b < 14 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
      have hrem : rem < a.M' := Nat.mod_lt i hMpos
      have hir : b * a.M' + rem = i := by dsimp only [b, rem]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
      have hbus : busVal (busAt a.M' b) (extendWire D w₁) = busVal (busAt a.M' b) (extendWire D w₂) := by
        match b with
        | 0 => exact congrArg (fun p => p.1.1) hEq
        | 1 => exact congrArg (fun p => p.1.2) hEq
        | 2 => exact congrArg (fun p => p.2.1.1) hEq
        | 3 => exact congrArg (fun p => p.2.1.2.1) hEq
        | 4 => exact congrArg (fun p => p.2.1.2.2.1) hEq
        | 5 => exact congrArg (fun p => p.2.1.2.2.2.1) hEq
        | 6 => exact congrArg (fun p => p.2.1.2.2.2.2.1) hEq
        | 7 => exact congrArg (fun p => p.2.1.2.2.2.2.2) hEq
        | 8 => exact congrArg (fun p => p.2.2.1) hEq
        | 9 => exact congrArg (fun p => p.2.2.2.1) hEq
        | 10 => exact congrArg (fun p => p.2.2.2.2.1) hEq
        | 11 => exact congrArg (fun p => p.2.2.2.2.2.1) hEq
        | 12 => exact congrArg (fun p => p.2.2.2.2.2.2.1) hEq
        | 13 => exact congrArg (fun p => p.2.2.2.2.2.2.2) hEq
        | n + 14 => omega
      unfold extendWire at hbus
      rw [busVal_busAt_of_fn hnw hb w₁, busVal_busAt_of_fn hnw hb w₂] at hbus
      have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨rem, hrem⟩
      have hilt : i < D.nWires := lt_of_lt_of_le hi hnw
      have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
      have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + rem, by omega⟩ := by simp [extendWire, hilt, hir]
      rw [h1, h2]; exact hbit
    funext ⟨i, hi⟩
    simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq0 hw₁ hw₂ i hi
  · rintro ⟨⟨n₁, n₂⟩, ⟨c₁, c₂⟩⟩ ht
    simp only [goldbachBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨⟨hn1L, hn2L⟩, ⟨⟨hd1L, hh1L, hm1L, hy1L, hu1L, hv1L⟩, ⟨hd2L, hh2L, hm2L, hy2L, hu2L, hv2L⟩⟩⟩, hW⟩
    let f : ℕ → ℕ := fun b => match b with
      | 0 => n₁ | 1 => n₂
      | 2 => c₁.1 | 3 => c₁.2.1 | 4 => c₁.2.2.1 | 5 => c₁.2.2.2.1 | 6 => c₁.2.2.2.2.1 | 7 => c₁.2.2.2.2.2
      | 8 => c₂.1 | 9 => c₂.2.1 | 10 => c₂.2.2.1 | 11 => c₂.2.2.2.1 | 12 => c₂.2.2.2.2.1 | 13 => c₂.2.2.2.2.2
      | _ => 0
    let v0 : ℕ → Bool := fun i => (f (i / a.M')).testBit (i % a.M')
    have hb0 : busVal (busAt a.M' 0) v0 = n₁ := busVal_of_testBit_fn_g hMpos f 0 hn1L
    have hb1 : busVal (busAt a.M' 1) v0 = n₂ := busVal_of_testBit_fn_g hMpos f 1 hn2L
    have hb2 : busVal (busAt a.M' 2) v0 = c₁.1 := busVal_of_testBit_fn_g hMpos f 2 hd1L
    have hb3 : busVal (busAt a.M' 3) v0 = c₁.2.1 := busVal_of_testBit_fn_g hMpos f 3 hh1L
    have hb4 : busVal (busAt a.M' 4) v0 = c₁.2.2.1 := busVal_of_testBit_fn_g hMpos f 4 hm1L
    have hb5 : busVal (busAt a.M' 5) v0 = c₁.2.2.2.1 := busVal_of_testBit_fn_g hMpos f 5 hy1L
    have hb6 : busVal (busAt a.M' 6) v0 = c₁.2.2.2.2.1 := busVal_of_testBit_fn_g hMpos f 6 hu1L
    have hb7 : busVal (busAt a.M' 7) v0 = c₁.2.2.2.2.2 := busVal_of_testBit_fn_g hMpos f 7 hv1L
    have hb8 : busVal (busAt a.M' 8) v0 = c₂.1 := busVal_of_testBit_fn_g hMpos f 8 hd2L
    have hb9 : busVal (busAt a.M' 9) v0 = c₂.2.1 := busVal_of_testBit_fn_g hMpos f 9 hh2L
    have hb10 : busVal (busAt a.M' 10) v0 = c₂.2.2.1 := busVal_of_testBit_fn_g hMpos f 10 hm2L
    have hb11 : busVal (busAt a.M' 11) v0 = c₂.2.2.2.1 := busVal_of_testBit_fn_g hMpos f 11 hy2L
    have hb12 : busVal (busAt a.M' 12) v0 = c₂.2.2.2.2.1 := busVal_of_testBit_fn_g hMpos f 12 hu2L
    have hb13 : busVal (busAt a.M' 13) v0 = c₂.2.2.2.2.2 := busVal_of_testBit_fn_g hMpos f 13 hv2L
    obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp (by
      dsimp only; rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]; exact hW)
    let w : Fin D.nWires → Bool := fun i => v' i.val
    have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
    refine ⟨w, ?_, ?_⟩
    · rw [mem_baseSupport_iff_gatesSat_g, hgs_eq]
      intro g hg
      have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
        List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
      rw [hmap]; exact hv'_sat g hg
    · have hbus_w : ∀ b < 14, busVal (busAt a.M' b) (extendWire D w) = busVal (busAt a.M' b) v0 := fun b hb =>
        busVal_congr (fun i hi => by
          have hi0 := busAt_bounds (k := 14) hb i hi
          rw [hext_eq i (lt_of_lt_of_le hi0 hnw), hv'_eq i hi0])
      simp only [hbus_w 0 (by omega), hbus_w 1 (by omega), hbus_w 2 (by omega), hbus_w 3 (by omega),
        hbus_w 4 (by omega), hbus_w 5 (by omega), hbus_w 6 (by omega), hbus_w 7 (by omega),
        hbus_w 8 (by omega), hbus_w 9 (by omega), hbus_w 10 (by omega), hbus_w 11 (by omega),
        hbus_w 12 (by omega), hbus_w 13 (by omega),
        hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · intro _ _; rfl

/-- Exact bijection, support cardinality `|D_I(ℓ)| ≤ 2^((2*|I|+1)*M') ≤ 2^(5*M') ≤ 2^(6*M')`,
and contraction for `goldbachBoxCircuitDesc a`. -/
theorem goldbachBox_bijection_and_support_card (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    (baseSupport (goldbachBoxCircuitDesc a)).card = (goldbachBoxWitnesses a).card ∧
    (baseSupport (goldbachBoxCircuitDesc a)).card ≤ 2 ^ ((2 * goldbachActiveCount a + 1) * a.M') ∧
    (baseSupport (goldbachBoxCircuitDesc a)).card ≤ 2 ^ (5 * a.M') ∧
    (baseSupport (goldbachBoxCircuitDesc a)).card ≤ 2 ^ (6 * a.M') ∧
    (goldbachBoxCircuitDesc a).evalWireSum.val = (goldbachBoxWitnesses a).card := by
  have hCardEq : (baseSupport (goldbachBoxCircuitDesc a)).card = (goldbachBoxWitnesses a).card := by
    have h := goldbachBox_baseSupport_sum_eq hL hM₀ a (fun _ _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
    exact h
  let Active := { b : Bool // (if b then a.mask₂ else a.mask₁) = true }
  let proj : ((ℕ × ℕ) × (CoordTuple × CoordTuple)) → ℕ × (Active → ℕ × ℕ) := fun t =>
    (t.1.1, fun i => if i.val then (t.2.2.1, t.2.2.2.1) else (t.2.1.1, t.2.1.2.1))
  let R := Finset.range (2 ^ a.M')
  let Target : Finset (ℕ × (Active → ℕ × ℕ)) := R ×ˢ Fintype.piFinset (fun _ : Active => R ×ˢ R)
  have hCoordUnique : ∀ {N : ℕ} {mask : Bool} {ℓd ℓm ℓy : ℕ} {c₁ c₂ : CoordTuple},
      c₁.2.2.2.1 = c₂.2.2.2.1 →
      IsGoldbachCoordBox N mask ℓd ℓm ℓy c₁ → IsGoldbachCoordBox N mask ℓd ℓm ℓy c₂ →
      (mask = true → c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1) → c₁ = c₂ := by
    intro N mask ℓd ℓm ℓy c₁ c₂ hyEq hc1 hc2 hdh
    unfold IsGoldbachCoordBox at hc1 hc2
    by_cases hm : mask = true
    · simp only [hm, ↓reduceIte] at hc1 hc2
      rcases hdh hm with ⟨hdEq, hhEq⟩
      rcases hc1 with ⟨hd2, _, _, _, _, _, _, _, _, _, hdm1, hh1, hhd, hu1, hud, hvh, hbz1⟩
      rcases hc2 with ⟨_, _, _, _, _, _, _, _, _, _, hdm2, _, _, hu2, hud2, hvh2, hbz2⟩
      have hmEq : c₁.2.2.1 = c₂.2.2.1 := by
        have hmul : c₁.1 * c₁.2.2.1 = c₁.1 * c₂.2.2.1 := by rw [hdm1, hyEq, ← hdm2, hdEq]
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      rw [← hdEq] at hud2 hbz2; rw [← hhEq] at hvh2 hbz2
      obtain ⟨huEq, hvEq⟩ := bezout_witness_unique hd2 hh1 hhd hu1 hud hvh hbz1 hu2 hud2 hvh2 hbz2
      exact Prod.ext hdEq (Prod.ext hhEq (Prod.ext hmEq (Prod.ext hyEq (Prod.ext huEq hvEq))))
    · have hmf : mask = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      rcases hc1 with ⟨hd1, hh1, hm1, hu1, hv1⟩
      rcases hc2 with ⟨hd2, hh2, hm2, hu2, hv2⟩
      exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext hyEq (Prod.ext (by omega) (by omega)))))
  have hCardBound : (goldbachBoxWitnesses a).card ≤ 2 ^ ((2 * goldbachActiveCount a + 1) * a.M') := by
    have hle : (goldbachBoxWitnesses a).card ≤ Target.card := by
      apply Finset.card_le_card_of_injOn proj
      · intro t ht
        simp only [goldbachBoxWitnesses, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        simp only [Target, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range, proj, R]
        exact ⟨ht.1.1.1, fun i => by cases i.val <;> simp [ht.1.2.1.1, ht.1.2.1.2.1, ht.1.2.2.1, ht.1.2.2.2.1]⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        simp only [goldbachBoxWitnesses, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        rcases ht₁.2 with ⟨_, _, hsum1, _, _, hp1_1, _, _, hp2_1, hc1_1, hc2_1⟩
        rcases ht₂.2 with ⟨_, _, hsum2, _, _, hp1_2, _, _, hp2_2, hc1_2, hc2_2⟩
        have hn1Eq : t₁.1.1 = t₂.1.1 := congrArg (fun p : ℕ × (Active → ℕ × ℕ) => p.1) hEq
        have hn2Eq : t₁.1.2 = t₂.1.2 := by omega
        have hy1Eq : t₁.2.1.2.2.2.1 = t₂.2.1.2.2.2.1 :=
          nat_pow_inj_of_pos_g a.hj1_lo (by rw [hp1_1, hp1_2, hn1Eq])
        have hy2Eq : t₁.2.2.2.2.2.1 = t₂.2.2.2.2.2.1 :=
          nat_pow_inj_of_pos_g a.hj2_lo (by rw [hp2_1, hp2_2, hn2Eq])
        have hc1Eq : t₁.2.1 = t₂.2.1 := hCoordUnique hy1Eq hc1_1 hc1_2 (fun hm => by
          have hi := congrFun (congrArg (fun p : ℕ × (Active → ℕ × ℕ) => p.2) hEq) ⟨false, by simpa using hm⟩
          dsimp only [proj] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi
          exact ⟨congrArg (fun p : ℕ × ℕ => p.1) hi, congrArg (fun p : ℕ × ℕ => p.2) hi⟩)
        have hc2Eq : t₁.2.2 = t₂.2.2 := hCoordUnique hy2Eq hc2_1 hc2_2 (fun hm => by
          have hi := congrFun (congrArg (fun p : ℕ × (Active → ℕ × ℕ) => p.2) hEq) ⟨true, by simpa using hm⟩
          dsimp only [proj] at hi; simp only [↓reduceIte] at hi
          exact ⟨congrArg (fun p : ℕ × ℕ => p.1) hi, congrArg (fun p : ℕ × ℕ => p.2) hi⟩)
        exact Prod.ext (Prod.ext hn1Eq hn2Eq) (Prod.ext hc1Eq hc2Eq)
    have hTargetCard : Target.card = 2 ^ ((2 * goldbachActiveCount a + 1) * a.M') := by
      simp only [Target, R, Finset.card_product, Fintype.card_piFinset, Finset.card_range,
        Finset.prod_const, Finset.card_univ]
      have hcardA : Fintype.card Active = goldbachActiveCount a := by
        rw [Fintype.card_subtype]
        unfold goldbachActiveCount
        cases a.mask₁ <;> cases a.mask₂ <;> decide
      rw [hcardA, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
    exact hTargetCard ▸ hle
  have hActLe : goldbachActiveCount a ≤ 2 := by unfold goldbachActiveCount; split_ifs <;> omega
  have hCard5 : (goldbachBoxWitnesses a).card ≤ 2 ^ (5 * a.M') :=
    le_trans hCardBound (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a.M' (by omega)))
  have hCard6 : (goldbachBoxWitnesses a).card ≤ 2 ^ (6 * a.M') :=
    le_trans hCard5 (Nat.pow_le_pow_right (by decide) (by omega))
  have hContr : (goldbachBoxCircuitDesc a).evalWireSum.val = (goldbachBoxWitnesses a).card := by
    have hsum := evalWireSum_eq_baseSupport_card_g (goldbachBoxCircuitDesc_isIndicator hL hM₀ a)
    have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
    have hltP : (goldbachBoxWitnesses a).card < 2 ^ (goldbachBoxCircuitDesc a).P :=
      lt_of_le_of_lt hCard5 (Nat.pow_lt_pow_right (by decide) (by change 5 * a.M' < 8 * a.M'; omega))
    rw [hsum, hCardEq]; exact ZMod.val_natCast_of_lt hltP
  exact ⟨hCardEq, hCardEq ▸ hCardBound, hCardEq ▸ hCard5, hCardEq ▸ hCard6, hContr⟩

end PrimeDirichletTM2.TM2.AffineCounting
