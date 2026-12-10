import PrimeDirichletTM2.BTNEngine.CircuitEvalTM2
import PrimeDirichletTM2.BTNEngine.FFTPrimeMachine
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.SubexpLeastPrime.SubexpHelpers

/-!
# Concrete `S_1^{(j)}` BTN Circuit Family & Subexponential Evaluator (`S1CircuitTM2`)

Implements Paper Lemma 9, Step 2 (`lem:btn-pi`):
1. `S1Instance`, `s1CircuitState`, `s1CircuitDesc`: concrete `CircuitDesc` enforcing
   `4 ≤ n ≤ U` and `n^j ≡ k [MOD N]` over `M'`-bit wires with precision `P = 2 * M'`.
   Proves `AllWiresUsed`, `edgeCount ≤ C * M'`, `normalizeFanout.edgeCount ≤ 3 * C * M'`,
   `maxDegree ≤ ⌈(M')^(9/10)⌉₊`, and exact contraction
   `(s1CircuitDesc a).evalWireSum.val = #{4 ≤ n ≤ U : n^j ≡ k [MOD N]}`.
2. `tmBuildS1Circuit`: genuine `FinTM2` circuit builder running in `poly(M')` time & space
   under `Model.UnconditionalLinnik5`.
3. `s1EvalMachine_exists`: applies `contractCircuitFamilyTM2 hBTN` + `tmIntRoot` to build
   a genuine `FinTM2` with `TM2IODiscipline` computing `S_1^{(j)}(T; N, k)` in bit time
   `2^(O(M_T / √(log M_T)))` and `poly(M_T)` working space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

private abbrev nat4BitEnc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

/-! ## Section 1: Concrete `S_1^{(j)}` Circuit Family (`s1CircuitDesc`) -/

/-- Validated `S_1^{(j)}` instance with bit-width `M' ≥ M₀` and `1 ≤ j ≤ 30`. -/
structure S1Instance (M₀ : ℕ) where
  j : ℕ
  U : ℕ
  N : ℕ
  k : ℕ
  M' : ℕ
  hj1 : 1 ≤ j
  hj30 : j ≤ 30
  hN1 : 1 ≤ N
  hU_lt : U < 2 ^ M'
  hN_lt : N < 2 ^ M'
  hk_lt : k < 2 ^ M'
  hM' : M₀ ≤ M'

/-- Bit encoding of `S1Instance M₀` including a unary length witness `List.replicate a.M' false`. -/
def eS1Inst {M₀ : ℕ} (a : S1Instance M₀) : List Bool :=
  pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) boolListBitEnc
    (((a.j, a.U), (a.N, (a.k, a.M'))), List.replicate a.M' false)

lemma eS1Inst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : S1Instance M₀) :
    a.M' ≤ (eS1Inst a).length ∧ (eS1Inst a).length ≤ 60 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hlen_lt : ∀ x, x < 2 ^ a.M' → (natEnc x).length ≤ a.M' := fun x hx => by
    by_cases h0 : x = 0
    · rw [h0, natEnc_length_zero]; omega
    · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hx
      have h1 := natEnc_length_le_log2_add_one x; omega
  have hjL : (natEnc a.j).length ≤ 5 := by
    have : a.j < 2 ^ 5 := by have := a.hj30; omega
    by_cases h0 : a.j = 0
    · rw [h0, natEnc_length_zero]; omega
    · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr this
      have h1 := natEnc_length_le_log2_add_one a.j; omega
  have hUL := hlen_lt a.U a.hU_lt
  have hNL := hlen_lt a.N a.hN_lt
  have hkL := hlen_lt a.k a.hk_lt
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eS1Inst
  simp only [pairBitEnc_length, hrep]
  omega

/-- Concrete `CircuitState` for Paper Lemma 9 step 2: enforces `4 ≤ n ≤ U` and `n^j ≡ k [MOD N]`. -/
noncomputable def s1CircuitState {M₀ : ℕ} (a : S1Instance M₀) : CircuitState :=
  let p1 := CircuitState.empty.allocBus a.M'
  let nBus := p1.1
  let s1 := p1.2
  have hn1 : ∀ w ∈ nBus, w < s1.nWires := fun w hw => (allocBus_bounds a.M' CircuitState.empty w hw).2
  let s2 := rangeGadget s1 nBus hn1 4 a.U
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 nBus hn1 4 a.U).1.1
  have hn2 : ∀ w ∈ nBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) hs12
  powerModGadget a.j a.hj1 a.N a.k s2 nBus hn2

/-- Concrete `CircuitDesc` for Paper Lemma 9 step 2 with precision `P = 2 * M'`. -/
noncomputable def s1CircuitDesc {M₀ : ℕ} (a : S1Instance M₀) : CircuitDesc :=
  (s1CircuitState a).toCircuitDesc (2 * a.M')

theorem s1CircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : S1Instance M₀) :
    StateGood (s1CircuitState a) := by
  unfold s1CircuitState; dsimp only
  set s1 := (CircuitState.empty.allocBus a.M').2
  set nBus := (CircuitState.empty.allocBus a.M').1
  have hn1 : ∀ w ∈ nBus, w < s1.nWires := fun w hw => (allocBus_bounds a.M' CircuitState.empty w hw).2
  have h12 := rangeGadget_ext s1 nBus hn1 4 a.U
  set s2 := rangeGadget s1 nBus hn1 4 a.U
  have hn2 : ∀ w ∈ nBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) h12.nw_le
  have hW : 16 ≤ nBus.length := by rw [allocBus_length]; exact le_trans hM₀ a.hM'
  have hN : a.N < 2 ^ nBus.length := by rw [allocBus_length]; exact a.hN_lt
  have h23 := powerModGadget_ext_covers_ys a.j a.hj1 a.N a.k s2 nBus hW hN a.hN1 hn2
  exact ((h12.trans h23.1).of_allocBus_covered h23.2).stateGood stateGood_empty

theorem s1CircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : S1Instance M₀) :
    (s1CircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (s1CircuitState_stateGood hM₀ a) (2 * a.M')

theorem s1CircuitDesc_nonempty {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : S1Instance M₀) :
    0 < (s1CircuitDesc a).nWires ∨ 0 < (s1CircuitDesc a).gates.length := by
  left
  have h1 : a.M' ≤ (s1CircuitState a).nWires := by
    unfold s1CircuitState; dsimp only
    set s1 := (CircuitState.empty.allocBus a.M').2
    set nBus := (CircuitState.empty.allocBus a.M').1
    have hs1 : a.M' = s1.nWires := by simp [s1, allocBus, CircuitState.empty]
    have hn1 : ∀ w ∈ nBus, w < s1.nWires := fun w hw => (allocBus_bounds a.M' CircuitState.empty w hw).2
    have h12 : s1.nWires ≤ (rangeGadget s1 nBus hn1 4 a.U).nWires := (rangeGadget_spec s1 nBus hn1 4 a.U).1.1
    set s2 := rangeGadget s1 nBus hn1 4 a.U
    have hn2 : ∀ w ∈ nBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) h12
    have h23 : s2.nWires ≤ (powerModGadget a.j a.hj1 a.N a.k s2 nBus hn2).nWires :=
      (powerModGadget_ext_covers_ys a.j a.hj1 a.N a.k s2 nBus
        (by rw [allocBus_length]; exact le_trans hM₀ a.hM')
        (by rw [allocBus_length]; exact a.hN_lt) a.hN1 hn2).1.nw_le
    exact le_trans (le_of_eq hs1) (le_trans h12 h23)
  have := le_trans hM₀ a.hM'
  change 0 < (s1CircuitState a).nWires; omega

/-- Exact contraction theorem for `s1CircuitDesc`:
`(s1CircuitDesc a).evalWireSum.val = #{4 ≤ n ≤ U : n^j ≡ k [MOD N]}`. -/
theorem s1CircuitDesc_evalWireSum (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : S1Instance M₀) :
    (s1CircuitDesc a).evalWireSum.val =
      ((Finset.Icc 4 a.U).filter (fun n => n ^ a.j ≡ a.k [MOD a.N])).card := by
  obtain ⟨_, _, _, _, hpm⟩ := powerModGadget_spec hL
  have hCov := s1CircuitDesc_allWiresUsed hM₀ a
  have hContr := (s1CircuitDesc a).contraction_eq_wire_sum hCov
  have hExt : ExtendsUniquely
      ⟨a.M', [], (fun _ h => by cases h), (fun _ h => by cases h)⟩
      (s1CircuitState a)
      (fun val => (4 ≤ busVal (List.range a.M') val ∧ busVal (List.range a.M') val ≤ a.U) ∧
        busVal (List.range a.M') val ^ a.j ≡ a.k [MOD a.N]) := by
    unfold s1CircuitState; dsimp only
    set s1 := (CircuitState.empty.allocBus a.M').2
    set nBus := (CircuitState.empty.allocBus a.M').1
    have hn1 : ∀ w ∈ nBus, w < s1.nWires := fun w hw => (allocBus_bounds a.M' CircuitState.empty w hw).2
    have hbus : nBus = List.range a.M' := by simp [nBus, CircuitState.allocBus, CircuitState.empty]
    have hr := (rangeGadget_spec s1 nBus hn1 4 a.U).1
    set s2 := rangeGadget s1 nBus hn1 4 a.U
    have hn2 : ∀ w ∈ nBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) hr.1
    have hp := (hpm a.j a.hj1 a.N a.k a.hN1 s2 nBus (by rw [allocBus_length]; exact a.hN_lt) hn2).1
    have hcomb := hr.trans hp (fun v₁ v₂ h12 => by
      rw [busVal_congr (fun u hu => h12 u (hn1 u hu))])
    have hpred : (fun val => (4 ≤ busVal nBus val ∧ busVal nBus val ≤ a.U) ∧
        busVal nBus val ^ a.j ≡ a.k [MOD a.N]) =
        (fun val => (4 ≤ busVal (List.range a.M') val ∧ busVal (List.range a.M') val ≤ a.U) ∧
        busVal (List.range a.M') val ^ a.j ≡ a.k [MOD a.N]) := by
      funext val; rw [hbus]
    have hs1_eq : s1 = ⟨a.M', [], (fun _ h => by cases h), (fun _ h => by cases h)⟩ := by
      simp [s1, CircuitState.allocBus, CircuitState.empty]
    rw [hpred] at hcomb
    rwa [hs1_eq] at hcomb
  have hcard_zmod := extendsUniquely_contraction_eq_card (P_mod := 2 * a.M') hExt hCov
  dsimp only at hcard_zmod
  rw [← hContr]
  change ((s1CircuitState a).toCircuitDesc (2 * a.M')).toConcreteBTN.contraction.val = _
  rw [hcard_zmod]
  set extendZero : (Fin a.M' → Bool) → (ℕ → Bool) := fun w i => if h : i < a.M' then w ⟨i, h⟩ else false
  have hbus_ext : ∀ w : Fin a.M' → Bool, busVal (List.range a.M') (extendZero w) = bitsToNat a.M' w := by
    intro w
    rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
    refine congrArg bitsToNatList (List.ext_getElem ?_ ?_)
    · simp
    · intro i hi1 hi2
      have hi : i < a.M' := by simpa using hi2
      simp [extendZero]
  have hbij : (Finset.univ.filter (fun w : Fin a.M' → Bool =>
      (4 ≤ busVal (List.range a.M') (extendZero w) ∧ busVal (List.range a.M') (extendZero w) ≤ a.U) ∧
        busVal (List.range a.M') (extendZero w) ^ a.j ≡ a.k [MOD a.N])).card =
      ((Finset.Icc 4 a.U).filter (fun n => n ^ a.j ≡ a.k [MOD a.N])).card := by
    apply Finset.card_bij (fun w _ => bitsToNat a.M' w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbus_ext, Finset.mem_Icc] at hw ⊢
      exact ⟨hw.1, hw.2⟩
    · intro w₁ _ w₂ _ hEq; exact bitsToNat_injective a.M' hEq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_lt : n < 2 ^ a.M' := lt_of_le_of_lt hn.1.2 a.hU_lt
      refine ⟨natToBits a.M' n, ?_, bitsToNat_natToBits a.M' n hn_lt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbus_ext, bitsToNat_natToBits a.M' n hn_lt]
      exact ⟨hn.1, hn.2⟩
  have hcard_lt : ((Finset.Icc 4 a.U).filter (fun n => n ^ a.j ≡ a.k [MOD a.N])).card < 2 ^ (2 * a.M') := by
    have h1 : ((Finset.Icc 4 a.U).filter (fun n => n ^ a.j ≡ a.k [MOD a.N])).card ≤ (Finset.Icc 4 a.U).card :=
      Finset.card_filter_le _ _
    have h2 : (Finset.Icc 4 a.U).card ≤ a.U + 1 := by simp [Nat.card_Icc]; omega
    have h3 : a.U + 1 ≤ 2 ^ a.M' := a.hU_lt
    have hM1 : 1 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
    have h4 : 2 ^ a.M' < 2 ^ (2 * a.M') := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hbij_any : ∀ (inst : DecidablePred (fun w : Fin a.M' → Bool =>
      (4 ≤ busVal (List.range a.M') (fun i => if h : i < a.M' then w ⟨i, h⟩ else false) ∧
        busVal (List.range a.M') (fun i => if h : i < a.M' then w ⟨i, h⟩ else false) ≤ a.U) ∧
        busVal (List.range a.M') (fun i => if h : i < a.M' then w ⟨i, h⟩ else false) ^ a.j ≡ a.k [MOD a.N])),
      (@Finset.filter _ _ inst Finset.univ).card =
      ((Finset.Icc 4 a.U).filter (fun n => n ^ a.j ≡ a.k [MOD a.N])).card := by
    intro inst; convert hbij
  refine Eq.trans ?_ (ZMod.val_natCast_of_lt hcard_lt)
  exact congrArg (fun k : ℕ => (k : ZMod (2 ^ (2 * a.M'))).val) (hbij_any _)

/-- Edge count, fanout-normalized edge count, degree, and vertex bounds for `s1CircuitDesc`. -/
theorem s1CircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 16 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : S1Instance M₀,
        (s1CircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (s1CircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        ((s1CircuitDesc a).normalizeFanout.toConcreteBTN).maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (s1CircuitDesc a).nWires + (s1CircuitDesc a).gates.length ≤ 2 * C_edge * a.M' := by
  obtain ⟨C_E, C_Δ, _, _, hpm⟩ := powerModGadget_spec hL
  obtain ⟨M₀, hM₀, hdeg⟩ := exists_deg_threshold C_Δ
  refine ⟨M₀, 6 * C_E + 80, hM₀, by omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hlogj : Nat.log 2 a.j ≤ 4 := by
    have hlt : a.j < 2 ^ 5 := by have := a.hj30; omega
    by_cases h0 : a.j = 0
    · rw [h0]; simp
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt; omega
  have hState : (s1CircuitState a).edgeCount ≤ (6 * C_E + 80) * a.M' ∧
      ((s1CircuitState a).maxGateArity : ℝ) ≤
        max 6 ((C_Δ : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
    unfold s1CircuitState; dsimp only
    set s1 := (CircuitState.empty.allocBus a.M').2
    set nBus := (CircuitState.empty.allocBus a.M').1
    have hn_len : nBus.length = a.M' := allocBus_length a.M' CircuitState.empty
    have hn1 : ∀ w ∈ nBus, w < s1.nWires := fun w hw => (allocBus_bounds a.M' CircuitState.empty w hw).2
    have hr := rangeGadget_spec s1 nBus hn1 4 a.U
    set s2 := rangeGadget s1 nBus hn1 4 a.U
    have hn2 : ∀ w ∈ nBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) hr.1.1
    have hp := hpm a.j a.hj1 a.N a.k a.hN1 s2 nBus (by rw [hn_len]; exact a.hN_lt) hn2
    have hs1_e : s1.edgeCount = 0 := rfl
    have hs1_a : s1.maxGateArity = 0 := rfl
    have he2 : s2.edgeCount ≤ 14 * a.M' + 8 := by
      have h := hr.2.1; rw [hs1_e, hn_len] at h; omega
    have ha2 : s2.maxGateArity ≤ 6 := by
      have h := hr.2.2; rw [hs1_a] at h; omega
    have he3 : (powerModGadget a.j a.hj1 a.N a.k s2 nBus hn2).edgeCount ≤ (6 * C_E + 80) * a.M' := by
      have h := hp.2.1; rw [hn_len] at h
      have hmul : C_E * a.M' * (Nat.log 2 a.j + 1) ≤ 5 * (C_E * a.M') := by
        have h1 : C_E * a.M' * (Nat.log 2 a.j + 1) ≤ C_E * a.M' * 5 :=
          Nat.mul_le_mul_left (C_E * a.M') (by omega)
        linarith
      have hring : (6 * C_E + 80) * a.M' = 6 * (C_E * a.M') + 80 * a.M' := by ring
      omega
    have ha3 : ((powerModGadget a.j a.hj1 a.N a.k s2 nBus hn2).maxGateArity : ℝ) ≤
        max 6 ((C_Δ : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
      have h := hp.2.2; rw [hn_len] at h
      have ha2r : (s2.maxGateArity : ℝ) ≤ 6 := by exact_mod_cast ha2
      exact le_trans h (max_le (le_trans ha2r (le_max_left _ _)) (le_max_right _ _))
    exact ⟨he3, ha3⟩
  have hEdge : (s1CircuitDesc a).edgeCount ≤ (6 * C_E + 80) * a.M' := hState.1
  have hNormEdge : (s1CircuitDesc a).normalizeFanout.edgeCount ≤ 3 * (6 * C_E + 80) * a.M' := by
    have h := (s1CircuitDesc a).normalizeFanout_edgeCount_le
    have : 3 * ((6 * C_E + 80) * a.M') = 3 * (6 * C_E + 80) * a.M' := by ring
    omega
  have hDeg : ((s1CircuitDesc a).normalizeFanout.toConcreteBTN).maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ :=
    le_trans (s1CircuitDesc a).normalizeFanout_maxDegree_le (hdeg a.M' a.hM' (s1CircuitDesc a).maxGateArity hState.2)
  have hGood := s1CircuitState_stateGood hM₀ a
  have hnw : (s1CircuitDesc a).nWires ≤ (s1CircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (2 * a.M')
  have hgl : (s1CircuitDesc a).gates.length ≤ (s1CircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (2 * a.M')
  refine ⟨hEdge, hNormEdge, hDeg, ?_⟩
  have : 2 * ((6 * C_E + 80) * a.M') = 2 * (6 * C_E + 80) * a.M' := by ring
  omega

/-! ## Section 2: Polynomial-Time `FinTM2` Builder `tmBuildS1Circuit` -/

abbrev s1RawIn := (((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × List Bool) × (ℕ × (ℕ × ℕ))
abbrev s1RawInEnc : s1RawIn → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) boolListBitEnc) fftTripleEnc

def rawS1Circuit (q : s1RawIn) : RawCircuit :=
  let j := q.1.1.1.1; let U := q.1.1.1.2
  let N := q.1.1.2.1; let k := q.1.1.2.2.1; let M' := q.1.1.2.2.2
  let wBus := q.1.2; let fft := q.2
  let nBus := (List.range wBus.length).map (fun i => 0 + i)
  let s1 : RawState := (wBus.length, [])
  let s2 := rawRange s1 nBus 4 U
  let s3 := rawPowerMod s2 j N k nBus fft
  ((2 * M', s3.1), s3.2)

private lemma s1_fftTriple_eq {W₁ W₂ : ℕ} (h1 : 16 ≤ W₁) (h2 : 16 ≤ W₂) (heq : W₁ = W₂) :
    ((leastFFTPrimeData h1).p, ((leastFFTPrimeData h1).ρ.val, (leastFFTPrimeData h1).D_inv.val)) =
    ((leastFFTPrimeData h2).p, ((leastFFTPrimeData h2).ρ.val, (leastFFTPrimeData h2).D_inv.val)) := by
  cases heq; rfl

private lemma rawS1Circuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : S1Instance M₀) :
    let F := leastFFTPrimeData (le_trans hM₀ a.hM')
    rawS1Circuit ((((a.j, a.U), (a.N, (a.k, a.M'))), List.replicate a.M' false),
        (F.p, (F.ρ.val, F.D_inv.val))) =
      circuitDescToRaw (s1CircuitDesc a) := by
  dsimp only
  unfold rawS1Circuit s1CircuitDesc s1CircuitState; dsimp only
  rw [stateToRaw_toCircuitDesc]
  set s1 := (CircuitState.empty.allocBus a.M').2
  set nBus := (CircuitState.empty.allocBus a.M').1
  have hrep : (List.replicate a.M' false).length = a.M' := List.length_replicate
  have hn_eq : (List.range (List.replicate a.M' false).length).map (fun i => 0 + i) = nBus := by
    rw [hrep]; rfl
  have hr1 : (((List.replicate a.M' false).length, []) : RawState) = stateToRaw s1 := by
    rw [hrep]; simp [s1, stateToRaw, CircuitState.allocBus, CircuitState.empty]
  have hn1 : ∀ w ∈ nBus, w < s1.nWires := fun w hw => (allocBus_bounds a.M' CircuitState.empty w hw).2
  have hs3_eq : rawPowerMod (rawRange ((List.replicate a.M' false).length, [])
        ((List.range (List.replicate a.M' false).length).map (fun i => 0 + i)) 4 a.U)
        a.j a.N a.k ((List.range (List.replicate a.M' false).length).map (fun i => 0 + i))
        ((leastFFTPrimeData (le_trans hM₀ a.hM')).p,
          ((leastFFTPrimeData (le_trans hM₀ a.hM')).ρ.val, (leastFFTPrimeData (le_trans hM₀ a.hM')).D_inv.val)) =
      stateToRaw (powerModGadget a.j a.hj1 a.N a.k (rangeGadget s1 nBus hn1 4 a.U) nBus
        (fun w hw => lt_of_lt_of_le (hn1 w hw) (rangeGadget_spec s1 nBus hn1 4 a.U).1.1)) := by
    rw [hn_eq, hr1, rawRange_eq s1 nBus hn1 4 a.U]
    set s2 := rangeGadget s1 nBus hn1 4 a.U
    have hnW : 16 ≤ nBus.length := by rw [allocBus_length]; exact le_trans hM₀ a.hM'
    have hF := s1_fftTriple_eq (le_trans hM₀ a.hM') hnW (allocBus_length a.M' CircuitState.empty).symm
    rw [hF]
    exact rawPowerMod_eq a.j a.hj1 (by have := a.hj30; omega) a.N a.k s2 nBus hnW
      (fun w hw => lt_of_lt_of_le (hn1 w hw) (rangeGadget_spec s1 nBus hn1 4 a.U).1.1)
  rw [hs3_eq]

private noncomputable def ptmS1CircuitRaw : PTM2 s1RawInEnc rawCircuitEnc rawS1Circuit := by
  let hdrE := pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)
  let instE := pairBitEnc hdrE boolListBitEnc
  let mInst := PTM2.fst instE fftTripleEnc
  let mFft := PTM2.snd instE fftTripleEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mJU := mHdr.comp (PTM2.fst nat2Enc (pairBitEnc natEnc nat2Enc))
  let mNKM := mHdr.comp (PTM2.snd nat2Enc (pairBitEnc natEnc nat2Enc))
  let mJ := mJU.comp (PTM2.fst natEnc natEnc)
  let mU := mJU.comp (PTM2.snd natEnc natEnc)
  let mN := mNKM.comp (PTM2.fst natEnc nat2Enc)
  let mKM := mNKM.comp (PTM2.snd natEnc nat2Enc)
  let mK := mKM.comp (PTM2.fst natEnc natEnc)
  let mM' := mKM.comp (PTM2.snd natEnc natEnc)
  let mNBus := ((PTM2.const s1RawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mS1 := (mWBus.comp (PTM2.listLength boolBitEnc false)).pair (PTM2.listNil s1RawInEnc rawGateEnc)
  let mS2 := (mS1.pair (mNBus.pair ((PTM2.const s1RawInEnc natEnc 4).pair mU))).comp ptmRange
  let mS3 := ((mS2.pair ((mJ.pair (mN.pair mK)).pair mNBus)).pair mFft).comp ptmPowerMod
  let mP := mM'.comp PTM2.natShiftL1
  let mNW := mS3.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS3.comp (PTM2.snd natEnc rawGateListEnc)
  exact ((mP.pair mNW).pair mGs).weaken (fun _ => rfl)
attribute [irreducible] ptmS1CircuitRaw

private abbrev s1RawInst := ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × List Bool
private abbrev s1RawInstEnc : s1RawInst → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) boolListBitEnc

private def s1ToRawInst {M₀ : ℕ} (a : S1Instance M₀) : s1RawInst :=
  (((a.j, a.U), (a.N, (a.k, a.M'))), List.replicate a.M' false)

private noncomputable def ptmS1GetM : PTM2 s1RawInstEnc natEnc (fun p => p.1.2.2.2) :=
  let hdrE := pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)
  (((PTM2.fst hdrE boolListBitEnc).comp (PTM2.snd nat2Enc (pairBitEnc natEnc nat2Enc))).comp
    (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
attribute [irreducible] ptmS1GetM

private noncomputable def ptmDropOmega :
    PTM2 nat4BitEnc fftTripleEnc (fun t => (t.1.1, (t.1.2, t.2.1))) :=
  ((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).pair
    (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)).pair
      ((PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)))
attribute [irreducible] ptmDropOmega

private noncomputable def tmS1AttachFFT :
    TM2Spec s1RawInstEnc s1RawInEnc
      (fun p => let t := findFFTPrimeTuple p.1.2.2.2; (p, (t.1.1, (t.1.2, t.2.1)))) :=
  TM2Spec.pair (TM2Spec.id s1RawInstEnc)
    (TM2Spec.comp (TM2Spec.comp ptmS1GetM.spec tmFindFFTPrime) ptmDropOmega.spec)
attribute [irreducible] tmS1AttachFFT

/-- Constructive `FinTM2` circuit builder for `s1CircuitDesc`: computes the Lemma 3 FFT prime
triple via `tmFindFFTPrime` and emits the exact `s1CircuitDesc`. -/
noncomputable def tmBuildS1Circuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eS1Inst (M₀ := M₀)) circuitDescEnc (s1CircuitDesc (M₀ := M₀)) :=
  tmReencOut (TM2Spec.comp (tmComap tmS1AttachFFT s1ToRawInst (fun _ => rfl)) ptmS1CircuitRaw.spec)
    (s1CircuitDesc (M₀ := M₀)) (fun a => by
      dsimp only [s1ToRawInst, circuitDescEnc]
      have hspec := findFFTPrimeTuple_spec (le_trans hM₀ a.hM')
      rw [hspec.1, hspec.2.1, hspec.2.2.1]
      exact congrArg rawCircuitEnc (rawS1Circuit_eq hM₀ a))
attribute [irreducible] tmBuildS1Circuit

/-- Polynomial time & space bound for `tmBuildS1Circuit` under `UnconditionalLinnik5`. -/
theorem tmBuildS1Circuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ C d, ∀ a : S1Instance M₀,
      (tmBuildS1Circuit hM₀).timeOf a ≤ C * a.M' ^ d ∧
      (tmBuildS1Circuit hM₀).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨Cg, dg, hGet⟩ := ptmS1GetM.poly
  obtain ⟨Cd, dd, hDrp⟩ := ptmDropOmega.poly
  obtain ⟨Cf, df, hFft⟩ := tmFindFFTPrime_poly_time_space hL
  obtain ⟨Cr, dr, hRaw⟩ := ptmS1CircuitRaw.poly
  let D0 := max (max dg dd) (max df dr) + 1
  let B0 := 200 * (Cf + 100)
  let D := (df + 1) * (D0 + 1) + D0 + 2
  let K0 := 10000 * (Cg + Cd + Cf + Cr + 100)
  refine ⟨K0 * B0 ^ (D0 + 1), D, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hM1 : 1 ≤ a.M' := by omega
  have hIn := eS1Inst_len_bounds hM₀ a
  have hFt := hFft a.M' hM16
  set t := findFFTPrimeTuple a.M'
  set B := B0 ^ (D0 + 1) * a.M' ^ D
  have hB0_1 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hMpow : ∀ k, k ≤ D → a.M' ^ k ≤ a.M' ^ D := fun k hk => Nat.pow_le_pow_right hM1 hk
  have hScale : ∀ x k, x ≤ B0 * a.M' ^ (df + 1) → k ≤ D0 → x ^ k ≤ B := fun x k hx hk => by
    have h1 := Nat.pow_le_pow_left hx k
    rw [mul_pow, ← pow_mul] at h1
    have h2 : B0 ^ k ≤ B0 ^ (D0 + 1) := Nat.pow_le_pow_right hB0_1 (by omega)
    have h3 : a.M' ^ ((df + 1) * k) ≤ a.M' ^ D :=
      hMpow _ (by
        have : (df + 1) * k ≤ (df + 1) * (D0 + 1) := Nat.mul_le_mul_left _ (by omega)
        dsimp only [D]; omega)
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  have hM_le_B : a.M' ≤ B := by
    have h1 : a.M' ≤ B0 * a.M' ^ (df + 1) := by
      have : a.M' ≤ a.M' ^ (df + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
      exact le_trans this (Nat.le_mul_of_pos_left _ hB0_1)
    simpa [pow_one] using hScale a.M' 1 h1 (by dsimp only [D0]; omega)
  have h1B : 1 ≤ B := le_trans hM1 hM_le_B
  have hIn_le : (eS1Inst a).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    dsimp only [B0]; nlinarith only [hIn.2, h1, h2]
  have hInB : (eS1Inst a).length ≤ B := by
    have := hScale ((eS1Inst a).length + 1) 1 hIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hFftOut : (nat4BitEnc t).length ≤ Cf * a.M' ^ df :=
    le_trans (tm2Spec_output_length_le_spaceOf tmFindFFTPrime a.M') hFt.2
  have hFftOut_le : (nat4BitEnc t).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h3 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h1
    dsimp only [B0]; nlinarith only [hFftOut, h2, h3]
  have hFftOutB : (nat4BitEnc t).length ≤ B := by
    have := hScale ((nat4BitEnc t).length + 1) 1 hFftOut_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hDropLen : (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length ≤ 2 * (nat4BitEnc t).length + 10 := by
    simp only [fftTripleEnc, nat4BitEnc, nat2Enc, pairBitEnc_length]; omega
  have hRawIn_le : (s1RawInEnc (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have hL : (s1RawInEnc (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length =
        2 * (eS1Inst a).length + 2 + (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length :=
      pairBitEnc_length s1RawInstEnc fftTripleEnc _
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h3 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h4 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h2
    dsimp only [B0]; nlinarith only [hL, hIn.2, hDropLen, hFftOut, h1, h3, h4]
  have hRawInB : (s1RawInEnc (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length ≤ B := by
    have := hScale ((s1RawInEnc (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) 1 hRawIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hGetTS : ptmS1GetM.spec.timeOf (s1ToRawInst a) ≤ Cg * B ∧
      ptmS1GetM.spec.spaceOf (s1ToRawInst a) ≤ Cg * B := by
    have hc := hGet (s1ToRawInst a)
    have hp := hScale ((s1RawInstEnc (s1ToRawInst a)).length + 1) dg hIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cg hp), le_trans hc.2 (Nat.mul_le_mul_left Cg hp)⟩
  have hFtTS : tmFindFFTPrime.timeOf a.M' ≤ Cf * B ∧ tmFindFFTPrime.spaceOf a.M' ≤ Cf * B := by
    have hp : a.M' ^ df ≤ B :=
      le_trans (hMpow df (by dsimp only [D, D0]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB0_1))
    exact ⟨le_trans hFt.1 (Nat.mul_le_mul_left Cf hp), le_trans hFt.2 (Nat.mul_le_mul_left Cf hp)⟩
  have hDrpTS : ptmDropOmega.spec.timeOf t ≤ Cd * B ∧ ptmDropOmega.spec.spaceOf t ≤ Cd * B := by
    have hc := hDrp t
    have hp := hScale ((nat4BitEnc t).length + 1) dd hFftOut_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cd hp), le_trans hc.2 (Nat.mul_le_mul_left Cd hp)⟩
  have hRawTS : ptmS1CircuitRaw.spec.timeOf (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B ∧
      ptmS1CircuitRaw.spec.spaceOf (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B := by
    have hc := hRaw (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))
    have hp := hScale ((s1RawInEnc (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) dr hRawIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cr hp), le_trans hc.2 (Nat.mul_le_mul_left Cr hp)⟩
  have hRawOutB : (rawCircuitEnc (rawS1Circuit (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length ≤ Cr * B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmS1CircuitRaw.spec _) hRawTS.2
  have hM'_L : (natEnc a.M').length ≤ B := le_trans (natEnc_length_le_self a.M') hM_le_B
  have hInstLen : (s1RawInstEnc (s1ToRawInst a)).length = (eS1Inst a).length := rfl
  have hK0B : K0 * B0 ^ (D0 + 1) * a.M' ^ D =
      10000 * (Cg * B) + 10000 * (Cd * B) + 10000 * (Cf * B) + 10000 * (Cr * B) + 1000000 * B := by
    dsimp only [K0, B]; ring
  unfold tmBuildS1Circuit; dsimp only
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, hK0B]
  have hStep1 : (TM2Spec.comp ptmS1GetM.spec tmFindFFTPrime).timeOf (s1ToRawInst a) ≤
      4 * (Cg * B) + 4 * (Cf * B) + 200 * B ∧
      (TM2Spec.comp ptmS1GetM.spec tmFindFFTPrime).spaceOf (s1ToRawInst a) ≤
      Cg * B + Cf * B + 100 * B := by
    have hc := comp_ts ptmS1GetM.spec tmFindFFTPrime (s1ToRawInst a) hGetTS hFtTS
    have hftEq : (BTNEngine.nat4Enc (findFFTPrimeTuple (s1ToRawInst a).1.2.2.2)).length = (nat4BitEnc t).length := rfl
    have hmEq : (natEnc (s1ToRawInst a).1.2.2.2).length = (natEnc a.M').length := rfl
    rw [hInstLen, hftEq, hmEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hStep2 : (TM2Spec.comp (TM2Spec.comp ptmS1GetM.spec tmFindFFTPrime) ptmDropOmega.spec).timeOf (s1ToRawInst a) ≤
      16 * (Cg * B) + 16 * (Cf * B) + 4 * (Cd * B) + 1000 * B ∧
      (TM2Spec.comp (TM2Spec.comp ptmS1GetM.spec tmFindFFTPrime) ptmDropOmega.spec).spaceOf (s1ToRawInst a) ≤
      Cg * B + Cf * B + Cd * B + 400 * B := by
    have hc := comp_ts (TM2Spec.comp ptmS1GetM.spec tmFindFFTPrime) ptmDropOmega.spec (s1ToRawInst a) hStep1 hDrpTS
    rw [hInstLen] at hc
    have hftEq : (nat4BitEnc (findFFTPrimeTuple (s1ToRawInst a).1.2.2.2)).length = (nat4BitEnc t).length := rfl
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (s1ToRawInst a).1.2.2.2).1.1,
        ((findFFTPrimeTuple (s1ToRawInst a).1.2.2.2).1.2, (findFFTPrimeTuple (s1ToRawInst a).1.2.2.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    rw [hftEq, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hAttach : (tmComap tmS1AttachFFT s1ToRawInst (fun _ => rfl)).timeOf a ≤
      64 * (Cg * B) + 64 * (Cf * B) + 16 * (Cd * B) + 5000 * B ∧
      (tmComap tmS1AttachFFT s1ToRawInst (fun _ => rfl)).spaceOf a ≤
      Cg * B + Cf * B + Cd * B + 1000 * B := by
    rw [tmComap_timeOf, tmComap_spaceOf]
    unfold tmS1AttachFFT
    have hc := pair_ts (TM2Spec.id s1RawInstEnc) _ (s1ToRawInst a) ⟨le_rfl, le_rfl⟩ hStep2
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (s1ToRawInst a).1.2.2.2).1.1,
        ((findFFTPrimeTuple (s1ToRawInst a).1.2.2.2).1.2, (findFFTPrimeTuple (s1ToRawInst a).1.2.2.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, hInstLen, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hFinal := comp_ts (tmComap tmS1AttachFFT s1ToRawInst (fun _ => rfl)) ptmS1CircuitRaw.spec a hAttach hRawTS
  have hRawInEq : (s1RawInEnc (let t' := findFFTPrimeTuple (s1ToRawInst a).1.2.2.2; (s1ToRawInst a, (t'.1.1, (t'.1.2, t'.2.1))))).length =
      (s1RawInEnc (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length := rfl
  have hRawOutEq : (rawCircuitEnc (rawS1Circuit (let t' := findFFTPrimeTuple (s1ToRawInst a).1.2.2.2; (s1ToRawInst a, (t'.1.1, (t'.1.2, t'.2.1)))))).length =
      (rawCircuitEnc (rawS1Circuit (s1ToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length := rfl
  rw [hRawInEq, hRawOutEq] at hFinal
  exact ⟨hFinal.1.trans (by omega), hFinal.2.trans (by omega)⟩

/-! ## Section 3: `S_1^{(j)}(T; N, k)` Subexponential `FinTM2` Evaluator (`s1EvalMachine_exists`) -/

/-- Query input for `S_1^{(j)}(T; N, k)` with `1 ≤ j ≤ 30`, `2 ≤ N`, `k < N`. -/
structure S1Query where
  j : ℕ
  T : ℕ
  N : ℕ
  k : ℕ
  hj1 : 1 ≤ j
  hj30 : j ≤ 30
  hN2 : 2 ≤ N
  hk : k < N

def eS1Query (q : S1Query) : List Bool := nat4BitEnc ((q.j, q.T), (q.N, q.k))

/-- Bit-size parameter `M_T = max(|N|, |T|) + 2 ≥ 2`. -/
def S1Query.M_T (q : S1Query) : ℕ := max (natEnc q.N).length (natEnc q.T).length + 2

/-- Target count `S_1^{(j)}(T; N, k) = #{4 ≤ n ≤ ⌊T^(1/j)⌋ : n^j ≡ k [MOD N]}`. -/
noncomputable def s1Count (q : S1Query) : ℕ :=
  ((Finset.Icc 4 (intRoot q.T q.j)).filter (fun n => n ^ q.j ≡ q.k [MOD q.N])).card

theorem s1Count_eq_pow_le (q : S1Query) :
    s1Count q = ((Finset.Icc 4 q.T).filter (fun n => n ^ q.j ≤ q.T ∧ n ^ q.j ≡ q.k [MOD q.N])).card := by
  have ⟨hpow_le, hpow_lt⟩ := intRoot_spec q.T q.j q.hj1
  unfold s1Count; congr 1; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h4, hU⟩, hmod⟩
    have hpow : n ^ q.j ≤ q.T := le_trans (Nat.pow_le_pow_left hU q.j) hpow_le
    have hleT : n ≤ q.T := le_trans (Nat.le_self_pow (by have := q.hj1; omega) n) hpow
    exact ⟨⟨h4, hleT⟩, hpow, hmod⟩
  · rintro ⟨⟨h4, _⟩, hpow, hmod⟩
    have hle : n ≤ intRoot q.T q.j := by
      by_contra hgt; push Not at hgt
      have h1 : (intRoot q.T q.j + 1) ^ q.j ≤ n ^ q.j := Nat.pow_le_pow_left hgt q.j
      omega
    exact ⟨⟨h4, hle⟩, hmod⟩

private def queryToInst (M₀ : ℕ) (q : S1Query) : S1Instance M₀ where
  j := q.j
  U := intRoot q.T q.j
  N := q.N
  k := q.k
  M' := (natEnc q.N).length + (natEnc q.T).length + M₀ + 1
  hj1 := q.hj1
  hj30 := q.hj30
  hN1 := by have := q.hN2; omega
  hU_lt := lt_of_le_of_lt (intRoot_le_self q.T q.j)
    (lt_of_lt_of_le (lt_two_pow_natEnc_length q.T) (Nat.pow_le_pow_right (by decide) (by omega)))
  hN_lt := lt_of_lt_of_le (lt_two_pow_natEnc_length q.N) (Nat.pow_le_pow_right (by decide) (by omega))
  hk_lt := lt_trans q.hk (lt_of_lt_of_le (lt_two_pow_natEnc_length q.N) (Nat.pow_le_pow_right (by decide) (by omega)))
  hM' := by omega

private noncomputable def ptmIntRoot : PTM2 nat2Enc natEnc (fun p => intRoot p.1 p.2) where
  spec := tmIntRoot
  poly := ⟨10 ^ 23, 4, fun p => by
    have hc := tmIntRoot_cost p
    have hL : (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
      BTNEngine.nat2Enc_len p
    have h1 : (natEnc p.1).length + 1 ≤ (nat2Enc p).length + 1 := by omega
    have h2 : (natEnc p.2).length + 1 ≤ (nat2Enc p).length + 1 := by omega
    have h1p : ((natEnc p.1).length + 1) ^ 4 ≤ ((nat2Enc p).length + 1) ^ 4 := Nat.pow_le_pow_left h1 4
    have h2p : (natEnc p.2).length + 1 ≤ ((nat2Enc p).length + 1) ^ 4 :=
      le_trans h2 (by simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ (nat2Enc p).length + 1 by omega) (by decide : 1 ≤ 4))
    have h1p1 : (natEnc p.1).length + 1 ≤ ((nat2Enc p).length + 1) ^ 4 :=
      le_trans h1 (by simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ (nat2Enc p).length + 1 by omega) (by decide : 1 ≤ 4))
    have h14 : 1 ≤ ((nat2Enc p).length + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩
attribute [irreducible] ptmIntRoot

private noncomputable def ptmQueryRaw (M₀ : ℕ) :
    PTM2 nat4BitEnc s1RawInstEnc
      (fun p =>
        let z := (List.replicate (natEnc p.2.1).length false ++ List.replicate (natEnc p.1.2).length false) ++
          List.replicate (M₀ + 1) false
        (((p.1.1, intRoot p.1.2 p.1.1), (p.2.1, (p.2.2, z.length))), z)) :=
  let mJ := (PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mT := (PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)
  let mN := (PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mK := (PTM2.snd nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)
  let mU := (mT.pair mJ).comp ptmIntRoot
  let mZN := mN.comp ptmZerosOfNat
  let mZT := mT.comp ptmZerosOfNat
  let mZConst := PTM2.const nat4BitEnc boolListBitEnc (List.replicate (M₀ + 1) false)
  let mZNT := (mZN.pair mZT).comp (PTM2.listAppend boolBitEnc false)
  let mWBus := (mZNT.pair mZConst).comp (PTM2.listAppend boolBitEnc false)
  let mM' := mWBus.comp (PTM2.listLength boolBitEnc false)
  (((mJ.pair mU).pair (mN.pair (mK.pair mM'))).pair mWBus).weaken (fun _ => rfl)
attribute [irreducible] ptmQueryRaw

private noncomputable def tmQueryToS1Inst (M₀ : ℕ) :
    TM2Spec eS1Query (eS1Inst (M₀ := M₀)) (queryToInst M₀) :=
  tmReencOut
    (tmComap (ptmQueryRaw M₀).spec (fun q : S1Query => ((q.j, q.T), (q.N, q.k))) (fun _ => rfl))
    (queryToInst M₀) (fun q => by
      have hrep : (List.replicate (natEnc q.N).length false ++ List.replicate (natEnc q.T).length false) ++
          List.replicate (M₀ + 1) false =
          List.replicate ((natEnc q.N).length + (natEnc q.T).length + M₀ + 1) false := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1
      change s1RawInstEnc
        (((q.j, intRoot q.T q.j), (q.N, (q.k,
            ((List.replicate (natEnc q.N).length false ++ List.replicate (natEnc q.T).length false) ++
              List.replicate (M₀ + 1) false).length))),
          (List.replicate (natEnc q.N).length false ++ List.replicate (natEnc q.T).length false) ++
            List.replicate (M₀ + 1) false) = eS1Inst (queryToInst M₀ q)
      rw [hrep, List.length_replicate]; rfl)
attribute [irreducible] tmQueryToS1Inst

private lemma tmQueryToS1Inst_poly (M₀ : ℕ) :
    ∃ C d, ∀ q : S1Query,
      (tmQueryToS1Inst M₀).timeOf q ≤ C * q.M_T ^ d ∧
      (tmQueryToS1Inst M₀).spaceOf q ≤ C * q.M_T ^ d := by
  obtain ⟨Cr, dr, hR⟩ := (ptmQueryRaw M₀).poly
  refine ⟨Cr * 40 ^ dr, dr, fun q => ?_⟩
  have hMT2 : 2 ≤ q.M_T := by unfold S1Query.M_T; omega
  have hNL : (natEnc q.N).length ≤ q.M_T := by unfold S1Query.M_T; omega
  have hTL : (natEnc q.T).length ≤ q.M_T := by unfold S1Query.M_T; omega
  have hkL : (natEnc q.k).length ≤ q.M_T := le_trans (natEnc_length_mono (le_of_lt q.hk)) hNL
  have hjL : (natEnc q.j).length ≤ 5 := by
    have : q.j < 2 ^ 5 := by have := q.hj30; omega
    by_cases h0 : q.j = 0
    · rw [h0, natEnc_length_zero]; omega
    · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr this
      have h1 := natEnc_length_le_log2_add_one q.j; omega
  have hLen : (nat4BitEnc ((q.j, q.T), (q.N, q.k))).length + 1 ≤ 40 * q.M_T := by
    simp only [nat4BitEnc, nat2Enc, pairBitEnc_length]; omega
  have hPow : ((nat4BitEnc ((q.j, q.T), (q.N, q.k))).length + 1) ^ dr ≤ 40 ^ dr * q.M_T ^ dr := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hLen dr
  unfold tmQueryToS1Inst
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, tmComap_timeOf, tmComap_spaceOf]
  have hc := hR ((q.j, q.T), (q.N, q.k))
  exact ⟨le_trans hc.1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cr hPow),
         le_trans hc.2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cr hPow)⟩

/-- **Paper Lemma 9, Step 2 (`lem:btn-pi` for `S_1^{(j)}`)**:
Given `Model.BTNOracleTM2` and `Model.UnconditionalLinnik5`, there exists a genuine `FinTM2`
machine with `TM2IODiscipline` computing `S_1^{(j)}(T; N, k)` for every `q : S1Query` in
bit time `2^(C_t * M_T / √(log M_T))` and working space `C_s * M_T ^ d_s`. -/
theorem s1EvalMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M : TM2Spec eS1Query natEnc s1Count) (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      Model.TM2IODiscipline M.tm ∧
      ∀ q : S1Query,
        (M.timeOf q : ℝ) ≤ (2 : ℝ) ^ (C_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) ∧
        M.spaceOf q ≤ C_s * q.M_T ^ d_s := by
  obtain ⟨M₀, C_edge, hM₀, hCedge, hBnd⟩ := s1CircuitDesc_bounds hL
  obtain ⟨Cb, db, hBuild⟩ := tmBuildS1Circuit_poly hL hM₀
  obtain ⟨M_inst, c_t, A_t, d_t, A_s, d_s, hc_pos, _, hInst⟩ :=
    contractCircuitFamilyTM2 hBTN
      (α := S1Instance M₀) (eInst := eS1Inst) (size := fun a => a.M')
      (fun a => by have := le_trans hM₀ a.hM'; omega)
      60 1 (fun a => by simpa only [pow_one] using (eS1Inst_len_bounds hM₀ a).2)
      (s1CircuitDesc (M₀ := M₀)) (tmBuildS1Circuit hM₀)
      Cb db Cb db (fun a => (hBuild a).1) (fun a => (hBuild a).2)
      (s1CircuitDesc_allWiresUsed hM₀) (s1CircuitDesc_nonempty hM₀)
      (2 * C_edge) 1 (fun a => by simpa only [pow_one] using (hBnd a).2.2.2)
      (fun a => by change 1 ≤ 2 * a.M'; have := le_trans hM₀ a.hM'; omega)
      ((3 * C_edge : ℕ) : ℝ) (by positivity)
      (fun a => by exact_mod_cast (hBnd a).2.1)
      (fun a => (hBnd a).2.2.1)
      (fun a => by
        change ((2 * a.M' : ℕ) : ℝ) ≤ ((3 * C_edge : ℕ) : ℝ) * (a.M' : ℝ)
        have hnat : 2 * a.M' ≤ 3 * C_edge * a.M' := Nat.mul_le_mul_right a.M' (by omega)
        exact_mod_cast hnat)
  obtain ⟨Cq, dq, hQ⟩ := tmQueryToS1Inst_poly M₀
  let M_raw := TM2Spec.comp (tmQueryToS1Inst M₀) M_inst
  have hfg : ∀ q : S1Query, (s1CircuitDesc (queryToInst M₀ q)).evalWireSum.val = s1Count q := fun q =>
    s1CircuitDesc_evalWireSum hL hM₀ (queryToInst M₀ q)
  let M_comp : TM2Spec eS1Query natEnc s1Count :=
    M_raw.weaken hfg M_raw.timeOf M_raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let M_io := tm2SpecToStrictIO_perInstance M_comp
  let M : TM2Spec eS1Query natEnc s1Count :=
    TM2Spec.of_perInstanceOutputs M_io.machine M_io.io M_io.timeOf M_io.spaceOf (fun q => ⟨M_io.runs q⟩)
  let d_all := max (max d_t dq) (max d_s 2)
  let A_time := 100 * (A_t + Cq + 100 * (M₀ + 10))
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb A_time d_all c_t hc_pos 2 (M₀ + 1)
  let C_s := 100 * (A_s + Cq + 100) * (M₀ + 4) ^ (d_all + 1)
  refine ⟨M, C_t, C_s, d_all + 1, hCt_pos, M_io.io, fun q => ?_⟩
  set a := queryToInst M₀ q
  have hMT2 : 2 ≤ q.M_T := by unfold S1Query.M_T; omega
  have hMT1 : 1 ≤ q.M_T := by omega
  have hM'2 : 2 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
  have hM'_le : a.M' ≤ 2 * q.M_T + (M₀ + 1) := by
    change (natEnc q.N).length + (natEnc q.T).length + M₀ + 1 ≤ 2 * (max (natEnc q.N).length (natEnc q.T).length + 2) + (M₀ + 1)
    omega
  have hM'_mul : a.M' ≤ (M₀ + 4) * q.M_T := by nlinarith only [hM'_le, hMT2]
  have hInst_q := hInst a
  have hQ_q := hQ q
  have hInL : (eS1Query q).length ≤ 20 * q.M_T := by
    have hNL : (natEnc q.N).length ≤ q.M_T := by unfold S1Query.M_T; omega
    have hTL : (natEnc q.T).length ≤ q.M_T := by unfold S1Query.M_T; omega
    have hkL : (natEnc q.k).length ≤ q.M_T := le_trans (natEnc_length_mono (le_of_lt q.hk)) hNL
    have hjL : (natEnc q.j).length ≤ 5 := by
      have : q.j < 2 ^ 5 := by have := q.hj30; omega
      by_cases h0 : q.j = 0
      · rw [h0, natEnc_length_zero]; omega
      · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr this
        have h1 := natEnc_length_le_log2_add_one q.j; omega
    unfold eS1Query; simp only [nat4BitEnc, nat2Enc, pairBitEnc_length]; omega
  have hMidL : (eS1Inst a).length ≤ 60 * a.M' := (eS1Inst_len_bounds hM₀ a).2
  have hOutL : (natEnc (s1Count q)).length ≤ q.M_T := by
    have hcard : s1Count q ≤ q.T + 1 := by
      unfold s1Count
      have h1 := Finset.card_filter_le (Finset.Icc 4 (intRoot q.T q.j)) (fun n => n ^ q.j ≡ q.k [MOD q.N])
      have h2 : (Finset.Icc 4 (intRoot q.T q.j)).card ≤ intRoot q.T q.j + 1 := by simp [Nat.card_Icc]; omega
      have h3 := intRoot_le_self q.T q.j; omega
    have h1 := natEnc_length_mono hcard
    have h2 := BTNEngine.natEnc_length_succ_le q.T
    unfold S1Query.M_T; omega
  have hOutEq : (natEnc (s1CircuitDesc a).evalWireSum.val).length = (natEnc (s1Count q)).length := by
    rw [hfg q]
  constructor
  · have hTime_eq : M.timeOf q = 2 * M_comp.timeOf q + 4 * (eS1Query q).length + 4 * (natEnc (s1Count q)).length + 12 := rfl
    have hComp_t : M_comp.timeOf q = M_raw.timeOf q := rfl
    have hComp_le : M_raw.timeOf q ≤ 2 * (tmQueryToS1Inst M₀).timeOf q + 2 * M_inst.timeOf a +
        4 * (eS1Query q).length + 4 * (eS1Inst a).length + 4 * (natEnc (s1Count q)).length + 18 := by
      have h := tm2Spec_comp_timeOf (tmQueryToS1Inst M₀) M_inst q
      rw [hOutEq] at h; exact le_of_eq h
    have hExp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
      apply Real.one_le_rpow (by norm_num)
      have : 0 < Real.log (a.M' : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a.M' by omega))
      positivity
    have hM'r1 : (1 : ℝ) ≤ (a.M' : ℝ) := by exact_mod_cast (show 1 ≤ a.M' by omega)
    have hM'pow_t : (a.M' : ℝ) ^ d_t ≤ (a.M' : ℝ) ^ d_all :=
      pow_le_pow_right₀ hM'r1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hMT_le_a : q.M_T ≤ a.M' := by
      have : max (natEnc q.N).length (natEnc q.T).length ≤ (natEnc q.N).length + (natEnc q.T).length := by omega
      have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
      change max (natEnc q.N).length (natEnc q.T).length + 2 ≤ (natEnc q.N).length + (natEnc q.T).length + M₀ + 1
      omega
    have hQpow_le : q.M_T ^ dq ≤ a.M' ^ d_all :=
      le_trans (Nat.pow_le_pow_left hMT_le_a dq)
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hM'1_le : a.M' ≤ a.M' ^ d_all := by
      simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ a.M' by omega)
        (le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hT_nat : (M.timeOf q : ℝ) ≤
        (A_time : ℝ) * (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
      have h1 : (M.timeOf q : ℝ) ≤ 4 * (M_inst.timeOf a : ℝ) + 4 * ((tmQueryToS1Inst M₀).timeOf q : ℝ) +
          20 * (eS1Query q).length + 12 * (eS1Inst a).length + 12 * (natEnc (s1Count q)).length + 100 := by
        rw [hTime_eq, hComp_t]
        exact_mod_cast (show 2 * M_raw.timeOf q + 4 * (eS1Query q).length + 4 * (natEnc (s1Count q)).length + 12 ≤
          4 * M_inst.timeOf a + 4 * (tmQueryToS1Inst M₀).timeOf q +
          20 * (eS1Query q).length + 12 * (eS1Inst a).length + 12 * (natEnc (s1Count q)).length + 100 by omega)
      have hInst_r : (M_inst.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_all *
          (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hM'pow_t (by positivity : (0 : ℝ) ≤ (A_t : ℝ))
        have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))))
        exact le_trans hInst_q.1 hmul2
      have hRest_nat : 4 * (tmQueryToS1Inst M₀).timeOf q + 20 * (eS1Query q).length +
          12 * (eS1Inst a).length + 12 * (natEnc (s1Count q)).length + 100 ≤
          (4 * Cq + 2000) * a.M' ^ d_all := by
        have h1pow : 1 ≤ a.M' ^ d_all := one_le_pow₀ (by omega)
        have hCq : Cq * q.M_T ^ dq ≤ Cq * a.M' ^ d_all := Nat.mul_le_mul_left Cq hQpow_le
        have hring : (4 * Cq + 2000) * a.M' ^ d_all = 4 * (Cq * a.M' ^ d_all) + 2000 * a.M' ^ d_all := by ring
        omega
      have hRest_r : (4 * ((tmQueryToS1Inst M₀).timeOf q : ℝ) + 20 * (eS1Query q).length +
          12 * (eS1Inst a).length + 12 * (natEnc (s1Count q)).length + 100) ≤
          ((4 * Cq + 2000 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all *
            (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
        have hcast : (4 * ((tmQueryToS1Inst M₀).timeOf q : ℝ) + 20 * (eS1Query q).length +
            12 * (eS1Inst a).length + 12 * (natEnc (s1Count q)).length + 100) ≤
            ((4 * Cq + 2000 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by exact_mod_cast hRest_nat
        have hnn : (0 : ℝ) ≤ ((4 * Cq + 2000 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by positivity
        nlinarith only [hcast, hExp_ge1, hnn]
      have hcoeff : (4 : ℝ) * (A_t : ℝ) + ((4 * Cq + 2000 : ℕ) : ℝ) ≤ (A_time : ℝ) := by
        dsimp only [A_time]; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
        positivity
      nlinarith only [h1, hInst_r, hRest_r, hcoeff, hfac_nn]
    exact le_trans hT_nat (hAbs q.M_T a.M' hMT2 hM'2 hM'_le)
  · change M_io.spaceOf q + (eS1Query q).length + (natEnc (s1Count q)).length ≤ C_s * q.M_T ^ (d_all + 1)
    have hSp_io : M_io.spaceOf q = max (M_raw.spaceOf q) (max (eS1Query q).length (natEnc (s1Count q)).length) + 1 := rfl
    have hComp_le : M_raw.spaceOf q ≤ (tmQueryToS1Inst M₀).spaceOf q + M_inst.spaceOf a +
        2 * (eS1Query q).length + (eS1Inst a).length + 2 * (natEnc (s1Count q)).length + 1 := by
      have h := tm2Spec_comp_spaceOf_le (tmQueryToS1Inst M₀) M_inst q
      change M_raw.spaceOf q ≤ _ at h
      rw [hOutEq] at h; exact h
    set U := (M₀ + 4) ^ (d_all + 1) * q.M_T ^ (d_all + 1)
    have hM'pow_s : a.M' ^ d_s ≤ U := by
      have h1 := Nat.pow_le_pow_left hM'_mul d_s
      rw [mul_pow] at h1
      have h2 := Nat.pow_le_pow_right (show 1 ≤ M₀ + 4 by omega) (show d_s ≤ d_all + 1 by dsimp only [d_all]; omega)
      have h3 := Nat.pow_le_pow_right hMT1 (show d_s ≤ d_all + 1 by dsimp only [d_all]; omega)
      exact le_trans h1 (Nat.mul_le_mul h2 h3)
    have hQpow_s : q.M_T ^ dq ≤ U := by
      have h1 : q.M_T ^ dq ≤ q.M_T ^ (d_all + 1) :=
        Nat.pow_le_pow_right hMT1 (by dsimp only [d_all]; omega)
      exact le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hMT_s : q.M_T ≤ U := by
      have h1 : q.M_T ≤ q.M_T ^ (d_all + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right hMT1 (show 1 ≤ d_all + 1 by omega)
      exact le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hM'_s : a.M' ≤ U := by
      have h1 := Nat.pow_le_pow_right (show 1 ≤ M₀ + 4 by omega) (show 1 ≤ d_all + 1 by omega)
      have h2 := Nat.pow_le_pow_right hMT1 (show 1 ≤ d_all + 1 by omega)
      rw [pow_one] at h1 h2
      exact le_trans hM'_mul (Nat.mul_le_mul h1 h2)
    have hU1 : 1 ≤ U := le_trans hMT1 hMT_s
    have hCsU : C_s * q.M_T ^ (d_all + 1) = 100 * (A_s * U) + 100 * (Cq * U) + 10000 * U := by
      dsimp only [C_s, U]; ring
    have hAs : M_inst.spaceOf a ≤ A_s * U := le_trans hInst_q.2 (Nat.mul_le_mul_left A_s hM'pow_s)
    have hCq : (tmQueryToS1Inst M₀).spaceOf q ≤ Cq * U := le_trans hQ_q.2 (Nat.mul_le_mul_left Cq hQpow_s)
    rw [hSp_io, hCsU]
    omega

end PrimeDirichletTM2.TM2.SubexpLeastPrime
