import PrimeDirichletTM2.MultSummatory.DivisorTotientTM2
import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxCircuitTM2
import PrimeDirichletTM2.BTNMath.CRTMatrixChain

/-!
# Mertens Dyadic-Box Base BTN Circuit & `FinTM2` Builder (`MertensBoxCircuitTM2`)

Concrete base indicator BTN circuit family for Remark 1 (Mertens sum `M(N) = 1 + ∑_{2 ≤ d ≤ N} μ(d)`),
ready for Stage B3 phase-only `QuadratureMachine` + `matrixChain_driver_tm2`:

1. `MertensBoxInstance M₀` & unary-`M'`-padded encoding `eMertensBoxInst`.
2. Concrete indicator circuit `mertensBoxCircuitDesc a` over `4 * M'` primary wires `(d, h, u, v)`
   with `2 * M'` designated bit wires `mertensBoxDesignatedWires a = List.range (2 * a.M')` (`(d, h)`),
   enforcing `2 ≤ d ≤ N`, `2^{ℓ_d} ≤ d < 2^{ℓ_d + 1}`, `1 ≤ h < d`, and unique bounded Bézout
   witness `1 ≤ u < d, v < h, u * h = v * d + 1`.
3. `mertensBoxCircuitDesc_isIndicator`, `mertensBoxCircuitDesc_allWiresUsed`,
   `mertensBoxCircuitDesc_bounds` (`edgeCount ≤ C * M'`, `maxGateArity ≤ ⌈(M')^(9/10)⌉₊`,
   `normalizeFanout.maxDegree ≤ ⌈(M')^(9/10)⌉₊`, `nWires + gates.length ≤ 2 * C * M'`).
4. Exact witness bijection (`mertensBox_bijection_and_support_card`), support bound `|D| ≤ 2^(2 * M')`,
   weighted sum transfer (`mertensBox_baseSupport_sum_eq`), and exact Möbius box identity
   (`mertensBox_witness_sum_eq_moebius`).
5. Constructive `[irreducible]` `FinTM2` builder `tmBuildMertensBoxCircuit` with polynomial
   time/space certificate `tmBuildMertensBoxCircuit_poly` and unified `mertensBoxCircuit_summary`.
-/

open scoped Classical ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: `MertensBoxInstance`, Circuit State, and Structural Bounds -/

/-- Validated dyadic-box instance for the Mertens sum `M(N)` (`1 ≤ ℓ_d < M'`, `2 ≤ N < 2^M'`). -/
structure MertensBoxInstance (M₀ : ℕ) where
  N : ℕ
  M' : ℕ
  ℓ_d : ℕ
  hN2 : 2 ≤ N
  hN_lt : N < 2 ^ M'
  hℓd_lo : 1 ≤ ℓ_d
  hℓd_hi : ℓ_d < M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded binary encoding of `MertensBoxInstance M₀`. -/
def eMertensBoxInst {M₀ : ℕ} (a : MertensBoxInstance M₀) : List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) boolListBitEnc
    (((a.N, a.M'), a.ℓ_d), List.replicate a.M' false)

lemma eMertensBoxInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : MertensBoxInstance M₀) :
    a.M' ≤ (eMertensBoxInst a).length ∧ (eMertensBoxInst a).length ≤ 30 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hNL : (natEnc a.N).length ≤ a.M' := by
    have h0 : a.N ≠ 0 := by have := a.hN2; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr a.hN_lt
    have h1 := natEnc_length_le_log2_add_one a.N; omega
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hldL : (natEnc a.ℓ_d).length ≤ a.M' := le_trans (natEnc_length_le_self a.ℓ_d) (le_of_lt a.hℓd_hi)
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eMertensBoxInst
  simp only [pairBitEnc_length, nat2Enc, hrep]
  omega

/-- Concrete `CircuitState` for a Mertens dyadic box `2^{ℓ_d} ≤ d < 2^{ℓ_d + 1}`. -/
noncomputable def mertensBoxCircuitState {M₀ : ℕ} (a : MertensBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := initBusState 4 M'
  let dBus := busAt M' 0; let hBus := busAt M' 1
  let uBus := busAt M' 2; let vBus := busAt M' 3
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ hBus, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ uBus, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ vBus, w < s0.nWires := busAt_bounds (by decide)
  let s1 := rangeGadget s0 dBus hd0 2 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 dBus hd0 2 a.N).1.1
  let s2 := rangeGadget s1 dBus (fun w hw => lt_of_lt_of_le (hd0 w hw) hs01)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 dBus _ _ _).1.1
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 hs12
  bezoutStage s2 M' a.N dBus hBus uBus vBus
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 2) (busAt_length M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) hs02)

/-- Concrete base `CircuitDesc` for a Mertens dyadic box (`P = 2 * M' + 1`). -/
noncomputable def mertensBoxCircuitDesc {M₀ : ℕ} (a : MertensBoxInstance M₀) : CircuitDesc :=
  (mertensBoxCircuitState a).toCircuitDesc (2 * a.M' + 1)

/-- The `2 * M'` designated bit wires `(d_0..d_{M'-1}, h_0..h_{M'-1})` of `mertensBoxCircuitDesc a`. -/
def mertensBoxDesignatedWires {M₀ : ℕ} (a : MertensBoxInstance M₀) : List ℕ :=
  List.range (2 * a.M')

lemma mertensBoxCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : MertensBoxInstance M₀) :
    StateGood (mertensBoxCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have h2lt : 2 < 2 ^ a.M' := lt_of_le_of_lt a.hN2 a.hN_lt
  unfold mertensBoxCircuitState; dsimp only
  set s0 := initBusState 4 a.M'
  have hd0 : ∀ w ∈ busAt a.M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ busAt a.M' 1, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ busAt a.M' 2, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ busAt a.M' 3, w < s0.nWires := busAt_bounds (by decide)
  have h01 := rangeGadget_ext_covers_xs s0 (busAt a.M' 0) hd0 2 a.N a.hN2
    (by rw [busAt_length]; exact h2lt) (by rw [busAt_length]; exact a.hN_lt)
  set s1 := rangeGadget s0 (busAt a.M' 0) hd0 2 a.N
  have h12 := rangeGadget_ext s1 (busAt a.M' 0) (fun w hw => lt_of_lt_of_le (hd0 w hw) h01.1.nw_le)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  set s2 := rangeGadget s1 (busAt a.M' 0) _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs02 : s0.nWires ≤ s2.nWires := le_trans h01.1.nw_le h12.nw_le
  have h23 := bezoutStage_ext s2 a.M' a.N hM16
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) hs02)
  have hAll : StateExtGood s0 (bezoutStage s2 a.M' a.N _ _ _ _ _ _ _ _ _ _ _ _) :=
    (h01.1.trans h12).trans h23.1
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h | h
    · exact absurd h (by simp [s0, initBusState])
    · exact h⟩
  by_cases hw0 : w < 4 * a.M'
  · by_cases c0 : w < a.M'
    · obtain ⟨g, hg, hgw⟩ := h01.2 w (mem_busAt_of_bounds (b := 0) (by omega) (by omega))
      exact ⟨g, h23.1.gates_sub _ (h12.gates_sub _ hg), hgw⟩
    · by_cases c1 : w < 2 * a.M'
      · exact h23.2.1 w (mem_busAt_of_bounds (b := 1) (by omega) (by omega))
      · by_cases c2 : w < 3 * a.M'
        · exact h23.2.2.1 w (mem_busAt_of_bounds (b := 2) (by omega) (by omega))
        · exact h23.2.2.2 w (mem_busAt_of_bounds (b := 3) (by omega) (by omega))
  · exact hAll.cov_new w (by change 4 * a.M' ≤ w; omega) hw

theorem mertensBoxCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : MertensBoxInstance M₀) :
    (mertensBoxCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (mertensBoxCircuitState_stateGood hM₀ a) (2 * a.M' + 1)

theorem mertensBoxCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 16 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : MertensBoxInstance M₀,
        (mertensBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (mertensBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (mertensBoxCircuitDesc a).maxGateArity ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (mertensBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (mertensBoxCircuitDesc a).nWires + (mertensBoxCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' ∧
        (mertensBoxCircuitDesc a).P = 2 * a.M' + 1 := by
  obtain ⟨C_m, C_dm, hCm1, _, hbez⟩ := bezoutStage_cost hL
  obtain ⟨M₀, hM₀, hdeg⟩ := exists_deg_threshold C_dm
  let C_edge := 2 * C_m + 120
  refine ⟨M₀, C_edge, hM₀, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hState : (mertensBoxCircuitState a).edgeCount ≤ C_edge * a.M' ∧
      ((mertensBoxCircuitState a).maxGateArity : ℝ) ≤
        max 6 ((C_dm : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
    unfold mertensBoxCircuitState; dsimp only
    set s0 := initBusState 4 a.M'
    have h1 := rangeGadget_spec s0 (busAt a.M' 0) (busAt_bounds (by decide)) 2 a.N
    set s1 := rangeGadget s0 (busAt a.M' 0) _ 2 a.N
    have h2 := rangeGadget_spec s1 (busAt a.M' 0)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.1)
      (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
    set s2 := rangeGadget s1 (busAt a.M' 0) _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
    have hs02 : s0.nWires ≤ s2.nWires := le_trans h1.1.1 h2.1.1
    have h3 := hbez s2 a.M' a.N (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
      (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs02)
    constructor
    · have hs0e : s0.edgeCount = 0 := rfl
      have he1 : s1.edgeCount ≤ 14 * a.M' + 8 := by simpa [hs0e, busAt_length] using h1.2.1
      have he2 : s2.edgeCount ≤ s1.edgeCount + 14 * a.M' + 8 := by simpa [busAt_length] using h2.2.1
      have hring : C_edge * a.M' = (2 * C_m + 60) * a.M' + 60 * a.M' := by dsimp only [C_edge]; ring
      exact le_trans h3.1 (by omega)
    · have ha0 : s0.maxGateArity = 0 := rfl
      have ha2 : s2.maxGateArity ≤ 6 := by have := h1.2.2; have := h2.2.2; omega
      have ha2r : (s2.maxGateArity : ℝ) ≤ 6 := by exact_mod_cast ha2
      exact le_trans h3.2 (max_le (le_trans ha2r (le_max_left _ _)) (le_max_right _ _))
  have hGood := mertensBoxCircuitState_stateGood hM₀ a
  have hnw : (mertensBoxCircuitDesc a).nWires ≤ (mertensBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (2 * a.M' + 1)
  have hgl : (mertensBoxCircuitDesc a).gates.length ≤ (mertensBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (2 * a.M' + 1)
  have hDegRaw := hdeg a.M' a.hM' (mertensBoxCircuitDesc a).maxGateArity hState.2
  refine ⟨hState.1, ?_, le_trans (le_max_right 3 _) hDegRaw,
    le_trans (mertensBoxCircuitDesc a).normalizeFanout_maxDegree_le hDegRaw, ?_, rfl⟩
  · have hne := (mertensBoxCircuitDesc a).normalizeFanout_edgeCount_le
    have hce : (mertensBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 3 * (C_edge * a.M') = 3 * C_edge * a.M' := by ring
    omega
  · have hce : (mertensBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 2 * (C_edge * a.M') = 2 * C_edge * a.M' := by ring
    omega

/-! ## Section 2: Exact Witness Bijection, Support Cardinality `|D| ≤ 2^(2 * M')`, and Phase Sum -/

/-- Exact admissible witness predicate for a Mertens dyadic box `2^{ℓ_d} ≤ d < 2^{ℓ_d + 1}`. -/
def IsMertensBoxWitness {M₀ : ℕ} (a : MertensBoxInstance M₀) (d h u v : ℕ) : Prop :=
  2 ≤ d ∧ d ≤ a.N ∧ 2 ^ a.ℓ_d ≤ d ∧ d < 2 ^ (a.ℓ_d + 1) ∧
  1 ≤ h ∧ h < d ∧ 1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1

/-- Finite set of admissible witness 4-tuples `(d, h, u, v)` in the Mertens dyadic box. -/
noncomputable def mertensBoxWitnesses {M₀ : ℕ} (a : MertensBoxInstance M₀) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.range (2 ^ a.M')
  (R ×ˢ R ×ˢ R ×ˢ R).filter (fun t => IsMertensBoxWitness a t.1 t.2.1 t.2.2.1 t.2.2.2)

theorem mertensBoxCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : MertensBoxInstance M₀) :
    ExtendsUniquely (initBusState 4 a.M') (mertensBoxCircuitState a) (fun val =>
      IsMertensBoxWitness a
        (busVal (busAt a.M' 0) val) (busVal (busAt a.M' 1) val)
        (busVal (busAt a.M' 2) val) (busVal (busAt a.M' 3) val)) := by
  unfold mertensBoxCircuitState; dsimp only
  set s0 := initBusState 4 a.M'
  have hd0 : ∀ w ∈ busAt a.M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ busAt a.M' 1, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ busAt a.M' 2, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ busAt a.M' 3, w < s0.nWires := busAt_bounds (by decide)
  have h1 := (rangeGadget_spec s0 (busAt a.M' 0) hd0 2 a.N).1
  set s1 := rangeGadget s0 (busAt a.M' 0) hd0 2 a.N
  have h2 := (rangeGadget_spec s1 (busAt a.M' 0) (fun w hw => lt_of_lt_of_le (hd0 w hw) h1.1)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)).1
  set s2 := rangeGadget s1 (busAt a.M' 0) _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs02 : s0.nWires ≤ s2.nWires := le_trans h1.1 h2.1
  have h3 := bezoutStage_extends hL s2 a.M' a.N
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) hs02)
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hd0 w hw))])
  have h03 := h02.trans h3 (fun v₁ v₂ heq => by
    dsimp only
    rw [busVal_congr (fun w hw => heq w (hd0 w hw)), busVal_congr (fun w hw => heq w (hh0 w hw)),
        busVal_congr (fun w hw => heq w (hu0 w hw)), busVal_congr (fun w hw => heq w (hv0 w hw))])
  rcases h03 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  have hpow1 : 1 ≤ 2 ^ (a.ℓ_d + 1) := Nat.one_le_pow _ _ (by decide)
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; unfold IsMertensBoxWitness; dsimp only
  constructor
  · rintro ⟨hd2, hdN, hld1, hld2, hh1, hhd, hu1, hud, hvh, hbez⟩
    exact ⟨⟨⟨hd2, hdN⟩, ⟨hld1, by omega⟩⟩, hh1, by omega, hhd, hu1, by omega, hud, hvh, hbez⟩
  · rintro ⟨⟨⟨hd2, hdN⟩, ⟨hld1, hld2⟩⟩, hh1, _, hhd, hu1, _, hud, hvh, hbez⟩
    exact ⟨hd2, hdN, hld1, by omega, hh1, hhd, hu1, hud, hvh, hbez⟩

theorem mertensBoxCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : MertensBoxInstance M₀) :
    (mertensBoxCircuitDesc a).IsIndicator := by
  rcases mertensBoxCircuitState_extends hL a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (mertensBoxCircuitDesc a).gates = gs := by
    change (mertensBoxCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg
  exact hind g hg

lemma mertensBoxCircuitDesc_nWires_ge (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : MertensBoxInstance M₀) :
    4 * a.M' ≤ (mertensBoxCircuitDesc a).nWires :=
  (mertensBoxCircuitState_extends hL a).1

lemma mertensBoxDesignatedWires_bounds (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : MertensBoxInstance M₀) :
    ∀ w ∈ mertensBoxDesignatedWires a, w < (mertensBoxCircuitDesc a).nWires := by
  intro w hw
  simp only [mertensBoxDesignatedWires, List.mem_range] at hw
  have h4 := mertensBoxCircuitDesc_nWires_ge hL a
  omega

/-- Restriction of a satisfying assignment to the `2 * M'` designated wires `(d, h)`. -/
def mertensBoxRestrictDesign {M₀ : ℕ} (a : MertensBoxInstance M₀)
    (h2 : 2 * a.M' ≤ (mertensBoxCircuitDesc a).nWires)
    (w : Fin (mertensBoxCircuitDesc a).nWires → Bool) : Fin (2 * a.M') → Bool :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h2⟩

/-- Designated-wire support `D ⊆ {0, 1}^{2 * M'}` on `(d, h)`. -/
noncomputable def mertensBoxDesignSupport (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : MertensBoxInstance M₀) : Finset (Fin (2 * a.M') → Bool) :=
  (baseSupport (mertensBoxCircuitDesc a)).image
    (mertensBoxRestrictDesign a (le_trans (by omega) (mertensBoxCircuitDesc_nWires_ge hL a)))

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

/-- Exact weighted sum bijection between `baseSupport (mertensBoxCircuitDesc a)` and
`mertensBoxWitnesses a` for any weight function `F : ℕ → ℕ → ℂ` of `(d, h)`. -/
theorem mertensBox_baseSupport_sum_eq (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : MertensBoxInstance M₀) (F : ℕ → ℕ → ℂ) :
    ∑ w ∈ baseSupport (mertensBoxCircuitDesc a),
        F (busVal (busAt a.M' 0) (extendWire (mertensBoxCircuitDesc a) w))
          (busVal (busAt a.M' 1) (extendWire (mertensBoxCircuitDesc a) w)) =
      ∑ t ∈ mertensBoxWitnesses a, F t.1 t.2.1 := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hExt := mertensBoxCircuitState_extends hL a
  have h4 : 4 * a.M' ≤ (mertensBoxCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (mertensBoxCircuitDesc a).gates = gs := by
    change (mertensBoxCircuitState a).gates = gs; rw [hgs]; rfl
  set D := mertensBoxCircuitDesc a
  apply Finset.sum_bij (fun w _ =>
    (busVal (busAt a.M' 0) (extendWire D w), busVal (busAt a.M' 1) (extendWire D w),
     busVal (busAt a.M' 2) (extendWire D w), busVal (busAt a.M' 3) (extendWire D w)))
  · intro w hw
    rw [mem_baseSupport_iff_gatesSat, hgs_eq] at hw
    have hW := (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩
    simp only [mertensBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by simpa [busAt_length] using busVal_lt (busAt a.M' 0) (extendWire D w),
            by simpa [busAt_length] using busVal_lt (busAt a.M' 1) (extendWire D w),
            by simpa [busAt_length] using busVal_lt (busAt a.M' 2) (extendWire D w),
            by simpa [busAt_length] using busVal_lt (busAt a.M' 3) (extendWire D w)⟩, hW⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_baseSupport_iff_gatesSat, hgs_eq] at hw₁ hw₂
    have heq4 : ∀ i < 4 * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
      let b := i / a.M'; let r := i % a.M'
      have hb : b < 4 := Nat.div_lt_of_lt_mul (by omega)
      have hr : r < a.M' := Nat.mod_lt i hMpos
      have hir : b * a.M' + r = i := by dsimp only [b, r]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
      have hbus : busVal (busAt a.M' b) (extendWire D w₁) = busVal (busAt a.M' b) (extendWire D w₂) := by
        have h1 := congrArg Prod.fst hEq; have h2 := congrArg (fun p => p.2.1) hEq
        have h3 := congrArg (fun p => p.2.2.1) hEq; have h4' := congrArg (fun p => p.2.2.2) hEq
        interval_cases b <;> assumption
      unfold extendWire at hbus
      rw [busVal_busAt_of_fn h4 hb w₁, busVal_busAt_of_fn h4 hb w₂] at hbus
      have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨r, hr⟩
      have hilt : i < D.nWires := lt_of_lt_of_le hi h4
      have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + r, by omega⟩ := by simp [extendWire, hilt, hir]
      have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + r, by omega⟩ := by simp [extendWire, hilt, hir]
      rw [h1, h2]; exact hbit
    funext ⟨i, hi⟩
    simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq4 hw₁ hw₂ i hi
  · rintro ⟨d, h, u, v⟩ ht
    simp only [mertensBoxWitnesses, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨hdL, hhL, huL, hvL⟩, hW⟩
    let v0 : ℕ → Bool := fun i =>
      match i / a.M' with
      | 0 => d.testBit (i % a.M')
      | 1 => h.testBit (i % a.M')
      | 2 => u.testBit (i % a.M')
      | _ => v.testBit (i % a.M')
    have hdiv_mod : ∀ b r, r < a.M' → (b * a.M' + r) / a.M' = b ∧ (b * a.M' + r) % a.M' = r := fun b r hr =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
    have hbus_v0 : ∀ b < 4, ∀ x, x < 2 ^ a.M' →
        (∀ r < a.M', v0 (b * a.M' + r) = x.testBit r) → busVal (busAt a.M' b) v0 = x := by
      intro b _ x hx hbit
      have hmap : (busAt a.M' b).map v0 = (List.range a.M').map (fun r => x.testBit r) := by
        apply List.ext_getElem
        · simp [busAt]
        · intro r _ hr2; have hr : r < a.M' := by simpa using hr2
          simp only [busAt, List.getElem_map, List.getElem_range]; exact hbit r hr
      unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit a.M' x hx
    have hd0 : busVal (busAt a.M' 0) v0 = d := hbus_v0 0 (by decide) d hdL (fun r hr => by
      have hdm := hdiv_mod 0 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hh0 : busVal (busAt a.M' 1) v0 = h := hbus_v0 1 (by decide) h hhL (fun r hr => by
      have hdm := hdiv_mod 1 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hu0 : busVal (busAt a.M' 2) v0 = u := hbus_v0 2 (by decide) u huL (fun r hr => by
      have hdm := hdiv_mod 2 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hv0 : busVal (busAt a.M' 3) v0 = v := hbus_v0 3 (by decide) v hvL (fun r hr => by
      have hdm := hdiv_mod 3 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp (by dsimp only; rw [hd0, hh0, hu0, hv0]; exact hW)
    let w : Fin D.nWires → Bool := fun i => v' i.val
    have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
    refine ⟨w, ?_, ?_⟩
    · rw [mem_baseSupport_iff_gatesSat, hgs_eq]
      intro g hg
      have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
        List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
      rw [hmap]; exact hv'_sat g hg
    · have hbus_w : ∀ b < 4, busVal (busAt a.M' b) (extendWire D w) = busVal (busAt a.M' b) v0 := fun b hb =>
        busVal_congr (fun i hi => by
          have hi4 := busAt_bounds (k := 4) hb i hi
          rw [hext_eq i (lt_of_lt_of_le hi4 h4), hv'_eq i hi4])
      simp only [hbus_w 0 (by decide), hbus_w 1 (by decide), hbus_w 2 (by decide), hbus_w 3 (by decide),
        hd0, hh0, hu0, hv0]
  · intro _ _; rfl

/-- Exact bijection, support cardinality `|D| ≤ 2^(2 * M')`, and contraction for `mertensBoxCircuitDesc`. -/
theorem mertensBox_bijection_and_support_card (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : MertensBoxInstance M₀) :
    (baseSupport (mertensBoxCircuitDesc a)).card = (mertensBoxWitnesses a).card ∧
    (mertensBoxDesignSupport hL a).card = (mertensBoxWitnesses a).card ∧
    (baseSupport (mertensBoxCircuitDesc a)).card ≤ 2 ^ (2 * a.M') ∧
    (mertensBoxDesignSupport hL a).card ≤ 2 ^ (2 * a.M') ∧
    (mertensBoxCircuitDesc a).evalWireSum.val = (mertensBoxWitnesses a).card := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hCardEq : (baseSupport (mertensBoxCircuitDesc a)).card = (mertensBoxWitnesses a).card := by
    have h := mertensBox_baseSupport_sum_eq hL hM₀ a (fun _ _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
    exact h
  have hExt := mertensBoxCircuitState_extends hL a
  have h4 : 4 * a.M' ≤ (mertensBoxCircuitDesc a).nWires := hExt.1
  have h2 : 2 * a.M' ≤ (mertensBoxCircuitDesc a).nWires := le_trans (by omega) h4
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (mertensBoxCircuitDesc a).gates = gs := by
    change (mertensBoxCircuitState a).gates = gs; rw [hgs]; rfl
  have hInjDesign : Set.InjOn (mertensBoxRestrictDesign a h2) (baseSupport (mertensBoxCircuitDesc a) : Set _) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [Finset.mem_coe, mem_baseSupport_iff_gatesSat, hgs_eq] at hw₁ hw₂
    have hW1 := (hex (extendWire (mertensBoxCircuitDesc a) w₁)).mpr ⟨extendWire (mertensBoxCircuitDesc a) w₁, fun _ _ => rfl, hw₁⟩
    have hW2 := (hex (extendWire (mertensBoxCircuitDesc a) w₂)).mpr ⟨extendWire (mertensBoxCircuitDesc a) w₂, fun _ _ => rfl, hw₂⟩
    have heq2 : ∀ i < 2 * a.M', extendWire (mertensBoxCircuitDesc a) w₁ i = extendWire (mertensBoxCircuitDesc a) w₂ i := fun i hi => by
      have h1 := congrFun hEq ⟨i, hi⟩
      simp only [mertensBoxRestrictDesign] at h1
      have hilt : i < (mertensBoxCircuitDesc a).nWires := lt_of_lt_of_le hi h2
      simpa [extendWire, hilt] using h1
    have hd_eq : busVal (busAt a.M' 0) (extendWire (mertensBoxCircuitDesc a) w₁) =
        busVal (busAt a.M' 0) (extendWire (mertensBoxCircuitDesc a) w₂) :=
      busVal_congr (fun i hi => heq2 i (by simp only [busAt, List.mem_map, List.mem_range] at hi; rcases hi with ⟨r, hr, rfl⟩; omega))
    have hh_eq : busVal (busAt a.M' 1) (extendWire (mertensBoxCircuitDesc a) w₁) =
        busVal (busAt a.M' 1) (extendWire (mertensBoxCircuitDesc a) w₂) :=
      busVal_congr (fun i hi => heq2 i (by simp only [busAt, List.mem_map, List.mem_range] at hi; rcases hi with ⟨r, hr, rfl⟩; omega))
    rcases hW1 with ⟨hd2, _, _, _, hh1, hhd, hu1, hud, hvh, hbez1⟩
    rcases hW2 with ⟨_, _, _, _, _, _, hu2, hud2, hvh2, hbez2⟩
    rw [← hd_eq] at hud2 hbez2
    rw [← hh_eq] at hvh2 hbez2
    obtain ⟨hu_eq, hv_eq⟩ := bezout_witness_unique hd2 hh1 hhd hu1 hud hvh hbez1 hu2 hud2 hvh2 hbez2
    have heq4 : ∀ i < 4 * a.M', extendWire (mertensBoxCircuitDesc a) w₁ i = extendWire (mertensBoxCircuitDesc a) w₂ i := fun i hi => by
      by_cases hi2 : i < 2 * a.M'
      · exact heq2 i hi2
      · by_cases hi3 : i < 3 * a.M'
        · unfold extendWire at hu_eq
          rw [busVal_busAt_of_fn h4 (by decide) w₁, busVal_busAt_of_fn h4 (by decide) w₂] at hu_eq
          have hbit := congrFun (bitsToNat_injective a.M' hu_eq) ⟨i - 2 * a.M', by omega⟩
          have hilt : i < (mertensBoxCircuitDesc a).nWires := lt_of_lt_of_le hi h4
          have hir : 2 * a.M' + (i - 2 * a.M') = i := by omega
          have h1 : extendWire (mertensBoxCircuitDesc a) w₁ i = w₁ ⟨2 * a.M' + (i - 2 * a.M'), by omega⟩ := by simp [extendWire, hilt, hir]
          have h2' : extendWire (mertensBoxCircuitDesc a) w₂ i = w₂ ⟨2 * a.M' + (i - 2 * a.M'), by omega⟩ := by simp [extendWire, hilt, hir]
          rw [h1, h2']; exact hbit
        · unfold extendWire at hv_eq
          rw [busVal_busAt_of_fn h4 (by decide) w₁, busVal_busAt_of_fn h4 (by decide) w₂] at hv_eq
          have hbit := congrFun (bitsToNat_injective a.M' hv_eq) ⟨i - 3 * a.M', by omega⟩
          have hilt : i < (mertensBoxCircuitDesc a).nWires := lt_of_lt_of_le hi h4
          have hir : 3 * a.M' + (i - 3 * a.M') = i := by omega
          have h1 : extendWire (mertensBoxCircuitDesc a) w₁ i = w₁ ⟨3 * a.M' + (i - 3 * a.M'), by omega⟩ := by simp [extendWire, hilt, hir]
          have h2' : extendWire (mertensBoxCircuitDesc a) w₂ i = w₂ ⟨3 * a.M' + (i - 3 * a.M'), by omega⟩ := by simp [extendWire, hilt, hir]
          rw [h1, h2']; exact hbit
    funext ⟨i, hi⟩
    have hu := huniq (extendWire (mertensBoxCircuitDesc a) w₁) (extendWire (mertensBoxCircuitDesc a) w₂) heq4 hw₁ hw₂ i hi
    simpa [extendWire, hi] using hu
  have hDesignCard : (mertensBoxDesignSupport hL a).card = (mertensBoxWitnesses a).card := by
    unfold mertensBoxDesignSupport; rw [Finset.card_image_of_injOn hInjDesign, hCardEq]
  have hSupportLe : (mertensBoxWitnesses a).card ≤ 2 ^ (2 * a.M') := by
    rw [← hDesignCard]
    have h1 := Finset.card_le_univ (mertensBoxDesignSupport hL a)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
  have hContr : (mertensBoxCircuitDesc a).evalWireSum.val = (mertensBoxWitnesses a).card := by
    have hCov := mertensBoxCircuitDesc_allWiresUsed hM₀ a
    have hInd := mertensBoxCircuitDesc_isIndicator hL a
    have hsum : (mertensBoxCircuitDesc a).evalWireSum = ((baseSupport (mertensBoxCircuitDesc a)).card : ZMod (2 ^ (2 * a.M' + 1))) := by
      unfold CircuitDesc.evalWireSum baseSupport
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hsat : ∀ g : Fin (mertensBoxCircuitDesc a).gates.length,
          gatePred ((mertensBoxCircuitDesc a).gates.get g).kind ((mertensBoxCircuitDesc a).readGate w g)
      · rw [ite_eq_left hsat, Nat.cast_one]
        refine Finset.prod_eq_one fun g _ => ?_
        have hgi := hInd _ (List.get_mem _ g)
        rw [evalGate_eq_ite_of_isIndicator hgi, ite_eq_left (hsat g)]
      · rw [ite_eq_right hsat, Nat.cast_zero]
        push Not at hsat; obtain ⟨g, hg⟩ := hsat
        refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
        have hgi := hInd _ (List.get_mem _ g)
        rw [evalGate_eq_ite_of_isIndicator hgi, ite_eq_right hg]
    have hlt : (mertensBoxWitnesses a).card < 2 ^ (2 * a.M' + 1) := by
      have : 2 ^ (2 * a.M') < 2 ^ (2 * a.M' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rw [hsum, hCardEq]
    exact ZMod.val_natCast_of_lt hlt
  exact ⟨hCardEq, hDesignCard, by omega, by omega, hContr⟩

/-- Exact complex Möbius identity on a Mertens dyadic box. -/
theorem mertensBox_witness_sum_eq_moebius {M₀ : ℕ} (a : MertensBoxInstance M₀) :
    ∑ t ∈ mertensBoxWitnesses a,
        Complex.exp (2 * Real.pi * Complex.I * (t.2.1 : ℂ) / (t.1 : ℂ)) =
      ∑ d ∈ (Finset.Icc 2 a.N).filter (fun d => 2 ^ a.ℓ_d ≤ d ∧ d < 2 ^ (a.ℓ_d + 1)),
        (ArithmeticFunction.moebius d : ℂ) := by
  set Dbox := (Finset.Icc 2 a.N).filter (fun d => 2 ^ a.ℓ_d ≤ d ∧ d < 2 ^ (a.ℓ_d + 1))
  have hbij : ∑ t ∈ mertensBoxWitnesses a,
        Complex.exp (2 * Real.pi * Complex.I * (t.2.1 : ℂ) / (t.1 : ℂ)) =
      ∑ p ∈ Dbox.sigma bezoutWitnesses,
        Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ) / (p.1 : ℂ)) := by
    apply Finset.sum_bij (fun t _ => (⟨t.1, (t.2.1, t.2.2.1, t.2.2.2)⟩ : Σ _ : ℕ, ℕ × ℕ × ℕ))
    · rintro ⟨d, h, u, v⟩ ht
      dsimp only [mertensBoxWitnesses] at ht
      rw [Finset.mem_filter] at ht
      rcases ht.2 with ⟨hd2, hdN, hld1, hld2, hh1, hhd, hu1, hud, hvh, hbez⟩
      simp only [Dbox, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_bezoutWitnesses]
      exact ⟨⟨⟨hd2, hdN⟩, hld1, hld2⟩, hh1, hhd, hu1, hud, hvh, hbez⟩
    · rintro ⟨d₁, h₁, u₁, v₁⟩ _ ⟨d₂, h₂, u₂, v₂⟩ _ hEq
      have hd := congrArg Sigma.fst hEq; dsimp only at hd; subst hd
      have hr := eq_of_heq (Sigma.mk.inj hEq).2
      rcases Prod.mk.inj hr with ⟨rfl, hr2⟩; rcases Prod.mk.inj hr2 with ⟨rfl, rfl⟩; rfl
    · rintro ⟨d, h, u, v⟩ hp
      simp only [Dbox, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_bezoutWitnesses] at hp
      rcases hp with ⟨⟨⟨hd2, hdN⟩, hld1, hld2⟩, hh1, hhd, hu1, hud, hvh, hbez⟩
      have hdlt : d < 2 ^ a.M' := lt_of_le_of_lt hdN a.hN_lt
      refine ⟨(d, h, u, v), ?_, rfl⟩
      dsimp only [mertensBoxWitnesses]
      rw [Finset.mem_filter]
      refine ⟨?_, hd2, hdN, hld1, hld2, hh1, hhd, hu1, hud, hvh, hbez⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hdlt, lt_trans hhd hdlt, lt_trans hud hdlt, lt_trans hvh (lt_trans hhd hdlt)⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact (moebius_eq_bezout_sum (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1).symm

/-! ## Section 3: Constructive Polynomial-Time `FinTM2` Builder (`tmBuildMertensBoxCircuit`) -/

private abbrev mertRawInst := ((ℕ × ℕ) × ℕ) × List Bool
private abbrev mertRawInstEnc : mertRawInst → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) boolListBitEnc
private abbrev mertRawIn := mertRawInst × (ℕ × (ℕ × ℕ))
private abbrev mertRawInEnc : mertRawIn → List Bool := pairBitEnc mertRawInstEnc fftTripleEnc
private abbrev nat4BitEnc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

private def mertToRawInst {M₀ : ℕ} (a : MertensBoxInstance M₀) : mertRawInst :=
  (((a.N, a.M'), a.ℓ_d), List.replicate a.M' false)

private lemma rangeFrom_two_eq (M' : ℕ) :
    rangeFrom 0 M' ++ rangeFrom M' M' = List.range (2 * M') := by
  apply List.ext_getElem
  · simp [rangeFrom]; omega
  · intro i hi1 hi2
    have hi : i < 2 * M' := by simpa using hi2
    by_cases hlt : i < M'
    · rw [List.getElem_append_left (by simp [rangeFrom]; omega)]
      simp [rangeFrom]
    · rw [List.getElem_append_right (by simp [rangeFrom]; omega)]
      simp only [rangeFrom, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      omega

private def rawMertensBoxCircuit (q : mertRawIn) : RawCircuit × List ℕ :=
  let N := q.1.1.1.1; let ℓ_d := q.1.1.2; let wBus := q.1.2; let M' := wBus.length; let fft := q.2
  let dBus := rangeFrom 0 M'; let hBus := rangeFrom M' M'
  let uBus := rangeFrom (2 * M') M'; let vBus := rangeFrom (3 * M') M'
  let s0 : RawState := (4 * M', [])
  let s1 := rawRange s0 dBus 2 N
  let s2 := rawRange s1 dBus (twoPowCapped ℓ_d wBus) (twoPowCapped (ℓ_d + 1) wBus - 1)
  let s3 := rawBezoutStage (((s2, (N, wBus)), ((dBus, hBus), (uBus, vBus))), fft)
  (((2 * M' + 1, s3.1), s3.2), dBus ++ hBus)

private lemma rawMertensBoxCircuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : MertensBoxInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawMertensBoxCircuit (mertToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      (circuitDescToRaw (mertensBoxCircuitDesc a), mertensBoxDesignatedWires a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawMertensBoxCircuit mertensBoxCircuitDesc mertensBoxCircuitState mertensBoxDesignatedWires
  dsimp only [mertToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate, rangeFrom_two_eq a.M']
  congr 1
  set M' := a.M'; set s0 := initBusState 4 M'
  have hbd : rangeFrom 0 M' = busAt M' 0 := by simp [busAt, rangeFrom]
  have hbh : rangeFrom M' M' = busAt M' 1 := by simp [busAt, rangeFrom]
  have hbu : rangeFrom (2 * M') M' = busAt M' 2 := rfl
  have hbv : rangeFrom (3 * M') M' = busAt M' 3 := rfl
  have hs0r : ((4 * M', []) : RawState) = stateToRaw s0 := rfl
  have htp1 : twoPowCapped a.ℓ_d (List.replicate M' false) = 2 ^ a.ℓ_d := by
    unfold twoPowCapped; simp [show a.ℓ_d ≤ M' by have := a.hℓd_hi; omega]
  have htp2 : twoPowCapped (a.ℓ_d + 1) (List.replicate M' false) = 2 ^ (a.ℓ_d + 1) := by
    unfold twoPowCapped; simp [show a.ℓ_d + 1 ≤ M' by have := a.hℓd_hi; omega]
  rw [hbd, hbh, hbu, hbv, hs0r, htp1, htp2]
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ busAt M' 1, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ busAt M' 3, w < s0.nWires := busAt_bounds (by decide)
  rw [rawRange_eq s0 (busAt M' 0) hd0 2 a.N]
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 _ hd0 2 a.N).1.1
  have hd1 : ∀ w ∈ busAt M' 0, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd0 w hw) hs01
  rw [rawRange_eq s1 (busAt M' 0) hd1 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)]
  set s2 := rangeGadget s1 (busAt M' 0) hd1 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 (rangeGadget_spec s1 (busAt M' 0) hd1 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)).1.1
  rw [rawBezoutStage_eq s2 M' a.N hM16 (busAt M' 0) (busAt M' 1) (busAt M' 2) (busAt M' 3)
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 2) (busAt_length M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs02)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) hs02)]

private noncomputable def ptmMertensBoxCircuitRaw :
    PTM2 mertRawInEnc (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc) rawMertensBoxCircuit := by
  let hdrE := pairBitEnc nat2Enc natEnc
  let mInst := PTM2.fst mertRawInstEnc fftTripleEnc
  let mFft := PTM2.snd mertRawInstEnc fftTripleEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mN := (mHdr.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.fst natEnc natEnc)
  let mLd := mHdr.comp (PTM2.snd nat2Enc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m3M := (m2M.pair mM).comp PTM2.natAdd
  let m4M := m2M.comp PTM2.natShiftL1
  let mDBus := ((PTM2.const mertRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mHBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mUBus := (m2M.pair mWBus).comp ptmRangeFromBool
  let mVBus := (m3M.pair mWBus).comp ptmRangeFromBool
  let mS0 := m4M.pair (PTM2.listNil mertRawInEnc rawGateEnc)
  let mS1 := (mS0.pair (mDBus.pair ((PTM2.const mertRawInEnc natEnc 2).pair mN))).comp ptmRange
  let mLoD := (mLd.pair mWBus).comp ptmTwoPowCapped
  let mHiD := (((mLd.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mS2 := (mS1.pair (mDBus.pair (mLoD.pair mHiD))).comp ptmRange
  let mBezIn := (((mS2.pair (mN.pair mWBus)).pair ((mDBus.pair mHBus).pair (mUBus.pair mVBus))).pair mFft)
  let mS3 := mBezIn.comp ptmBezoutStage
  let mP := m2M.comp (PTM2.addConst 1)
  let mCirc := (mP.pair (mS3.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS3.comp (PTM2.snd natEnc rawGateListEnc))
  let mDes := (mDBus.pair mHBus).comp (PTM2.listAppend natEnc 0)
  exact (mCirc.pair mDes).weaken (fun q => by
    unfold rawMertensBoxCircuit; dsimp only
    have h3 : 3 * q.1.2.length = 2 * q.1.2.length + q.1.2.length := by ring
    have h4 : 4 * q.1.2.length = 2 * (2 * q.1.2.length) := by ring
    simp only [rangeFrom, h3, h4])
attribute [irreducible] ptmMertensBoxCircuitRaw

private noncomputable def ptmMertGetM : PTM2 mertRawInstEnc natEnc (fun p => p.1.1.2) :=
  ((PTM2.fst (pairBitEnc nat2Enc natEnc) boolListBitEnc).comp (PTM2.fst nat2Enc natEnc)).comp
    (PTM2.snd natEnc natEnc)
attribute [irreducible] ptmMertGetM

private noncomputable def ptmMertDropOmega :
    PTM2 nat4BitEnc fftTripleEnc (fun t => (t.1.1, (t.1.2, t.2.1))) :=
  ((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).pair
    (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)).pair
      ((PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)))
attribute [irreducible] ptmMertDropOmega

private noncomputable def tmMertAttachFFT :
    TM2Spec mertRawInstEnc mertRawInEnc
      (fun p => let t := findFFTPrimeTuple p.1.1.2; (p, (t.1.1, (t.1.2, t.2.1)))) :=
  TM2Spec.pair (TM2Spec.id mertRawInstEnc)
    (TM2Spec.comp (TM2Spec.comp ptmMertGetM.spec tmFindFFTPrime) ptmMertDropOmega.spec)
attribute [irreducible] tmMertAttachFFT

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `mertensBoxCircuitDesc`, emitting
`(mertensBoxCircuitDesc a, mertensBoxDesignatedWires a)`. -/
noncomputable def tmBuildMertensBoxCircuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eMertensBoxInst (M₀ := M₀)) (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc)
      (fun a => (mertensBoxCircuitDesc a, mertensBoxDesignatedWires a)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmMertAttachFFT mertToRawInst (fun _ => rfl)) ptmMertensBoxCircuitRaw.spec)
    (fun a => (mertensBoxCircuitDesc a, mertensBoxDesignatedWires a))
    (fun a => by
      have hspec := findFFTPrimeTuple_spec (le_trans hM₀ a.hM')
      have hraw : rawMertensBoxCircuit (let t := findFFTPrimeTuple (mertToRawInst a).1.1.2;
          (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))) =
          (circuitDescToRaw (mertensBoxCircuitDesc a), mertensBoxDesignatedWires a) := by
        dsimp only [mertToRawInst]
        rw [hspec.1, hspec.2.1, hspec.2.2.1]
        exact rawMertensBoxCircuit_eq hM₀ a
      rw [hraw]; rfl)
attribute [irreducible] tmBuildMertensBoxCircuit

theorem tmBuildMertensBoxCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ C d, ∀ a : MertensBoxInstance M₀,
      (tmBuildMertensBoxCircuit hM₀).timeOf a ≤ C * a.M' ^ d ∧
      (tmBuildMertensBoxCircuit hM₀).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨Cg, dg, hGet⟩ := ptmMertGetM.poly
  obtain ⟨Cd, dd, hDrp⟩ := ptmMertDropOmega.poly
  obtain ⟨Cf, df, hFft⟩ := tmFindFFTPrime_poly_time_space hL
  obtain ⟨Cr, dr, hRaw⟩ := ptmMertensBoxCircuitRaw.poly
  let D0 := max (max dg dd) (max df dr) + 1
  let B0 := 200 * (Cf + 100)
  let D := (df + 1) * (D0 + 1) + D0 + 2
  let K0 := 10000 * (Cg + Cd + Cf + Cr + 100)
  refine ⟨K0 * B0 ^ (D0 + 1), D, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hM1 : 1 ≤ a.M' := by omega
  have hIn := eMertensBoxInst_len_bounds hM₀ a
  have hFt := hFft a.M' hM16
  set t := findFFTPrimeTuple a.M'
  set B := B0 ^ (D0 + 1) * a.M' ^ D
  have hB0_1 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hMpow : ∀ k, k ≤ D → a.M' ^ k ≤ a.M' ^ D := fun k hk => Nat.pow_le_pow_right hM1 hk
  have hScale : ∀ x k, x ≤ B0 * a.M' ^ (df + 1) → k ≤ D0 → x ^ k ≤ B := fun x k hx hk => by
    have h1 := Nat.pow_le_pow_left hx k; rw [mul_pow, ← pow_mul] at h1
    have h2 : B0 ^ k ≤ B0 ^ (D0 + 1) := Nat.pow_le_pow_right hB0_1 (by omega)
    have h3 : a.M' ^ ((df + 1) * k) ≤ a.M' ^ D :=
      hMpow _ (by have := Nat.mul_le_mul_left (df + 1) (show k ≤ D0 + 1 by omega); dsimp only [D]; omega)
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  have hM_le_B : a.M' ≤ B := by
    have h1 : a.M' ≤ B0 * a.M' ^ (df + 1) :=
      le_trans (by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega))
        (Nat.le_mul_of_pos_left _ hB0_1)
    simpa [pow_one] using hScale a.M' 1 h1 (by dsimp only [D0]; omega)
  have h1B : 1 ≤ B := le_trans hM1 hM_le_B
  have hIn_le : (eMertensBoxInst a).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    dsimp only [B0]; nlinarith only [hIn.2, h1, h2]
  have hInB : (eMertensBoxInst a).length ≤ B := by
    have := hScale ((eMertensBoxInst a).length + 1) 1 hIn_le (by dsimp only [D0]; omega)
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
  have hRawIn_le : (mertRawInEnc (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have hL : (mertRawInEnc (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length =
        2 * (eMertensBoxInst a).length + 2 + (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length :=
      pairBitEnc_length mertRawInstEnc fftTripleEnc _
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h3 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h4 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h2
    dsimp only [B0]; nlinarith only [hL, hIn.2, hDropLen, hFftOut, h1, h3, h4]
  have hRawInB : (mertRawInEnc (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length ≤ B := by
    have := hScale ((mertRawInEnc (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) 1 hRawIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hGetTS : ptmMertGetM.spec.timeOf (mertToRawInst a) ≤ Cg * B ∧ ptmMertGetM.spec.spaceOf (mertToRawInst a) ≤ Cg * B := by
    have hc := hGet (mertToRawInst a)
    have hp := hScale ((mertRawInstEnc (mertToRawInst a)).length + 1) dg hIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cg hp), le_trans hc.2 (Nat.mul_le_mul_left Cg hp)⟩
  have hFtTS : tmFindFFTPrime.timeOf a.M' ≤ Cf * B ∧ tmFindFFTPrime.spaceOf a.M' ≤ Cf * B := by
    have hp : a.M' ^ df ≤ B :=
      le_trans (hMpow df (by dsimp only [D, D0]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB0_1))
    exact ⟨le_trans hFt.1 (Nat.mul_le_mul_left Cf hp), le_trans hFt.2 (Nat.mul_le_mul_left Cf hp)⟩
  have hDrpTS : ptmMertDropOmega.spec.timeOf t ≤ Cd * B ∧ ptmMertDropOmega.spec.spaceOf t ≤ Cd * B := by
    have hc := hDrp t
    have hp := hScale ((nat4BitEnc t).length + 1) dd hFftOut_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cd hp), le_trans hc.2 (Nat.mul_le_mul_left Cd hp)⟩
  have hRawTS : ptmMertensBoxCircuitRaw.spec.timeOf (mertToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B ∧
      ptmMertensBoxCircuitRaw.spec.spaceOf (mertToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B := by
    have hc := hRaw (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))
    have hp := hScale ((mertRawInEnc (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) dr hRawIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cr hp), le_trans hc.2 (Nat.mul_le_mul_left Cr hp)⟩
  have hRawOutB : (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
      (rawMertensBoxCircuit (mertToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length ≤ Cr * B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmMertensBoxCircuitRaw.spec _) hRawTS.2
  have hM'_L : (natEnc a.M').length ≤ B := le_trans (natEnc_length_le_self a.M') hM_le_B
  have hInstLen : (mertRawInstEnc (mertToRawInst a)).length = (eMertensBoxInst a).length := rfl
  have hK0B : K0 * B0 ^ (D0 + 1) * a.M' ^ D =
      10000 * (Cg * B) + 10000 * (Cd * B) + 10000 * (Cf * B) + 10000 * (Cr * B) + 1000000 * B := by
    dsimp only [K0, B]; ring
  unfold tmBuildMertensBoxCircuit; dsimp only
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, hK0B]
  have hStep1 : (TM2Spec.comp ptmMertGetM.spec tmFindFFTPrime).timeOf (mertToRawInst a) ≤
      4 * (Cg * B) + 4 * (Cf * B) + 200 * B ∧
      (TM2Spec.comp ptmMertGetM.spec tmFindFFTPrime).spaceOf (mertToRawInst a) ≤ Cg * B + Cf * B + 100 * B := by
    have hc := ArithSubroutines.comp_ts ptmMertGetM.spec tmFindFFTPrime (mertToRawInst a) hGetTS hFtTS
    have hftEq : (BTNEngine.nat4Enc (findFFTPrimeTuple (mertToRawInst a).1.1.2)).length = (nat4BitEnc t).length := rfl
    have hmEq : (natEnc (mertToRawInst a).1.1.2).length = (natEnc a.M').length := rfl
    rw [hInstLen, hftEq, hmEq] at hc; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hStep2 : (TM2Spec.comp (TM2Spec.comp ptmMertGetM.spec tmFindFFTPrime) ptmMertDropOmega.spec).timeOf (mertToRawInst a) ≤
      16 * (Cg * B) + 16 * (Cf * B) + 4 * (Cd * B) + 1000 * B ∧
      (TM2Spec.comp (TM2Spec.comp ptmMertGetM.spec tmFindFFTPrime) ptmMertDropOmega.spec).spaceOf (mertToRawInst a) ≤
      Cg * B + Cf * B + Cd * B + 400 * B := by
    have hc := ArithSubroutines.comp_ts (TM2Spec.comp ptmMertGetM.spec tmFindFFTPrime) ptmMertDropOmega.spec (mertToRawInst a) hStep1 hDrpTS
    rw [hInstLen] at hc
    have hftEq : (nat4BitEnc (findFFTPrimeTuple (mertToRawInst a).1.1.2)).length = (nat4BitEnc t).length := rfl
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (mertToRawInst a).1.1.2).1.1,
        ((findFFTPrimeTuple (mertToRawInst a).1.1.2).1.2, (findFFTPrimeTuple (mertToRawInst a).1.1.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    rw [hftEq, hdrEq] at hc; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hAttach : (tmComap tmMertAttachFFT mertToRawInst (fun _ => rfl)).timeOf a ≤
      64 * (Cg * B) + 64 * (Cf * B) + 16 * (Cd * B) + 5000 * B ∧
      (tmComap tmMertAttachFFT mertToRawInst (fun _ => rfl)).spaceOf a ≤ Cg * B + Cf * B + Cd * B + 1000 * B := by
    rw [tmComap_timeOf, tmComap_spaceOf]; unfold tmMertAttachFFT
    have hc := ArithSubroutines.pair_ts (TM2Spec.id mertRawInstEnc) _ (mertToRawInst a) ⟨le_rfl, le_rfl⟩ hStep2
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (mertToRawInst a).1.1.2).1.1,
        ((findFFTPrimeTuple (mertToRawInst a).1.1.2).1.2, (findFFTPrimeTuple (mertToRawInst a).1.1.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, hInstLen, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hFinal := ArithSubroutines.comp_ts (tmComap tmMertAttachFFT mertToRawInst (fun _ => rfl))
    ptmMertensBoxCircuitRaw.spec a hAttach hRawTS
  have hRawInEq : (mertRawInEnc (let t' := findFFTPrimeTuple (mertToRawInst a).1.1.2; (mertToRawInst a, (t'.1.1, (t'.1.2, t'.2.1))))).length =
      (mertRawInEnc (mertToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length := rfl
  have hRawOutEq : (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
      (rawMertensBoxCircuit (let t' := findFFTPrimeTuple (mertToRawInst a).1.1.2; (mertToRawInst a, (t'.1.1, (t'.1.2, t'.2.1)))))).length =
      (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
      (rawMertensBoxCircuit (mertToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length := rfl
  rw [hRawInEq, hRawOutEq] at hFinal
  exact ⟨hFinal.1.trans (by omega), hFinal.2.trans (by omega)⟩

/-- Unified Remark 1 Mertens dyadic-box base circuit summary theorem ready for Stage B3. -/
theorem mertensBoxCircuit_summary (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge C_b d_b : ℕ) (hM₀ : 16 ≤ M₀), 1 ≤ C_edge ∧
      ∀ a : MertensBoxInstance M₀,
        (mertensBoxCircuitDesc a).IsIndicator ∧
        (mertensBoxCircuitDesc a).AllWiresUsed ∧
        (mertensBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (mertensBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (mertensBoxCircuitDesc a).maxGateArity ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (mertensBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (mertensBoxCircuitDesc a).nWires + (mertensBoxCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' ∧
        (baseSupport (mertensBoxCircuitDesc a)).card = (mertensBoxWitnesses a).card ∧
        (mertensBoxDesignSupport hL a).card = (mertensBoxWitnesses a).card ∧
        (baseSupport (mertensBoxCircuitDesc a)).card ≤ 2 ^ (2 * a.M') ∧
        (mertensBoxCircuitDesc a).evalWireSum.val = (mertensBoxWitnesses a).card ∧
        (tmBuildMertensBoxCircuit hM₀).timeOf a ≤ C_b * a.M' ^ d_b ∧
        (tmBuildMertensBoxCircuit hM₀).spaceOf a ≤ C_b * a.M' ^ d_b := by
  obtain ⟨M₀, C_edge, hM₀, hCe, hBnd⟩ := mertensBoxCircuitDesc_bounds hL
  obtain ⟨C_b, d_b, hPoly⟩ := tmBuildMertensBoxCircuit_poly hL hM₀
  refine ⟨M₀, C_edge, C_b, d_b, hM₀, hCe, fun a => ?_⟩
  have hb := hBnd a
  have hbij := mertensBox_bijection_and_support_card hL hM₀ a
  have hp := hPoly a
  exact ⟨mertensBoxCircuitDesc_isIndicator hL a, mertensBoxCircuitDesc_allWiresUsed hM₀ a,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2.2, hp.1, hp.2⟩

end PrimeDirichletTM2.TM2.MultSummatory
