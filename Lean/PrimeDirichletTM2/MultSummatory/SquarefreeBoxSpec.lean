import PrimeDirichletTM2.MultSummatory.SharedBezoutStage
import PrimeDirichletTM2.QuadratureMath.Remark1AndCorollaries
import PrimeDirichletTM2.BTNMath.CRTMatrixChain

/-!
# Squarefree Dyadic-Box Base BTN Circuit Specification & Bijection (`SquarefreeBoxSpec`)

Concrete base indicator BTN circuit specification for Remark 1 (squarefree count
`Q(N) = N + ∑_{d ≥ 2, d^2 m ≤ N} μ(d)`), ready for `SquarefreeBoxCircuitTM2` and Stage B3:

1. `SquarefreeBoxInstance M₀` & unary-`M'`-padded encoding `eSquarefreeBoxInst`.
2. Two-stage indicator circuit `squarefreeBoxStage1` + `squarefreeBoxCircuitState` over `5 * M'`
   primary wires `(d, h, m, u, v)` with `2 * M'` designated wires
   `squarefreeBoxDesignatedWires a = List.range (2 * a.M')` (`(d, h)`), enforcing `2 ≤ d`,
   `1 ≤ m`, `d^2 * m ≤ N` (via two `mulGadget`s: `d2 = d * d < 2^M'` and `p = d2 * m ≤ N`),
   `2^{ℓ_d} ≤ d < 2^{ℓ_d + 1}`, `1 ≤ h < d`, and unique bounded Bézout witness `(u, v)`.
3. `squarefreeBoxCircuitDesc_isIndicator`, `squarefreeBoxCircuitDesc_allWiresUsed`,
   `squarefreeBoxCircuitDesc_bounds` (`edgeCount ≤ C * M'`, `maxGateArity ≤ ⌈(M')^(9/10)⌉₊`,
   `normalizeFanout.maxDegree ≤ ⌈(M')^(9/10)⌉₊`, `nWires + gates.length ≤ 2 * C * M'`, `P = 3 * M' + 1`).
4. Exact witness bijection (`squarefreeBox_baseSupport_sum_eq`,
   `squarefreeBox_bijection_and_support_card`), support bound `|D| ≤ 2^(3 * M')`, and exact
   Möbius box identity (`squarefreeBox_witness_sum_eq_moebius`).
-/

open scoped Classical ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: `SquarefreeBoxInstance` and Two-Stage Circuit State -/

/-- Validated dyadic-box instance for the squarefree count `Q(N)` (`1 ≤ ℓ_d < M'`, `2 ≤ N < 2^M'`). -/
structure SquarefreeBoxInstance (M₀ : ℕ) where
  N : ℕ
  M' : ℕ
  ℓ_d : ℕ
  hN2 : 2 ≤ N
  hN_lt : N < 2 ^ M'
  hℓd_lo : 1 ≤ ℓ_d
  hℓd_hi : ℓ_d < M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded binary encoding of `SquarefreeBoxInstance M₀`. -/
def eSquarefreeBoxInst {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) : List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) boolListBitEnc
    (((a.N, a.M'), a.ℓ_d), List.replicate a.M' false)

lemma eSquarefreeBoxInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    a.M' ≤ (eSquarefreeBoxInst a).length ∧ (eSquarefreeBoxInst a).length ≤ 30 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hNL : (natEnc a.N).length ≤ a.M' := by
    have h0 : a.N ≠ 0 := by have := a.hN2; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr a.hN_lt
    have h1 := natEnc_length_le_log2_add_one a.N; omega
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hldL : (natEnc a.ℓ_d).length ≤ a.M' := le_trans (natEnc_length_le_self a.ℓ_d) (le_of_lt a.hℓd_hi)
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eSquarefreeBoxInst
  simp only [pairBitEnc_length, nat2Enc, hrep]
  omega

/-- Stage 1 of the squarefree dyadic-box circuit: enforces `2 ≤ d ≤ N`, `2^{ℓ_d} ≤ d < 2^{ℓ_d + 1}`,
`1 ≤ m ≤ N`, `d^2 = d2 < 2^M'`, `1 ≤ d2 ≤ N`, and `1 ≤ d2 * m ≤ N` on `initBusState 5 M'`
where bus 0 = `d`, bus 1 = `h`, bus 2 = `m`, bus 3 = `u`, bus 4 = `v`. -/
noncomputable def squarefreeBoxStage1 {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := initBusState 5 M'
  let dBus := busAt M' 0; let mBus := busAt M' 2
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ mBus, w < s0.nWires := busAt_bounds (by decide)
  let s1 := rangeGadget s0 dBus hd0 2 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 dBus hd0 2 a.N).1.1
  let s2 := rangeGadget s1 dBus (fun w hw => lt_of_lt_of_le (hd0 w hw) hs01)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 dBus _ _ _).1.1
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 hs12
  let s3 := rangeGadget s2 mBus (fun w hw => lt_of_lt_of_le (hm0 w hw) hs02) 1 a.N
  have hs03 : s0.nWires ≤ s3.nWires := le_trans hs02 (rangeGadget_spec s2 mBus _ 1 a.N).1.1
  let d2Bus := (s3.allocBus M').1; let s4 := (s3.allocBus M').2
  let zeroPad := (s4.allocBus M').1; let s5 := (s4.allocBus M').2
  have hd2_5 : ∀ w ∈ d2Bus, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)
  have hz5 : ∀ w ∈ zeroPad, w < s5.nWires := fun w hw => (allocBus_bounds M' s4 w hw).2
  let s6 := clampConstGadget s5 zeroPad hz5 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 zeroPad hz5 0).1.1
  have hs06 : s0.nWires ≤ s6.nWires :=
    le_trans hs03 (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hs56))
  let s7 := mulGadget s6 dBus dBus (d2Bus ++ zeroPad)
    (by simp [dBus, busAt_length])
    (by simp [dBus, d2Bus, zeroPad, busAt_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact lt_of_lt_of_le (hd2_5 w h) hs56
      · exact lt_of_lt_of_le (hz5 w h) hs56)
  have hs67 : s6.nWires ≤ s7.nWires := mulGadget_nWires_le s6 dBus dBus (d2Bus ++ zeroPad) _ _ _ _ _
  let s8 := rangeGadget s7 d2Bus (fun w hw => lt_of_lt_of_le (hd2_5 w hw) (le_trans hs56 hs67)) 1 a.N
  have hs78 : s7.nWires ≤ s8.nWires := (rangeGadget_spec s7 d2Bus _ 1 a.N).1.1
  let pBus := (s8.allocBus (2 * M')).1; let s9 := (s8.allocBus (2 * M')).2
  have hs59 : s5.nWires ≤ s9.nWires := le_trans hs56 (le_trans hs67 (le_trans hs78 (Nat.le_add_right _ _)))
  have hs09 : s0.nWires ≤ s9.nWires := le_trans hs06 (le_trans hs67 (le_trans hs78 (Nat.le_add_right _ _)))
  have hp9 : ∀ w ∈ pBus, w < s9.nWires := fun w hw => (allocBus_bounds (2 * M') s8 w hw).2
  let s10 := mulGadget s9 d2Bus mBus pBus
    (by simp [d2Bus, mBus, busAt_length, allocBus_length])
    (by simp [d2Bus, pBus, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd2_5 w hw) hs59)
    (fun w hw => lt_of_lt_of_le (hm0 w hw) hs09) hp9
  have hs910 : s9.nWires ≤ s10.nWires := mulGadget_nWires_le s9 d2Bus mBus pBus _ _ _ _ _
  rangeGadget s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) hs910) 1 a.N

lemma squarefreeBoxStage1_nWires_le {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    (initBusState 5 a.M').nWires ≤ (squarefreeBoxStage1 a).nWires := by
  unfold squarefreeBoxStage1; dsimp only
  set M' := a.M'; set s0 := initBusState 5 M'
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  have h1 := (rangeGadget_spec s0 (busAt M' 0) hd0 2 a.N).1.1
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have h2 := (rangeGadget_spec s1 (busAt M' 0) (fun w hw => lt_of_lt_of_le (hd0 w hw) h1)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)).1.1
  set s2 := rangeGadget s1 (busAt M' 0) _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have h3 := (rangeGadget_spec s2 (busAt M' 2) (fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans h1 h2)) 1 a.N).1.1
  set s3 := rangeGadget s2 (busAt M' 2) _ 1 a.N
  set d2Bus := (s3.allocBus M').1; set s4 := (s3.allocBus M').2
  set zeroPad := (s4.allocBus M').1; set s5 := (s4.allocBus M').2
  have hs35 : s3.nWires ≤ s5.nWires := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have h6 := (clampConstGadget_spec s5 zeroPad (fun w hw => (allocBus_bounds M' s4 w hw).2) 0).1.1
  set s6 := clampConstGadget s5 zeroPad _ 0
  have hs06 : s0.nWires ≤ s6.nWires := le_trans h1 (le_trans h2 (le_trans h3 (le_trans hs35 h6)))
  have h7 := mulGadget_nWires_le s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad)
    (by simp [busAt_length]) (by simp [d2Bus, zeroPad, busAt_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact lt_of_lt_of_le (lt_of_lt_of_le (allocBus_bounds M' s3 w h).2 (Nat.le_add_right _ _)) h6
      · exact lt_of_lt_of_le (allocBus_bounds M' s4 w h).2 h6)
  set s7 := mulGadget s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad) _ _ _ _ _
  have h8 := (rangeGadget_spec s7 d2Bus (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)) (le_trans h6 h7)) 1 a.N).1.1
  set s8 := rangeGadget s7 d2Bus _ 1 a.N
  set pBus := (s8.allocBus (2 * M')).1; set s9 := (s8.allocBus (2 * M')).2
  have hs89 : s8.nWires ≤ s9.nWires := Nat.le_add_right _ _
  have h10 := mulGadget_nWires_le s9 d2Bus (busAt M' 2) pBus
    (by simp [d2Bus, busAt_length, allocBus_length]) (by simp [d2Bus, pBus, allocBus_length])
    (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)) (le_trans h6 (le_trans h7 (le_trans h8 hs89))))
    (fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans hs06 (le_trans h7 (le_trans h8 hs89))))
    (fun w hw => (allocBus_bounds (2 * M') s8 w hw).2)
  exact le_trans hs06 (le_trans h7 (le_trans h8 (le_trans hs89 (le_trans h10 (rangeGadget_spec ..).1.1))))

/-- Full `CircuitState` for a squarefree dyadic box: `squarefreeBoxStage1` followed by `bezoutStage`. -/
noncomputable def squarefreeBoxCircuitState {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s11 := squarefreeBoxStage1 a
  have hs011 : (initBusState 5 M').nWires ≤ s11.nWires := squarefreeBoxStage1_nWires_le a
  bezoutStage s11 M' a.N (busAt M' 0) (busAt M' 1) (busAt M' 3) (busAt M' 4)
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 3) (busAt_length M' 4)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs011)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs011)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs011)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) hs011)

/-- Concrete base `CircuitDesc` for a squarefree dyadic box (`P = 3 * M' + 1`). -/
noncomputable def squarefreeBoxCircuitDesc {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) : CircuitDesc :=
  (squarefreeBoxCircuitState a).toCircuitDesc (3 * a.M' + 1)

/-- The `2 * M'` designated bit wires `(d_0..d_{M'-1}, h_0..h_{M'-1})` of `squarefreeBoxCircuitDesc a`. -/
def squarefreeBoxDesignatedWires {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) : List ℕ :=
  List.range (2 * a.M')

/-! ## Section 2: `AllWiresUsed`, Edge Count, and Max-Degree Bounds -/

private lemma squarefreeBoxStage1_ext {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    StateExtGood (initBusState 5 a.M') (squarefreeBoxStage1 a) ∧
    (∀ w ∈ busAt a.M' 0, ∃ g ∈ (squarefreeBoxStage1 a).gates, w ∈ g.wires) ∧
    (∀ w ∈ busAt a.M' 2, ∃ g ∈ (squarefreeBoxStage1 a).gates, w ∈ g.wires) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hN1 : 1 ≤ a.N := by have := a.hN2; omega
  have h1lt : 1 < 2 ^ a.M' := Nat.one_lt_two_pow (by omega)
  have h2lt : 2 < 2 ^ a.M' := lt_of_le_of_lt a.hN2 a.hN_lt
  have h1lt2 : 1 < 2 ^ (2 * a.M') := Nat.one_lt_two_pow (by omega)
  have hNlt2 : a.N < 2 ^ (2 * a.M') :=
    lt_of_lt_of_le a.hN_lt (Nat.pow_le_pow_right (by decide) (by omega))
  unfold squarefreeBoxStage1; dsimp only
  set M' := a.M'; set s0 := initBusState 5 M'
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  have h01 := rangeGadget_ext_covers_xs s0 (busAt M' 0) hd0 2 a.N a.hN2
    (by rw [busAt_length]; exact h2lt) (by rw [busAt_length]; exact a.hN_lt)
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have h12 := rangeGadget_ext s1 (busAt M' 0) (fun w hw => lt_of_lt_of_le (hd0 w hw) h01.1.nw_le)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  set s2 := rangeGadget s1 (busAt M' 0) _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs02 : s0.nWires ≤ s2.nWires := le_trans h01.1.nw_le h12.nw_le
  have h23 := rangeGadget_ext_covers_xs s2 (busAt M' 2) (fun w hw => lt_of_lt_of_le (hm0 w hw) hs02) 1 a.N hN1
    (by rw [busAt_length]; exact h1lt) (by rw [busAt_length]; exact a.hN_lt)
  set s3 := rangeGadget s2 (busAt M' 2) _ 1 a.N
  have h03 : StateExtGood s0 s3 := (h01.1.trans h12).trans h23.1
  set d2Bus := (s3.allocBus M').1; set s4 := (s3.allocBus M').2
  set zeroPad := (s4.allocBus M').1; set s5 := (s4.allocBus M').2
  have hd2_5 : ∀ w ∈ d2Bus, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)
  have hz5 : ∀ w ∈ zeroPad, w < s5.nWires := fun w hw => (allocBus_bounds M' s4 w hw).2
  have h56 := clampConstGadget_ext zeroPad hz5 0 (by rw [allocBus_length]; exact pow_pos (by decide) M')
  set s6 := clampConstGadget s5 zeroPad hz5 0
  have hs06 : s0.nWires ≤ s6.nWires :=
    le_trans h03.nw_le (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h56.1.nw_le))
  have h67 := mulGadget_ge16_ext (s := s6) (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad)
    (by rw [busAt_length]; exact hM16) (by simp [busAt_length])
    (by simp [d2Bus, zeroPad, busAt_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact lt_of_lt_of_le (hd2_5 w h) h56.1.nw_le
      · exact lt_of_lt_of_le (hz5 w h) h56.1.nw_le)
  set s7 := mulGadget s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad) _ _ _ _ _
  have h78 := rangeGadget_ext_covers_xs s7 d2Bus
    (fun w hw => lt_of_lt_of_le (hd2_5 w hw) (le_trans h56.1.nw_le h67.1.nw_le)) 1 a.N hN1
    (by rw [allocBus_length]; exact h1lt) (by rw [allocBus_length]; exact a.hN_lt)
  set s8 := rangeGadget s7 d2Bus _ 1 a.N
  have h48 : StateExtGood s4 s8 :=
    ((h56.1.trans h67.1).trans h78.1).of_allocBus_covered (fun u hu => by
      obtain ⟨g, hg, hgu⟩ := h56.2 u hu
      exact ⟨g, h78.1.gates_sub _ (h67.1.gates_sub _ hg), hgu⟩)
  have h38 : StateExtGood s3 s8 := h48.of_allocBus_covered h78.2
  set pBus := (s8.allocBus (2 * M')).1; set s9 := (s8.allocBus (2 * M')).2
  have hs59 : s5.nWires ≤ s9.nWires := le_trans h56.1.nw_le (le_trans h67.1.nw_le (le_trans h78.1.nw_le (Nat.le_add_right _ _)))
  have hs09 : s0.nWires ≤ s9.nWires := le_trans hs06 (le_trans h67.1.nw_le (le_trans h78.1.nw_le (Nat.le_add_right _ _)))
  have hp9 : ∀ w ∈ pBus, w < s9.nWires := fun w hw => (allocBus_bounds (2 * M') s8 w hw).2
  have h910 := mulGadget_ge16_ext (s := s9) d2Bus (busAt M' 2) pBus
    (by rw [allocBus_length]; exact hM16)
    (by simp [d2Bus, busAt_length, allocBus_length])
    (by simp [d2Bus, pBus, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd2_5 w hw) hs59)
    (fun w hw => lt_of_lt_of_le (hm0 w hw) hs09) hp9
  set s10 := mulGadget s9 d2Bus (busAt M' 2) pBus _ _ _ _ _
  have h1011 := rangeGadget_ext_covers_xs s10 pBus
    (fun w hw => lt_of_lt_of_le (hp9 w hw) h910.1.nw_le) 1 a.N hN1
    (by rw [allocBus_length]; exact h1lt2) (by rw [allocBus_length]; exact hNlt2)
  set s11 := rangeGadget s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) h910.1.nw_le) 1 a.N
  have h811 : StateExtGood s8 s11 := (h910.1.trans h1011.1).of_allocBus_covered h1011.2
  have h311 : StateExtGood s3 s11 := h38.trans h811
  refine ⟨h03.trans h311,
    fun w hw => by obtain ⟨g, hg, hgw⟩ := h01.2 w hw; exact ⟨g, h311.gates_sub _ (h23.1.gates_sub _ (h12.gates_sub _ hg)), hgw⟩,
    fun w hw => by obtain ⟨g, hg, hgw⟩ := h23.2 w hw; exact ⟨g, h311.gates_sub _ hg, hgw⟩⟩

lemma squarefreeBoxCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    StateGood (squarefreeBoxCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have h1 := squarefreeBoxStage1_ext hM₀ a
  unfold squarefreeBoxCircuitState; dsimp only
  set s11 := squarefreeBoxStage1 a
  have h2 := bezoutStage_ext s11 a.M' a.N hM16
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 3) (busAt a.M' 4)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 3) (busAt_length a.M' 4)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.nw_le)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.nw_le)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.nw_le)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1.nw_le)
  have hAll : StateExtGood (initBusState 5 a.M') (bezoutStage s11 a.M' a.N _ _ _ _ _ _ _ _ _ _ _ _) :=
    h1.1.trans h2.1
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h | h
    · exact absurd h (by simp [initBusState])
    · exact h⟩
  by_cases hw0 : w < 5 * a.M'
  · by_cases c0 : w < a.M'
    · obtain ⟨g, hg, hgw⟩ := h1.2.1 w (mem_busAt_of_bounds (b := 0) (by omega) (by omega))
      exact ⟨g, h2.1.gates_sub _ hg, hgw⟩
    · by_cases c1 : w < 2 * a.M'
      · exact h2.2.1 w (mem_busAt_of_bounds (b := 1) (by omega) (by omega))
      · by_cases c2 : w < 3 * a.M'
        · obtain ⟨g, hg, hgw⟩ := h1.2.2 w (mem_busAt_of_bounds (b := 2) (by omega) (by omega))
          exact ⟨g, h2.1.gates_sub _ hg, hgw⟩
        · by_cases c3 : w < 4 * a.M'
          · exact h2.2.2.1 w (mem_busAt_of_bounds (b := 3) (by omega) (by omega))
          · exact h2.2.2.2 w (mem_busAt_of_bounds (b := 4) (by omega) (by omega))
  · exact hAll.cov_new w (by change 5 * a.M' ≤ w; omega) hw

theorem squarefreeBoxCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    (squarefreeBoxCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (squarefreeBoxCircuitState_stateGood hM₀ a) (3 * a.M' + 1)

private lemma squarefreeBoxStage1_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_m C_dm : ℕ), 1 ≤ C_m ∧ 1 ≤ C_dm ∧
      ∀ {M₀ : ℕ}, 16 ≤ M₀ → ∀ a : SquarefreeBoxInstance M₀,
        (squarefreeBoxStage1 a).edgeCount ≤ (2 * C_m + 100) * a.M' ∧
        ((squarefreeBoxStage1 a).maxGateArity : ℝ) ≤
          max 6 ((C_dm : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
  obtain ⟨C_m, C_dm, hCm1, hCdm1, hmul⟩ := mulGadget_spec hL
  refine ⟨C_m, C_dm, hCm1, hCdm1, fun {M₀} hM₀ a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  unfold squarefreeBoxStage1; dsimp only
  set M' := a.M'; set s0 := initBusState 5 M'
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  have h1 := rangeGadget_spec s0 (busAt M' 0) hd0 2 a.N
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have h2 := rangeGadget_spec s1 (busAt M' 0) (fun w hw => lt_of_lt_of_le (hd0 w hw) h1.1.1)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  set s2 := rangeGadget s1 (busAt M' 0) _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have h3 := rangeGadget_spec s2 (busAt M' 2) (fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans h1.1.1 h2.1.1)) 1 a.N
  set s3 := rangeGadget s2 (busAt M' 2) _ 1 a.N
  set d2Bus := (s3.allocBus M').1; set s4 := (s3.allocBus M').2
  set zeroPad := (s4.allocBus M').1; set s5 := (s4.allocBus M').2
  have hd2_5 : ∀ w ∈ d2Bus, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)
  have hz5 : ∀ w ∈ zeroPad, w < s5.nWires := fun w hw => (allocBus_bounds M' s4 w hw).2
  have h6 := clampConstGadget_spec s5 zeroPad hz5 0
  set s6 := clampConstGadget s5 zeroPad hz5 0
  have hs06 : s0.nWires ≤ s6.nWires :=
    le_trans h1.1.1 (le_trans h2.1.1 (le_trans h3.1.1 (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h6.1.1))))
  have h7 := hmul s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad)
    (by simp [busAt_length]) (by simp [d2Bus, zeroPad, busAt_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06) (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact lt_of_lt_of_le (hd2_5 w h) h6.1.1
      · exact lt_of_lt_of_le (hz5 w h) h6.1.1)
  set s7 := mulGadget s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad) _ _ _ _ _
  have h8 := rangeGadget_spec s7 d2Bus (fun w hw => lt_of_lt_of_le (hd2_5 w hw) (le_trans h6.1.1 h7.1.1)) 1 a.N
  set s8 := rangeGadget s7 d2Bus _ 1 a.N
  set pBus := (s8.allocBus (2 * M')).1; set s9 := (s8.allocBus (2 * M')).2
  have hp9 : ∀ w ∈ pBus, w < s9.nWires := fun w hw => (allocBus_bounds (2 * M') s8 w hw).2
  have h10 := hmul s9 d2Bus (busAt M' 2) pBus
    (by simp [d2Bus, busAt_length, allocBus_length]) (by simp [d2Bus, pBus, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd2_5 w hw) (le_trans h6.1.1 (le_trans h7.1.1 (le_trans h8.1.1 (Nat.le_add_right _ _)))))
    (fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans hs06 (le_trans h7.1.1 (le_trans h8.1.1 (Nat.le_add_right _ _))))) hp9
  set s10 := mulGadget s9 d2Bus (busAt M' 2) pBus _ _ _ _ _
  have h11 := rangeGadget_spec s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) h10.1.1) 1 a.N
  set s11 := rangeGadget s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) h10.1.1) 1 a.N
  constructor
  · have hs0e : s0.edgeCount = 0 := rfl
    have hs5e : s5.edgeCount = s3.edgeCount := by rw [allocBus_edgeCount, allocBus_edgeCount]
    have hs9e : s9.edgeCount = s8.edgeCount := allocBus_edgeCount (2 * M') s8
    have hd2L : d2Bus.length = M' := allocBus_length M' s3
    have hzL : zeroPad.length = M' := allocBus_length M' s4
    have hpL : pBus.length = 2 * M' := allocBus_length (2 * M') s8
    have he1 : s1.edgeCount ≤ 14 * M' + 8 := by simpa [hs0e, busAt_length] using h1.2.1
    have he2 : s2.edgeCount ≤ s1.edgeCount + 14 * M' + 8 := by simpa [busAt_length] using h2.2.1
    have he3 : s3.edgeCount ≤ s2.edgeCount + 14 * M' + 8 := by simpa [busAt_length] using h3.2.1
    have he6 : s6.edgeCount ≤ s5.edgeCount + M' + 1 := by simpa [hzL] using h6.2.1
    have he7 : s7.edgeCount ≤ s6.edgeCount + C_m * M' + 30 := by simpa [busAt_length] using h7.2.1
    have he8 : s8.edgeCount ≤ s7.edgeCount + 14 * M' + 8 := by simpa [hd2L] using h8.2.1
    have he10 : s10.edgeCount ≤ s9.edgeCount + C_m * M' + 30 := by simpa [hd2L] using h10.2.1
    have he11 : s11.edgeCount ≤ s10.edgeCount + 14 * (2 * M') + 8 := by simpa [s11, hpL] using h11.2.1
    have hring : (2 * C_m + 100) * M' = 2 * (C_m * M') + 100 * M' := by ring
    change s11.edgeCount ≤ (2 * C_m + 100) * M'
    omega
  · set R : ℝ := max 6 ((C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96)
    have hR6 : (6 : ℝ) ≤ R := le_max_left _ _
    have hRdm : (C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ R := le_max_right _ _
    have hSt : ∀ {x y : CircuitState}, (x.maxGateArity : ℝ) ≤ R → y.maxGateArity ≤ max x.maxGateArity 6 →
        (y.maxGateArity : ℝ) ≤ R := fun hx hle =>
      le_trans (by exact_mod_cast hle : (_ : ℝ) ≤ max (_ : ℝ) 6) (max_le hx hR6)
    have ha0 : (s0.maxGateArity : ℝ) ≤ R := by
      have : s0.maxGateArity = 0 := rfl
      rw [this, Nat.cast_zero]; linarith
    have ha1 := hSt ha0 h1.2.2
    have ha2 := hSt ha1 h2.2.2
    have ha3 := hSt ha2 h3.2.2
    have ha5 : (s5.maxGateArity : ℝ) ≤ R := by
      have : s5.maxGateArity = s3.maxGateArity := by rw [allocBus_maxGateArity, allocBus_maxGateArity]
      rwa [this]
    have ha6 := hSt ha5 (le_trans h6.2.2 (max_le_max_left _ (by decide : 1 ≤ 6)))
    have ha7 : (s7.maxGateArity : ℝ) ≤ R := by
      have h := h7.2.2; rw [busAt_length] at h; exact le_trans h (max_le ha6 hRdm)
    have ha8 := hSt ha7 h8.2.2
    have ha9 : (s9.maxGateArity : ℝ) ≤ R := by rwa [allocBus_maxGateArity]
    have ha10 : (s10.maxGateArity : ℝ) ≤ R := by
      have h := h10.2.2; rw [allocBus_length] at h; exact le_trans h (max_le ha9 hRdm)
    exact hSt ha10 h11.2.2

theorem squarefreeBoxCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 16 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : SquarefreeBoxInstance M₀,
        (squarefreeBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (squarefreeBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (squarefreeBoxCircuitDesc a).maxGateArity ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (squarefreeBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (squarefreeBoxCircuitDesc a).nWires + (squarefreeBoxCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' ∧
        (squarefreeBoxCircuitDesc a).P = 3 * a.M' + 1 := by
  obtain ⟨C_m1, C_d1, _, _, hS1⟩ := squarefreeBoxStage1_cost hL
  obtain ⟨C_m2, C_d2, _, _, hbez⟩ := bezoutStage_cost hL
  let C_d := max C_d1 C_d2
  obtain ⟨M₀, hM₀, hdeg⟩ := exists_deg_threshold C_d
  let C_edge := 2 * C_m1 + 2 * C_m2 + 200
  refine ⟨M₀, C_edge, hM₀, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hs1 := hS1 hM₀ a
  have hState : (squarefreeBoxCircuitState a).edgeCount ≤ C_edge * a.M' ∧
      ((squarefreeBoxCircuitState a).maxGateArity : ℝ) ≤
        max 6 ((C_d : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) := by
    unfold squarefreeBoxCircuitState; dsimp only
    set s11 := squarefreeBoxStage1 a
    have h2 := hbez s11 a.M' a.N (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 3) (busAt a.M' 4)
      (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 3) (busAt_length a.M' 4)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
      (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
    constructor
    · have hring : C_edge * a.M' = (2 * C_m1 + 100) * a.M' + (2 * C_m2 + 60) * a.M' + 40 * a.M' := by
        dsimp only [C_edge]; ring
      exact le_trans h2.1 (by omega)
    · have hsq_nn : 0 ≤ Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) := Real.sqrt_nonneg _
      have hd1 : (C_d1 : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤
          (C_d : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 := by
        have : (C_d1 : ℝ) ≤ (C_d : ℝ) := by exact_mod_cast le_max_left C_d1 C_d2
        nlinarith
      have hd2 : (C_d2 : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤
          (C_d : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 := by
        have : (C_d2 : ℝ) ≤ (C_d : ℝ) := by exact_mod_cast le_max_right C_d1 C_d2
        nlinarith
      have hs1' : (s11.maxGateArity : ℝ) ≤ max 6 ((C_d : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96) :=
        le_trans hs1.2 (max_le (le_max_left _ _) (le_trans hd1 (le_max_right _ _)))
      exact le_trans h2.2 (max_le hs1' (le_trans hd2 (le_max_right _ _)))
  have hGood := squarefreeBoxCircuitState_stateGood hM₀ a
  have hnw : (squarefreeBoxCircuitDesc a).nWires ≤ (squarefreeBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (3 * a.M' + 1)
  have hgl : (squarefreeBoxCircuitDesc a).gates.length ≤ (squarefreeBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (3 * a.M' + 1)
  have hDegRaw := hdeg a.M' a.hM' (squarefreeBoxCircuitDesc a).maxGateArity hState.2
  refine ⟨hState.1, ?_, le_trans (le_max_right 3 _) hDegRaw,
    le_trans (squarefreeBoxCircuitDesc a).normalizeFanout_maxDegree_le hDegRaw, ?_, rfl⟩
  · have hne := (squarefreeBoxCircuitDesc a).normalizeFanout_edgeCount_le
    have hce : (squarefreeBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 3 * (C_edge * a.M') = 3 * C_edge * a.M' := by ring
    omega
  · have hce : (squarefreeBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' := hState.1
    have hring : 2 * (C_edge * a.M') = 2 * C_edge * a.M' := by ring
    omega

/-! ## Section 3: Exact Witness Bijection, Support Cardinality `|D| ≤ 2^(3 * M')`, and Phase Sum -/

/-- Exact admissible witness predicate for a squarefree dyadic box `2^{ℓ_d} ≤ d < 2^{ℓ_d + 1}`. -/
def IsSquarefreeBoxWitness {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) (d h m u v : ℕ) : Prop :=
  2 ≤ d ∧ 1 ≤ m ∧ d * d * m ≤ a.N ∧ 2 ^ a.ℓ_d ≤ d ∧ d < 2 ^ (a.ℓ_d + 1) ∧
  1 ≤ h ∧ h < d ∧ 1 ≤ u ∧ u < d ∧ v < h ∧ u * h = v * d + 1

/-- Finite set of admissible witness 5-tuples `(d, h, m, u, v)` in the squarefree dyadic box. -/
noncomputable def squarefreeBoxWitnesses {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.range (2 ^ a.M')
  (R ×ˢ R ×ˢ R ×ˢ R ×ˢ R).filter (fun t =>
    IsSquarefreeBoxWitness a t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

private lemma squarefreeBoxStage1_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    ExtendsUniquely (initBusState 5 a.M') (squarefreeBoxStage1 a) (fun val =>
      let d := busVal (busAt a.M' 0) val; let m := busVal (busAt a.M' 2) val
      2 ≤ d ∧ d ≤ a.N ∧ 2 ^ a.ℓ_d ≤ d ∧ d ≤ 2 ^ (a.ℓ_d + 1) - 1 ∧
      1 ≤ m ∧ m ≤ a.N ∧ d * d * m ≤ a.N) := by
  obtain ⟨_, _, _, _, hmul⟩ := mulGadget_spec hL
  unfold squarefreeBoxStage1; dsimp only
  set M' := a.M'; set s0 := initBusState 5 M'
  set dBus := busAt M' 0; set mBus := busAt M' 2
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ mBus, w < s0.nWires := busAt_bounds (by decide)
  have h1 := (rangeGadget_spec s0 dBus hd0 2 a.N).1
  set s1 := rangeGadget s0 dBus hd0 2 a.N
  have h2 := (rangeGadget_spec s1 dBus (fun w hw => lt_of_lt_of_le (hd0 w hw) h1.1)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)).1
  set s2 := rangeGadget s1 dBus _ (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have h3 := (rangeGadget_spec s2 mBus (fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans h1.1 h2.1)) 1 a.N).1
  set s3 := rangeGadget s2 mBus _ 1 a.N
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hd0 w hw))])
  have h03 := h02.trans h3 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hm0 w hw))])
  set d2Bus := (s3.allocBus M').1; set s4 := (s3.allocBus M').2
  set zeroPad := (s4.allocBus M').1; set s5 := (s4.allocBus M').2
  have hs03 : s0.nWires ≤ s3.nWires := h03.1
  have hs35 : s3.nWires ≤ s5.nWires := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hd2_5 : ∀ w ∈ d2Bus, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)
  have hz5 : ∀ w ∈ zeroPad, w < s5.nWires := fun w hw => (allocBus_bounds M' s4 w hw).2
  have h6 := (clampConstGadget_spec s5 zeroPad hz5 0).1
  set s6 := clampConstGadget s5 zeroPad hz5 0
  have hs06 : s0.nWires ≤ s6.nWires := le_trans hs03 (le_trans hs35 h6.1)
  have h7 := (hmul s6 dBus dBus (d2Bus ++ zeroPad)
    (by simp [dBus, busAt_length]) (by simp [dBus, d2Bus, zeroPad, busAt_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06) (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact lt_of_lt_of_le (hd2_5 w h) h6.1
      · exact lt_of_lt_of_le (hz5 w h) h6.1)).1
  set s7 := mulGadget s6 dBus dBus (d2Bus ++ zeroPad) _ _ _ _ _
  have h8 := (rangeGadget_spec s7 d2Bus (fun w hw => lt_of_lt_of_le (hd2_5 w hw) (le_trans h6.1 h7.1)) 1 a.N).1
  set s8 := rangeGadget s7 d2Bus _ 1 a.N
  have h57 := h6.trans h7 (fun v₁ v₂ heq => by
    have hcd : busVal dBus v₁ = busVal dBus v₂ :=
      busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd0 w hw) (le_trans hs03 hs35)))
    have hcz : busVal (d2Bus ++ zeroPad) v₁ = busVal (d2Bus ++ zeroPad) v₂ :=
      busVal_congr (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact heq w (hd2_5 w h)
        · exact heq w (hz5 w h))
    rw [hcd, hcz])
  have h58 := h57.trans h8 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hd2_5 w hw))])
  set pBus := (s8.allocBus (2 * M')).1; set s9 := (s8.allocBus (2 * M')).2
  have hs89 : s8.nWires ≤ s9.nWires := Nat.le_add_right _ _
  have hs58 : s5.nWires ≤ s8.nWires := h58.1
  have hs59 : s5.nWires ≤ s9.nWires := le_trans hs58 hs89
  have hs08 : s0.nWires ≤ s8.nWires := le_trans (le_trans hs03 hs35) hs58
  have hs09 : s0.nWires ≤ s9.nWires := le_trans hs08 hs89
  have hp9 : ∀ w ∈ pBus, w < s9.nWires := fun w hw => (allocBus_bounds (2 * M') s8 w hw).2
  have h10 := (hmul s9 d2Bus mBus pBus
    (by simp [d2Bus, mBus, busAt_length, allocBus_length]) (by simp [d2Bus, pBus, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd2_5 w hw) hs59) (fun w hw => lt_of_lt_of_le (hm0 w hw) hs09) hp9).1
  set s10 := mulGadget s9 d2Bus mBus pBus _ _ _ _ _
  have h11 := (rangeGadget_spec s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) h10.1) 1 a.N).1
  set s11 := rangeGadget s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) h10.1) 1 a.N
  have h911 := h10.trans h11 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hp9 w hw))])
  have h811 : ExtendsUniquely s8 s11 (fun val =>
      1 ≤ busVal d2Bus val * busVal mBus val ∧ busVal d2Bus val * busVal mBus val ≤ a.N) := by
    rcases h911 with ⟨hw911, g9, hg9, hind9, hex9, huniq9⟩
    refine ⟨le_trans hs89 hw911, g9, hg9, hind9, fun val => ?_, fun v₁ v₂ heq hs1 hs2 i hi => ?_⟩
    · constructor
      · rintro ⟨hp1, hpN⟩
        set prod := busVal d2Bus val * busVal mBus val
        have hplt : prod < 2 ^ (2 * M') := by
          have ha : busVal d2Bus val < 2 ^ M' := by simpa [d2Bus, allocBus_length] using busVal_lt d2Bus val
          have hb : busVal mBus val < 2 ^ M' := by simpa [mBus, busAt_length] using busVal_lt mBus val
          calc prod < 2 ^ M' * 2 ^ M' := Nat.mul_lt_mul'' ha hb
            _ = 2 ^ (2 * M') := by rw [← pow_add, two_mul]
        let v9 : ℕ → Bool := fun i => if i < s8.nWires then val i else prod.testBit (i - s8.nWires)
        have hv9_old : ∀ i < s8.nWires, v9 i = val i := fun i hi => by simp [v9, hi]
        have hv9_p : busVal pBus v9 = prod := by
          have hmap : pBus.map v9 = (List.range (2 * M')).map (fun j => prod.testBit j) := by
            apply List.ext_getElem
            · simp [pBus, allocBus_length]
            · intro j hj1 _
              have hjW : j < 2 * M' := by simpa [pBus, allocBus_length] using hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [allocBus_getElem (2 * M') s8 j hjW]; simp [v9]
          unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit (2 * M') prod hplt
        have hcond : busVal d2Bus v9 * busVal mBus v9 = busVal pBus v9 ∧
            (1 ≤ busVal pBus v9 ∧ busVal pBus v9 ≤ a.N) := by
          rw [hv9_p, busVal_congr (fun w hw => hv9_old w (lt_of_lt_of_le (hd2_5 w hw) hs58)),
              busVal_congr (fun w hw => hv9_old w (lt_of_lt_of_le (hm0 w hw) hs08))]
          exact ⟨rfl, hp1, hpN⟩
        obtain ⟨v11, hv11_eq, hv11_sat⟩ := (hex9 v9).mp hcond
        exact ⟨v11, fun i hi => (hv11_eq i (lt_of_lt_of_le hi hs89)).trans (hv9_old i hi), hv11_sat⟩
      · rintro ⟨v11, hv11_eq, hv11_sat⟩
        have hcond := (hex9 v11).mpr ⟨v11, fun _ _ => rfl, hv11_sat⟩
        dsimp only at hcond
        rw [busVal_congr (fun w hw => hv11_eq w (lt_of_lt_of_le (hd2_5 w hw) hs58)),
            busVal_congr (fun w hw => hv11_eq w (lt_of_lt_of_le (hm0 w hw) hs08))] at hcond
        rw [hcond.1]; exact hcond.2
    · have hc1 := (hex9 v₁).mpr ⟨v₁, fun _ _ => rfl, hs1⟩
      have hc2 := (hex9 v₂).mpr ⟨v₂, fun _ _ => rfl, hs2⟩
      have hp_eq : busVal pBus v₁ = busVal pBus v₂ := by
        rw [← hc1.1, ← hc2.1,
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd2_5 w hw) hs58)),
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hm0 w hw) hs08))]
      have heq9 : ∀ j < s9.nWires, v₁ j = v₂ j := fun j hj => by
        by_cases hj8 : j < s8.nWires
        · exact heq j hj8
        · have hjW : j - s8.nWires < 2 * M' := by change j < s8.nWires + 2 * M' at hj; omega
          have hje : j = pBus[j - s8.nWires]'(by simp [pBus, allocBus_length]; omega) := by
            rw [allocBus_getElem (2 * M') s8 (j - s8.nWires) hjW]; omega
          rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hp_eq
          simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective pBus.length hp_eq)
            ⟨j - s8.nWires, by simp [pBus, allocBus_length]; omega⟩
      exact huniq9 v₁ v₂ heq9 hs1 hs2 i hi
  have h511 := h58.trans h811 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hd2_5 w hw)),
        busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hm0 w hw) (le_trans hs03 hs35)))])
  have h311 : ExtendsUniquely s3 s11 (fun val =>
      let d := busVal dBus val; let m := busVal mBus val
      1 ≤ d * d ∧ d * d ≤ a.N ∧ 1 ≤ d * d * m ∧ d * d * m ≤ a.N) := by
    rcases h511 with ⟨hw511, g5, hg5, hind5, hex5, huniq5⟩
    refine ⟨le_trans hs35 hw511, g5, hg5, hind5, fun val => ?_, fun v₁ v₂ heq hs1 hs2 i hi => ?_⟩
    · constructor
      · rintro ⟨hd2_1, hd2_N, hp1, hpN⟩
        set d2 := busVal dBus val * busVal dBus val
        have hd2_lt : d2 < 2 ^ M' := lt_of_le_of_lt hd2_N a.hN_lt
        let v5 : ℕ → Bool := fun i =>
          if i < s3.nWires then val i
          else if i < s4.nWires then d2.testBit (i - s3.nWires)
          else false
        have hv5_old : ∀ i < s3.nWires, v5 i = val i := fun i hi => by simp [v5, hi]
        have hv5_d2 : busVal d2Bus v5 = d2 := by
          have hmap : d2Bus.map v5 = (List.range M').map (fun j => d2.testBit j) := by
            apply List.ext_getElem
            · simp [d2Bus, allocBus_length]
            · intro j hj1 _
              have hjW : j < M' := by simpa [d2Bus, allocBus_length] using hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [allocBus_getElem M' s3 j hjW]
              have hlt4 : s3.nWires + j < s4.nWires := by change s3.nWires + j < s3.nWires + M'; omega
              simp [v5, hlt4]
          unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit M' d2 hd2_lt
        have hv5_z : busVal zeroPad v5 = 0 := by
          have hmap : zeroPad.map v5 = List.replicate M' false := by
            apply List.ext_getElem
            · simp [zeroPad, allocBus_length]
            · intro j hj1 _
              have hjW : j < M' := by simpa [zeroPad, allocBus_length] using hj1
              simp only [List.getElem_map, List.getElem_replicate]
              rw [allocBus_getElem M' s4 j hjW]
              have hge3 : ¬ (s4.nWires + j < s3.nWires) := by change ¬ (s3.nWires + M' + j < s3.nWires); omega
              have hge4 : ¬ (s4.nWires + j < s4.nWires) := by omega
              simp [v5, hge3, hge4]
          unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false M'
        have hcond5 : ((busVal zeroPad v5 = 0 ∧ busVal dBus v5 * busVal dBus v5 = busVal (d2Bus ++ zeroPad) v5) ∧
            (1 ≤ busVal d2Bus v5 ∧ busVal d2Bus v5 ≤ a.N)) ∧
            (1 ≤ busVal d2Bus v5 * busVal mBus v5 ∧ busVal d2Bus v5 * busVal mBus v5 ≤ a.N) := by
          rw [busVal_append_zero d2Bus zeroPad v5 hv5_z, hv5_z, hv5_d2,
              busVal_congr (fun w hw => hv5_old w (lt_of_lt_of_le (hd0 w hw) hs03)),
              busVal_congr (fun w hw => hv5_old w (lt_of_lt_of_le (hm0 w hw) hs03))]
          exact ⟨⟨⟨rfl, rfl⟩, hd2_1, hd2_N⟩, hp1, hpN⟩
        obtain ⟨v11, hv11_eq, hv11_sat⟩ := (hex5 v5).mp hcond5
        exact ⟨v11, fun i hi => (hv11_eq i (lt_of_lt_of_le hi hs35)).trans (hv5_old i hi), hv11_sat⟩
      · rintro ⟨v11, hv11_eq, hv11_sat⟩
        have hcond := (hex5 v11).mpr ⟨v11, fun _ _ => rfl, hv11_sat⟩
        dsimp only at hcond
        rw [busVal_append_zero d2Bus zeroPad v11 hcond.1.1.1,
            busVal_congr (fun w hw => hv11_eq w (lt_of_lt_of_le (hd0 w hw) hs03)),
            busVal_congr (fun w hw => hv11_eq w (lt_of_lt_of_le (hm0 w hw) hs03))] at hcond
        have hd2_eq : busVal dBus val * busVal dBus val = busVal d2Bus v11 := hcond.1.1.2
        dsimp only; rw [hd2_eq]
        exact ⟨hcond.1.2.1, hcond.1.2.2, hcond.2.1, hcond.2.2⟩
    · have hc1 := (hex5 v₁).mpr ⟨v₁, fun _ _ => rfl, hs1⟩
      have hc2 := (hex5 v₂).mpr ⟨v₂, fun _ _ => rfl, hs2⟩
      have hz1 : busVal zeroPad v₁ = 0 := hc1.1.1.1
      have hz2 : busVal zeroPad v₂ = 0 := hc2.1.1.1
      have hd2_eq : busVal d2Bus v₁ = busVal d2Bus v₂ := by
        have h1' := hc1.1.1.2; rw [busVal_append_zero d2Bus zeroPad v₁ hz1] at h1'
        have h2' := hc2.1.1.2; rw [busVal_append_zero d2Bus zeroPad v₂ hz2] at h2'
        rw [← h1', ← h2', busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd0 w hw) hs03))]
      have heq5 : ∀ j < s5.nWires, v₁ j = v₂ j := fun j hj => by
        by_cases hj3 : j < s3.nWires
        · exact heq j hj3
        · by_cases hj4 : j < s4.nWires
          · have hjW : j - s3.nWires < M' := by change j < s3.nWires + M' at hj4; omega
            have hje : j = d2Bus[j - s3.nWires]'(by simp [d2Bus, allocBus_length]; omega) := by
              rw [allocBus_getElem M' s3 (j - s3.nWires) hjW]; omega
            rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hd2_eq
            simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective d2Bus.length hd2_eq)
              ⟨j - s3.nWires, by simp [d2Bus, allocBus_length]; omega⟩
          · have hjW : j - s4.nWires < M' := by change j < s4.nWires + M' at hj; omega
            have hje : j = zeroPad[j - s4.nWires]'(by simp [zeroPad, allocBus_length]; omega) := by
              rw [allocBus_getElem M' s4 (j - s4.nWires) hjW]; omega
            rw [hje]; have hz_eq : busVal zeroPad v₁ = busVal zeroPad v₂ := hz1.trans hz2.symm
            rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hz_eq
            simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective zeroPad.length hz_eq)
              ⟨j - s4.nWires, by simp [zeroPad, allocBus_length]; omega⟩
      exact huniq5 v₁ v₂ heq5 hs1 hs2 i hi
  have h011 := h03.trans h311 (fun v₁ v₂ heq => by
    dsimp only
    rw [busVal_congr (fun w hw => heq w (hd0 w hw)), busVal_congr (fun w hw => heq w (hm0 w hw))])
  rcases h011 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; dsimp only
  constructor
  · rintro ⟨hd2, hdN, hld1, hld2, hm1, hmN, hd2m⟩
    have hd2_le : busVal dBus val * busVal dBus val ≤ a.N :=
      le_trans (Nat.le_mul_of_pos_right _ hm1) hd2m
    exact ⟨⟨⟨⟨hd2, hdN⟩, ⟨hld1, hld2⟩⟩, ⟨hm1, hmN⟩⟩, by nlinarith, hd2_le, by nlinarith, hd2m⟩
  · rintro ⟨⟨⟨⟨hd2, hdN⟩, ⟨hld1, hld2⟩⟩, ⟨hm1, hmN⟩⟩, _, _, _, hd2m⟩
    exact ⟨hd2, hdN, hld1, hld2, hm1, hmN, hd2m⟩

theorem squarefreeBoxCircuitState_extends (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    ExtendsUniquely (initBusState 5 a.M') (squarefreeBoxCircuitState a) (fun val =>
      IsSquarefreeBoxWitness a
        (busVal (busAt a.M' 0) val) (busVal (busAt a.M' 1) val)
        (busVal (busAt a.M' 2) val) (busVal (busAt a.M' 3) val) (busVal (busAt a.M' 4) val)) := by
  have h1 := squarefreeBoxStage1_extends hL a
  unfold squarefreeBoxCircuitState; dsimp only
  set s11 := squarefreeBoxStage1 a
  have h2 := bezoutStage_extends hL s11 a.M' a.N
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 3) (busAt a.M' 4)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 3) (busAt_length a.M' 4)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) h1.1)
  have h12 := h1.trans h2 (fun v₁ v₂ heq => by
    dsimp only
    rw [busVal_congr (fun w hw => heq w (busAt_bounds (k := 5) (by decide) w hw)),
        busVal_congr (fun w hw => heq w (busAt_bounds (k := 5) (by decide) w hw)),
        busVal_congr (fun w hw => heq w (busAt_bounds (k := 5) (by decide) w hw)),
        busVal_congr (fun w hw => heq w (busAt_bounds (k := 5) (by decide) w hw))])
  rcases h12 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  have hpow1 : 1 ≤ 2 ^ (a.ℓ_d + 1) := Nat.one_le_pow _ _ (by decide)
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; unfold IsSquarefreeBoxWitness; dsimp only
  constructor
  · rintro ⟨hd2, hm1, hd2m, hld1, hld2, hh1, hhd, hu1, hud, hvh, hbez⟩
    have hdd : 1 ≤ busVal (busAt a.M' 0) val * busVal (busAt a.M' 0) val := by nlinarith
    have hdN : busVal (busAt a.M' 0) val ≤ a.N := by nlinarith
    have hmN : busVal (busAt a.M' 2) val ≤ a.N := le_trans (Nat.le_mul_of_pos_left _ hdd) hd2m
    exact ⟨⟨hd2, hdN, hld1, by omega, hm1, hmN, hd2m⟩, hh1, by omega, hhd, hu1, by omega, hud, hvh, hbez⟩
  · rintro ⟨⟨hd2, _, hld1, hld2, hm1, _, hd2m⟩, hh1, _, hhd, hu1, _, hud, hvh, hbez⟩
    exact ⟨hd2, hm1, hd2m, hld1, by omega, hh1, hhd, hu1, hud, hvh, hbez⟩

theorem squarefreeBoxCircuitDesc_isIndicator (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    (squarefreeBoxCircuitDesc a).IsIndicator := by
  rcases squarefreeBoxCircuitState_extends hL a with ⟨_, gs, hgs, hind, _, _⟩
  intro g hg
  have hgs_eq : (squarefreeBoxCircuitDesc a).gates = gs := by
    change (squarefreeBoxCircuitState a).gates = gs; rw [hgs]; rfl
  rw [hgs_eq] at hg
  exact hind g hg

lemma squarefreeBoxCircuitDesc_nWires_ge (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    5 * a.M' ≤ (squarefreeBoxCircuitDesc a).nWires :=
  (squarefreeBoxCircuitState_extends hL a).1

lemma squarefreeBoxDesignatedWires_bounds (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    ∀ w ∈ squarefreeBoxDesignatedWires a, w < (squarefreeBoxCircuitDesc a).nWires := by
  intro w hw
  simp only [squarefreeBoxDesignatedWires, List.mem_range] at hw
  have h5 := squarefreeBoxCircuitDesc_nWires_ge hL a
  omega

private lemma sf_mem_baseSupport_iff {D : CircuitDesc} {w : Fin D.nWires → Bool} :
    w ∈ baseSupport D ↔ GatesSat D.gates (extendWire D w) := by
  unfold baseSupport GatesSat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h g hg
    obtain ⟨i, rfl⟩ := List.get_of_mem hg
    have hi := h i; rwa [CircuitDesc.readGate_eq_map] at hi
  · intro h i
    rw [CircuitDesc.readGate_eq_map]; exact h (D.gates.get i) (List.get_mem _ _)

/-- Exact weighted sum bijection between `baseSupport (squarefreeBoxCircuitDesc a)` and
`squarefreeBoxWitnesses a` for any weight function `F : ℕ → ℕ → ℂ` of `(d, h)`. -/
theorem squarefreeBox_baseSupport_sum_eq (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) (F : ℕ → ℕ → ℂ) :
    ∑ w ∈ baseSupport (squarefreeBoxCircuitDesc a),
        F (busVal (busAt a.M' 0) (extendWire (squarefreeBoxCircuitDesc a) w))
          (busVal (busAt a.M' 1) (extendWire (squarefreeBoxCircuitDesc a) w)) =
      ∑ t ∈ squarefreeBoxWitnesses a, F t.1 t.2.1 := by
  have hMpos : 0 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hExt := squarefreeBoxCircuitState_extends hL a
  have h5 : 5 * a.M' ≤ (squarefreeBoxCircuitDesc a).nWires := hExt.1
  rcases hExt with ⟨_, gs, hgs, _, hex, huniq⟩
  have hgs_eq : (squarefreeBoxCircuitDesc a).gates = gs := by
    change (squarefreeBoxCircuitState a).gates = gs; rw [hgs]; rfl
  set D := squarefreeBoxCircuitDesc a
  apply Finset.sum_bij (fun w _ =>
    (busVal (busAt a.M' 0) (extendWire D w), busVal (busAt a.M' 1) (extendWire D w),
     busVal (busAt a.M' 2) (extendWire D w), busVal (busAt a.M' 3) (extendWire D w),
     busVal (busAt a.M' 4) (extendWire D w)))
  · intro w hw
    rw [sf_mem_baseSupport_iff, hgs_eq] at hw
    have hW := (hex (extendWire D w)).mpr ⟨extendWire D w, fun _ _ => rfl, hw⟩
    dsimp only [squarefreeBoxWitnesses]
    rw [Finset.mem_filter]
    refine ⟨?_, hW⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by simpa [busAt_length] using busVal_lt (busAt a.M' 0) (extendWire D w),
           by simpa [busAt_length] using busVal_lt (busAt a.M' 1) (extendWire D w),
           by simpa [busAt_length] using busVal_lt (busAt a.M' 2) (extendWire D w),
           by simpa [busAt_length] using busVal_lt (busAt a.M' 3) (extendWire D w),
           by simpa [busAt_length] using busVal_lt (busAt a.M' 4) (extendWire D w)⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [sf_mem_baseSupport_iff, hgs_eq] at hw₁ hw₂
    have heq5 : ∀ i < 5 * a.M', extendWire D w₁ i = extendWire D w₂ i := fun i hi => by
      let b := i / a.M'; let r := i % a.M'
      have hb : b < 5 := Nat.div_lt_of_lt_mul (by omega)
      have hr : r < a.M' := Nat.mod_lt i hMpos
      have hir : b * a.M' + r = i := by dsimp only [b, r]; rw [mul_comm]; exact Nat.div_add_mod i a.M'
      have hbus : busVal (busAt a.M' b) (extendWire D w₁) = busVal (busAt a.M' b) (extendWire D w₂) := by
        have h1 := congrArg Prod.fst hEq; have h2 := congrArg (fun p => p.2.1) hEq
        have h3 := congrArg (fun p => p.2.2.1) hEq; have h4 := congrArg (fun p => p.2.2.2.1) hEq
        have h5' := congrArg (fun p => p.2.2.2.2) hEq
        interval_cases b <;> assumption
      unfold extendWire at hbus
      rw [busVal_busAt_of_fn h5 hb w₁, busVal_busAt_of_fn h5 hb w₂] at hbus
      have hbit := congrFun (bitsToNat_injective a.M' hbus) ⟨r, hr⟩
      have hilt : i < D.nWires := lt_of_lt_of_le hi h5
      have h1 : extendWire D w₁ i = w₁ ⟨b * a.M' + r, by omega⟩ := by simp [extendWire, hilt, hir]
      have h2 : extendWire D w₂ i = w₂ ⟨b * a.M' + r, by omega⟩ := by simp [extendWire, hilt, hir]
      rw [h1, h2]; exact hbit
    funext ⟨i, hi⟩
    simpa [extendWire, hi] using huniq (extendWire D w₁) (extendWire D w₂) heq5 hw₁ hw₂ i hi
  · rintro ⟨d, h, m, u, v⟩ ht
    dsimp only [squarefreeBoxWitnesses] at ht
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨hmem, hW⟩
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    rcases hmem with ⟨hdL, hhL, hmL, huL, hvL⟩
    let v0 : ℕ → Bool := fun i =>
      match i / a.M' with
      | 0 => d.testBit (i % a.M')
      | 1 => h.testBit (i % a.M')
      | 2 => m.testBit (i % a.M')
      | 3 => u.testBit (i % a.M')
      | _ => v.testBit (i % a.M')
    have hdiv_mod : ∀ b r, r < a.M' → (b * a.M' + r) / a.M' = b ∧ (b * a.M' + r) % a.M' = r := fun b r hr =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
    have hbus_v0 : ∀ b < 5, ∀ x, x < 2 ^ a.M' →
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
    have hm0 : busVal (busAt a.M' 2) v0 = m := hbus_v0 2 (by decide) m hmL (fun r hr => by
      have hdm := hdiv_mod 2 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hu0 : busVal (busAt a.M' 3) v0 = u := hbus_v0 3 (by decide) u huL (fun r hr => by
      have hdm := hdiv_mod 3 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    have hv0 : busVal (busAt a.M' 4) v0 = v := hbus_v0 4 (by decide) v hvL (fun r hr => by
      have hdm := hdiv_mod 4 r hr; dsimp only [v0]; rw [hdm.1, hdm.2]; rfl)
    obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v0).mp (by dsimp only; rw [hd0, hh0, hm0, hu0, hv0]; exact hW)
    let w : Fin D.nWires → Bool := fun i => v' i.val
    have hext_eq : ∀ i < D.nWires, extendWire D w i = v' i := fun i hi => by simp [extendWire, w, hi]
    refine ⟨w, ?_, ?_⟩
    · rw [sf_mem_baseSupport_iff, hgs_eq]
      intro g hg
      have hmap : g.wires.map (extendWire D w) = g.wires.map v' :=
        List.map_congr_left (fun i hi => hext_eq i (D.hBounds g (by rw [hgs_eq]; exact hg) i hi))
      rw [hmap]; exact hv'_sat g hg
    · have hbus_w : ∀ b < 5, busVal (busAt a.M' b) (extendWire D w) = busVal (busAt a.M' b) v0 := fun b hb =>
        busVal_congr (fun i hi => by
          have hi5 := busAt_bounds (k := 5) hb i hi
          rw [hext_eq i (lt_of_lt_of_le hi5 h5), hv'_eq i hi5])
      simp only [hbus_w 0 (by decide), hbus_w 1 (by decide), hbus_w 2 (by decide),
        hbus_w 3 (by decide), hbus_w 4 (by decide), hd0, hh0, hm0, hu0, hv0]
  · intro _ _; rfl

/-- Exact bijection, support cardinality `|D| ≤ 2^(3 * M')`, and contraction for `squarefreeBoxCircuitDesc`. -/
theorem squarefreeBox_bijection_and_support_card (hL : Model.UnconditionalLinnik5)
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    (baseSupport (squarefreeBoxCircuitDesc a)).card = (squarefreeBoxWitnesses a).card ∧
    (baseSupport (squarefreeBoxCircuitDesc a)).card ≤ 2 ^ (3 * a.M') ∧
    (squarefreeBoxCircuitDesc a).evalWireSum.val = (squarefreeBoxWitnesses a).card := by
  have hCardEq : (baseSupport (squarefreeBoxCircuitDesc a)).card = (squarefreeBoxWitnesses a).card := by
    have h := squarefreeBox_baseSupport_sum_eq hL hM₀ a (fun _ _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
    exact h
  have hSupportLe : (squarefreeBoxWitnesses a).card ≤ 2 ^ (3 * a.M') := by
    let R := Finset.range (2 ^ a.M')
    have hcard_prod : (R ×ˢ R ×ˢ R).card = 2 ^ (3 * a.M') := by
      simp only [R, Finset.card_product, Finset.card_range]; rw [← pow_add, ← pow_add]; congr 1; ring
    rw [← hcard_prod]
    apply Finset.card_le_card_of_injOn (fun t => (t.1, (t.2.1, t.2.2.1)))
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      dsimp only [squarefreeBoxWitnesses] at ht
      rw [Finset.mem_filter] at ht
      simp only [Finset.mem_product, R, Finset.mem_range] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe] at ht₁ ht₂
      dsimp only [squarefreeBoxWitnesses] at ht₁ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂
      rcases Prod.mk.inj hEq with ⟨hd, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨hh, hm⟩
      rcases ht₁.2 with ⟨hd2, _, _, _, _, hh1, hhd, hu1, hud1, hvh1, hbez1⟩
      rcases ht₂.2 with ⟨_, _, _, _, _, _, _, hu2, hud2, hvh2, hbez2⟩
      rw [← hd] at hud2 hbez2
      rw [← hh] at hvh2 hbez2
      obtain ⟨hu, hv⟩ := bezout_witness_unique hd2 hh1 hhd hu1 hud1 hvh1 hbez1 hu2 hud2 hvh2 hbez2
      exact Prod.ext hd (Prod.ext hh (Prod.ext hm (Prod.ext hu hv)))
  have hContr : (squarefreeBoxCircuitDesc a).evalWireSum.val = (squarefreeBoxWitnesses a).card := by
    have hInd := squarefreeBoxCircuitDesc_isIndicator hL a
    have hsum : (squarefreeBoxCircuitDesc a).evalWireSum =
        ((baseSupport (squarefreeBoxCircuitDesc a)).card : ZMod (2 ^ (3 * a.M' + 1))) := by
      unfold CircuitDesc.evalWireSum baseSupport
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hsat : ∀ g : Fin (squarefreeBoxCircuitDesc a).gates.length,
          gatePred ((squarefreeBoxCircuitDesc a).gates.get g).kind ((squarefreeBoxCircuitDesc a).readGate w g)
      · rw [ite_eq_left hsat, Nat.cast_one]
        refine Finset.prod_eq_one fun g _ => ?_
        have hgi := hInd _ (List.get_mem _ g)
        rw [evalGate_eq_ite_of_isIndicator hgi, ite_eq_left (hsat g)]
      · rw [ite_eq_right hsat, Nat.cast_zero]
        push Not at hsat; obtain ⟨g, hg⟩ := hsat
        refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
        have hgi := hInd _ (List.get_mem _ g)
        rw [evalGate_eq_ite_of_isIndicator hgi, ite_eq_right hg]
    have hlt : (squarefreeBoxWitnesses a).card < 2 ^ (3 * a.M' + 1) := by
      have : 2 ^ (3 * a.M') < 2 ^ (3 * a.M' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rw [hsum, hCardEq]
    exact ZMod.val_natCast_of_lt hlt
  exact ⟨hCardEq, by omega, hContr⟩

/-- Exact complex Möbius identity on a squarefree dyadic box. -/
theorem squarefreeBox_witness_sum_eq_moebius {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) :
    ∑ t ∈ squarefreeBoxWitnesses a,
        Complex.exp (2 * Real.pi * Complex.I * (t.2.1 : ℂ) / (t.1 : ℂ)) =
      ∑ p ∈ ((Finset.Icc 2 a.N ×ˢ Finset.Icc 1 a.N).filter
          (fun p => p.1 * p.1 * p.2 ≤ a.N ∧ 2 ^ a.ℓ_d ≤ p.1 ∧ p.1 < 2 ^ (a.ℓ_d + 1))),
        (ArithmeticFunction.moebius p.1 : ℂ) := by
  set Pbox := (Finset.Icc 2 a.N ×ˢ Finset.Icc 1 a.N).filter
    (fun p => p.1 * p.1 * p.2 ≤ a.N ∧ 2 ^ a.ℓ_d ≤ p.1 ∧ p.1 < 2 ^ (a.ℓ_d + 1))
  have hbij : ∑ t ∈ squarefreeBoxWitnesses a,
        Complex.exp (2 * Real.pi * Complex.I * (t.2.1 : ℂ) / (t.1 : ℂ)) =
      ∑ q ∈ Pbox.sigma (fun p => bezoutWitnesses p.1),
        Complex.exp (2 * Real.pi * Complex.I * (q.2.1 : ℂ) / (q.1.1 : ℂ)) := by
    apply Finset.sum_bij (fun t _ => (⟨(t.1, t.2.2.1), (t.2.1, t.2.2.2.1, t.2.2.2.2)⟩ :
        Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ))
    · rintro ⟨d, h, m, u, v⟩ ht
      dsimp only [squarefreeBoxWitnesses] at ht
      rw [Finset.mem_filter] at ht
      rcases ht.2 with ⟨hd2, hm1, hd2m, hld1, hld2, hh1, hhd, hu1, hud, hvh, hbez⟩
      have hdd : 1 ≤ d * d := by dsimp only at hd2; nlinarith
      have hdN : d ≤ a.N := by dsimp only at hd2 hm1 hd2m; nlinarith
      have hmN : m ≤ a.N := le_trans (Nat.le_mul_of_pos_left m hdd) hd2m
      simp only [Pbox, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_bezoutWitnesses]
      exact ⟨⟨⟨⟨hd2, hdN⟩, ⟨hm1, hmN⟩⟩, hd2m, hld1, hld2⟩, hh1, hhd, hu1, hud, hvh, hbez⟩
    · rintro ⟨d₁, h₁, m₁, u₁, v₁⟩ _ ⟨d₂, h₂, m₂, u₂, v₂⟩ _ hEq
      have hdm := congrArg Sigma.fst hEq; dsimp only at hdm
      rcases Prod.mk.inj hdm with ⟨rfl, rfl⟩
      have hr := eq_of_heq (Sigma.mk.inj hEq).2
      rcases Prod.mk.inj hr with ⟨rfl, hr2⟩; rcases Prod.mk.inj hr2 with ⟨rfl, rfl⟩; rfl
    · rintro ⟨⟨d, m⟩, h, u, v⟩ hp
      simp only [Pbox, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_bezoutWitnesses] at hp
      rcases hp with ⟨⟨⟨⟨hd2, hdN⟩, ⟨hm1, hmN⟩⟩, hd2m, hld1, hld2⟩, hh1, hhd, hu1, hud, hvh, hbez⟩
      have hdlt : d < 2 ^ a.M' := lt_of_le_of_lt hdN a.hN_lt
      have hmlt : m < 2 ^ a.M' := lt_of_le_of_lt hmN a.hN_lt
      refine ⟨(d, h, m, u, v), ?_, rfl⟩
      dsimp only [squarefreeBoxWitnesses]
      rw [Finset.mem_filter]
      refine ⟨?_, hd2, hm1, hd2m, hld1, hld2, hh1, hhd, hu1, hud, hvh, hbez⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hdlt, lt_trans hhd hdlt, hmlt, lt_trans hud hdlt, lt_trans hvh (lt_trans hhd hdlt)⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact (moebius_eq_bezout_sum (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).symm

end PrimeDirichletTM2.TM2.MultSummatory
