import PrimeDirichletTM2.SubexpLeastPrime.SubexpHelpers
import PrimeDirichletTM2.NumberTheory.BasicArith

/-!
# Concrete BTN Circuit Specification for Paper Lemma 9, Step 3 (`SigmaBoxSpec`)

Formalizes the dyadic-box circuit family `sigmaBoxCircuitDesc` of Paper Lemma 9, Step 3
in three modular stages (`sigmaBoxStage1`, `sigmaBoxStage2`, `sigmaBoxCircuitState`):
1. `SigmaBoxInstance M₀` & unary-padded encoding `eSigmaBoxInst`.
2. Concrete `CircuitState` `sigmaBoxCircuitState` and `CircuitDesc` `sigmaBoxCircuitDesc`
   with `4 * M'` designated wires `sigmaBoxDesignatedWires a = List.range (4 * a.M')`
   representing `(d, h, m, n)`.
3. `sigmaBoxCircuitDesc_allWiresUsed` and `sigmaBoxCircuitDesc_bounds`
   (`edgeCount ≤ C * M'`, `normalizeFanout.edgeCount ≤ 3 * C * M'`,
   `normalizeFanout.maxDegree ≤ ⌈(M')^(9/10)⌉₊`, `P = 4 * M'`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState
open PrimeDirichletTM2.NumberTheory

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Gadget Coverage & `ExtendsUniquely` Helpers -/

lemma busVal_append_zero (xs zs : List ℕ) (val : ℕ → Bool) (hz : busVal zs val = 0) :
    busVal (xs ++ zs) val = busVal xs val := by
  unfold busVal at hz ⊢
  rw [List.map_append, bitsToNatList_append, hz, mul_zero, add_zero]

lemma rangeGadget_ext_covers_xs (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires)
    (A B : ℕ) (hAB : A ≤ B) (hA : A < 2 ^ xs.length) (hB : B < 2 ^ xs.length) :
    StateExtGood s (rangeGadget s xs hxs A B) ∧
    (∀ u ∈ xs, ∃ g ∈ (rangeGadget s xs hxs A B).gates, u ∈ g.wires) := by
  refine ⟨rangeGadget_ext s xs hxs A B, ?_⟩
  unfold rangeGadget; dsimp only
  have h1 : A ≤ B ∧ A < 2 ^ xs.length := ⟨hAB, hA⟩
  rw [dite_eq_left h1, dite_eq_left hB]
  set s1 := (s.allocBus xs.length).2; set aBus := (s.allocBus xs.length).1
  have ha_len : aBus.length = xs.length := allocBus_length xs.length s
  have ha_lt : ∀ u ∈ aBus, u < s1.nWires := fun u hu => (allocBus_bounds xs.length s u hu).2
  set s2 := clampConstGadget s1 aBus ha_lt A
  have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 aBus ha_lt A).1.1
  set s3 := leGadget s2 aBus xs ha_len
    (fun w hw => lt_of_lt_of_le (ha_lt w hw) hs12)
    (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _)) hs12)
  set s4 := (s3.allocBus xs.length).2; set bBus := (s3.allocBus xs.length).1
  have hb_len : bBus.length = xs.length := allocBus_length xs.length s3
  have hb_lt : ∀ u ∈ bBus, u < s4.nWires := fun u hu => (allocBus_bounds xs.length s3 u hu).2
  set s5 := clampConstGadget s4 bBus hb_lt B
  have hs45 : s4.nWires ≤ s5.nWires := (clampConstGadget_spec s4 bBus hb_lt B).1.1
  exact (orderGadget_ext false xs bBus hb_len.symm
    (fun w hw => lt_of_lt_of_le (lt_of_lt_of_le
      (lt_of_lt_of_le (lt_of_lt_of_le (hxs w hw) (Nat.le_add_right _ _))
        (le_trans hs12 (orderGadget_spec false s2 aBus xs ha_len _ _).1.1))
      (Nat.le_add_right _ _)) hs45)
    (fun w hw => lt_of_lt_of_le (hb_lt w hw) hs45)).2

lemma affineShiftGadget_pos_ext (s : CircuitState) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (b : ℕ) (hb : b < 2 ^ xs.length) :
    StateExtGood s (affineShiftGadget s xs ys hlen hxs hys (b : ℤ)) ∧
    (∀ u ∈ xs, ∃ g ∈ (affineShiftGadget s xs ys hlen hxs hys (b : ℤ)).gates, u ∈ g.wires) ∧
    (∀ u ∈ ys, ∃ g ∈ (affineShiftGadget s xs ys hlen hxs hys (b : ℤ)).gates, u ∈ g.wires) := by
  unfold affineShiftGadget; dsimp only
  have hna : (b : ℤ).natAbs = b := Int.natAbs_natCast b
  have hb' : (b : ℤ).natAbs < 2 ^ xs.length := by rwa [hna]
  have hnn : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  rw [dite_eq_left hb', ite_eq_left hnn]
  set s1 := (s.allocBus xs.length).2; set bBus := (s.allocBus xs.length).1
  have hb_len : bBus.length = xs.length := allocBus_length xs.length s
  have hb_lt : ∀ u ∈ bBus, u < s1.nWires := fun u hu => (allocBus_bounds xs.length s u hu).2
  have h12 := clampConstGadget_ext bBus hb_lt (b : ℤ).natAbs (by rw [hb_len]; exact hb')
  set s2 := clampConstGadget s1 bBus hb_lt (b : ℤ).natAbs
  have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
  have h23 := addGadget_ext xs bBus ys hb_len.symm hlen
    (fun u hu => lt_of_lt_of_le (hxs u hu) h02.nw_le)
    (fun u hu => lt_of_lt_of_le (hb_lt u hu) h12.1.nw_le)
    (fun u hu => lt_of_lt_of_le (hys u hu) h02.nw_le)
  exact ⟨h02.trans h23.1, h23.2.1, h23.2.2⟩

lemma bitsToNatList_replicate_false (k : ℕ) : bitsToNatList (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToNatList, ih]

/-- Allocating a `W`-bit bus `zBus` and clamping it to `0` extends `s` uniquely with `busVal zBus = 0`. -/
lemma allocZeroBus_extends (s : CircuitState) (W : ℕ) :
    let zBus := (s.allocBus W).1
    let s1 := (s.allocBus W).2
    let s2 := clampConstGadget s1 zBus (fun w hw => (allocBus_bounds W s w hw).2) 0
    s.nWires ≤ s2.nWires ∧
    ∃ gs : List GateSpec,
      s2.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool, ∃ v : ℕ → Bool,
        (∀ i < s.nWires, v i = val i) ∧ busVal zBus v = 0 ∧ GatesSat gs v) ∧
      (∀ v₁ v₂ : ℕ → Bool, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < s2.nWires, v₁ i = v₂ i) ∧
      (∀ v : ℕ → Bool, GatesSat gs v → busVal zBus v = 0) := by
  dsimp only
  set zBus := (s.allocBus W).1
  set s1 := (s.allocBus W).2
  have hz_len : zBus.length = W := allocBus_length W s
  have hz_lt : ∀ w ∈ zBus, w < s1.nWires := fun w hw => (allocBus_bounds W s w hw).2
  set s2 := clampConstGadget s1 zBus hz_lt 0
  have hcl := (clampConstGadget_spec s1 zBus hz_lt 0).1
  rcases hcl with ⟨hw12, gs, hgs, hind, hex, huniq⟩
  refine ⟨le_trans (Nat.le_add_right s.nWires W) hw12, gs, hgs, hind, ?_, ?_, ?_⟩
  · intro val
    let v1 : ℕ → Bool := fun i => if i < s.nWires then val i else false
    have hv1_old : ∀ i < s.nWires, v1 i = val i := fun i hi => by simp [v1, hi]
    have hv1_z : busVal zBus v1 = 0 := by
      have hmap : zBus.map v1 = List.replicate W false := by
        apply List.ext_getElem
        · simp [hz_len]
        · intro j hj1 hj2
          have hjW : j < W := by simpa [hz_len] using hj1
          simp only [List.getElem_map, List.getElem_replicate]
          rw [allocBus_getElem W s j hjW]; simp [v1]
      unfold busVal; rw [hmap]; exact bitsToNatList_replicate_false W
    obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex v1).mp hv1_z
    refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv1_old i hi), ?_, hv2_sat⟩
    rw [busVal_congr (fun w hw => hv2_eq w (hz_lt w hw))]; exact hv1_z
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    have hb1 : busVal zBus v₁ = 0 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1⟩
    have hb2 : busVal zBus v₂ = 0 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2⟩
    have h12 : ∀ j < s1.nWires, v₁ j = v₂ j := by
      intro j hj
      by_cases hj0 : j < s.nWires
      · exact heq j hj0
      · have hjW : j - s.nWires < W := by change j < s.nWires + W at hj; omega
        have hj_eq : j = zBus[j - s.nWires]'(by omega) := by rw [allocBus_getElem W s (j - s.nWires) hjW]; omega
        rw [hj_eq]
        rw [busVal_eq_bitsToNat] at hb1 hb2
        have hbits := bitsToNat_injective zBus.length (hb1.trans hb2.symm)
        simpa [List.get_eq_getElem] using congrFun hbits ⟨j - s.nWires, by omega⟩
    exact huniq v₁ v₂ h12 hsat1 hsat2 i hi
  · intro v hsat; exact (hex v).mpr ⟨v, fun _ _ => rfl, hsat⟩

/-! ## Section 2: `SigmaBoxInstance` and Three-Stage `sigmaBoxCircuitDesc` -/

/-- Valid instance for Paper Lemma 9, Step 3 (`SigmaBoxInstance M₀`). -/
structure SigmaBoxInstance (M₀ : ℕ) where
  j : ℕ
  U : ℕ
  N : ℕ
  k : ℕ
  M' : ℕ
  ℓ_d : ℕ
  ℓ_m : ℕ
  ℓ_n : ℕ
  hj1 : 1 ≤ j
  hj30 : j ≤ 30
  hN1 : 1 ≤ N
  hU_lt : U < 2 ^ M'
  hN_lt : N < 2 ^ M'
  hk_lt : k < 2 ^ M'
  hℓd_lo : 1 ≤ ℓ_d
  hℓd_hi : ℓ_d < M'
  hℓm_lo : 1 ≤ ℓ_m
  hℓm_hi : ℓ_m < M'
  hℓn_lo : 2 ≤ ℓ_n
  hℓn_hi : ℓ_n < M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded binary encoding of `SigmaBoxInstance M₀`. -/
def eSigmaBoxInst {M₀ : ℕ} (a : SigmaBoxInstance M₀) : List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))
    boolListBitEnc
    (((((a.j, a.U), (a.N, (a.k, a.M'))), (a.ℓ_d, (a.ℓ_m, a.ℓ_n)))), List.replicate a.M' false)

lemma eSigmaBoxInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    a.M' ≤ (eSigmaBoxInst a).length ∧ (eSigmaBoxInst a).length ≤ 140 * a.M' := by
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
  have hldL : (natEnc a.ℓ_d).length ≤ a.M' := le_trans (natEnc_length_le_self a.ℓ_d) (le_of_lt a.hℓd_hi)
  have hlmL : (natEnc a.ℓ_m).length ≤ a.M' := le_trans (natEnc_length_le_self a.ℓ_m) (le_of_lt a.hℓm_hi)
  have hlnL : (natEnc a.ℓ_n).length ≤ a.M' := le_trans (natEnc_length_le_self a.ℓ_n) (le_of_lt a.hℓn_hi)
  have hrep := boolListBitEnc_replicate_len a.M'
  unfold eSigmaBoxInst
  simp only [pairBitEnc_length, nat2Enc, hrep]
  omega

/-- Initial `6 * M'`-wire empty state holding the 6 primary `M'`-bit buses `(d, h, m, n, u, v)`. -/
def sigmaBoxInitState (M' : ℕ) : CircuitState where
  nWires := 6 * M'
  gates := []
  hArity := fun _ h => by cases h
  hBounds := fun _ h => by cases h

/-- Bus `b` (`0 ≤ b < 6`) inside `sigmaBoxInitState M'`: wires `[b*M' .. (b+1)*M' - 1]`. -/
def sigmaBoxBus (M' b : ℕ) : List ℕ :=
  (List.range M').map (fun i => b * M' + i)

lemma sigmaBoxBus_length (M' b : ℕ) : (sigmaBoxBus M' b).length = M' := by
  simp [sigmaBoxBus]

lemma sigmaBoxBus_bounds (M' b : ℕ) (hb : b < 6) :
    ∀ w ∈ sigmaBoxBus M' b, w < (sigmaBoxInitState M').nWires := by
  intro w hw
  simp only [sigmaBoxBus, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨i, hi, rfl⟩
  change b * M' + i < 6 * M'
  have : (b + 1) * M' ≤ 6 * M' := Nat.mul_le_mul_right M' (by omega)
  nlinarith

/-- The `4 * M'` designated wires `(d, h, m, n)` of `sigmaBoxCircuitDesc`. -/
def sigmaBoxDesignatedWires {M₀ : ℕ} (a : SigmaBoxInstance M₀) : List ℕ :=
  List.range (4 * a.M')

lemma powerModGadget_nWires_le (j : ℕ) (hj : 1 ≤ j) (N k : ℕ) (s : CircuitState) (ys : List ℕ)
    (hys : ∀ w ∈ ys, w < s.nWires) : s.nWires ≤ (powerModGadget j hj N k s ys hys).nWires := by
  unfold powerModGadget; dsimp only
  set p1 := s.allocBus ys.length; set rBus := p1.1; set s1 := p1.2
  have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hys1 : ∀ u ∈ ys, u < s1.nWires := fun u hu => lt_of_lt_of_le (hys u hu) hs01
  have hr1 : ∀ u ∈ rBus, u < s1.nWires := fun u hu => (allocBus_bounds ys.length s u hu).2
  set s2 := modReduceGadget N s1 ys rBus (allocBus_length ys.length s).symm hys1 hr1
  have hs12 : s1.nWires ≤ s2.nWires := by
    unfold s2 modReduceGadget
    have ha : ∀ (t : CircuitState) (m : ℕ), t.nWires ≤ (t.allocBus m).2.nWires := fun _ _ => Nat.le_add_right _ _
    exact le_trans (ha _ _) (le_trans (clampConstGadget_spec _ _ _ N).1.1
      (le_trans (ha _ _) (le_trans (ha _ _) (le_trans (ha _ _)
      (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (ha _ _)
      (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (mulGadget_nWires_le _ _ _ _ _ _ _ _ _)
      (le_trans (addGadget_spec _ _ _ _ _ _ _ _ _).1.1 (orderGadget_spec true _ _ _ _ _ _).1.1)))))))))
  set p3 := s2.allocBus ys.length; set zBus := p3.1; set s3 := p3.2
  have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hr3 : ∀ u ∈ rBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (hr1 u hu) (le_trans hs12 hs23)
  have hz3 : ∀ u ∈ zBus, u < s3.nWires := fun u hu => (allocBus_bounds ys.length s2 u hu).2
  set r4 := powerModAux j hj N s3 rBus zBus (by rw [allocBus_length, allocBus_length]) hr3 hz3
  have hs45 : r4.1.nWires ≤ (clampConstGadget r4.1 zBus (fun u hu => lt_of_lt_of_le (hz3 u hu) r4.2) (k % N)).nWires :=
    (clampConstGadget_spec r4.1 zBus _ (k % N)).1.1
  exact le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans r4.2 hs45)))

/-- Stage 1: `zeroPad = 0`, `4 ≤ n ≤ U`, `n^j ≡ k [MOD N]`, dyadic boxes for `(d, m, n)`, and `d * m = n`. -/
noncomputable def sigmaBoxStage1 {M₀ : ℕ} (a : SigmaBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := sigmaBoxInitState M'
  let dBus := sigmaBoxBus M' 0
  let mBus := sigmaBoxBus M' 2
  let nBus := sigmaBoxBus M' 3
  have hd0 : ∀ w ∈ dBus, w < s0.nWires := sigmaBoxBus_bounds M' 0 (by decide)
  have hm0 : ∀ w ∈ mBus, w < s0.nWires := sigmaBoxBus_bounds M' 2 (by decide)
  have hn0 : ∀ w ∈ nBus, w < s0.nWires := sigmaBoxBus_bounds M' 3 (by decide)
  let zeroPad := (s0.allocBus M').1
  let s1 := (s0.allocBus M').2
  have hz1 : ∀ w ∈ zeroPad, w < s1.nWires := fun w hw => (allocBus_bounds M' s0 w hw).2
  let s2 := clampConstGadget s1 zeroPad hz1 0
  have hs02 : s0.nWires ≤ s2.nWires := le_trans (Nat.le_add_right _ _) (clampConstGadget_spec s1 zeroPad hz1 0).1.1
  let s3 := rangeGadget s2 nBus (fun w hw => lt_of_lt_of_le (hn0 w hw) hs02) 4 a.U
  have hs23 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 nBus _ 4 a.U).1.1
  let s4 := powerModGadget a.j a.hj1 a.N a.k s3 nBus
    (fun w hw => lt_of_lt_of_le (hn0 w hw) (le_trans hs02 hs23))
  have hs34 : s3.nWires ≤ s4.nWires := powerModGadget_nWires_le a.j a.hj1 a.N a.k s3 nBus _
  have hs04 : s0.nWires ≤ s4.nWires := le_trans hs02 (le_trans hs23 hs34)
  let s5 := rangeGadget s4 dBus (fun w hw => lt_of_lt_of_le (hd0 w hw) hs04)
    (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs45 : s4.nWires ≤ s5.nWires := (rangeGadget_spec s4 dBus _ _ _).1.1
  let s6 := rangeGadget s5 mBus (fun w hw => lt_of_lt_of_le (hm0 w hw) (le_trans hs04 hs45))
    (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  have hs56 : s5.nWires ≤ s6.nWires := (rangeGadget_spec s5 mBus _ _ _).1.1
  let s7 := rangeGadget s6 nBus (fun w hw => lt_of_lt_of_le (hn0 w hw) (le_trans hs04 (le_trans hs45 hs56)))
    (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  have hs67 : s6.nWires ≤ s7.nWires := (rangeGadget_spec s6 nBus _ _ _).1.1
  have hs07 : s0.nWires ≤ s7.nWires := le_trans hs04 (le_trans hs45 (le_trans hs56 hs67))
  have hs17 : s1.nWires ≤ s7.nWires := le_trans (clampConstGadget_spec s1 zeroPad hz1 0).1.1
    (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67))))
  mulGadget s7 dBus mBus (nBus ++ zeroPad)
    (by simp [dBus, mBus, sigmaBoxBus_length])
    (by simp [dBus, nBus, zeroPad, sigmaBoxBus_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hm0 w hw) hs07)
    (fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (hn0 w h1) hs07
      · exact lt_of_lt_of_le (hz1 w h2) hs17)

lemma sigmaBoxStage1_nWires_le {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    (sigmaBoxInitState a.M').nWires ≤ (sigmaBoxStage1 a).nWires := by
  unfold sigmaBoxStage1; dsimp only
  set s0 := sigmaBoxInitState a.M'
  set zeroPad := (s0.allocBus a.M').1; set s1 := (s0.allocBus a.M').2
  have hs01 : s0.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hz1 : ∀ w ∈ zeroPad, w < s1.nWires := fun w hw => (allocBus_bounds a.M' s0 w hw).2
  have hs12 : s1.nWires ≤ (clampConstGadget s1 zeroPad hz1 0).nWires := (clampConstGadget_spec s1 zeroPad hz1 0).1.1
  set s2 := clampConstGadget s1 zeroPad hz1 0
  have hn2 : ∀ w ∈ sigmaBoxBus a.M' 3, w < s2.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 3 (by decide) w hw) (le_trans hs01 hs12)
  have hs23 : s2.nWires ≤ (rangeGadget s2 (sigmaBoxBus a.M' 3) hn2 4 a.U).nWires := (rangeGadget_spec s2 _ hn2 4 a.U).1.1
  set s3 := rangeGadget s2 (sigmaBoxBus a.M' 3) hn2 4 a.U
  have hn3 : ∀ w ∈ sigmaBoxBus a.M' 3, w < s3.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) hs23
  have hs34 : s3.nWires ≤ (powerModGadget a.j a.hj1 a.N a.k s3 (sigmaBoxBus a.M' 3) hn3).nWires :=
    powerModGadget_nWires_le a.j a.hj1 a.N a.k s3 _ hn3
  set s4 := powerModGadget a.j a.hj1 a.N a.k s3 (sigmaBoxBus a.M' 3) hn3
  have hs04 : s0.nWires ≤ s4.nWires := le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))
  have hd4 : ∀ w ∈ sigmaBoxBus a.M' 0, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 0 (by decide) w hw) hs04
  have hs45 : s4.nWires ≤ (rangeGadget s4 (sigmaBoxBus a.M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)).nWires :=
    (rangeGadget_spec s4 _ hd4 _ _).1.1
  set s5 := rangeGadget s4 (sigmaBoxBus a.M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hm5 : ∀ w ∈ sigmaBoxBus a.M' 2, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 2 (by decide) w hw) (le_trans hs04 hs45)
  have hs56 : s5.nWires ≤ (rangeGadget s5 (sigmaBoxBus a.M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)).nWires :=
    (rangeGadget_spec s5 _ hm5 _ _).1.1
  set s6 := rangeGadget s5 (sigmaBoxBus a.M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  have hn6 : ∀ w ∈ sigmaBoxBus a.M' 3, w < s6.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 3 (by decide) w hw) (le_trans hs04 (le_trans hs45 hs56))
  have hs67 : s6.nWires ≤ (rangeGadget s6 (sigmaBoxBus a.M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)).nWires :=
    (rangeGadget_spec s6 _ hn6 _ _).1.1
  set s7 := rangeGadget s6 (sigmaBoxBus a.M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  have hs07 : s0.nWires ≤ s7.nWires := le_trans hs04 (le_trans hs45 (le_trans hs56 hs67))
  have hs17 : s1.nWires ≤ s7.nWires := le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67))))
  have hs78 := mulGadget_nWires_le s7 (sigmaBoxBus a.M' 0) (sigmaBoxBus a.M' 2) (sigmaBoxBus a.M' 3 ++ zeroPad)
    (by simp [sigmaBoxBus_length]) (by simp [zeroPad, sigmaBoxBus_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 0 (by decide) w hw) hs07)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 2 (by decide) w hw) hs07)
    (fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (sigmaBoxBus_bounds a.M' 3 (by decide) w h1) hs07
      · exact lt_of_lt_of_le (hz1 w h2) hs17)
  exact le_trans hs07 hs78

/-- Stage 2: `1 ≤ h ≤ U`, `h < d`, `1 ≤ u ≤ U`, `u < d`, `v < h`. -/
noncomputable def sigmaBoxStage2 {M₀ : ℕ} (a : SigmaBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s8 := sigmaBoxStage1 a
  have hs08 : (sigmaBoxInitState M').nWires ≤ s8.nWires := sigmaBoxStage1_nWires_le a
  let dBus := sigmaBoxBus M' 0; let hBus := sigmaBoxBus M' 1
  let uBus := sigmaBoxBus M' 4; let vBus := sigmaBoxBus M' 5
  have hd0 : ∀ w ∈ dBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 0 (by decide)
  have hh0 : ∀ w ∈ hBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 1 (by decide)
  have hu0 : ∀ w ∈ uBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 4 (by decide)
  have hv0 : ∀ w ∈ vBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 5 (by decide)
  let s9 := rangeGadget s8 hBus (fun w hw => lt_of_lt_of_le (hh0 w hw) hs08) 1 a.U
  have hs89 : s8.nWires ≤ s9.nWires := (rangeGadget_spec s8 hBus _ 1 a.U).1.1
  let s10 := ltGadget s9 hBus dBus (by simp [hBus, dBus, sigmaBoxBus_length])
    (fun w hw => lt_of_lt_of_le (hh0 w hw) (le_trans hs08 hs89))
    (fun w hw => lt_of_lt_of_le (hd0 w hw) (le_trans hs08 hs89))
  have hs910 : s9.nWires ≤ s10.nWires := (orderGadget_spec true s9 hBus dBus _ _ _).1.1
  let s11 := rangeGadget s10 uBus
    (fun w hw => lt_of_lt_of_le (hu0 w hw) (le_trans hs08 (le_trans hs89 hs910))) 1 a.U
  have hs1011 : s10.nWires ≤ s11.nWires := (rangeGadget_spec s10 uBus _ 1 a.U).1.1
  let s12 := ltGadget s11 uBus dBus (by simp [uBus, dBus, sigmaBoxBus_length])
    (fun w hw => lt_of_lt_of_le (hu0 w hw) (le_trans hs08 (le_trans hs89 (le_trans hs910 hs1011))))
    (fun w hw => lt_of_lt_of_le (hd0 w hw) (le_trans hs08 (le_trans hs89 (le_trans hs910 hs1011))))
  have hs1112 : s11.nWires ≤ s12.nWires := (orderGadget_spec true s11 uBus dBus _ _ _).1.1
  ltGadget s12 vBus hBus (by simp [vBus, hBus, sigmaBoxBus_length])
    (fun w hw => lt_of_lt_of_le (hv0 w hw) (le_trans hs08 (le_trans hs89 (le_trans hs910 (le_trans hs1011 hs1112)))))
    (fun w hw => lt_of_lt_of_le (hh0 w hw) (le_trans hs08 (le_trans hs89 (le_trans hs910 (le_trans hs1011 hs1112)))))

lemma sigmaBoxStage2_nWires_le {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    (sigmaBoxStage1 a).nWires ≤ (sigmaBoxStage2 a).nWires := by
  unfold sigmaBoxStage2; dsimp only
  exact le_trans (rangeGadget_spec ..).1.1 (le_trans (orderGadget_spec true ..).1.1
    (le_trans (rangeGadget_spec ..).1.1 (le_trans (orderGadget_spec true ..).1.1
      (orderGadget_spec true ..).1.1)))

/-- Stage 3 (final): allocates `uhBus, vdBus` (`2*M'` bits), enforces `u*h = uh`, `v*d = vd`, `uh = vd + 1`. -/
noncomputable def sigmaBoxCircuitState {M₀ : ℕ} (a : SigmaBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s13 := sigmaBoxStage2 a
  have hs013 : (sigmaBoxInitState M').nWires ≤ s13.nWires :=
    le_trans (sigmaBoxStage1_nWires_le a) (sigmaBoxStage2_nWires_le a)
  let dBus := sigmaBoxBus M' 0; let hBus := sigmaBoxBus M' 1
  let uBus := sigmaBoxBus M' 4; let vBus := sigmaBoxBus M' 5
  have hd0 : ∀ w ∈ dBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 0 (by decide)
  have hh0 : ∀ w ∈ hBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 1 (by decide)
  have hu0 : ∀ w ∈ uBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 4 (by decide)
  have hv0 : ∀ w ∈ vBus, w < (sigmaBoxInitState M').nWires := sigmaBoxBus_bounds M' 5 (by decide)
  let uhBus := (s13.allocBus (2 * M')).1
  let s14 := (s13.allocBus (2 * M')).2
  have huh14 : ∀ w ∈ uhBus, w < s14.nWires := fun w hw => (allocBus_bounds (2 * M') s13 w hw).2
  let vdBus := (s14.allocBus (2 * M')).1
  let s15 := (s14.allocBus (2 * M')).2
  have hvd15 : ∀ w ∈ vdBus, w < s15.nWires := fun w hw => (allocBus_bounds (2 * M') s14 w hw).2
  have hs015 : (sigmaBoxInitState M').nWires ≤ s15.nWires :=
    le_trans hs013 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  let s16 := mulGadget s15 uBus hBus uhBus
    (by simp [uBus, hBus, sigmaBoxBus_length])
    (by simp [uBus, uhBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs015)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs015)
    (fun w hw => lt_of_lt_of_le (huh14 w hw) (Nat.le_add_right _ _))
  have hs1516 : s15.nWires ≤ s16.nWires := mulGadget_nWires_le s15 uBus hBus uhBus _ _ _ _ _
  let s17 := mulGadget s16 vBus dBus vdBus
    (by simp [vBus, dBus, sigmaBoxBus_length])
    (by simp [vBus, vdBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv0 w hw) (le_trans hs015 hs1516))
    (fun w hw => lt_of_lt_of_le (hd0 w hw) (le_trans hs015 hs1516))
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) hs1516)
  have hs1617 : s16.nWires ≤ s17.nWires := mulGadget_nWires_le s16 vBus dBus vdBus _ _ _ _ _
  affineShiftGadget s17 vdBus uhBus
    (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans hs1516 hs1617))
    (fun w hw => lt_of_lt_of_le (huh14 w hw) (le_trans (Nat.le_add_right _ _) (le_trans hs1516 hs1617)))
    (1 : ℤ)

/-- Concrete `CircuitDesc` for Paper Lemma 9, Step 3 (`P = 4 * a.M'`). -/
noncomputable def sigmaBoxCircuitDesc {M₀ : ℕ} (a : SigmaBoxInstance M₀) : CircuitDesc :=
  (sigmaBoxCircuitState a).toCircuitDesc (4 * a.M')

/-! ## Section 3: `AllWiresUsed`, Edge Count, and Max-Degree Bounds -/

private lemma sigmaBoxStage1_ext {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    StateExtGood (sigmaBoxInitState a.M') (sigmaBoxStage1 a) ∧
    (∀ u ∈ sigmaBoxBus a.M' 0, ∃ g ∈ (sigmaBoxStage1 a).gates, u ∈ g.wires) ∧
    (∀ u ∈ sigmaBoxBus a.M' 2, ∃ g ∈ (sigmaBoxStage1 a).gates, u ∈ g.wires) ∧
    (∀ u ∈ sigmaBoxBus a.M' 3, ∃ g ∈ (sigmaBoxStage1 a).gates, u ∈ g.wires) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  unfold sigmaBoxStage1; dsimp only
  set M' := a.M'; set s0 := sigmaBoxInitState M'
  set zeroPad := (s0.allocBus M').1; set s1 := (s0.allocBus M').2
  have hz1 : ∀ w ∈ zeroPad, w < s1.nWires := fun w hw => (allocBus_bounds M' s0 w hw).2
  have h12 := clampConstGadget_ext zeroPad hz1 0 (by rw [allocBus_length]; exact pow_pos (by decide) M')
  set s2 := clampConstGadget s1 zeroPad hz1 0
  have h02 : StateExtGood s0 s2 := h12.1.of_allocBus_covered h12.2
  have hn2 : ∀ w ∈ sigmaBoxBus M' 3, w < s2.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w hw) h02.nw_le
  have h23 := rangeGadget_ext s2 (sigmaBoxBus M' 3) hn2 4 a.U
  set s3 := rangeGadget s2 (sigmaBoxBus M' 3) hn2 4 a.U
  have hn3 : ∀ w ∈ sigmaBoxBus M' 3, w < s3.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) h23.nw_le
  have h34 := powerModGadget_ext_covers_ys a.j a.hj1 a.N a.k s3 (sigmaBoxBus M' 3)
    (by rw [sigmaBoxBus_length]; exact hM16) (by rw [sigmaBoxBus_length]; exact a.hN_lt) a.hN1 hn3
  set s4 := powerModGadget a.j a.hj1 a.N a.k s3 (sigmaBoxBus M' 3) hn3
  have h04 : StateExtGood s0 s4 := (h02.trans h23).trans h34.1
  have hpow_bounds : ∀ ℓ, ℓ < M' → 2 ^ ℓ ≤ 2 ^ (ℓ + 1) - 1 ∧ 2 ^ ℓ < 2 ^ M' ∧ 2 ^ (ℓ + 1) - 1 < 2 ^ M' := fun ℓ hℓ => by
    have h1 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    have h2 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide)
    have h3 : 2 ^ (ℓ + 1) ≤ 2 ^ M' := Nat.pow_le_pow_right (by decide) hℓ
    exact ⟨by omega, Nat.pow_lt_pow_right (by decide) hℓ, by omega⟩
  have hld := hpow_bounds a.ℓ_d a.hℓd_hi
  have hlm := hpow_bounds a.ℓ_m a.hℓm_hi
  have hd4 : ∀ w ∈ sigmaBoxBus M' 0, w < s4.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) h04.nw_le
  have h45 := rangeGadget_ext_covers_xs s4 (sigmaBoxBus M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
    hld.1 (by rw [sigmaBoxBus_length]; exact hld.2.1) (by rw [sigmaBoxBus_length]; exact hld.2.2)
  set s5 := rangeGadget s4 (sigmaBoxBus M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hm5 : ∀ w ∈ sigmaBoxBus M' 2, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 2 (by decide) w hw) (le_trans h04.nw_le h45.1.nw_le)
  have h56 := rangeGadget_ext_covers_xs s5 (sigmaBoxBus M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
    hlm.1 (by rw [sigmaBoxBus_length]; exact hlm.2.1) (by rw [sigmaBoxBus_length]; exact hlm.2.2)
  set s6 := rangeGadget s5 (sigmaBoxBus M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  have hn6 : ∀ w ∈ sigmaBoxBus M' 3, w < s6.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w hw) (le_trans h04.nw_le (le_trans h45.1.nw_le h56.1.nw_le))
  have h67 := rangeGadget_ext s6 (sigmaBoxBus M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  set s7 := rangeGadget s6 (sigmaBoxBus M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  have h07 : StateExtGood s0 s7 := ((h04.trans h45.1).trans h56.1).trans h67
  have h17 : s1.nWires ≤ s7.nWires :=
    le_trans h12.1.nw_le (le_trans h23.nw_le (le_trans h34.1.nw_le (le_trans h45.1.nw_le (le_trans h56.1.nw_le h67.nw_le))))
  have h78 := mulGadget_ge16_ext (s := s7) (sigmaBoxBus M' 0) (sigmaBoxBus M' 2) (sigmaBoxBus M' 3 ++ zeroPad)
    (by rw [sigmaBoxBus_length]; exact hM16) (by simp [sigmaBoxBus_length])
    (by simp [zeroPad, sigmaBoxBus_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) h07.nw_le)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 2 (by decide) w hw) h07.nw_le)
    (fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w h1) h07.nw_le
      · exact lt_of_lt_of_le (hz1 w h2) h17)
  refine ⟨h07.trans h78.1,
    fun u hu => by obtain ⟨g, hg, hgw⟩ := h45.2 u hu; exact ⟨g, h78.1.gates_sub _ (h67.gates_sub _ (h56.1.gates_sub _ hg)), hgw⟩,
    fun u hu => by obtain ⟨g, hg, hgw⟩ := h56.2 u hu; exact ⟨g, h78.1.gates_sub _ (h67.gates_sub _ hg), hgw⟩,
    fun u hu => by obtain ⟨g, hg, hgw⟩ := h34.2 u hu; exact ⟨g, h78.1.gates_sub _ (h67.gates_sub _ (h56.1.gates_sub _ (h45.1.gates_sub _ hg))), hgw⟩⟩

private lemma sigmaBoxStage2_ext {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    StateExtGood (sigmaBoxStage1 a) (sigmaBoxStage2 a) ∧
    (∀ u ∈ sigmaBoxBus a.M' 1, ∃ g ∈ (sigmaBoxStage2 a).gates, u ∈ g.wires) ∧
    (∀ u ∈ sigmaBoxBus a.M' 4, ∃ g ∈ (sigmaBoxStage2 a).gates, u ∈ g.wires) ∧
    (∀ u ∈ sigmaBoxBus a.M' 5, ∃ g ∈ (sigmaBoxStage2 a).gates, u ∈ g.wires) := by
  unfold sigmaBoxStage2; dsimp only
  set M' := a.M'; set s8 := sigmaBoxStage1 a
  have hs08 : (sigmaBoxInitState M').nWires ≤ s8.nWires := sigmaBoxStage1_nWires_le a
  have hh8 : ∀ w ∈ sigmaBoxBus M' 1, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs08
  have h89 := rangeGadget_ext s8 (sigmaBoxBus M' 1) hh8 1 a.U
  set s9 := rangeGadget s8 (sigmaBoxBus M' 1) hh8 1 a.U
  have hh9 : ∀ w ∈ sigmaBoxBus M' 1, w < s9.nWires := fun w hw => lt_of_lt_of_le (hh8 w hw) h89.nw_le
  have hd9 : ∀ w ∈ sigmaBoxBus M' 0, w < s9.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) (le_trans hs08 h89.nw_le)
  have h910 := orderGadget_ext true (sigmaBoxBus M' 1) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hh9 hd9
  set s10 := ltGadget s9 (sigmaBoxBus M' 1) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hh9 hd9
  have hu10 : ∀ w ∈ sigmaBoxBus M' 4, w < s10.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) (le_trans hs08 (le_trans h89.nw_le h910.1.nw_le))
  have h1011 := rangeGadget_ext s10 (sigmaBoxBus M' 4) hu10 1 a.U
  set s11 := rangeGadget s10 (sigmaBoxBus M' 4) hu10 1 a.U
  have hu11 : ∀ w ∈ sigmaBoxBus M' 4, w < s11.nWires := fun w hw => lt_of_lt_of_le (hu10 w hw) h1011.nw_le
  have hd11 : ∀ w ∈ sigmaBoxBus M' 0, w < s11.nWires := fun w hw =>
    lt_of_lt_of_le (hd9 w hw) (le_trans h910.1.nw_le h1011.nw_le)
  have h1112 := orderGadget_ext true (sigmaBoxBus M' 4) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hu11 hd11
  set s12 := ltGadget s11 (sigmaBoxBus M' 4) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hu11 hd11
  have hv12 : ∀ w ∈ sigmaBoxBus M' 5, w < s12.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) (le_trans hs08 (le_trans h89.nw_le (le_trans h910.1.nw_le (le_trans h1011.nw_le h1112.1.nw_le))))
  have hh12 : ∀ w ∈ sigmaBoxBus M' 1, w < s12.nWires := fun w hw =>
    lt_of_lt_of_le (hh9 w hw) (le_trans h910.1.nw_le (le_trans h1011.nw_le h1112.1.nw_le))
  have h1213 := orderGadget_ext true (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12
  refine ⟨(((h89.trans h910.1).trans h1011).trans h1112.1).trans h1213.1,
    fun u hu => by obtain ⟨g, hg, hgw⟩ := h910.2 u hu; exact ⟨g, h1213.1.gates_sub _ (h1112.1.gates_sub _ (h1011.gates_sub _ hg)), hgw⟩,
    fun u hu => by obtain ⟨g, hg, hgw⟩ := h1112.2 u hu; exact ⟨g, h1213.1.gates_sub _ hg, hgw⟩,
    h1213.2⟩

private lemma sigmaBoxStage3_ext {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    StateExtGood (sigmaBoxStage2 a) (sigmaBoxCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  unfold sigmaBoxCircuitState; dsimp only
  set M' := a.M'; set s13 := sigmaBoxStage2 a
  have hs013 : (sigmaBoxInitState M').nWires ≤ s13.nWires := le_trans (sigmaBoxStage1_nWires_le a) (sigmaBoxStage2_nWires_le a)
  set uhBus := (s13.allocBus (2 * M')).1; set s14 := (s13.allocBus (2 * M')).2
  set vdBus := (s14.allocBus (2 * M')).1; set s15 := (s14.allocBus (2 * M')).2
  have hs015 : (sigmaBoxInitState M').nWires ≤ s15.nWires := le_trans hs013 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh15 : ∀ w ∈ uhBus, w < s15.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s13 w hw).2 (Nat.le_add_right _ _)
  have hvd15 : ∀ w ∈ vdBus, w < s15.nWires := fun w hw => (allocBus_bounds (2 * M') s14 w hw).2
  have h1516 := mulGadget_ge16_ext (s := s15) (sigmaBoxBus M' 4) (sigmaBoxBus M' 1) uhBus
    (by rw [sigmaBoxBus_length]; exact hM16) (by simp [sigmaBoxBus_length]) (by simp [uhBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) hs015)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs015) huh15
  set s16 := mulGadget s15 (sigmaBoxBus M' 4) (sigmaBoxBus M' 1) uhBus _ _ _ _ _
  have h1617 := mulGadget_ge16_ext (s := s16) (sigmaBoxBus M' 5) (sigmaBoxBus M' 0) vdBus
    (by rw [sigmaBoxBus_length]; exact hM16) (by simp [sigmaBoxBus_length]) (by simp [vdBus, sigmaBoxBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) (le_trans hs015 h1516.1.nw_le))
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) (le_trans hs015 h1516.1.nw_le))
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) h1516.1.nw_le)
  set s17 := mulGadget s16 (sigmaBoxBus M' 5) (sigmaBoxBus M' 0) vdBus _ _ _ _ _
  have h1718 := affineShiftGadget_pos_ext s17 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans h1516.1.nw_le h1617.1.nw_le))
    (fun w hw => lt_of_lt_of_le (huh15 w hw) (le_trans h1516.1.nw_le h1617.1.nw_le)) 1
    (by rw [allocBus_length]; exact Nat.one_lt_two_pow (by omega))
  exact (((h1516.1.trans h1617.1).trans h1718.1).of_allocBus_covered h1718.2.1).of_allocBus_covered h1718.2.2

lemma sigmaBoxCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    StateGood (sigmaBoxCircuitState a) := by
  have h1 := sigmaBoxStage1_ext hM₀ a
  have h2 := sigmaBoxStage2_ext a
  have h3 := sigmaBoxStage3_ext hM₀ a
  have hAll : StateExtGood (sigmaBoxInitState a.M') (sigmaBoxCircuitState a) := (h1.1.trans h2.1).trans h3
  refine ⟨fun w hw => ?_, fun g hg => by
    rcases hAll.pos_new g hg with h0 | hne
    · exact absurd h0 (by simp [sigmaBoxInitState])
    · exact hne⟩
  by_cases hw0 : w < 6 * a.M'
  · have hmemBus : ∀ b < 6, b * a.M' ≤ w → w < (b + 1) * a.M' → w ∈ sigmaBoxBus a.M' b := fun b _ ha hb => by
      simp only [sigmaBoxBus, List.mem_map, List.mem_range]
      have hmul : (b + 1) * a.M' = b * a.M' + a.M' := by ring
      exact ⟨w - b * a.M', by omega, by omega⟩
    by_cases c0 : w < a.M'
    · obtain ⟨g, hg, hgw⟩ := h1.2.1 w (hmemBus 0 (by decide) (by omega) (by omega))
      exact ⟨g, h3.gates_sub _ (h2.1.gates_sub _ hg), hgw⟩
    · by_cases c1 : w < 2 * a.M'
      · obtain ⟨g, hg, hgw⟩ := h2.2.1 w (hmemBus 1 (by decide) (by omega) (by omega))
        exact ⟨g, h3.gates_sub _ hg, hgw⟩
      · by_cases c2 : w < 3 * a.M'
        · obtain ⟨g, hg, hgw⟩ := h1.2.2.1 w (hmemBus 2 (by decide) (by omega) (by omega))
          exact ⟨g, h3.gates_sub _ (h2.1.gates_sub _ hg), hgw⟩
        · by_cases c3 : w < 4 * a.M'
          · obtain ⟨g, hg, hgw⟩ := h1.2.2.2 w (hmemBus 3 (by decide) (by omega) (by omega))
            exact ⟨g, h3.gates_sub _ (h2.1.gates_sub _ hg), hgw⟩
          · by_cases c4 : w < 5 * a.M'
            · obtain ⟨g, hg, hgw⟩ := h2.2.2.1 w (hmemBus 4 (by decide) (by omega) (by omega))
              exact ⟨g, h3.gates_sub _ hg, hgw⟩
            · obtain ⟨g, hg, hgw⟩ := h2.2.2.2 w (hmemBus 5 (by decide) (by omega) (by omega))
              exact ⟨g, h3.gates_sub _ hg, hgw⟩
  · exact hAll.cov_new w (by change 6 * a.M' ≤ w; omega) hw

theorem sigmaBoxCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    (sigmaBoxCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (sigmaBoxCircuitState_stateGood hM₀ a) (4 * a.M')

private lemma sigmaBoxStage1_cost (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ (C_e C_d : ℕ), 1 ≤ C_e ∧ 1 ≤ C_d ∧ ∀ a : SigmaBoxInstance M₀,
      (sigmaBoxStage1 a).edgeCount ≤ C_e * a.M' ∧
      ((sigmaBoxStage1 a).maxGateArity : ℝ) ≤ (C_d : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 := by
  obtain ⟨C_pm, C_dp, _, hCdp1, hpm⟩ := powerModGadget_spec hL
  obtain ⟨C_m, C_dm, _, hCdm1, hmul⟩ := mulGadget_spec hL
  refine ⟨6 * C_pm + C_m + 200, max C_dp C_dm, by omega, by omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hlogj : Nat.log 2 a.j ≤ 4 := by
    have : a.j < 2 ^ 5 := by have := a.hj30; omega
    have h1 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by have := a.hj1; omega)).mpr this; omega
  unfold sigmaBoxStage1; dsimp only
  set M' := a.M'; set s0 := sigmaBoxInitState M'
  set zeroPad := (s0.allocBus M').1; set s1 := (s0.allocBus M').2
  have h12 := clampConstGadget_spec s1 zeroPad (fun w hw => (allocBus_bounds M' s0 w hw).2) 0
  set s2 := clampConstGadget s1 zeroPad _ 0
  have hs02 : s0.nWires ≤ s2.nWires := le_trans (Nat.le_add_right _ _) h12.1.1
  have hn2 : ∀ w ∈ sigmaBoxBus M' 3, w < s2.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w hw) hs02
  have h23 := rangeGadget_spec s2 (sigmaBoxBus M' 3) hn2 4 a.U
  set s3 := rangeGadget s2 (sigmaBoxBus M' 3) hn2 4 a.U
  have hn3 : ∀ w ∈ sigmaBoxBus M' 3, w < s3.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) h23.1.1
  have h34 := hpm a.j a.hj1 a.N a.k a.hN1 s3 (sigmaBoxBus M' 3) (by rw [sigmaBoxBus_length]; exact a.hN_lt) hn3
  set s4 := powerModGadget a.j a.hj1 a.N a.k s3 (sigmaBoxBus M' 3) hn3
  have hs04 : s0.nWires ≤ s4.nWires := le_trans hs02 (le_trans h23.1.1 h34.1.1)
  have hd4 : ∀ w ∈ sigmaBoxBus M' 0, w < s4.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) hs04
  have h45 := rangeGadget_spec s4 (sigmaBoxBus M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  set s5 := rangeGadget s4 (sigmaBoxBus M' 0) hd4 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hm5 : ∀ w ∈ sigmaBoxBus M' 2, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 2 (by decide) w hw) (le_trans hs04 h45.1.1)
  have h56 := rangeGadget_spec s5 (sigmaBoxBus M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  set s6 := rangeGadget s5 (sigmaBoxBus M' 2) hm5 (2 ^ a.ℓ_m) (2 ^ (a.ℓ_m + 1) - 1)
  have hn6 : ∀ w ∈ sigmaBoxBus M' 3, w < s6.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w hw) (le_trans hs04 (le_trans h45.1.1 h56.1.1))
  have h67 := rangeGadget_spec s6 (sigmaBoxBus M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  set s7 := rangeGadget s6 (sigmaBoxBus M' 3) hn6 (2 ^ a.ℓ_n) (2 ^ (a.ℓ_n + 1) - 1)
  have hs07 : s0.nWires ≤ s7.nWires := le_trans hs04 (le_trans h45.1.1 (le_trans h56.1.1 h67.1.1))
  have hs17 : s1.nWires ≤ s7.nWires := le_trans h12.1.1 (le_trans h23.1.1 (le_trans h34.1.1 (le_trans h45.1.1 (le_trans h56.1.1 h67.1.1))))
  have h78 := hmul s7 (sigmaBoxBus M' 0) (sigmaBoxBus M' 2) (sigmaBoxBus M' 3 ++ zeroPad)
    (by simp [sigmaBoxBus_length]) (by simp [zeroPad, sigmaBoxBus_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) hs07)
    (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 2 (by decide) w hw) hs07)
    (fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (sigmaBoxBus_bounds M' 3 (by decide) w h1) hs07
      · exact lt_of_lt_of_le (allocBus_bounds M' s0 w h2).2 hs17)
  constructor
  · have hs0e : s0.edgeCount = 0 := rfl
    have hs1e : s1.edgeCount = 0 := by rw [allocBus_edgeCount]; exact hs0e
    have hzL : zeroPad.length = M' := allocBus_length M' s0
    have he12 : s2.edgeCount ≤ s1.edgeCount + zeroPad.length + 1 := h12.2.1
    have he23 : s3.edgeCount ≤ s2.edgeCount + 14 * (sigmaBoxBus M' 3).length + 8 := h23.2.1
    have he34 : s4.edgeCount ≤ s3.edgeCount + C_pm * (sigmaBoxBus M' 3).length * (Nat.log 2 a.j + 1) + 138 * Nat.log 2 a.j + 41 := h34.2.1
    have he45 : s5.edgeCount ≤ s4.edgeCount + 14 * (sigmaBoxBus M' 0).length + 8 := h45.2.1
    have he56 : s6.edgeCount ≤ s5.edgeCount + 14 * (sigmaBoxBus M' 2).length + 8 := h56.2.1
    have he67 : s7.edgeCount ≤ s6.edgeCount + 14 * (sigmaBoxBus M' 3).length + 8 := h67.2.1
    have he78 := h78.2.1
    simp only [sigmaBoxBus_length, hs1e, hzL] at he12 he23 he34 he45 he56 he67 he78
    have hpm_le : C_pm * M' * (Nat.log 2 a.j + 1) ≤ 5 * (C_pm * M') := by
      have := Nat.mul_le_mul_left (C_pm * M') (show Nat.log 2 a.j + 1 ≤ 5 by omega); linarith
    have hCE : (6 * C_pm + C_m + 200) * M' = 6 * (C_pm * M') + C_m * M' + 200 * M' := by ring
    change (mulGadget s7 (sigmaBoxBus M' 0) (sigmaBoxBus M' 2) (sigmaBoxBus M' 3 ++ zeroPad) _ _ _ _ _).edgeCount ≤
      (6 * C_pm + C_m + 200) * M'
    omega
  · set R : ℝ := ((max C_dp C_dm : ℕ) : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
    have hsq_nn : 0 ≤ Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := Real.sqrt_nonneg _
    have hR6 : (6 : ℝ) ≤ R := by dsimp only [R]; linarith [mul_nonneg (Nat.cast_nonneg (max C_dp C_dm)) hsq_nn]
    have hRdp : (C_dp : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ R := by
      have : (C_dp : ℝ) ≤ ((max C_dp C_dm : ℕ) : ℝ) := by exact_mod_cast le_max_left C_dp C_dm
      dsimp only [R]; nlinarith
    have hRdm : (C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ R := by
      have : (C_dm : ℝ) ≤ ((max C_dp C_dm : ℕ) : ℝ) := by exact_mod_cast le_max_right C_dp C_dm
      dsimp only [R]; nlinarith
    have hSt : ∀ {s s' : CircuitState}, (s.maxGateArity : ℝ) ≤ R → s'.maxGateArity ≤ max s.maxGateArity 6 →
        (s'.maxGateArity : ℝ) ≤ R := fun {s s'} hs hle =>
      le_trans (by exact_mod_cast hle : (s'.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 6) (max_le hs hR6)
    have ha0 : (s0.maxGateArity : ℝ) ≤ R := by change ((0 : ℕ) : ℝ) ≤ R; rw [Nat.cast_zero]; linarith
    have ha2 : (s2.maxGateArity : ℝ) ≤ R := by
      have h1 : s2.maxGateArity ≤ max s0.maxGateArity 6 := by
        have := h12.2.2; rw [allocBus_maxGateArity] at this; omega
      exact hSt ha0 h1
    have ha3 := hSt ha2 h23.2.2
    have ha4 : (s4.maxGateArity : ℝ) ≤ R := by
      have h := h34.2.2; simp only [sigmaBoxBus_length] at h; exact le_trans h (max_le ha3 hRdp)
    have ha5 := hSt ha4 h45.2.2
    have ha6 := hSt ha5 h56.2.2
    have ha7 := hSt ha6 h67.2.2
    have h8 := h78.2.2; simp only [sigmaBoxBus_length] at h8
    exact le_trans h8 (max_le ha7 hRdm)

private lemma sigmaBoxStage2_cost {M₀ : ℕ} (a : SigmaBoxInstance M₀) :
    (sigmaBoxStage2 a).edgeCount ≤ (sigmaBoxStage1 a).edgeCount + 46 * a.M' + 25 ∧
    (sigmaBoxStage2 a).maxGateArity ≤ max (sigmaBoxStage1 a).maxGateArity 6 := by
  unfold sigmaBoxStage2; dsimp only
  set M' := a.M'; set s8 := sigmaBoxStage1 a
  have hs08 : (sigmaBoxInitState M').nWires ≤ s8.nWires := sigmaBoxStage1_nWires_le a
  have hh8 : ∀ w ∈ sigmaBoxBus M' 1, w < s8.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs08
  have h89 := rangeGadget_spec s8 (sigmaBoxBus M' 1) hh8 1 a.U
  set s9 := rangeGadget s8 (sigmaBoxBus M' 1) hh8 1 a.U
  have hh9 : ∀ w ∈ sigmaBoxBus M' 1, w < s9.nWires := fun w hw => lt_of_lt_of_le (hh8 w hw) h89.1.1
  have hd9 : ∀ w ∈ sigmaBoxBus M' 0, w < s9.nWires := fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) (le_trans hs08 h89.1.1)
  have h910 := orderGadget_spec true s9 (sigmaBoxBus M' 1) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hh9 hd9
  set s10 := ltGadget s9 (sigmaBoxBus M' 1) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hh9 hd9
  have hu10 : ∀ w ∈ sigmaBoxBus M' 4, w < s10.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) (le_trans hs08 (le_trans h89.1.1 h910.1.1))
  have h1011 := rangeGadget_spec s10 (sigmaBoxBus M' 4) hu10 1 a.U
  set s11 := rangeGadget s10 (sigmaBoxBus M' 4) hu10 1 a.U
  have hu11 : ∀ w ∈ sigmaBoxBus M' 4, w < s11.nWires := fun w hw => lt_of_lt_of_le (hu10 w hw) h1011.1.1
  have hd11 : ∀ w ∈ sigmaBoxBus M' 0, w < s11.nWires := fun w hw => lt_of_lt_of_le (hd9 w hw) (le_trans h910.1.1 h1011.1.1)
  have h1112 := orderGadget_spec true s11 (sigmaBoxBus M' 4) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hu11 hd11
  set s12 := ltGadget s11 (sigmaBoxBus M' 4) (sigmaBoxBus M' 0) (by simp [sigmaBoxBus_length]) hu11 hd11
  have hv12 : ∀ w ∈ sigmaBoxBus M' 5, w < s12.nWires := fun w hw =>
    lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) (le_trans hs08 (le_trans h89.1.1 (le_trans h910.1.1 (le_trans h1011.1.1 h1112.1.1))))
  have hh12 : ∀ w ∈ sigmaBoxBus M' 1, w < s12.nWires := fun w hw => lt_of_lt_of_le (hh9 w hw) (le_trans h910.1.1 (le_trans h1011.1.1 h1112.1.1))
  have h1213 := orderGadget_spec true s12 (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12
  have he89 : s9.edgeCount ≤ s8.edgeCount + 14 * M' + 8 := by simpa [sigmaBoxBus_length] using h89.2.1
  have he910 : s10.edgeCount = s9.edgeCount + 6 * M' + 3 := by simpa [s10, ltGadget, sigmaBoxBus_length] using h910.2.1
  have he1011 : s11.edgeCount ≤ s10.edgeCount + 14 * M' + 8 := by simpa [sigmaBoxBus_length] using h1011.2.1
  have he1112 : s12.edgeCount = s11.edgeCount + 6 * M' + 3 := by simpa [s12, ltGadget, sigmaBoxBus_length] using h1112.2.1
  have he1213 : (ltGadget s12 (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12).edgeCount =
      s12.edgeCount + 6 * M' + 3 := by simpa [ltGadget, sigmaBoxBus_length] using h1213.2.1
  have ha89 : s9.maxGateArity ≤ max s8.maxGateArity 6 := h89.2.2
  have ha910 : s10.maxGateArity ≤ max s9.maxGateArity 6 := h910.2.2
  have ha1011 : s11.maxGateArity ≤ max s10.maxGateArity 6 := h1011.2.2
  have ha1112 : s12.maxGateArity ≤ max s11.maxGateArity 6 := h1112.2.2
  have ha1213 : (ltGadget s12 (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12).maxGateArity ≤
      max s12.maxGateArity 6 := h1213.2.2
  change (ltGadget s12 (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12).edgeCount ≤
      s8.edgeCount + 46 * M' + 25 ∧
    (ltGadget s12 (sigmaBoxBus M' 5) (sigmaBoxBus M' 1) (by simp [sigmaBoxBus_length]) hv12 hh12).maxGateArity ≤
      max s8.maxGateArity 6
  exact ⟨by omega, by omega⟩

theorem sigmaBoxCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 16 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : SigmaBoxInstance M₀,
        (sigmaBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
        (sigmaBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
        (sigmaBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          Nat.ceil ((a.M' : ℝ) ^ ((9 : ℝ) / 10)) ∧
        (sigmaBoxCircuitDesc a).P = 4 * a.M' := by
  obtain ⟨C_e1, C_d1, hCe1, hCd1, hS1⟩ := sigmaBoxStage1_cost hL (M₀ := 16) le_rfl
  obtain ⟨C_m, C_dm, hCm1, hCdm1, hmul⟩ := mulGadget_spec hL
  let C_d := max C_d1 C_dm
  obtain ⟨M₀, hM₀, hDeg⟩ := exists_deg_threshold C_d
  let C_edge := C_e1 + 2 * C_m + 100
  refine ⟨M₀, C_edge, hM₀, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  let a16 : SigmaBoxInstance 16 :=
    { a with hM' := hM16 }
  have hs1 := hS1 a16
  have hs2 := sigmaBoxStage2_cost a
  have hStage1Eq : sigmaBoxStage1 a16 = sigmaBoxStage1 a := rfl
  rw [hStage1Eq] at hs1
  have hEdgeArity : (sigmaBoxCircuitState a).edgeCount ≤ C_edge * a.M' ∧
      ((sigmaBoxCircuitState a).maxGateArity : ℝ) ≤
        (C_d : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 := by
    unfold sigmaBoxCircuitState; dsimp only
    set M' := a.M'; set s13 := sigmaBoxStage2 a
    have hs013 : (sigmaBoxInitState M').nWires ≤ s13.nWires := le_trans (sigmaBoxStage1_nWires_le a) (sigmaBoxStage2_nWires_le a)
    set uhBus := (s13.allocBus (2 * M')).1; set s14 := (s13.allocBus (2 * M')).2
    set vdBus := (s14.allocBus (2 * M')).1; set s15 := (s14.allocBus (2 * M')).2
    have hs015 : (sigmaBoxInitState M').nWires ≤ s15.nWires := le_trans hs013 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have huh15 : ∀ w ∈ uhBus, w < s15.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s13 w hw).2 (Nat.le_add_right _ _)
    have hvd15 : ∀ w ∈ vdBus, w < s15.nWires := fun w hw => (allocBus_bounds (2 * M') s14 w hw).2
    have h1516 := hmul s15 (sigmaBoxBus M' 4) (sigmaBoxBus M' 1) uhBus
      (by simp [sigmaBoxBus_length]) (by simp [uhBus, sigmaBoxBus_length, allocBus_length])
      (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 4 (by decide) w hw) hs015)
      (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 1 (by decide) w hw) hs015) huh15
    set s16 := mulGadget s15 (sigmaBoxBus M' 4) (sigmaBoxBus M' 1) uhBus _ _ _ _ _
    have h1617 := hmul s16 (sigmaBoxBus M' 5) (sigmaBoxBus M' 0) vdBus
      (by simp [sigmaBoxBus_length]) (by simp [vdBus, sigmaBoxBus_length, allocBus_length])
      (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 5 (by decide) w hw) (le_trans hs015 h1516.1.1))
      (fun w hw => lt_of_lt_of_le (sigmaBoxBus_bounds M' 0 (by decide) w hw) (le_trans hs015 h1516.1.1))
      (fun w hw => lt_of_lt_of_le (hvd15 w hw) h1516.1.1)
    set s17 := mulGadget s16 (sigmaBoxBus M' 5) (sigmaBoxBus M' 0) vdBus _ _ _ _ _
    have h1718 := affineShiftGadget_spec s17 vdBus uhBus (by rw [allocBus_length, allocBus_length])
      (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans h1516.1.1 h1617.1.1))
      (fun w hw => lt_of_lt_of_le (huh15 w hw) (le_trans h1516.1.1 h1617.1.1)) (1 : ℤ)
    constructor
    · have hs15e : s15.edgeCount = s13.edgeCount := by rw [allocBus_edgeCount, allocBus_edgeCount]
      have hvdL : vdBus.length = 2 * M' := allocBus_length (2 * M') s14
      have he1 : s16.edgeCount ≤ s15.edgeCount + C_m * M' + 30 := by simpa [sigmaBoxBus_length] using h1516.2.1
      have he2 : s17.edgeCount ≤ s16.edgeCount + C_m * M' + 30 := by simpa [sigmaBoxBus_length] using h1617.2.1
      have he3 : (affineShiftGadget s17 vdBus uhBus (by rw [allocBus_length, allocBus_length])
          (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans h1516.1.1 h1617.1.1))
          (fun w hw => lt_of_lt_of_le (huh15 w hw) (le_trans h1516.1.1 h1617.1.1)) (1 : ℤ)).edgeCount ≤
          s17.edgeCount + 6 * (2 * M') + 5 := by simpa [hvdL] using h1718.2.1
      have hCE : C_edge * M' = C_e1 * M' + 2 * (C_m * M') + 100 * M' := by dsimp only [C_edge]; ring
      change (affineShiftGadget s17 vdBus uhBus _ _ _ (1 : ℤ)).edgeCount ≤ C_edge * M'
      omega
    · set R := (C_d : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
      have hsq_nn : 0 ≤ Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := Real.sqrt_nonneg _
      have hR6 : (6 : ℝ) ≤ R := by dsimp only [R]; linarith [mul_nonneg (Nat.cast_nonneg C_d) hsq_nn]
      have hRd1 : (C_d1 : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ R := by
        have : (C_d1 : ℝ) ≤ (C_d : ℝ) := by exact_mod_cast le_max_left C_d1 C_dm
        dsimp only [R]; nlinarith
      have hRdm : (C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ R := by
        have : (C_dm : ℝ) ≤ (C_d : ℝ) := by exact_mod_cast le_max_right C_d1 C_dm
        dsimp only [R]; nlinarith
      have ha13 : (s13.maxGateArity : ℝ) ≤ R := by
        have h1 : (s13.maxGateArity : ℝ) ≤ max ((sigmaBoxStage1 a).maxGateArity : ℝ) 6 := by
          exact_mod_cast hs2.2
        exact le_trans h1 (max_le (le_trans hs1.2 hRd1) hR6)
      have ha15 : (s15.maxGateArity : ℝ) ≤ R := by
        have : s15.maxGateArity = s13.maxGateArity := by rw [allocBus_maxGateArity, allocBus_maxGateArity]
        rwa [this]
      have ha16 : (s16.maxGateArity : ℝ) ≤ R := by
        have h := h1516.2.2; simp only [sigmaBoxBus_length] at h; exact le_trans h (max_le ha15 hRdm)
      have ha17 : (s17.maxGateArity : ℝ) ≤ R := by
        have h := h1617.2.2; simp only [sigmaBoxBus_length] at h; exact le_trans h (max_le ha16 hRdm)
      have h18 : ((affineShiftGadget s17 vdBus uhBus (by rw [allocBus_length, allocBus_length])
          (fun w hw => lt_of_lt_of_le (hvd15 w hw) (le_trans h1516.1.1 h1617.1.1))
          (fun w hw => lt_of_lt_of_le (huh15 w hw) (le_trans h1516.1.1 h1617.1.1)) (1 : ℤ)).maxGateArity : ℝ) ≤
          max (s17.maxGateArity : ℝ) 5 := by
        exact_mod_cast h1718.2.2
      exact le_trans h18 (max_le ha17 (by linarith))
  have hNormDeg : (sigmaBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
      max 3 (sigmaBoxCircuitDesc a).maxGateArity :=
    (sigmaBoxCircuitDesc a).normalizeFanout_maxDegree_le
  have hDegBnd := hDeg a.M' a.hM' (sigmaBoxCircuitDesc a).maxGateArity
    (le_trans hEdgeArity.2 (le_max_right 6 _))
  refine ⟨hEdgeArity.1, by
    have hne := (sigmaBoxCircuitDesc a).normalizeFanout_edgeCount_le
    have hce := hEdgeArity.1
    change (sigmaBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' at hce
    have : 3 * (sigmaBoxCircuitDesc a).edgeCount ≤ 3 * (C_edge * a.M') := Nat.mul_le_mul_left 3 hce
    rw [← Nat.mul_assoc] at this; exact le_trans hne this, le_trans hNormDeg hDegBnd, rfl⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
