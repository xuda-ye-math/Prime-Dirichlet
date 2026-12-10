import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxSpec
import PrimeDirichletTM2.NumberTheory.BasicArith

/-!
# Shared Multi-Bus Helpers & Reusable Bézout Stage (`SharedBezoutStage`)

Reusable circuit building blocks shared across `DivisorTotientCircuits`, `MertensBoxCircuitTM2`,
and `SquarefreeBoxSpec`:
1. `initBusState`, `busAt`, `busVal_busAt_of_fn`, `bezout_witness_unique`.
2. `bezoutStage`: appends the bounded Bézout constraints `1 ≤ h ≤ N`, `h < d`, `1 ≤ u ≤ N`,
   `u < d`, `v < h`, `u * h = v * d + 1` onto any four `M'`-bit buses `(dBus, hBus, uBus, vBus)`,
   with `bezoutStage_ext`, `bezoutStage_extends`, and `bezoutStage_cost`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-- Empty initial `CircuitState` holding `k` primary `M'`-bit buses (`k * M'` wires). -/
def initBusState (k M' : ℕ) : CircuitState where
  nWires := k * M'
  gates := []
  hArity := fun _ h => by cases h
  hBounds := fun _ h => by cases h

/-- Bus `b` inside `initBusState k M'`: wires `[b * M' .. (b + 1) * M' - 1]`. -/
def busAt (M' b : ℕ) : List ℕ :=
  (List.range M').map (fun i => b * M' + i)

lemma busAt_length (M' b : ℕ) : (busAt M' b).length = M' := by
  simp [busAt]

lemma busAt_eq_rangeFrom (M' b : ℕ) : busAt M' b = rangeFrom (b * M') M' := rfl

lemma busAt_bounds {k M' b : ℕ} (hb : b < k) :
    ∀ w ∈ busAt M' b, w < (initBusState k M').nWires := by
  intro w hw
  simp only [busAt, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨i, hi, rfl⟩
  change b * M' + i < k * M'
  have : (b + 1) * M' ≤ k * M' := Nat.mul_le_mul_right M' (by omega)
  nlinarith

lemma mem_busAt_of_bounds {M' b w : ℕ} (h1 : b * M' ≤ w) (h2 : w < (b + 1) * M') :
    w ∈ busAt M' b := by
  simp only [busAt, List.mem_map, List.mem_range]
  have hmul : (b + 1) * M' = b * M' + M' := by ring
  exact ⟨w - b * M', by omega, by omega⟩

lemma busVal_busAt_of_fn {k M' nW : ℕ} (hk : k * M' ≤ nW) {b : ℕ} (hb : b < k)
    (w : Fin nW → Bool) :
    busVal (busAt M' b) (fun i => if h : i < nW then w ⟨i, h⟩ else false) =
      bitsToNat M' (fun i : Fin M' => w ⟨b * M' + i.val, by
        have : (b + 1) * M' ≤ k * M' := Nat.mul_le_mul_right M' (by omega)
        nlinarith [i.isLt]⟩) := by
  rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
  refine congrArg bitsToNatList (List.ext_getElem ?_ ?_)
  · simp [busAt_length]
  · intro i _ hi2
    have hi : i < M' := by simpa using hi2
    have hlt : b * M' + i < nW := by
      have : (b + 1) * M' ≤ k * M' := Nat.mul_le_mul_right M' (by omega)
      nlinarith
    simp [busAt, hlt]

/-- Uniqueness of bounded Bézout witnesses `(u, v)` for `d ≥ 2`, `1 ≤ h < d`. -/
lemma bezout_witness_unique {d h u₁ v₁ u₂ v₂ : ℕ} (hd2 : 2 ≤ d) (hh1 : 1 ≤ h) (hhd : h < d)
    (hu1 : 1 ≤ u₁) (hud1 : u₁ < d) (hvh1 : v₁ < h) (hb1 : u₁ * h = v₁ * d + 1)
    (hu2 : 1 ≤ u₂) (hud2 : u₂ < d) (hvh2 : v₂ < h) (hb2 : u₂ * h = v₂ * d + 1) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hcop : Nat.Coprime h d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hg1 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h d) u₁
    have hg2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h d) v₁
    rw [hb1] at hg1
    exact (Nat.dvd_add_right hg2).mp hg1
  obtain ⟨q, _, hq_uniq⟩ := (bezout_unique_iff hd2 hh1 hhd).mp hcop
  have heq := (hq_uniq (u₁, v₁) ⟨hu1, hud1, hvh1, hb1⟩).trans
    (hq_uniq (u₂, v₂) ⟨hu2, hud2, hvh2, hb2⟩).symm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Reusable Bézout witness stage: enforces `1 ≤ h ≤ N`, `h < d`, `1 ≤ u ≤ N`, `u < d`,
`v < h`, and `u * h = v * d + 1` on four `M'`-bit buses `(dBus, hBus, uBus, vBus)`. -/
noncomputable def bezoutStage (s : CircuitState) (M' N : ℕ)
    (dBus hBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M')
    (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) : CircuitState :=
  let s1 := rangeGadget s hBus hh 1 N
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s hBus hh 1 N).1.1
  let s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL])
    (fun w hw => lt_of_lt_of_le (hh w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hd w hw) hs01)
  have hs12 : s1.nWires ≤ s2.nWires := (orderGadget_spec true s1 hBus dBus _ _ _).1.1
  let s3 := rangeGadget s2 uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans hs01 hs12)) 1 N
  have hs23 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 uBus _ 1 N).1.1
  let s4 := ltGadget s3 uBus dBus (by rw [huL, hdL])
    (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans hs01 (le_trans hs12 hs23)))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs01 (le_trans hs12 hs23)))
  have hs34 : s3.nWires ≤ s4.nWires := (orderGadget_spec true s3 uBus dBus _ _ _).1.1
  let s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))
    (fun w hw => lt_of_lt_of_le (hh w hw) (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))
  have hs05 : s.nWires ≤ s5.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (orderGadget_spec true s4 vBus hBus _ _ _).1.1)))
  let uhBus := (s5.allocBus (2 * M')).1
  let s6 := (s5.allocBus (2 * M')).2
  let vdBus := (s6.allocBus (2 * M')).1
  let s7 := (s6.allocBus (2 * M')).2
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  let s8 := mulGadget s7 uBus hBus uhBus (by rw [huL, hhL]) (by rw [huL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7
  have hs78 : s7.nWires ≤ s8.nWires := mulGadget_nWires_le s7 uBus hBus uhBus _ _ _ _ _
  let s9 := mulGadget s8 vBus dBus vdBus (by rw [hvL, hdL]) (by rw [hvL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 hs78))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 hs78))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) hs78)
  have hs89 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 vBus dBus vdBus _ _ _ _ _
  affineShiftGadget s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans hs78 hs89))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans hs78 hs89)) (1 : ℤ)

lemma bezoutStage_ext (s : CircuitState) (M' N : ℕ) (hM16 : 16 ≤ M')
    (dBus hBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M')
    (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    StateExtGood s (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv) ∧
    (∀ w ∈ hBus, ∃ g ∈ (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).gates, w ∈ g.wires) ∧
    (∀ w ∈ uBus, ∃ g ∈ (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).gates, w ∈ g.wires) ∧
    (∀ w ∈ vBus, ∃ g ∈ (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).gates, w ∈ g.wires) := by
  unfold bezoutStage; dsimp only
  have h01 := rangeGadget_ext s hBus hh 1 N
  set s1 := rangeGadget s hBus hh 1 N
  have hh1 : ∀ w ∈ hBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hh w hw) h01.nw_le
  have hd1 : ∀ w ∈ dBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd w hw) h01.nw_le
  have h12 := orderGadget_ext true hBus dBus (by rw [hhL, hdL]) hh1 hd1
  set s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1
  have hu2 : ∀ w ∈ uBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h01.nw_le h12.1.nw_le)
  have h23 := rangeGadget_ext s2 uBus hu2 1 N
  set s3 := rangeGadget s2 uBus hu2 1 N
  have hu3 : ∀ w ∈ uBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hu2 w hw) h23.nw_le
  have hd3 : ∀ w ∈ dBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hd1 w hw) (le_trans h12.1.nw_le h23.nw_le)
  have h34 := orderGadget_ext true uBus dBus (by rw [huL, hdL]) hu3 hd3
  set s4 := ltGadget s3 uBus dBus (by rw [huL, hdL]) hu3 hd3
  have hv4 : ∀ w ∈ vBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hv w hw) (le_trans h01.nw_le (le_trans h12.1.nw_le (le_trans h23.nw_le h34.1.nw_le)))
  have hh4 : ∀ w ∈ hBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hh1 w hw) (le_trans h12.1.nw_le (le_trans h23.nw_le h34.1.nw_le))
  have h45 := orderGadget_ext true vBus hBus (by rw [hvL, hhL]) hv4 hh4
  set s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4
  have h05 : StateExtGood s s5 := (((h01.trans h12.1).trans h23).trans h34.1).trans h45.1
  set uhBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  set vdBus := (s6.allocBus (2 * M')).1; set s7 := (s6.allocBus (2 * M')).2
  have hs07 : s.nWires ≤ s7.nWires := le_trans h05.nw_le (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  have h78 := mulGadget_ge16_ext (s := s7) uBus hBus uhBus (by omega) (by rw [huL, hhL])
    (by rw [huL, allocBus_length]) (fun w hw => lt_of_lt_of_le (hu w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7
  set s8 := mulGadget s7 uBus hBus uhBus _ _ _ _ _
  have h89 := mulGadget_ge16_ext (s := s8) vBus dBus vdBus (by omega) (by rw [hvL, hdL])
    (by rw [hvL, allocBus_length]) (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 h78.1.nw_le))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 h78.1.nw_le))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) h78.1.nw_le)
  set s9 := mulGadget s8 vBus dBus vdBus _ _ _ _ _
  have h910 := affineShiftGadget_pos_ext s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h78.1.nw_le h89.1.nw_le))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h78.1.nw_le h89.1.nw_le)) 1
    (by rw [allocBus_length]; exact Nat.one_lt_two_pow (by omega))
  set s10 := affineShiftGadget s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h78.1.nw_le h89.1.nw_le))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h78.1.nw_le h89.1.nw_le)) (1 : ℤ)
  have h510 : StateExtGood s5 s10 :=
    (((h78.1.trans h89.1).trans h910.1).of_allocBus_covered h910.2.1).of_allocBus_covered h910.2.2
  refine ⟨h05.trans h510,
    fun w hw => by obtain ⟨g, hg, hgw⟩ := h12.2 w hw; exact ⟨g, h510.gates_sub _ (h45.1.gates_sub _ (h34.1.gates_sub _ (h23.gates_sub _ hg))), hgw⟩,
    fun w hw => by obtain ⟨g, hg, hgw⟩ := h34.2 w hw; exact ⟨g, h510.gates_sub _ (h45.1.gates_sub _ hg), hgw⟩,
    fun w hw => by obtain ⟨g, hg, hgw⟩ := h45.2 w hw; exact ⟨g, h510.gates_sub _ hg, hgw⟩⟩

lemma bezoutStage_extends (hL : Model.UnconditionalLinnik5)
    (s : CircuitState) (M' N : ℕ)
    (dBus hBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M')
    (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    ExtendsUniquely s (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv) (fun val =>
      let d := busVal dBus val; let h := busVal hBus val
      let u := busVal uBus val; let v := busVal vBus val
      1 ≤ h ∧ h ≤ N ∧ h < d ∧ 1 ≤ u ∧ u ≤ N ∧ u < d ∧ v < h ∧ u * h = v * d + 1) := by
  obtain ⟨_, _, _, _, hmul⟩ := mulGadget_spec hL
  unfold bezoutStage; dsimp only
  have h1 := (rangeGadget_spec s hBus hh 1 N).1
  set s1 := rangeGadget s hBus hh 1 N
  have hh1 : ∀ w ∈ hBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hh w hw) h1.1
  have hd1 : ∀ w ∈ dBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd w hw) h1.1
  have h2 := (orderGadget_spec true s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1).1
  set s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1
  have hu2 : ∀ w ∈ uBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1.1 h2.1)
  have h3 := (rangeGadget_spec s2 uBus hu2 1 N).1
  set s3 := rangeGadget s2 uBus hu2 1 N
  have hu3 : ∀ w ∈ uBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hu2 w hw) h3.1
  have hd3 : ∀ w ∈ dBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hd1 w hw) (le_trans h2.1 h3.1)
  have h4 := (orderGadget_spec true s3 uBus dBus (by rw [huL, hdL]) hu3 hd3).1
  set s4 := ltGadget s3 uBus dBus (by rw [huL, hdL]) hu3 hd3
  have hv4 : ∀ w ∈ vBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hv w hw) (le_trans h1.1 (le_trans h2.1 (le_trans h3.1 h4.1)))
  have hh4 : ∀ w ∈ hBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hh1 w hw) (le_trans h2.1 (le_trans h3.1 h4.1))
  have h5 := (orderGadget_spec true s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4).1
  set s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hh w hw)), busVal_congr (fun w hw => heq w (hd w hw))])
  have h03 := h02.trans h3 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hu w hw))])
  have h04 := h03.trans h4 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hu w hw)), busVal_congr (fun w hw => heq w (hd w hw))])
  have h05 := h04.trans h5 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hv w hw)), busVal_congr (fun w hw => heq w (hh w hw))])
  set uhBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  set vdBus := (s6.allocBus (2 * M')).1; set s7 := (s6.allocBus (2 * M')).2
  have hs05 : s.nWires ≤ s5.nWires := h05.1
  have hs57 : s5.nWires ≤ s7.nWires := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs05 hs57
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  have h8 := (hmul s7 uBus hBus uhBus (by rw [huL, hhL]) (by rw [huL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7).1
  set s8 := mulGadget s7 uBus hBus uhBus _ _ _ _ _
  have h9 := (hmul s8 vBus dBus vdBus (by rw [hvL, hdL]) (by rw [hvL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 h8.1))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 h8.1))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) h8.1)).1
  set s9 := mulGadget s8 vBus dBus vdBus _ _ _ _ _
  have h10 := (affineShiftGadget_spec s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h8.1 h9.1))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h8.1 h9.1)) (1 : ℤ)).1
  set s10 := affineShiftGadget s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h8.1 h9.1))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h8.1 h9.1)) (1 : ℤ)
  have h79 := h8.trans h9 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hv w hw) hs07)),
        busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd w hw) hs07)),
        busVal_congr (fun w hw => heq w (hvd7 w hw))])
  have h710 := h79.trans h10 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (huh7 w hw)), busVal_congr (fun w hw => heq w (hvd7 w hw))])
  have h510 : ExtendsUniquely s5 s10 (fun val =>
      busVal uBus val * busVal hBus val = busVal vBus val * busVal dBus val + 1) := by
    rcases h710 with ⟨hw710, g7, hg7, hind7, hex7, huniq7⟩
    refine ⟨le_trans hs57 hw710, g7, hg7, hind7, fun val => ?_, fun v₁ v₂ heq hs1 hs2 i hi => ?_⟩
    · constructor
      · intro hbez
        set p1 := busVal uBus val * busVal hBus val
        set p2 := busVal vBus val * busVal dBus val
        have hp1 : p1 < 2 ^ (2 * M') := by
          have ha : busVal uBus val < 2 ^ M' := by simpa [huL] using busVal_lt uBus val
          have hb : busVal hBus val < 2 ^ M' := by simpa [hhL] using busVal_lt hBus val
          calc p1 < 2 ^ M' * 2 ^ M' := Nat.mul_lt_mul'' ha hb
            _ = 2 ^ (2 * M') := by rw [← pow_add, two_mul]
        have hp2 : p2 < 2 ^ (2 * M') := by
          have ha : busVal vBus val < 2 ^ M' := by simpa [hvL] using busVal_lt vBus val
          have hb : busVal dBus val < 2 ^ M' := by simpa [hdL] using busVal_lt dBus val
          calc p2 < 2 ^ M' * 2 ^ M' := Nat.mul_lt_mul'' ha hb
            _ = 2 ^ (2 * M') := by rw [← pow_add, two_mul]
        let v7 : ℕ → Bool := fun i =>
          if i < s5.nWires then val i
          else if i < s6.nWires then p1.testBit (i - s5.nWires)
          else p2.testBit (i - s6.nWires)
        have hv7_old : ∀ i < s5.nWires, v7 i = val i := fun i hi => by simp [v7, hi]
        have hv7_uh : busVal uhBus v7 = p1 := by
          have hmap : uhBus.map v7 = (List.range (2 * M')).map (fun j => p1.testBit j) := by
            apply List.ext_getElem
            · simp [uhBus, allocBus_length]
            · intro j hj1 _
              have hjW : j < 2 * M' := by simpa [uhBus, allocBus_length] using hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [allocBus_getElem (2 * M') s5 j hjW]
              have hlt6 : s5.nWires + j < s6.nWires := by change s5.nWires + j < s5.nWires + 2 * M'; omega
              simp [v7, hlt6]
          unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit (2 * M') p1 hp1
        have hv7_vd : busVal vdBus v7 = p2 := by
          have hmap : vdBus.map v7 = (List.range (2 * M')).map (fun j => p2.testBit j) := by
            apply List.ext_getElem
            · simp [vdBus, allocBus_length]
            · intro j hj1 _
              have hjW : j < 2 * M' := by simpa [vdBus, allocBus_length] using hj1
              simp only [List.getElem_map, List.getElem_range]
              rw [allocBus_getElem (2 * M') s6 j hjW]
              have hge5 : ¬ (s6.nWires + j < s5.nWires) := by change ¬ (s5.nWires + 2 * M' + j < s5.nWires); omega
              have hge6 : ¬ (s6.nWires + j < s6.nWires) := by omega
              simp [v7, hge5, hge6]
          unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit (2 * M') p2 hp2
        have hcond7 : (busVal uBus v7 * busVal hBus v7 = busVal uhBus v7 ∧
            busVal vBus v7 * busVal dBus v7 = busVal vdBus v7) ∧
            (busVal uhBus v7 : ℤ) = (busVal vdBus v7 : ℤ) + (1 : ℤ) := by
          rw [hv7_uh, hv7_vd,
            busVal_congr (fun w hw => hv7_old w (lt_of_lt_of_le (hu w hw) hs05)),
            busVal_congr (fun w hw => hv7_old w (lt_of_lt_of_le (hh w hw) hs05)),
            busVal_congr (fun w hw => hv7_old w (lt_of_lt_of_le (hv w hw) hs05)),
            busVal_congr (fun w hw => hv7_old w (lt_of_lt_of_le (hd w hw) hs05))]
          exact ⟨⟨rfl, rfl⟩, by exact_mod_cast hbez⟩
        obtain ⟨v10, hv10_eq, hv10_sat⟩ := (hex7 v7).mp hcond7
        exact ⟨v10, fun i hi => (hv10_eq i (lt_of_lt_of_le hi hs57)).trans (hv7_old i hi), hv10_sat⟩
      · rintro ⟨v10, hv10_eq, hv10_sat⟩
        have hcond := (hex7 v10).mpr ⟨v10, fun _ _ => rfl, hv10_sat⟩
        dsimp only at hcond
        rw [busVal_congr (fun w hw => hv10_eq w (lt_of_lt_of_le (hu w hw) hs05)),
            busVal_congr (fun w hw => hv10_eq w (lt_of_lt_of_le (hh w hw) hs05)),
            busVal_congr (fun w hw => hv10_eq w (lt_of_lt_of_le (hv w hw) hs05)),
            busVal_congr (fun w hw => hv10_eq w (lt_of_lt_of_le (hd w hw) hs05))] at hcond
        have h1' : busVal uBus val * busVal hBus val = busVal uhBus v10 := hcond.1.1
        have h2' : busVal vBus val * busVal dBus val = busVal vdBus v10 := hcond.1.2
        have h3' : (busVal uhBus v10 : ℤ) = (busVal vdBus v10 : ℤ) + 1 := hcond.2
        omega
    · have hc1 := (hex7 v₁).mpr ⟨v₁, fun _ _ => rfl, hs1⟩
      have hc2 := (hex7 v₂).mpr ⟨v₂, fun _ _ => rfl, hs2⟩
      have huh_eq : busVal uhBus v₁ = busVal uhBus v₂ := by
        rw [← hc1.1.1, ← hc2.1.1,
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hu w hw) hs05)),
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hh w hw) hs05))]
      have hvd_eq : busVal vdBus v₁ = busVal vdBus v₂ := by
        rw [← hc1.1.2, ← hc2.1.2,
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hv w hw) hs05)),
          busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hd w hw) hs05))]
      have heq7 : ∀ j < s7.nWires, v₁ j = v₂ j := fun j hj => by
        by_cases hj5 : j < s5.nWires
        · exact heq j hj5
        · by_cases hj6 : j < s6.nWires
          · have hjW : j - s5.nWires < 2 * M' := by change j < s5.nWires + 2 * M' at hj6; omega
            have hje : j = uhBus[j - s5.nWires]'(by simp [uhBus, allocBus_length]; omega) := by
              rw [allocBus_getElem (2 * M') s5 (j - s5.nWires) hjW]; omega
            rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at huh_eq
            simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective uhBus.length huh_eq)
              ⟨j - s5.nWires, by simp [uhBus, allocBus_length]; omega⟩
          · have hjW : j - s6.nWires < 2 * M' := by change j < s6.nWires + 2 * M' at hj; omega
            have hje : j = vdBus[j - s6.nWires]'(by simp [vdBus, allocBus_length]; omega) := by
              rw [allocBus_getElem (2 * M') s6 (j - s6.nWires) hjW]; omega
            rw [hje]; rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hvd_eq
            simpa [List.get_eq_getElem] using congrFun (bitsToNat_injective vdBus.length hvd_eq)
              ⟨j - s6.nWires, by simp [vdBus, allocBus_length]; omega⟩
      exact huniq7 v₁ v₂ heq7 hs1 hs2 i hi
  have h010 := h05.trans h510 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hu w hw)), busVal_congr (fun w hw => heq w (hh w hw)),
        busVal_congr (fun w hw => heq w (hv w hw)), busVal_congr (fun w hw => heq w (hd w hw))])
  rcases h010 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]; simp only [↓reduceIte]; tauto

lemma bezoutStage_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_m C_dm : ℕ), 1 ≤ C_m ∧ 1 ≤ C_dm ∧
      ∀ (s : CircuitState) (M' N : ℕ) (dBus hBus uBus vBus : List ℕ)
        (hdL : dBus.length = M') (hhL : hBus.length = M')
        (huL : uBus.length = M') (hvL : vBus.length = M')
        (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
        (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires),
        (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).edgeCount ≤
          s.edgeCount + (2 * C_m + 60) * M' + 90 ∧
        ((bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ)
            ((C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨C_m, C_dm, hCm1, hCdm1, hmul⟩ := mulGadget_spec hL
  refine ⟨C_m, C_dm, hCm1, hCdm1, fun s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv => ?_⟩
  unfold bezoutStage; dsimp only
  have h1 := rangeGadget_spec s hBus hh 1 N
  set s1 := rangeGadget s hBus hh 1 N
  have hh1 : ∀ w ∈ hBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hh w hw) h1.1.1
  have hd1 : ∀ w ∈ dBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd w hw) h1.1.1
  have h2 := orderGadget_spec true s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1
  set s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1
  have hu2 : ∀ w ∈ uBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1.1.1 h2.1.1)
  have h3 := rangeGadget_spec s2 uBus hu2 1 N
  set s3 := rangeGadget s2 uBus hu2 1 N
  have hu3 : ∀ w ∈ uBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hu2 w hw) h3.1.1
  have hd3 : ∀ w ∈ dBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hd1 w hw) (le_trans h2.1.1 h3.1.1)
  have h4 := orderGadget_spec true s3 uBus dBus (by rw [huL, hdL]) hu3 hd3
  set s4 := ltGadget s3 uBus dBus (by rw [huL, hdL]) hu3 hd3
  have hv4 : ∀ w ∈ vBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hv w hw) (le_trans h1.1.1 (le_trans h2.1.1 (le_trans h3.1.1 h4.1.1)))
  have hh4 : ∀ w ∈ hBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hh1 w hw) (le_trans h2.1.1 (le_trans h3.1.1 h4.1.1))
  have h5 := orderGadget_spec true s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4
  set s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4
  have hs05 : s.nWires ≤ s5.nWires := le_trans h1.1.1 (le_trans h2.1.1 (le_trans h3.1.1 (le_trans h4.1.1 h5.1.1)))
  set uhBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  set vdBus := (s6.allocBus (2 * M')).1; set s7 := (s6.allocBus (2 * M')).2
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  have h8 := hmul s7 uBus hBus uhBus (by rw [huL, hhL]) (by rw [huL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu w hw) hs07) (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7
  set s8 := mulGadget s7 uBus hBus uhBus _ _ _ _ _
  have h9 := hmul s8 vBus dBus vdBus (by rw [hvL, hdL]) (by rw [hvL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 h8.1.1))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 h8.1.1))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) h8.1.1)
  set s9 := mulGadget s8 vBus dBus vdBus _ _ _ _ _
  have h10 := affineShiftGadget_spec s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h8.1.1 h9.1.1))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h8.1.1 h9.1.1)) (1 : ℤ)
  set s10 := affineShiftGadget s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h8.1.1 h9.1.1))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h8.1.1 h9.1.1)) (1 : ℤ)
  constructor
  · have hs7e : s7.edgeCount = s5.edgeCount := by rw [allocBus_edgeCount, allocBus_edgeCount]
    have hvdL : vdBus.length = 2 * M' := allocBus_length (2 * M') s6
    have he1 : s1.edgeCount ≤ s.edgeCount + 14 * M' + 8 := by simpa [hhL] using h1.2.1
    have he2 : s2.edgeCount = s1.edgeCount + 6 * M' + 3 := by simpa [s2, ltGadget, hhL] using h2.2.1
    have he3 : s3.edgeCount ≤ s2.edgeCount + 14 * M' + 8 := by simpa [huL] using h3.2.1
    have he4 : s4.edgeCount = s3.edgeCount + 6 * M' + 3 := by simpa [s4, ltGadget, huL] using h4.2.1
    have he5 : s5.edgeCount = s4.edgeCount + 6 * M' + 3 := by simpa [s5, ltGadget, hvL] using h5.2.1
    have he8 : s8.edgeCount ≤ s7.edgeCount + C_m * M' + 30 := by simpa [huL] using h8.2.1
    have he9 : s9.edgeCount ≤ s8.edgeCount + C_m * M' + 30 := by simpa [hvL] using h9.2.1
    have he10 : s10.edgeCount ≤ s9.edgeCount + 6 * (2 * M') + 5 := by simpa [s10, hvdL] using h10.2.1
    have hring : (2 * C_m + 60) * M' = 2 * (C_m * M') + 60 * M' := by ring
    change s10.edgeCount ≤ _
    omega
  · set R : ℝ := max (s.maxGateArity : ℝ) ((C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96)
    have hR6 : (6 : ℝ) ≤ R := by
      have hsq := Real.sqrt_nonneg ((M' : ℝ) * Real.log ((M' : ℝ) + 2))
      have : (6 : ℝ) ≤ (C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 := by
        linarith [mul_nonneg (Nat.cast_nonneg C_dm) hsq]
      exact le_trans this (le_max_right _ _)
    have hRdm : (C_dm : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤ R := le_max_right _ _
    have hSt : ∀ {a b : CircuitState}, (a.maxGateArity : ℝ) ≤ R → b.maxGateArity ≤ max a.maxGateArity 6 →
        (b.maxGateArity : ℝ) ≤ R := fun hs hle =>
      le_trans (by exact_mod_cast hle : (_ : ℝ) ≤ max (_ : ℝ) 6) (max_le hs hR6)
    have ha0 : (s.maxGateArity : ℝ) ≤ R := le_max_left _ _
    have ha1 := hSt ha0 h1.2.2
    have ha2 := hSt ha1 h2.2.2
    have ha3 := hSt ha2 h3.2.2
    have ha4 := hSt ha3 h4.2.2
    have ha5 := hSt ha4 h5.2.2
    have ha7 : (s7.maxGateArity : ℝ) ≤ R := by
      have : s7.maxGateArity = s5.maxGateArity := by rw [allocBus_maxGateArity, allocBus_maxGateArity]
      rwa [this]
    have ha8 : (s8.maxGateArity : ℝ) ≤ R := by
      have h := h8.2.2; rw [huL] at h; exact le_trans h (max_le ha7 hRdm)
    have ha9 : (s9.maxGateArity : ℝ) ≤ R := by
      have h := h9.2.2; rw [hvL] at h; exact le_trans h (max_le ha8 hRdm)
    have ha10 : (s10.maxGateArity : ℝ) ≤ max (s9.maxGateArity : ℝ) 5 := by exact_mod_cast h10.2.2
    exact le_trans ha10 (max_le ha9 (by linarith))

end PrimeDirichletTM2.TM2.MultSummatory
