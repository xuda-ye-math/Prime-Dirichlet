import PrimeDirichletTM2.AffineCounting.CoupledStages
import PrimeDirichletTM2.AffineCounting.CoupledBoxSpec
import PrimeDirichletTM2.AffineCounting.GoldbachMobiusStepTM2

/-!
# Goldbach `r = 2` BTN Circuit Specifications & Structural Bounds (`GoldbachBoxSpec`)

Direct positive-only `r = 2` Goldbach BTN circuit specifications (Paper Lemma 12(c)):
1. Reusable `goldbachBaseStage`: enforces `2 ≤ n₁ ≤ x.N₀`, `n₁ + n₂ = x.N`, `4 ≤ y₁, y₂ ≤ x.N`,
   `y₁^{j₁} = n₁`, `y₂^{j₂} = n₂` on `M'`-bit buses using overflow-free `addGadget` and `O(M')`-edge
   `exactPowerGadget`, avoiding signed arithmetic entirely.
2. Empty-subset (`I = ∅`, `Σ_∅`) family `goldbachEmptyCircuitDesc`:
   - `GoldbachEmptyInstance M₀`, unary-`M'`-padded encoding `eGoldbachEmptyInst`,
   - `AllWiresUsed`, `edgeCount ≤ C_edge * (2 * M')`, raw `maxGateArity ≤ ⌈(2 * M')^(9/10)⌉₊`,
     `normalizeFanout.maxDegree ≤ ⌈(2 * M')^(9/10)⌉₊`, `nWires + gates.length ≤ 2 * C_edge * (2 * M')`,
     `P = 2 * M'`.
3. Non-empty dyadic-box (`I ≠ ∅`, `I ∈ {{0}, {1}, {0, 1}}`, `Σ_I`) family `goldbachBoxCircuitDesc`:
   - `GoldbachBoxInstance M₀`, unary-`M'`-padded encoding `eGoldbachBoxInst`,
   - reuses `coordBoxStage` and `coordInactiveStage` on the two coordinate 6-bus blocks,
   - designated wires `goldbachBoxDesignatedWires` (`4 * |I| * M'` wires for active `(d_i, h_i, m_i, y_i)`),
   - `AllWiresUsed`, `edgeCount ≤ C_edge * (2 * M')`, raw `maxGateArity ≤ ⌈(2 * M')^(9/10)⌉₊`,
     `normalizeFanout.maxDegree ≤ ⌈(2 * M')^(9/10)⌉₊`, `nWires + gates.length ≤ 2 * C_edge * (2 * M')`,
     `P = 8 * M'`.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Local Wire-Extension Helpers & `goldbachBaseStage` -/

private lemma busVal_allocBus_testBit_g (s : CircuitState) (k x : ℕ) (hx : x < 2 ^ k) (val : ℕ → Bool) :
    busVal (s.allocBus k).1 (fun u => if u < s.nWires then val u else x.testBit (u - s.nWires)) = x := by
  have hmap : (s.allocBus k).1.map (fun u => if u < s.nWires then val u else x.testBit (u - s.nWires)) =
      (List.range k).map (fun r => x.testBit r) := by
    apply List.ext_getElem (by simp [allocBus]) fun r _ hr2 => by
      have hr : r < k := by simpa using hr2
      simp [allocBus, show ¬ (s.nWires + r < s.nWires) by omega]
  unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit k x hx

private lemma allocBus_eq_of_busVal_eq_g (s : CircuitState) (k : ℕ) (v₁ v₂ : ℕ → Bool)
    (heq : ∀ u < s.nWires, v₁ u = v₂ u)
    (hbus : busVal (s.allocBus k).1 v₁ = busVal (s.allocBus k).1 v₂) :
    ∀ u < (s.allocBus k).2.nWires, v₁ u = v₂ u := fun u hu => by
  by_cases hus : u < s.nWires
  · exact heq u hus
  · have hsub : u - s.nWires < k := by change u < s.nWires + k at hu; omega
    have hbe : bitsToNat k (fun r : Fin k => v₁ (s.nWires + r.val)) =
        bitsToNat k (fun r : Fin k => v₂ (s.nWires + r.val)) := by
      have hb : ∀ v : ℕ → Bool, busVal (s.allocBus k).1 v = bitsToNat k (fun r : Fin k => v (s.nWires + r.val)) := fun v => by
        rw [busVal_eq_bitsToNat, bitsToNat_eq_bitsToNatList, bitsToNat_eq_bitsToNatList]
        exact congrArg bitsToNatList (List.ext_getElem (by simp [allocBus]) fun r _ hr => by simp [allocBus])
      rw [← hb v₁, ← hb v₂, hbus]
    have hpt := congrFun (bitsToNat_injective k hbe) ⟨u - s.nWires, hsub⟩
    simpa [Nat.add_sub_of_le (by omega : s.nWires ≤ u)] using hpt

private lemma bezoutStage_nWires_le_g (s : CircuitState) (M' Ymax : ℕ)
    (dBus hBus uBus vBus : List ℕ) (hdL : dBus.length = M') (hhL : hBus.length = M')
    (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    s.nWires ≤ (bezoutStage s M' Ymax dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv).nWires := by
  unfold bezoutStage; dsimp only
  set s1 := rangeGadget s hBus hh 1 Ymax; have h1 : s.nWires ≤ s1.nWires := (rangeGadget_spec s hBus hh 1 Ymax).1.1
  set s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL]) (fun w hw => lt_of_lt_of_le (hh w hw) h1) (fun w hw => lt_of_lt_of_le (hd w hw) h1)
  have h2 : s1.nWires ≤ s2.nWires := (orderGadget_spec true s1 hBus dBus _ _ _).1.1
  set s3 := rangeGadget s2 uBus (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1 h2)) 1 Ymax
  have h3 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 uBus _ 1 Ymax).1.1
  set s4 := ltGadget s3 uBus dBus (by rw [huL, hdL]) (fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h1 (le_trans h2 h3))) (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans h1 (le_trans h2 h3)))
  have h4 : s3.nWires ≤ s4.nWires := (orderGadget_spec true s3 uBus dBus _ _ _).1.1
  set s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL]) (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans h1 (le_trans h2 (le_trans h3 h4)))) (fun w hw => lt_of_lt_of_le (hh w hw) (le_trans h1 (le_trans h2 (le_trans h3 h4))))
  have h5 : s4.nWires ≤ s5.nWires := (orderGadget_spec true s4 vBus hBus _ _ _).1.1
  have hs05 : s.nWires ≤ s5.nWires := le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))
  set uhBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  set vdBus := (s6.allocBus (2 * M')).1; set s7 := (s6.allocBus (2 * M')).2
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw => lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  set s8 := mulGadget s7 uBus hBus uhBus (by rw [huL, hhL]) (by rw [huL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu w hw) hs07) (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7
  have h8 : s7.nWires ≤ s8.nWires := mulGadget_nWires_le s7 uBus hBus uhBus _ _ _ _ _
  set s9 := mulGadget s8 vBus dBus vdBus (by rw [hvL, hdL]) (by rw [hvL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 h8))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 h8))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) h8)
  have h9 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 vBus dBus vdBus _ _ _ _ _
  have h10 := (affineShiftGadget_spec s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans h8 h9))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans h8 h9)) 1).1.1
  exact le_trans hs07 (le_trans h8 (le_trans h9 h10))

private lemma coordBoxStage_nWires_le_g (s : CircuitState) (M' Ymax ℓd ℓm ℓy : ℕ)
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    s.nWires ≤ (coordBoxStage s M' Ymax ℓd ℓm ℓy dBus hBus mBus yBus uBus vBus
      hdL hhL hmL hyL huL hvL hd hh hm hy hu hv).nWires := by
  unfold coordBoxStage coordBoxTail; dsimp only
  set s5 := coordBoxRanges s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  have hs05 : s.nWires ≤ s5.nWires := coordBoxRanges_nWires_le s Ymax ℓd ℓm ℓy dBus mBus yBus hd hm hy
  set dmBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  set s7 := mulGadget s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL])
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs05 (Nat.le_add_right _ _)))
    (fun w hw => lt_of_lt_of_le (hm w hw) (le_trans hs05 (Nat.le_add_right _ _))) hdm6
  have h7 : s6.nWires ≤ s7.nWires := mulGadget_nWires_le s6 dBus mBus dmBus _ _ _ _ _
  set s8 := eqBusGadget s7 (dmBus.take M') yBus (by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL])
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) h7)
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs05 (le_trans (Nat.le_add_right _ _) h7)))
  have h8 : s7.nWires ≤ s8.nWires := (eqBusGadget_spec s7 (dmBus.take M') yBus _ _ _).1.1
  set s9 := clampConstGadget s8 (dmBus.drop M')
    (fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans h7 h8)) 0
  have h9 : s8.nWires ≤ s9.nWires := (clampConstGadget_spec s8 (dmBus.drop M') _ 0).1.1
  have hs09 : s.nWires ≤ s9.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (le_trans h7 (le_trans h8 h9)))
  have h10 := bezoutStage_nWires_le_g s9 M' Ymax dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) hs09) (fun w hw => lt_of_lt_of_le (hh w hw) hs09)
    (fun w hw => lt_of_lt_of_le (hu w hw) hs09) (fun w hw => lt_of_lt_of_le (hv w hw) hs09)
  exact le_trans hs09 h10

/-- Enforces `2 ≤ n₁ ≤ N₀`, `0 ≤ n₂ ≤ N`, `n₁ + n₂ = N`, `4 ≤ y₁, y₂ ≤ N`, `y₁^{j₁} = n₁`, `y₂^{j₂} = n₂`
on `M'`-bit buses `(n1Bus, n2Bus, y1Bus, y2Bus)`. -/
noncomputable def goldbachBaseStage (s : CircuitState) (N N₀ j₁ j₂ M' : ℕ)
    (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hM2 : 2 ≤ M') (hj1M : j₁ ≤ M') (hj2M : j₂ ≤ M')
    (n1Bus n2Bus y1Bus y2Bus : List ℕ)
    (hn1L : n1Bus.length = M') (hn2L : n2Bus.length = M')
    (hy1L : y1Bus.length = M') (hy2L : y2Bus.length = M')
    (hn1 : ∀ w ∈ n1Bus, w < s.nWires) (hn2 : ∀ w ∈ n2Bus, w < s.nWires)
    (hy1 : ∀ w ∈ y1Bus, w < s.nWires) (hy2 : ∀ w ∈ y2Bus, w < s.nWires) : CircuitState :=
  let s1 := rangeGadget s n1Bus hn1 2 N₀
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s n1Bus hn1 2 N₀).1.1
  let s2 := rangeGadget s1 n2Bus (fun w hw => lt_of_lt_of_le (hn2 w hw) hs01) 0 N
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 n2Bus _ 0 N).1.1
  have hs02 : s.nWires ≤ s2.nWires := le_trans hs01 hs12
  let pN := s2.allocBus M'; let NBus := pN.1; let s3 := pN.2
  have hNL : NBus.length = M' := allocBus_length M' s2
  have hN3 : ∀ w ∈ NBus, w < s3.nWires := fun w hw => (allocBus_bounds M' s2 w hw).2
  let s4 := clampConstGadget s3 NBus hN3 N
  have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 NBus hN3 N).1.1
  have hs04 : s.nWires ≤ s4.nWires := le_trans hs02 (le_trans (Nat.le_add_right _ _) hs34)
  let s5 := addGadget s4 n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL])
    (fun w hw => lt_of_lt_of_le (hn1 w hw) hs04)
    (fun w hw => lt_of_lt_of_le (hn2 w hw) hs04)
    (fun w hw => lt_of_lt_of_le (hN3 w hw) hs34)
  have hs45 : s4.nWires ≤ s5.nWires := (addGadget_spec s4 n1Bus n2Bus NBus _ _ _ _ _).1.1
  have hs05 : s.nWires ≤ s5.nWires := le_trans hs04 hs45
  let s6 := rangeGadget s5 y1Bus (fun w hw => lt_of_lt_of_le (hy1 w hw) hs05) 4 N
  have hs56 : s5.nWires ≤ s6.nWires := (rangeGadget_spec s5 y1Bus _ 4 N).1.1
  have hs06 : s.nWires ≤ s6.nWires := le_trans hs05 hs56
  let s7 := rangeGadget s6 y2Bus (fun w hw => lt_of_lt_of_le (hy2 w hw) hs06) 4 N
  have hs67 : s6.nWires ≤ s7.nWires := (rangeGadget_spec s6 y2Bus _ 4 N).1.1
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs06 hs67
  let s8 := exactPowerGadget j₁ hj1 s7 y1Bus n1Bus (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M)
    (by rw [hy1L, hn1L])
    (fun w hw => lt_of_lt_of_le (hy1 w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hn1 w hw) hs07)
  have hs78 : s7.nWires ≤ s8.nWires := exactPowerGadget_nWires_le j₁ hj1 s7 y1Bus n1Bus _ _ _ _ _
  have hs08 : s.nWires ≤ s8.nWires := le_trans hs07 hs78
  exactPowerGadget j₂ hj2 s8 y2Bus n2Bus (by rw [hy2L]; exact hM2) (by rw [hy2L]; exact hj2M)
    (by rw [hy2L, hn2L])
    (fun w hw => lt_of_lt_of_le (hy2 w hw) hs08)
    (fun w hw => lt_of_lt_of_le (hn2 w hw) hs08)

lemma goldbachBaseStage_nWires_le (s : CircuitState) (N N₀ j₁ j₂ M' : ℕ)
    (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hM2 : 2 ≤ M') (hj1M : j₁ ≤ M') (hj2M : j₂ ≤ M')
    (n1Bus n2Bus y1Bus y2Bus : List ℕ)
    (hn1L : n1Bus.length = M') (hn2L : n2Bus.length = M')
    (hy1L : y1Bus.length = M') (hy2L : y2Bus.length = M')
    (hn1 : ∀ w ∈ n1Bus, w < s.nWires) (hn2 : ∀ w ∈ n2Bus, w < s.nWires)
    (hy1 : ∀ w ∈ y1Bus, w < s.nWires) (hy2 : ∀ w ∈ y2Bus, w < s.nWires) :
    s.nWires ≤ (goldbachBaseStage s N N₀ j₁ j₂ M' hj1 hj2 hM2 hj1M hj2M
      n1Bus n2Bus y1Bus y2Bus hn1L hn2L hy1L hy2L hn1 hn2 hy1 hy2).nWires := by
  unfold goldbachBaseStage; dsimp only
  have h1 := (rangeGadget_spec s n1Bus hn1 2 N₀).1.1
  set s1 := rangeGadget s n1Bus hn1 2 N₀
  have h2 := (rangeGadget_spec s1 n2Bus (fun w hw => lt_of_lt_of_le (hn2 w hw) h1) 0 N).1.1
  set s2 := rangeGadget s1 n2Bus _ 0 N
  set NBus := (s2.allocBus M').1; set s3 := (s2.allocBus M').2
  have hNL : NBus.length = M' := allocBus_length M' s2
  have hN3 : ∀ w ∈ NBus, w < s3.nWires := fun w hw => (allocBus_bounds M' s2 w hw).2
  have h4 := (clampConstGadget_spec s3 NBus hN3 N).1.1
  set s4 := clampConstGadget s3 NBus hN3 N
  have hs04 : s.nWires ≤ s4.nWires := le_trans h1 (le_trans h2 (le_trans (Nat.le_add_right _ _) h4))
  have h5 := (addGadget_spec s4 n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL])
    (fun w hw => lt_of_lt_of_le (hn1 w hw) hs04) (fun w hw => lt_of_lt_of_le (hn2 w hw) hs04)
    (fun w hw => lt_of_lt_of_le (hN3 w hw) h4)).1.1
  set s5 := addGadget s4 n1Bus n2Bus NBus _ _ _ _ _
  have hs05 : s.nWires ≤ s5.nWires := le_trans hs04 h5
  have h6 := (rangeGadget_spec s5 y1Bus (fun w hw => lt_of_lt_of_le (hy1 w hw) hs05) 4 N).1.1
  set s6 := rangeGadget s5 y1Bus _ 4 N
  have hs06 : s.nWires ≤ s6.nWires := le_trans hs05 h6
  have h7 := (rangeGadget_spec s6 y2Bus (fun w hw => lt_of_lt_of_le (hy2 w hw) hs06) 4 N).1.1
  set s7 := rangeGadget s6 y2Bus _ 4 N
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs06 h7
  have h8 := exactPowerGadget_nWires_le j₁ hj1 s7 y1Bus n1Bus (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M)
    (by rw [hy1L, hn1L]) (fun w hw => lt_of_lt_of_le (hy1 w hw) hs07) (fun w hw => lt_of_lt_of_le (hn1 w hw) hs07)
  set s8 := exactPowerGadget j₁ hj1 s7 y1Bus n1Bus _ _ _ _ _
  have hs08 : s.nWires ≤ s8.nWires := le_trans hs07 h8
  have h9 := exactPowerGadget_nWires_le j₂ hj2 s8 y2Bus n2Bus (by rw [hy2L]; exact hM2) (by rw [hy2L]; exact hj2M)
    (by rw [hy2L, hn2L]) (fun w hw => lt_of_lt_of_le (hy2 w hw) hs08) (fun w hw => lt_of_lt_of_le (hn2 w hw) hs08)
  exact le_trans hs08 h9

lemma goldbachBaseStage_ext (s : CircuitState) (N N₀ j₁ j₂ M' : ℕ)
    (hN4 : 4 ≤ N) (hN0_lo : 2 ≤ N₀) (hN0_hi : N₀ ≤ N) (hN_lt : N < 2 ^ M')
    (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hM2 : 2 ≤ M') (hj1M : j₁ ≤ M') (hj2M : j₂ ≤ M')
    (n1Bus n2Bus y1Bus y2Bus : List ℕ)
    (hn1L : n1Bus.length = M') (hn2L : n2Bus.length = M')
    (hy1L : y1Bus.length = M') (hy2L : y2Bus.length = M')
    (hn1 : ∀ w ∈ n1Bus, w < s.nWires) (hn2 : ∀ w ∈ n2Bus, w < s.nWires)
    (hy1 : ∀ w ∈ y1Bus, w < s.nWires) (hy2 : ∀ w ∈ y2Bus, w < s.nWires) :
    let s' := goldbachBaseStage s N N₀ j₁ j₂ M' hj1 hj2 hM2 hj1M hj2M
      n1Bus n2Bus y1Bus y2Bus hn1L hn2L hy1L hy2L hn1 hn2 hy1 hy2
    StateExtGood s s' ∧
    (∀ w ∈ n1Bus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ n2Bus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ y1Bus, ∃ g ∈ s'.gates, w ∈ g.wires) ∧
    (∀ w ∈ y2Bus, ∃ g ∈ s'.gates, w ∈ g.wires) := by
  unfold goldbachBaseStage; dsimp only
  have h1 := rangeGadget_ext_covers_xs s n1Bus hn1 2 N₀ hN0_lo
    (by rw [hn1L]; omega) (by rw [hn1L]; omega)
  set s1 := rangeGadget s n1Bus hn1 2 N₀
  have h2 := rangeGadget_ext_covers_xs s1 n2Bus (fun w hw => lt_of_lt_of_le (hn2 w hw) h1.1.nw_le) 0 N
    (by omega) (by rw [hn2L]; exact Nat.two_pow_pos M') (by rw [hn2L]; exact hN_lt)
  set s2 := rangeGadget s1 n2Bus _ 0 N
  set NBus := (s2.allocBus M').1; set s3 := (s2.allocBus M').2
  have hNL : NBus.length = M' := allocBus_length M' s2
  have hN3 : ∀ w ∈ NBus, w < s3.nWires := fun w hw => (allocBus_bounds M' s2 w hw).2
  have h4 := clampConstGadget_ext NBus hN3 N (by rw [hNL]; exact hN_lt)
  set s4 := clampConstGadget s3 NBus hN3 N
  have h24 : StateExtGood s2 s4 :=
    { nw_le := le_trans (Nat.le_add_right _ _) h4.1.nw_le
      gates_sub := fun g hg => h4.1.gates_sub g hg
      pos_new := fun g hg => h4.1.pos_new g hg
      cov_new := fun u hu1 hu2 => by
        by_cases hu3 : u < s3.nWires
        · have hmem : u ∈ NBus := by
            simp only [NBus, allocBus, List.mem_map, List.mem_range]
            exact ⟨u - s2.nWires, by change u < s2.nWires + M' at hu3; omega, by omega⟩
          exact h4.2 u hmem
        · exact h4.1.cov_new u (by omega) hu2 }
  have h04 : StateExtGood s s4 := (h1.1.trans h2.1).trans h24
  have h5 := addGadget_ext (s := s4) n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL])
    (fun w hw => lt_of_lt_of_le (hn1 w hw) h04.nw_le)
    (fun w hw => lt_of_lt_of_le (hn2 w hw) h04.nw_le)
    (fun w hw => lt_of_lt_of_le (hN3 w hw) h4.1.nw_le)
  set s5 := addGadget s4 n1Bus n2Bus NBus _ _ _ _ _
  have h05 : StateExtGood s s5 := h04.trans h5.1
  have h6 := rangeGadget_ext_covers_xs s5 y1Bus (fun w hw => lt_of_lt_of_le (hy1 w hw) h05.nw_le) 4 N hN4
    (by rw [hy1L]; omega) (by rw [hy1L]; exact hN_lt)
  set s6 := rangeGadget s5 y1Bus _ 4 N
  have h06 : StateExtGood s s6 := h05.trans h6.1
  have h7 := rangeGadget_ext_covers_xs s6 y2Bus (fun w hw => lt_of_lt_of_le (hy2 w hw) h06.nw_le) 4 N hN4
    (by rw [hy2L]; omega) (by rw [hy2L]; exact hN_lt)
  set s7 := rangeGadget s6 y2Bus _ 4 N
  have h07 : StateExtGood s s7 := h06.trans h7.1
  have h8 := exactPowerGadget_ext j₁ hj1 s7 y1Bus n1Bus (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M)
    (by rw [hy1L, hn1L]) (fun w hw => lt_of_lt_of_le (hy1 w hw) h07.nw_le)
    (fun w hw => lt_of_lt_of_le (hn1 w hw) h07.nw_le)
  set s8 := exactPowerGadget j₁ hj1 s7 y1Bus n1Bus _ _ _ _ _
  have h08 : StateExtGood s s8 := h07.trans h8.1
  have h9 := exactPowerGadget_ext j₂ hj2 s8 y2Bus n2Bus (by rw [hy2L]; exact hM2) (by rw [hy2L]; exact hj2M)
    (by rw [hy2L, hn2L]) (fun w hw => lt_of_lt_of_le (hy2 w hw) h08.nw_le)
    (fun w hw => lt_of_lt_of_le (hn2 w hw) h08.nw_le)
  have h19 : StateExtGood s1 _ := (((((h2.1.trans h24).trans h5.1).trans h6.1).trans h7.1).trans h8.1).trans h9.1
  have h29 : StateExtGood s2 _ := ((((h24.trans h5.1).trans h6.1).trans h7.1).trans h8.1).trans h9.1
  have h69 : StateExtGood s6 _ := (h7.1.trans h8.1).trans h9.1
  have h79 : StateExtGood s7 _ := h8.1.trans h9.1
  refine ⟨h1.1.trans h19,
    fun w hw => by rcases h1.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h19.gates_sub g hg, hgw⟩,
    fun w hw => by rcases h2.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h29.gates_sub g hg, hgw⟩,
    fun w hw => by rcases h6.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h69.gates_sub g hg, hgw⟩,
    fun w hw => by rcases h7.2 w hw with ⟨g, hg, hgw⟩; exact ⟨g, h79.gates_sub g hg, hgw⟩⟩

lemma goldbachBaseStage_extends (hL : Model.UnconditionalLinnik5)
    (s : CircuitState) (N N₀ j₁ j₂ M' : ℕ) (hN_lt : N < 2 ^ M')
    (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hM2 : 2 ≤ M') (hj1M : j₁ ≤ M') (hj2M : j₂ ≤ M')
    (n1Bus n2Bus y1Bus y2Bus : List ℕ)
    (hn1L : n1Bus.length = M') (hn2L : n2Bus.length = M')
    (hy1L : y1Bus.length = M') (hy2L : y2Bus.length = M')
    (hn1 : ∀ w ∈ n1Bus, w < s.nWires) (hn2 : ∀ w ∈ n2Bus, w < s.nWires)
    (hy1 : ∀ w ∈ y1Bus, w < s.nWires) (hy2 : ∀ w ∈ y2Bus, w < s.nWires) :
    ExtendsUniquely s
      (goldbachBaseStage s N N₀ j₁ j₂ M' hj1 hj2 hM2 hj1M hj2M
        n1Bus n2Bus y1Bus y2Bus hn1L hn2L hy1L hy2L hn1 hn2 hy1 hy2)
      (fun val =>
        2 ≤ busVal n1Bus val ∧ busVal n1Bus val ≤ N₀ ∧
        busVal n1Bus val + busVal n2Bus val = N ∧
        4 ≤ busVal y1Bus val ∧ busVal y1Bus val ≤ N ∧
        4 ≤ busVal y2Bus val ∧ busVal y2Bus val ≤ N ∧
        busVal y1Bus val ^ j₁ = busVal n1Bus val ∧
        busVal y2Bus val ^ j₂ = busVal n2Bus val) := by
  obtain ⟨_, _, _, _, hPow⟩ := exactPowerGadget_spec hL
  unfold goldbachBaseStage; dsimp only
  have h1 := (rangeGadget_spec s n1Bus hn1 2 N₀).1; set s1 := rangeGadget s n1Bus hn1 2 N₀
  have h2 := (rangeGadget_spec s1 n2Bus (fun w hw => lt_of_lt_of_le (hn2 w hw) h1.1) 0 N).1
  set s2 := rangeGadget s1 n2Bus _ 0 N
  set NBus := (s2.allocBus M').1; set s3 := (s2.allocBus M').2
  have hNL : NBus.length = M' := allocBus_length M' s2
  have hN3 : ∀ w ∈ NBus, w < s3.nWires := fun w hw => (allocBus_bounds M' s2 w hw).2
  have h4 := (clampConstGadget_spec s3 NBus hN3 N).1
  set s4 := clampConstGadget s3 NBus hN3 N
  have h5 := (addGadget_spec s4 n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL])
    (fun w hw => lt_of_lt_of_le (hn1 w hw) (le_trans h1.1 (le_trans h2.1 (le_trans (Nat.le_add_right _ _) h4.1))))
    (fun w hw => lt_of_lt_of_le (hn2 w hw) (le_trans h1.1 (le_trans h2.1 (le_trans (Nat.le_add_right _ _) h4.1))))
    (fun w hw => lt_of_lt_of_le (hN3 w hw) h4.1)).1
  set s5 := addGadget s4 n1Bus n2Bus NBus _ _ _ _ _
  have h35 := h4.trans h5 (fun v₁ v₂ heq => by
    have hbn1 : busVal n1Bus v₁ = busVal n1Bus v₂ :=
      busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hn1 w hw) (le_trans h1.1 (le_trans h2.1 (Nat.le_add_right _ _)))))
    have hbn2 : busVal n2Bus v₁ = busVal n2Bus v₂ :=
      busVal_congr (fun w hw => heq w (lt_of_lt_of_le (hn2 w hw) (le_trans h1.1 (le_trans h2.1 (Nat.le_add_right _ _)))))
    have hbN : busVal NBus v₁ = busVal NBus v₂ := busVal_congr (fun w hw => heq w (hN3 w hw))
    rw [hbn1, hbn2, hbN])
  have h25 : ExtendsUniquely s2 s5 (fun val => busVal n1Bus val + busVal n2Bus val = N) := by
    rcases h35 with ⟨hw35, gs, hgs, hind, hex, huniq⟩
    refine ⟨le_trans (Nat.le_add_right _ _) hw35, gs, hgs, hind, fun val => ?_, fun v₁ v₂ heq hs₁ hs₂ => ?_⟩
    · constructor
      · intro hsum
        let v3 : ℕ → Bool := fun u => if u < s2.nWires then val u else N.testBit (u - s2.nWires)
        have hv3_eq : ∀ u < s2.nWires, v3 u = val u := fun u hu => by simp [v3, hu]
        have hv3_N : busVal NBus v3 = N := busVal_allocBus_testBit_g s2 M' N hN_lt val
        have hv3_n1 : busVal n1Bus v3 = busVal n1Bus val :=
          busVal_congr (fun w hw => hv3_eq w (lt_of_lt_of_le (hn1 w hw) (le_trans h1.1 h2.1)))
        have hv3_n2 : busVal n2Bus v3 = busVal n2Bus val :=
          busVal_congr (fun w hw => hv3_eq w (lt_of_lt_of_le (hn2 w hw) (le_trans h1.1 h2.1)))
        obtain ⟨v', hv'_eq, hv'_sat⟩ := (hex v3).mp ⟨hv3_N, by rw [hv3_n1, hv3_n2, hv3_N]; exact hsum⟩
        exact ⟨v', fun u hu => by rw [hv'_eq u (lt_of_lt_of_le hu (Nat.le_add_right _ _)), hv3_eq u hu], hv'_sat⟩
      · rintro ⟨v', hv'_eq, hv'_sat⟩
        have hP := (hex v').mpr ⟨v', fun _ _ => rfl, hv'_sat⟩
        have hv'_n1 : busVal n1Bus v' = busVal n1Bus val :=
          busVal_congr (fun w hw => hv'_eq w (lt_of_lt_of_le (hn1 w hw) (le_trans h1.1 h2.1)))
        have hv'_n2 : busVal n2Bus v' = busVal n2Bus val :=
          busVal_congr (fun w hw => hv'_eq w (lt_of_lt_of_le (hn2 w hw) (le_trans h1.1 h2.1)))
        rw [← hv'_n1, ← hv'_n2, hP.2, hP.1]
    · have hP1 := (hex v₁).mpr ⟨v₁, fun _ _ => rfl, hs₁⟩
      have hP2 := (hex v₂).mpr ⟨v₂, fun _ _ => rfl, hs₂⟩
      exact huniq v₁ v₂ (allocBus_eq_of_busVal_eq_g s2 M' v₁ v₂ heq (by rw [hP1.1, hP2.1])) hs₁ hs₂
  have h02 := h1.trans h2 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hn2 w hw))])
  have h05 := h02.trans h25 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hn1 w hw)), busVal_congr (fun w hw => heq w (hn2 w hw))])
  have h6 := (rangeGadget_spec s5 y1Bus (fun w hw => lt_of_lt_of_le (hy1 w hw) h05.1) 4 N).1
  set s6 := rangeGadget s5 y1Bus _ 4 N
  have h06 := h05.trans h6 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hy1 w hw))])
  have h7 := (rangeGadget_spec s6 y2Bus (fun w hw => lt_of_lt_of_le (hy2 w hw) h06.1) 4 N).1
  set s7 := rangeGadget s6 y2Bus _ 4 N
  have h07 := h06.trans h7 (fun v₁ v₂ heq => by rw [busVal_congr (fun w hw => heq w (hy2 w hw))])
  have h8 := (hPow j₁ hj1 s7 y1Bus n1Bus (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M)
    (by rw [hy1L, hn1L]) (fun w hw => lt_of_lt_of_le (hy1 w hw) h07.1)
    (fun w hw => lt_of_lt_of_le (hn1 w hw) h07.1)).1
  set s8 := exactPowerGadget j₁ hj1 s7 y1Bus n1Bus _ _ _ _ _
  have h08 := h07.trans h8 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hy1 w hw)), busVal_congr (fun w hw => heq w (hn1 w hw))])
  have h9 := (hPow j₂ hj2 s8 y2Bus n2Bus (by rw [hy2L]; exact hM2) (by rw [hy2L]; exact hj2M)
    (by rw [hy2L, hn2L]) (fun w hw => lt_of_lt_of_le (hy2 w hw) h08.1)
    (fun w hw => lt_of_lt_of_le (hn2 w hw) h08.1)).1
  have h09 := h08.trans h9 (fun v₁ v₂ heq => by
    rw [busVal_congr (fun w hw => heq w (hy2 w hw)), busVal_congr (fun w hw => heq w (hn2 w hw))])
  rcases h09 with ⟨hw, gs, hgs, hind, hex, huniq⟩
  refine ⟨hw, gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]
  constructor
  · rintro ⟨hn1_lo, hn1_hi, hsum, hy1_lo, hy1_hi, hy2_lo, hy2_hi, hp1, hp2⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hn1_lo, hn1_hi⟩, ⟨Nat.zero_le _, by omega⟩⟩, hsum⟩, ⟨hy1_lo, hy1_hi⟩⟩, ⟨hy2_lo, hy2_hi⟩⟩, hp1⟩, hp2⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨hn1_lo, hn1_hi⟩, _⟩, hsum⟩, ⟨hy1_lo, hy1_hi⟩⟩, ⟨hy2_lo, hy2_hi⟩⟩, hp1⟩, hp2⟩
    exact ⟨hn1_lo, hn1_hi, hsum, hy1_lo, hy1_hi, hy2_lo, hy2_hi, hp1, hp2⟩

lemma goldbachBaseStage_cost (hL : Model.UnconditionalLinnik5) :
    ∃ (C_e C_d : ℕ), 1 ≤ C_e ∧ 1 ≤ C_d ∧
      ∀ (s : CircuitState) (N N₀ j₁ j₂ M' : ℕ)
        (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hM2 : 2 ≤ M') (hj1M : j₁ ≤ M') (hj2M : j₂ ≤ M')
        (n1Bus n2Bus y1Bus y2Bus : List ℕ)
        (hn1L : n1Bus.length = M') (hn2L : n2Bus.length = M')
        (hy1L : y1Bus.length = M') (hy2L : y2Bus.length = M')
        (hn1 : ∀ w ∈ n1Bus, w < s.nWires) (hn2 : ∀ w ∈ n2Bus, w < s.nWires)
        (hy1 : ∀ w ∈ y1Bus, w < s.nWires) (hy2 : ∀ w ∈ y2Bus, w < s.nWires),
        let s' := goldbachBaseStage s N N₀ j₁ j₂ M' hj1 hj2 hM2 hj1M hj2M
          n1Bus n2Bus y1Bus y2Bus hn1L hn2L hy1L hy2L hn1 hn2 hy1 hy2
        s'.edgeCount ≤ s.edgeCount + C_e * M' ∧
        (s'.maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) ((C_d : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) := by
  obtain ⟨Cp, Cdp, hCp, hCdp, hPow⟩ := exactPowerGadget_spec hL
  refine ⟨2 * Cp + 120, Cdp, by omega, hCdp,
    fun s N N₀ j₁ j₂ M' hj1 hj2 hM2 hj1M hj2M n1Bus n2Bus y1Bus y2Bus hn1L hn2L hy1L hy2L hn1 hn2 hy1 hy2 => ?_⟩
  set B_Δ : ℝ := (Cdp : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96
  have hB6 : (6 : ℝ) ≤ B_Δ := by
    have : 0 ≤ (Cdp : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) := by positivity
    dsimp only [B_Δ]; linarith
  unfold goldbachBaseStage; dsimp only
  have h1 := rangeGadget_spec s n1Bus hn1 2 N₀; set s1 := rangeGadget s n1Bus hn1 2 N₀
  have h2 := rangeGadget_spec s1 n2Bus (fun w hw => lt_of_lt_of_le (hn2 w hw) h1.1.1) 0 N
  set s2 := rangeGadget s1 n2Bus _ 0 N
  set NBus := (s2.allocBus M').1; set s3 := (s2.allocBus M').2
  have hNL : NBus.length = M' := allocBus_length M' s2
  have hN3 : ∀ w ∈ NBus, w < s3.nWires := fun w hw => (allocBus_bounds M' s2 w hw).2
  have h4 := clampConstGadget_spec s3 NBus hN3 N; set s4 := clampConstGadget s3 NBus hN3 N
  have hs04 : s.nWires ≤ s4.nWires := le_trans h1.1.1 (le_trans h2.1.1 (le_trans (Nat.le_add_right _ _) h4.1.1))
  have h5 := addGadget_spec s4 n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL])
    (fun w hw => lt_of_lt_of_le (hn1 w hw) hs04) (fun w hw => lt_of_lt_of_le (hn2 w hw) hs04)
    (fun w hw => lt_of_lt_of_le (hN3 w hw) h4.1.1)
  set s5 := addGadget s4 n1Bus n2Bus NBus _ _ _ _ _
  have hs05 : s.nWires ≤ s5.nWires := le_trans hs04 h5.1.1
  have h6 := rangeGadget_spec s5 y1Bus (fun w hw => lt_of_lt_of_le (hy1 w hw) hs05) 4 N
  set s6 := rangeGadget s5 y1Bus _ 4 N
  have hs06 : s.nWires ≤ s6.nWires := le_trans hs05 h6.1.1
  have h7 := rangeGadget_spec s6 y2Bus (fun w hw => lt_of_lt_of_le (hy2 w hw) hs06) 4 N
  set s7 := rangeGadget s6 y2Bus _ 4 N
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs06 h7.1.1
  have h8 := hPow j₁ hj1 s7 y1Bus n1Bus (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M)
    (by rw [hy1L, hn1L]) (fun w hw => lt_of_lt_of_le (hy1 w hw) hs07) (fun w hw => lt_of_lt_of_le (hn1 w hw) hs07)
  set s8 := exactPowerGadget j₁ hj1 s7 y1Bus n1Bus _ _ _ _ _
  have hs08 : s.nWires ≤ s8.nWires := le_trans hs07 h8.1.1
  have h9 := hPow j₂ hj2 s8 y2Bus n2Bus (by rw [hy2L]; exact hM2) (by rw [hy2L]; exact hj2M)
    (by rw [hy2L, hn2L]) (fun w hw => lt_of_lt_of_le (hy2 w hw) hs08) (fun w hw => lt_of_lt_of_le (hn2 w hw) hs08)
  set s9 := exactPowerGadget j₂ hj2 s8 y2Bus n2Bus _ _ _ _ _
  change s9.edgeCount ≤ s.edgeCount + (2 * Cp + 120) * M' ∧ (s9.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ
  constructor
  · have e1 := h1.2.1; rw [hn1L] at e1
    have e2 := h2.2.1; rw [hn2L] at e2
    have e4 := h4.2.1; rw [hNL, allocBus_edgeCount] at e4
    have e5 := h5.2.1; rw [hn1L] at e5
    have e6 := h6.2.1; rw [hy1L] at e6
    have e7 := h7.2.1; rw [hy2L] at e7
    have e8 := h8.2.1; rw [hy1L] at e8
    have e9 := h9.2.1; rw [hy2L] at e9
    have hring : (2 * Cp + 120) * M' = Cp * M' + Cp * M' + 120 * M' := by ring
    omega
  · have ha7 : s7.maxGateArity ≤ max s.maxGateArity 6 := by
      have a1 := h1.2.2; have a2 := h2.2.2
      have a3 : s3.maxGateArity = s2.maxGateArity := allocBus_maxGateArity M' s2
      have a4 := h4.2.2; have a5 := h5.2.2; have a6 := h6.2.2; have a7 := h7.2.2
      omega
    have ha7r : (s7.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
      le_trans (show (s7.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 6 by exact_mod_cast ha7)
        (max_le (le_max_left _ _) (le_trans hB6 (le_max_right _ _)))
    have ha8 : (s8.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
      have hm := h8.2.2; rw [hy1L] at hm
      exact le_trans hm (max_le ha7r (le_max_right _ _))
    have hm9 := h9.2.2; rw [hy2L] at hm9
    exact le_trans hm9 (max_le ha8 (le_max_right _ _))

/-! ## Section 2: Goldbach Empty-Subset (`I = ∅`, `Σ_∅`) Circuit Family & Bounds -/

/-- Validated instance for the Goldbach `I = ∅` (`Σ_∅`) base BTN circuit. -/
structure GoldbachEmptyInstance (M₀ : ℕ) where
  x : GoldbachPrefixInput
  j₁ : ℕ
  j₂ : ℕ
  M' : ℕ
  hj1_lo : 1 ≤ j₁
  hj1_hi : j₁ ≤ x.M
  hj2_lo : 1 ≤ j₂
  hj2_hi : j₂ ≤ x.M
  hM'_x : x.M + 1 ≤ M'
  hM' : M₀ ≤ M'

/-- Unary-`M'`-padded binary encoding of `GoldbachEmptyInstance M₀`. -/
def eGoldbachEmptyInst {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) : List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc) boolListBitEnc
    ((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'), List.replicate a.M' false)

lemma eGoldbachEmptyInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachEmptyInstance M₀) :
    a.M' ≤ (eGoldbachEmptyInst a).length ∧ (eGoldbachEmptyInst a).length ≤ 50 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hN1 : 1 ≤ a.x.N := by have := a.x.hN; omega
  have hNL : (natEnc a.x.N).length ≤ a.x.M := by
    have h := natEnc_length_eq_bitLen hN1; exact le_of_eq h
  have hN0L : (natEnc a.x.N₀).length ≤ a.x.M :=
    le_trans (natEnc_length_mono (le_trans a.x.hN₀_hi (Nat.div_le_self a.x.N 2))) hNL
  have hj1L : (natEnc a.j₁).length ≤ a.x.M := le_trans (natEnc_length_le_self _) a.hj1_hi
  have hj2L : (natEnc a.j₂).length ≤ a.x.M := le_trans (natEnc_length_le_self _) a.hj2_hi
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hrep := boolListBitEnc_replicate_len a.M'
  have hMx : a.x.M ≤ a.M' := by have := a.hM'_x; omega
  unfold eGoldbachEmptyInst nat2Enc; simp only [pairBitEnc_length, hrep]; omega

/-- Concrete `CircuitState` for Goldbach `Σ_∅` over 4 primary buses `(n₁, n₂, y₁, y₂)`. -/
noncomputable def goldbachEmptyCircuitState {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := initBusState 4 M'
  have hM2 : 2 ≤ M' := by have := goldbachPrefixInput_M_ge_3 a.x; have := a.hM'_x; omega
  have hj1M : a.j₁ ≤ M' := by have := a.hj1_hi; have := a.hM'_x; omega
  have hj2M : a.j₂ ≤ M' := by have := a.hj2_hi; have := a.hM'_x; omega
  goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ M' a.hj1_lo a.hj2_lo hM2 hj1M hj2M
    (busAt M' 0) (busAt M' 1) (busAt M' 2) (busAt M' 3)
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 2) (busAt_length M' 3)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))

/-- Concrete base `CircuitDesc` for Goldbach `Σ_∅` (`P = 2 * M'`). -/
noncomputable def goldbachEmptyCircuitDesc {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) : CircuitDesc :=
  (goldbachEmptyCircuitState a).toCircuitDesc (2 * a.M')

lemma goldbachEmptyCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachEmptyInstance M₀) :
    StateGood (goldbachEmptyCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hNlt : a.x.N < 2 ^ a.M' :=
    lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow a.x)
      (Nat.pow_le_pow_right (by decide) (by have := a.hM'_x; omega))
  have hN0_hi : a.x.N₀ ≤ a.x.N := le_trans a.x.hN₀_hi (Nat.div_le_self a.x.N 2)
  have hext := goldbachBaseStage_ext (initBusState 4 a.M') a.x.N a.x.N₀ a.j₁ a.j₂ a.M'
    a.x.hN a.x.hN₀_lo hN0_hi hNlt a.hj1_lo a.hj2_lo (by omega)
    (by have := a.hj1_hi; have := a.hM'_x; omega) (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  refine ⟨fun u hu => ?_, fun g hg => (hext.1.pos_new g hg).elim (fun h0 => absurd h0 List.not_mem_nil) id⟩
  by_cases hu0 : u < (initBusState 4 a.M').nWires
  · let b := u / a.M'; let rem := u % a.M'
    have hb : b < 4 := Nat.div_lt_of_lt_mul (by change u < 4 * a.M' at hu0; rw [mul_comm]; exact hu0)
    have hrem : rem < a.M' := Nat.mod_lt u (by omega)
    have hmem : u ∈ busAt a.M' b := by
      simp only [busAt, List.mem_map, List.mem_range]
      exact ⟨rem, hrem, by dsimp only [b, rem]; rw [mul_comm]; exact Nat.div_add_mod u a.M'⟩
    match b with
    | 0 => exact hext.2.1 u hmem
    | 1 => exact hext.2.2.1 u hmem
    | 2 => exact hext.2.2.2.1 u hmem
    | 3 => exact hext.2.2.2.2 u hmem
    | n + 4 => omega
  · exact hext.1.cov_new u (not_lt.mp hu0) hu

lemma goldbachEmptyCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachEmptyInstance M₀) :
    (goldbachEmptyCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (goldbachEmptyCircuitState_stateGood hM₀ a) (2 * a.M')

theorem goldbachEmptyCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 1024 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : GoldbachEmptyInstance M₀,
        (goldbachEmptyCircuitDesc a).edgeCount ≤ C_edge * (2 * a.M') ∧
        (goldbachEmptyCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * (2 * a.M') ∧
        (goldbachEmptyCircuitDesc a).maxGateArity ≤ ⌈(((2 * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (goldbachEmptyCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          ⌈(((2 * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (goldbachEmptyCircuitDesc a).nWires + (goldbachEmptyCircuitDesc a).gates.length ≤
          2 * C_edge * (2 * a.M') ∧
        (goldbachEmptyCircuitDesc a).P = 2 * a.M' := by
  obtain ⟨Ce, Cd, _, _, hBase⟩ := goldbachBaseStage_cost hL
  obtain ⟨M₀_raw, _, hdeg⟩ := exists_deg_threshold Cd
  let M₀ := max M₀_raw 1024
  let C_edge := Ce + 10
  refine ⟨M₀, C_edge, le_max_right _ _, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM1024 : 1024 ≤ a.M' := le_trans (le_max_right _ _) a.hM'
  have hS_ge : M₀_raw ≤ 2 * a.M' := by have := le_trans (le_max_left M₀_raw 1024) a.hM'; omega
  have hc := hBase (initBusState 4 a.M') a.x.N a.x.N₀ a.j₁ a.j₂ a.M' a.hj1_lo a.hj2_lo (by omega)
    (by have := a.hj1_hi; have := a.hM'_x; omega) (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  have hEdge : (goldbachEmptyCircuitDesc a).edgeCount ≤ C_edge * (2 * a.M') := by
    have h0 : (initBusState 4 a.M').edgeCount = 0 := rfl
    have he : (goldbachEmptyCircuitState a).edgeCount ≤ Ce * a.M' := by
      simpa only [goldbachEmptyCircuitState, h0, zero_add] using hc.1
    change (goldbachEmptyCircuitState a).edgeCount ≤ _
    have hring : C_edge * (2 * a.M') = 2 * (Ce * a.M') + 20 * a.M' := by dsimp only [C_edge]; ring
    omega
  have hArity : ((goldbachEmptyCircuitDesc a).maxGateArity : ℝ) ≤
      max 6 ((Cd : ℝ) * Real.sqrt (((2 * a.M' : ℕ) : ℝ) * Real.log (((2 * a.M' : ℕ) : ℝ) + 2)) + 96) := by
    have h0 : ((initBusState 4 a.M').maxGateArity : ℝ) = 0 := by change ((0 : ℕ) : ℝ) = 0; simp
    have hmono : Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) ≤
        Real.sqrt (((2 * a.M' : ℕ) : ℝ) * Real.log (((2 * a.M' : ℕ) : ℝ) + 2)) := by
      apply Real.sqrt_le_sqrt
      have hMle : (a.M' : ℝ) ≤ ((2 * a.M' : ℕ) : ℝ) := by exact_mod_cast (show a.M' ≤ 2 * a.M' by omega)
      have hMnn : (0 : ℝ) ≤ (a.M' : ℝ) := Nat.cast_nonneg _
      have hlog : Real.log ((a.M' : ℝ) + 2) ≤ Real.log (((2 * a.M' : ℕ) : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      exact mul_le_mul hMle hlog (Real.log_nonneg (by linarith)) (by positivity)
    have hcd : (Cd : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤
        (Cd : ℝ) * Real.sqrt (((2 * a.M' : ℕ) : ℝ) * Real.log (((2 * a.M' : ℕ) : ℝ) + 2)) + 96 :=
      add_le_add (mul_le_mul_of_nonneg_left hmono (by positivity)) le_rfl
    change ((goldbachEmptyCircuitState a).maxGateArity : ℝ) ≤ _
    exact le_trans hc.2 (max_le (by rw [h0]; exact le_trans (by norm_num) (le_max_left _ _))
      (le_trans hcd (le_max_right _ _)))
  have hGood := goldbachEmptyCircuitState_stateGood (by dsimp only [M₀]; omega) a
  have hnw : (goldbachEmptyCircuitDesc a).nWires ≤ (goldbachEmptyCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (2 * a.M')
  have hgl : (goldbachEmptyCircuitDesc a).gates.length ≤ (goldbachEmptyCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (2 * a.M')
  have hDegRaw := hdeg (2 * a.M') hS_ge (goldbachEmptyCircuitDesc a).maxGateArity hArity
  refine ⟨hEdge, ?_, le_trans (le_max_right 3 _) hDegRaw,
    le_trans (goldbachEmptyCircuitDesc a).normalizeFanout_maxDegree_le hDegRaw, ?_, rfl⟩
  · have hne := (goldbachEmptyCircuitDesc a).normalizeFanout_edgeCount_le
    have hr : 3 * (C_edge * (2 * a.M')) = 3 * C_edge * (2 * a.M') := by ring
    omega
  · have hr : 2 * C_edge * (2 * a.M') = 2 * (C_edge * (2 * a.M')) := by ring
    omega

/-! ## Section 3: Goldbach Dyadic-Box (`I ≠ ∅`, `Σ_I`) Circuit Family & Bounds -/

/-- Validated dyadic-box instance for Goldbach `r = 2` with non-empty active subset `(mask₁, mask₂)`. -/
structure GoldbachBoxInstance (M₀ : ℕ) where
  x : GoldbachPrefixInput
  j₁ : ℕ
  j₂ : ℕ
  M' : ℕ
  mask₁ : Bool
  mask₂ : Bool
  ℓd₁ : ℕ
  ℓm₁ : ℕ
  ℓy₁ : ℕ
  ℓd₂ : ℕ
  ℓm₂ : ℕ
  ℓy₂ : ℕ
  hj1_lo : 1 ≤ j₁
  hj1_hi : j₁ ≤ x.M
  hj2_lo : 1 ≤ j₂
  hj2_hi : j₂ ≤ x.M
  hM'_x : x.M + 1 ≤ M'
  hM' : M₀ ≤ M'
  hMaskNonempty : mask₁ = true ∨ mask₂ = true
  hℓd₁_lt : ℓd₁ < M'
  hℓm₁_lt : ℓm₁ < M'
  hℓy₁_lt : ℓy₁ < M'
  hℓd₂_lt : ℓd₂ < M'
  hℓm₂_lt : ℓm₂ < M'
  hℓy₂_lt : ℓy₂ < M'
  hℓ1_lo : mask₁ = true → 1 ≤ ℓd₁ ∧ 1 ≤ ℓm₁ ∧ 2 ≤ ℓy₁
  hℓ2_lo : mask₂ = true → 1 ≤ ℓd₂ ∧ 1 ≤ ℓm₂ ∧ 2 ≤ ℓy₂

/-- Unary-`M'`-padded binary encoding of `GoldbachBoxInstance M₀`. -/
def eGoldbachBoxInst {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc)
      (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc)
        (pairBitEnc (pairBitEnc natEnc (pairBitEnc natEnc natEnc))
          (pairBitEnc natEnc (pairBitEnc natEnc natEnc)))))
    boolListBitEnc
    (((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'),
      ((a.mask₁, a.mask₂), ((a.ℓd₁, (a.ℓm₁, a.ℓy₁)), (a.ℓd₂, (a.ℓm₂, a.ℓy₂))))),
     List.replicate a.M' false)

lemma eGoldbachBoxInst_len_bounds {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    a.M' ≤ (eGoldbachBoxInst a).length ∧ (eGoldbachBoxInst a).length ≤ 120 * a.M' := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hN1 : 1 ≤ a.x.N := by have := a.x.hN; omega
  have hNL : (natEnc a.x.N).length ≤ a.x.M := by
    have h := natEnc_length_eq_bitLen hN1; exact le_of_eq h
  have hN0L : (natEnc a.x.N₀).length ≤ a.x.M :=
    le_trans (natEnc_length_mono (le_trans a.x.hN₀_hi (Nat.div_le_self a.x.N 2))) hNL
  have hj1L : (natEnc a.j₁).length ≤ a.x.M := le_trans (natEnc_length_le_self _) a.hj1_hi
  have hj2L : (natEnc a.j₂).length ≤ a.x.M := le_trans (natEnc_length_le_self _) a.hj2_hi
  have hML : (natEnc a.M').length ≤ a.M' := natEnc_length_le_self a.M'
  have hd1L : (natEnc a.ℓd₁).length ≤ a.M' := le_trans (natEnc_length_le_self _) (le_of_lt a.hℓd₁_lt)
  have hm1L : (natEnc a.ℓm₁).length ≤ a.M' := le_trans (natEnc_length_le_self _) (le_of_lt a.hℓm₁_lt)
  have hy1L : (natEnc a.ℓy₁).length ≤ a.M' := le_trans (natEnc_length_le_self _) (le_of_lt a.hℓy₁_lt)
  have hd2L : (natEnc a.ℓd₂).length ≤ a.M' := le_trans (natEnc_length_le_self _) (le_of_lt a.hℓd₂_lt)
  have hm2L : (natEnc a.ℓm₂).length ≤ a.M' := le_trans (natEnc_length_le_self _) (le_of_lt a.hℓm₂_lt)
  have hy2L : (natEnc a.ℓy₂).length ≤ a.M' := le_trans (natEnc_length_le_self _) (le_of_lt a.hℓy₂_lt)
  have hrep := boolListBitEnc_replicate_len a.M'
  have hMx : a.x.M ≤ a.M' := by have := a.hM'_x; omega
  unfold eGoldbachBoxInst nat2Enc; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, hrep]; omega

/-- Concrete `CircuitState` for a Goldbach dyadic box over 14 primary buses:
`0: n₁, 1: n₂, 2..7: (d₁,h₁,m₁,y₁,u₁,v₁), 8..13: (d₂,h₂,m₂,y₂,u₂,v₂)`. -/
noncomputable def goldbachBoxCircuitState {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : CircuitState :=
  let M' := a.M'
  let s0 := initBusState 14 M'
  have hM2 : 2 ≤ M' := by have := goldbachPrefixInput_M_ge_3 a.x; have := a.hM'_x; omega
  have hj1M : a.j₁ ≤ M' := by have := a.hj1_hi; have := a.hM'_x; omega
  have hj2M : a.j₂ ≤ M' := by have := a.hj2_hi; have := a.hM'_x; omega
  let s1 := goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ M' a.hj1_lo a.hj2_lo hM2 hj1M hj2M
    (busAt M' 0) (busAt M' 1) (busAt M' 5) (busAt M' 11)
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 5) (busAt_length M' 11)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  have hs01 : s0.nWires ≤ s1.nWires := goldbachBaseStage_nWires_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let s2 :=
    if a.mask₁ then
      coordBoxStage s1 M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁
        (busAt M' 2) (busAt M' 3) (busAt M' 4) (busAt M' 5) (busAt M' 6) (busAt M' 7)
        (busAt_length M' 2) (busAt_length M' 3) (busAt_length M' 4)
        (busAt_length M' 5) (busAt_length M' 6) (busAt_length M' 7)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
    else
      coordInactiveStage s1
        (busAt M' 2) (busAt M' 3) (busAt M' 4) (busAt M' 6) (busAt M' 7)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
  have hs12 : s1.nWires ≤ s2.nWires := by
    dsimp only [s2]; split_ifs
    · exact coordBoxStage_nWires_le_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact (coordInactiveStage_extends _ _ _ _ _ _ _ _ _ _ _).1
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 hs12
  if a.mask₂ then
    coordBoxStage s2 M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂
      (busAt M' 8) (busAt M' 9) (busAt M' 10) (busAt M' 11) (busAt M' 12) (busAt M' 13)
      (busAt_length M' 8) (busAt_length M' 9) (busAt_length M' 10)
      (busAt_length M' 11) (busAt_length M' 12) (busAt_length M' 13)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
  else
    coordInactiveStage s2
      (busAt M' 8) (busAt M' 9) (busAt M' 10) (busAt M' 12) (busAt M' 13)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)

/-- Concrete base `CircuitDesc` for a Goldbach dyadic box (`P = 8 * M'`). -/
noncomputable def goldbachBoxCircuitDesc {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : CircuitDesc :=
  (goldbachBoxCircuitState a).toCircuitDesc (8 * a.M')

/-- Active count `|I| ∈ {1, 2}` for `GoldbachBoxInstance M₀`. -/
def goldbachActiveCount {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : ℕ :=
  (if a.mask₁ then 1 else 0) + (if a.mask₂ then 1 else 0)

/-- The `4 * |I| * M'` designated bit wires `(d_i, h_i, m_i, y_i)_{i ∈ I}` of `goldbachBoxCircuitDesc a`. -/
def goldbachBoxDesignatedWires {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : List ℕ :=
  (if a.mask₁ then busAt a.M' 2 ++ busAt a.M' 3 ++ busAt a.M' 4 ++ busAt a.M' 5 else []) ++
  (if a.mask₂ then busAt a.M' 8 ++ busAt a.M' 9 ++ busAt a.M' 10 ++ busAt a.M' 11 else [])

lemma goldbachBoxCircuitState_nWires_le {M₀ : ℕ} (a : GoldbachBoxInstance M₀) :
    14 * a.M' ≤ (goldbachBoxCircuitState a).nWires := by
  change (initBusState 14 a.M').nWires ≤ (goldbachBoxCircuitState a).nWires
  unfold goldbachBoxCircuitState; dsimp only
  set s0 := initBusState 14 a.M'
  have hs01 := goldbachBaseStage_nWires_le s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M'
    a.hj1_lo a.hj2_lo (by have := goldbachPrefixInput_M_ge_3 a.x; have := a.hM'_x; omega)
    (by have := a.hj1_hi; have := a.hM'_x; omega) (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 5) (busAt a.M' 11)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 5) (busAt_length a.M' 11)
    (busAt_bounds (by decide)) (busAt_bounds (by decide)) (busAt_bounds (by decide)) (busAt_bounds (by decide))
  set s1 := goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  set s2 := if a.mask₁ then
      coordBoxStage s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
    else
      coordInactiveStage s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
  have hs12 : s1.nWires ≤ s2.nWires := by
    dsimp only [s2]; by_cases hm : a.mask₁ = true
    · simp only [hm, ↓reduceIte]; exact coordBoxStage_nWires_le_g s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [hm]
      exact (coordInactiveStage_extends s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)
        (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs01)).1
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 hs12
  by_cases hm2 : a.mask₂ = true
  · simp only [hm2, ↓reduceIte]
    exact le_trans hs02 (coordBoxStage_nWires_le_g s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · simp only [hm2]
    exact le_trans hs02 (coordInactiveStage_extends s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)
      (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 14) (by decide) w hw) hs02)).1

lemma goldbachBoxDesignatedWires_bounds {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    (goldbachBoxDesignatedWires a).length = 4 * goldbachActiveCount a * a.M' ∧
    1 ≤ (goldbachBoxDesignatedWires a).length ∧
    (goldbachBoxDesignatedWires a).length ≤ 8 * a.M' ∧
    ∀ w ∈ goldbachBoxDesignatedWires a, w < (goldbachBoxCircuitDesc a).nWires := by
  have hM1 : 1 ≤ a.M' := le_trans hM₀ a.hM'
  have hlen : (goldbachBoxDesignatedWires a).length = 4 * goldbachActiveCount a * a.M' := by
    unfold goldbachBoxDesignatedWires goldbachActiveCount
    cases a.mask₁ <;> cases a.mask₂ <;> simp [busAt_length] <;> ring
  have hact : 1 ≤ goldbachActiveCount a ∧ goldbachActiveCount a ≤ 2 := by
    unfold goldbachActiveCount; rcases a.hMaskNonempty with h | h <;> simp [h] <;> split_ifs <;> omega
  have hnw : 14 * a.M' ≤ (goldbachBoxCircuitDesc a).nWires := goldbachBoxCircuitState_nWires_le a
  refine ⟨hlen, by nlinarith, by nlinarith, fun w hw => lt_of_lt_of_le ?_ hnw⟩
  unfold goldbachBoxDesignatedWires at hw
  simp only [List.mem_append] at hw
  rcases hw with hw1 | hw2
  · split_ifs at hw1
    · simp only [List.mem_append] at hw1
      rcases hw1 with ((h | h) | h) | h
      · exact busAt_bounds (k := 14) (by decide) w h
      · exact busAt_bounds (k := 14) (by decide) w h
      · exact busAt_bounds (k := 14) (by decide) w h
      · exact busAt_bounds (k := 14) (by decide) w h
    · exact absurd hw1 (List.not_mem_nil)
  · split_ifs at hw2
    · simp only [List.mem_append] at hw2
      rcases hw2 with ((h | h) | h) | h
      · exact busAt_bounds (k := 14) (by decide) w h
      · exact busAt_bounds (k := 14) (by decide) w h
      · exact busAt_bounds (k := 14) (by decide) w h
      · exact busAt_bounds (k := 14) (by decide) w h
    · exact absurd hw2 (List.not_mem_nil)

lemma goldbachBoxCircuitState_stateGood {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    StateGood (goldbachBoxCircuitState a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hNlt : a.x.N < 2 ^ a.M' :=
    lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow a.x)
      (Nat.pow_le_pow_right (by decide) (by have := a.hM'_x; omega))
  have hN0_hi : a.x.N₀ ≤ a.x.N := le_trans a.x.hN₀_hi (Nat.div_le_self a.x.N 2)
  unfold goldbachBoxCircuitState; dsimp only
  set s0 := initBusState 14 a.M'
  have h01 := goldbachBaseStage_ext s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' a.x.hN a.x.hN₀_lo hN0_hi hNlt
    a.hj1_lo a.hj2_lo (by omega) (by have := a.hj1_hi; have := a.hM'_x; omega)
    (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 5) (busAt a.M' 11)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 5) (busAt_length a.M' 11)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  set s1 := goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hs01 : s0.nWires ≤ s1.nWires := h01.1.nw_le
  have hb1 : ∀ b < 14, ∀ w ∈ busAt a.M' b, w < s1.nWires := fun b hb w hw => lt_of_lt_of_le (busAt_bounds (k := 14) hb w hw) hs01
  set s2 := if a.mask₁ then
      coordBoxStage s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
    else
      coordInactiveStage s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
  have h12 : StateExtGood s1 s2 ∧
      (∀ w ∈ busAt a.M' 2, ∃ g ∈ s2.gates, w ∈ g.wires) ∧ (∀ w ∈ busAt a.M' 3, ∃ g ∈ s2.gates, w ∈ g.wires) ∧
      (∀ w ∈ busAt a.M' 4, ∃ g ∈ s2.gates, w ∈ g.wires) ∧ (∀ w ∈ busAt a.M' 6, ∃ g ∈ s2.gates, w ∈ g.wires) ∧
      (∀ w ∈ busAt a.M' 7, ∃ g ∈ s2.gates, w ∈ g.wires) := by
    dsimp only [s2]; by_cases hm : a.mask₁ = true
    · simp only [hm, ↓reduceIte]
      exact coordBoxStage_ext s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ hM16 (by have := a.x.hN; omega) hNlt
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
    · have hmf : a.mask₁ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact coordInactiveStage_ext s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 h12.1.nw_le
  have hb2 : ∀ b < 14, ∀ w ∈ busAt a.M' b, w < s2.nWires := fun b hb w hw => lt_of_lt_of_le (busAt_bounds (k := 14) hb w hw) hs02
  set s3 := if a.mask₂ then
      coordBoxStage s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂
        (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
        (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
        (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
    else
      coordInactiveStage s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
  have h23 : StateExtGood s2 s3 ∧
      (∀ w ∈ busAt a.M' 8, ∃ g ∈ s3.gates, w ∈ g.wires) ∧ (∀ w ∈ busAt a.M' 9, ∃ g ∈ s3.gates, w ∈ g.wires) ∧
      (∀ w ∈ busAt a.M' 10, ∃ g ∈ s3.gates, w ∈ g.wires) ∧ (∀ w ∈ busAt a.M' 12, ∃ g ∈ s3.gates, w ∈ g.wires) ∧
      (∀ w ∈ busAt a.M' 13, ∃ g ∈ s3.gates, w ∈ g.wires) := by
    dsimp only [s3]; by_cases hm : a.mask₂ = true
    · simp only [hm, ↓reduceIte]
      exact coordBoxStage_ext s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂ hM16 (by have := a.x.hN; omega) hNlt
        (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
        (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
        (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
    · have hmf : a.mask₂ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact coordInactiveStage_ext s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
  have h03 : StateExtGood s0 s3 := (h01.1.trans h12.1).trans h23.1
  have h13 : StateExtGood s1 s3 := h12.1.trans h23.1
  refine ⟨fun u hu => ?_, fun g hg => (h03.pos_new g hg).elim (fun h0 => absurd h0 List.not_mem_nil) id⟩
  by_cases hu0 : u < s0.nWires
  · let b := u / a.M'; let rem := u % a.M'
    have hb : b < 14 := Nat.div_lt_of_lt_mul (by change u < 14 * a.M' at hu0; rw [mul_comm]; exact hu0)
    have hrem : rem < a.M' := Nat.mod_lt u (by omega)
    have hmem : u ∈ busAt a.M' b := by
      simp only [busAt, List.mem_map, List.mem_range]
      exact ⟨rem, hrem, by dsimp only [b, rem]; rw [mul_comm]; exact Nat.div_add_mod u a.M'⟩
    have lift1 : ∀ (P : ∃ g ∈ s1.gates, u ∈ g.wires), ∃ g ∈ s3.gates, u ∈ g.wires := fun ⟨g, hg, hgw⟩ => ⟨g, h13.gates_sub g hg, hgw⟩
    have lift2 : ∀ (P : ∃ g ∈ s2.gates, u ∈ g.wires), ∃ g ∈ s3.gates, u ∈ g.wires := fun ⟨g, hg, hgw⟩ => ⟨g, h23.1.gates_sub g hg, hgw⟩
    match b with
    | 0 => exact lift1 (h01.2.1 u hmem)
    | 1 => exact lift1 (h01.2.2.1 u hmem)
    | 2 => exact lift2 (h12.2.1 u hmem)
    | 3 => exact lift2 (h12.2.2.1 u hmem)
    | 4 => exact lift2 (h12.2.2.2.1 u hmem)
    | 5 => exact lift1 (h01.2.2.2.1 u hmem)
    | 6 => exact lift2 (h12.2.2.2.2.1 u hmem)
    | 7 => exact lift2 (h12.2.2.2.2.2 u hmem)
    | 8 => exact h23.2.1 u hmem
    | 9 => exact h23.2.2.1 u hmem
    | 10 => exact h23.2.2.2.1 u hmem
    | 11 => exact lift1 (h01.2.2.2.2 u hmem)
    | 12 => exact h23.2.2.2.2.1 u hmem
    | 13 => exact h23.2.2.2.2.2 u hmem
    | n + 14 => omega
  · exact h03.cov_new u (not_lt.mp hu0) hu

lemma goldbachBoxCircuitDesc_allWiresUsed {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    (goldbachBoxCircuitDesc a).AllWiresUsed :=
  stateGood_toCircuitDesc_allWiresUsed (goldbachBoxCircuitState_stateGood hM₀ a) (8 * a.M')

theorem goldbachBoxCircuitDesc_bounds (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge : ℕ), 1024 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : GoldbachBoxInstance M₀,
        (goldbachBoxCircuitDesc a).edgeCount ≤ C_edge * (2 * a.M') ∧
        (goldbachBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * (2 * a.M') ∧
        (goldbachBoxCircuitDesc a).maxGateArity ≤ ⌈(((2 * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (goldbachBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          ⌈(((2 * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (goldbachBoxCircuitDesc a).nWires + (goldbachBoxCircuitDesc a).gates.length ≤
          2 * C_edge * (2 * a.M') ∧
        (goldbachBoxCircuitDesc a).P = 8 * a.M' := by
  obtain ⟨Ce1, Cd1, _, _, hBase⟩ := goldbachBaseStage_cost hL
  obtain ⟨Ce2, Cd2, _, _, hBox⟩ := coordBoxStage_cost hL
  let Cd := max Cd1 Cd2 + 1
  obtain ⟨M₀_raw, _, hdeg⟩ := exists_deg_threshold Cd
  let M₀ := max M₀_raw 1024
  let C_edge := Ce1 + Ce2 + 30
  refine ⟨M₀, C_edge, le_max_right _ _, by dsimp only [C_edge]; omega, fun a => ?_⟩
  have hM1024 : 1024 ≤ a.M' := le_trans (le_max_right _ _) a.hM'
  have hS_ge : M₀_raw ≤ 2 * a.M' := by have := le_trans (le_max_left M₀_raw 1024) a.hM'; omega
  set B_Δ : ℝ := (Cd : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96
  have hB1 : (1 : ℝ) ≤ B_Δ := by
    have : 0 ≤ (Cd : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) := by positivity
    dsimp only [B_Δ]; linarith
  have hCd1 : (Cd1 : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤ B_Δ :=
    add_le_add (mul_le_mul_of_nonneg_right
      (show (Cd1 : ℝ) ≤ (Cd : ℝ) by exact_mod_cast (show Cd1 ≤ Cd by dsimp only [Cd]; omega)) (Real.sqrt_nonneg _)) le_rfl
  have hCd2 : (Cd2 : ℝ) * Real.sqrt ((a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2)) + 96 ≤ B_Δ :=
    add_le_add (mul_le_mul_of_nonneg_right
      (show (Cd2 : ℝ) ≤ (Cd : ℝ) by exact_mod_cast (show Cd2 ≤ Cd by dsimp only [Cd]; omega)) (Real.sqrt_nonneg _)) le_rfl
  have hState : (goldbachBoxCircuitState a).edgeCount ≤ (Ce1 + 2 * Ce2 + 20) * a.M' ∧
      ((goldbachBoxCircuitState a).maxGateArity : ℝ) ≤ B_Δ := by
    unfold goldbachBoxCircuitState; dsimp only
    set s0 := initBusState 14 a.M'
    have hc1 := hBase s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' a.hj1_lo a.hj2_lo (by omega)
      (by have := a.hj1_hi; have := a.hM'_x; omega) (by have := a.hj2_hi; have := a.hM'_x; omega)
      (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 5) (busAt a.M' 11)
      (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 5) (busAt_length a.M' 11)
      (busAt_bounds (by decide)) (busAt_bounds (by decide))
      (busAt_bounds (by decide)) (busAt_bounds (by decide))
    set s1 := goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hs1E : s1.edgeCount ≤ Ce1 * a.M' := by
      have h0 : s0.edgeCount = 0 := rfl; have := hc1.1; omega
    have hs1A : (s1.maxGateArity : ℝ) ≤ B_Δ := by
      have h0 : (s0.maxGateArity : ℝ) = 0 := by change ((0 : ℕ) : ℝ) = 0; simp
      have hnn : (0 : ℝ) ≤ B_Δ := by linarith
      exact le_trans hc1.2 (max_le (by rw [h0]; exact hnn) hCd1)
    have hs01 : s0.nWires ≤ s1.nWires := goldbachBaseStage_nWires_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hb1 : ∀ b < 14, ∀ w ∈ busAt a.M' b, w < s1.nWires := fun b hb w hw =>
      lt_of_lt_of_le (busAt_bounds (k := 14) hb w hw) hs01
    set s2 := if a.mask₁ then
        coordBoxStage s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁
          (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
          (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
          (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
          (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
          (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
      else
        coordInactiveStage s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
          (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
          (hb1 6 (by decide)) (hb1 7 (by decide))
    have hs12 : s1.nWires ≤ s2.nWires := by
      dsimp only [s2]; by_cases hm : a.mask₁ = true
      · simp only [hm, ↓reduceIte]; exact coordBoxStage_nWires_le_g s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      · simp only [hm]; exact (coordInactiveStage_extends s1 _ _ _ _ _ (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))).1
    have hb2 : ∀ b < 14, ∀ w ∈ busAt a.M' b, w < s2.nWires := fun b hb w hw =>
      lt_of_lt_of_le (hb1 b hb w hw) hs12
    have hs2B : s2.edgeCount ≤ s1.edgeCount + (Ce2 + 10) * a.M' ∧ (s2.maxGateArity : ℝ) ≤ B_Δ := by
      dsimp only [s2]; by_cases hm : a.mask₁ = true
      · simp only [hm, ↓reduceIte]
        have hc := hBox s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ (by omega)
          (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
          (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
          (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
          (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
          (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
        have hr : (Ce2 + 10) * a.M' = Ce2 * a.M' + 10 * a.M' := by ring
        exact ⟨by have := hc.1; omega, le_trans hc.2 (max_le hs1A hCd2)⟩
      · have hmf1 : a.mask₁ = false := Bool.eq_false_iff.mpr hm
        simp only [hmf1, Bool.false_eq_true, ↓reduceIte]
        have hc := coordInactiveStage_cost s1 a.M' (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
          (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4) (busAt_length a.M' 6) (busAt_length a.M' 7)
          (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
        have hr : (Ce2 + 10) * a.M' = Ce2 * a.M' + 10 * a.M' := by ring
        exact ⟨by have := hc.1; omega, le_trans (show (_ : ℝ) ≤ max (s1.maxGateArity : ℝ) 1 by exact_mod_cast hc.2) (max_le hs1A hB1)⟩
    change (if a.mask₂ = true then
        coordBoxStage s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂
          (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
          (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
          (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
          (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide))
          (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
      else
        coordInactiveStage s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
          (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))).edgeCount ≤ _ ∧ _
    by_cases hm2 : a.mask₂ = true
    · simp only [hm2, ↓reduceIte]
      have hc := hBox s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂ (by omega)
        (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
        (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
        (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide))
        (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
      have hr1 : (Ce2 + 10) * a.M' = Ce2 * a.M' + 10 * a.M' := by ring
      have hr2 : (Ce1 + 2 * Ce2 + 20) * a.M' = Ce1 * a.M' + 2 * (Ce2 * a.M') + 20 * a.M' := by ring
      exact ⟨by have := hc.1; have := hs2B.1; omega, le_trans hc.2 (max_le hs2B.2 hCd2)⟩
    · have hmf2 : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hmf2, Bool.false_eq_true, ↓reduceIte]
      have hc := coordInactiveStage_cost s2 a.M' (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
        (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10) (busAt_length a.M' 12) (busAt_length a.M' 13)
        (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
      have hr1 : (Ce2 + 10) * a.M' = Ce2 * a.M' + 10 * a.M' := by ring
      have hr2 : (Ce1 + 2 * Ce2 + 20) * a.M' = Ce1 * a.M' + 2 * (Ce2 * a.M') + 20 * a.M' := by ring
      exact ⟨by have := hc.1; have := hs2B.1; omega,
        le_trans (show (_ : ℝ) ≤ max (s2.maxGateArity : ℝ) 1 by exact_mod_cast hc.2) (max_le hs2B.2 hB1)⟩
  have hEdge : (goldbachBoxCircuitDesc a).edgeCount ≤ C_edge * (2 * a.M') := by
    change (goldbachBoxCircuitState a).edgeCount ≤ _
    have hr1 : (Ce1 + 2 * Ce2 + 20) * a.M' = Ce1 * a.M' + 2 * (Ce2 * a.M') + 20 * a.M' := by ring
    have hr2 : C_edge * (2 * a.M') = 2 * (Ce1 * a.M') + 2 * (Ce2 * a.M') + 60 * a.M' := by dsimp only [C_edge]; ring
    have := hState.1; omega
  have hArity : ((goldbachBoxCircuitDesc a).maxGateArity : ℝ) ≤
      max 6 ((Cd : ℝ) * Real.sqrt (((2 * a.M' : ℕ) : ℝ) * Real.log (((2 * a.M' : ℕ) : ℝ) + 2)) + 96) := by
    have hmono : B_Δ ≤ (Cd : ℝ) * Real.sqrt (((2 * a.M' : ℕ) : ℝ) * Real.log (((2 * a.M' : ℕ) : ℝ) + 2)) + 96 := by
      have hMle : (a.M' : ℝ) ≤ ((2 * a.M' : ℕ) : ℝ) := by exact_mod_cast (show a.M' ≤ 2 * a.M' by omega)
      have hMnn : (0 : ℝ) ≤ (a.M' : ℝ) := Nat.cast_nonneg _
      have hlog : Real.log ((a.M' : ℝ) + 2) ≤ Real.log (((2 * a.M' : ℕ) : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hprod : (a.M' : ℝ) * Real.log ((a.M' : ℝ) + 2) ≤
          ((2 * a.M' : ℕ) : ℝ) * Real.log (((2 * a.M' : ℕ) : ℝ) + 2) :=
        mul_le_mul hMle hlog (Real.log_nonneg (by linarith)) (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity)) le_rfl
    exact le_trans hState.2 (le_trans hmono (le_max_right _ _))
  have hGood := goldbachBoxCircuitState_stateGood (by dsimp only [M₀]; omega) a
  have hnw : (goldbachBoxCircuitDesc a).nWires ≤ (goldbachBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_nWires_le hGood (8 * a.M')
  have hgl : (goldbachBoxCircuitDesc a).gates.length ≤ (goldbachBoxCircuitDesc a).edgeCount :=
    stateGood_toCircuitDesc_gates_le hGood (8 * a.M')
  have hDegRaw := hdeg (2 * a.M') hS_ge (goldbachBoxCircuitDesc a).maxGateArity hArity
  refine ⟨hEdge, ?_, le_trans (le_max_right 3 _) hDegRaw,
    le_trans (goldbachBoxCircuitDesc a).normalizeFanout_maxDegree_le hDegRaw, ?_, rfl⟩
  · have hne := (goldbachBoxCircuitDesc a).normalizeFanout_edgeCount_le
    have hr : 3 * (C_edge * (2 * a.M')) = 3 * C_edge * (2 * a.M') := by ring
    omega
  · have hr : 2 * C_edge * (2 * a.M') = 2 * (C_edge * (2 * a.M')) := by ring
    omega

end PrimeDirichletTM2.TM2.AffineCounting
