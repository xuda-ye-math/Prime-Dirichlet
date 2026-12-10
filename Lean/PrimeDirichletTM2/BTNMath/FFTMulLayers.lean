import PrimeDirichletTM2.BTNMath.FFTPrime

/-!
# FFT Multiplication Layer Builders (`FFTMulLayers`)

Low-level DFT, twiddle-scaling, and pointwise modular multiplication layer builders
and their exact unit-multiplicity specifications for Proposition 1 (`prop:fft-mul`).
-/

open Finset BigOperators

namespace PrimeDirichletTM2.BTNMath

open CircuitState

/-! ### Helper Lemmas for `dftModEq` and `mulModEq` Gates on Concatenated Buses -/

private lemma drop_take_flatMap_fixed {α : Type*} {R w : ℕ} (f : ℕ → List α)
    (hlen : ∀ j < R, (f j).length = w) (j : ℕ) (hj : j < R) :
    (((List.range R).flatMap f).drop (j * w)).take w = f j := by
  induction R generalizing j f with
  | zero => omega
  | succ R ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases j with
    | zero =>
      simp only [zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (le_of_eq (hlen 0 (Nat.zero_lt_succ R)).symm)]
      rw [← hlen 0 (Nat.zero_lt_succ R), List.take_length]
    | succ j =>
      have hdrop : (j + 1) * w = (f 0).length + j * w := by
        rw [hlen 0 (Nat.zero_lt_succ R)]; ring
      rw [hdrop, ← List.drop_drop, List.drop_append, List.drop_length, Nat.sub_self,
          List.drop_zero, List.nil_append]
      exact ih (fun k => f (k + 1)) (fun k hk => hlen (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hj)

private lemma flatMap_fixed_length {α : Type*} (R w : ℕ) (f : ℕ → List α)
    (hlen : ∀ j < R, (f j).length = w) :
    ((List.range R).flatMap f).length = R * w := by
  rw [List.length_flatMap]
  have h : (List.range R).map (fun j => (f j).length) = List.replicate R w := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < R := by simpa using hi1
      simp [hlen i hi]
  rw [h, List.sum_replicate, smul_eq_mul]

/-- Exact characterization of `dftModHolds` on concatenated `R` input buses and `R` output buses. -/
private lemma dftModHolds_concat {p R wIn wOut ω scale : ℕ}
    (xBus yBus : ℕ → List ℕ)
    (hx : ∀ j < R, (xBus j).length = wIn)
    (hy : ∀ k < R, (yBus k).length = wOut)
    (val : ℕ → Bool) :
    let wires := (List.range R).flatMap xBus ++ (List.range R).flatMap yBus
    dftModHolds p R wIn wOut ω scale (wires.map val) ↔
      ∀ k : Fin R,
        busVal (yBus k.val) val < p ∧
        busVal (yBus k.val) val =
          (scale * ∑ j : Fin R, busVal (xBus j.val) val * ω ^ (j.val * k.val)) % p := by
  dsimp only
  set xAll := (List.range R).flatMap xBus
  set yAll := (List.range R).flatMap yBus
  have hxLen : xAll.length = R * wIn := flatMap_fixed_length R wIn xBus hx
  have hyLen : yAll.length = R * wOut := flatMap_fixed_length R wOut yBus hy
  have htake : ((xAll ++ yAll).map val).take (R * wIn) = xAll.map val := by
    rw [List.map_append, List.take_append_of_le_length (by simp [hxLen]),
        show R * wIn = (xAll.map val).length by simp [hxLen], List.take_length]
  have hdrop : ((xAll ++ yAll).map val).drop (R * wIn) = yAll.map val := by
    rw [List.map_append, List.drop_append_of_le_length (by simp [hxLen])]
    simp [hxLen]
  have hgetX : ∀ j : Fin R,
      (extractWords R wIn (xAll.map val)).getD j.val 0 = busVal (xBus j.val) val := by
    intro j
    unfold extractWords busVal
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
    have hmap : xAll.map val = (List.range R).flatMap (fun i => (xBus i).map val) := by
      simp [xAll, List.map_flatMap]
    rw [hmap, drop_take_flatMap_fixed (fun i => (xBus i).map val) (fun i hi => by simp [hx i hi]) j.val j.isLt]
  have hgetY : ∀ k : Fin R,
      (extractWords R wOut (yAll.map val)).getD k.val 0 = busVal (yBus k.val) val := by
    intro k
    unfold extractWords busVal
    rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_map, List.getElem_range]
    have hmap : yAll.map val = (List.range R).flatMap (fun i => (yBus i).map val) := by
      simp [yAll, List.map_flatMap]
    rw [hmap, drop_take_flatMap_fixed (fun i => (yBus i).map val) (fun i hi => by simp [hy i hi]) k.val k.isLt]
  unfold dftModHolds
  rw [htake, hdrop]
  have hlenTot : ((xAll ++ yAll).map val).length = R * wIn + R * wOut := by
    simp [hxLen, hyLen]
  simp only [hlenTot, true_and, hgetX, hgetY]

/-- Helper: attach a `dftModEq` gate allocating `R` fresh `wOut`-bit output buses whose values are
uniquely determined modulo prime `p` (`p ≤ 2 ^ wOut`). -/
def allocDftLayer (p R wIn wOut ω scale : ℕ) (s : CircuitState)
    (xBus : ℕ → List ℕ) (hxLen : ∀ j < R, (xBus j).length = wIn)
    (hxBnd : ∀ j < R, ∀ w ∈ xBus j, w < s.nWires) :
    (ℕ → List ℕ) × CircuitState :=
  let yFlat := (s.allocBus (R * wOut)).1
  let s1 := (s.allocBus (R * wOut)).2
  let yBus : ℕ → List ℕ := fun k => (yFlat.drop (k * wOut)).take wOut
  let xFlat := (List.range R).flatMap xBus
  have hxFlatLen : xFlat.length = R * wIn := flatMap_fixed_length R wIn xBus hxLen
  have hyFlatLen : yFlat.length = R * wOut := allocBus_length (R * wOut) s
  let s2 := s1.addGate ⟨.dftModEq p R wIn wOut ω scale, xFlat ++ yFlat⟩
    (by simp [GateKind.arity, hxFlatLen, hyFlatLen])
    (by
      intro w hw
      rw [List.mem_append] at hw
      rcases hw with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨j, hj, hwj⟩
        exact lt_of_lt_of_le (hxBnd j (List.mem_range.mp hj) w hwj) (Nat.le_add_right _ _)
      · exact (allocBus_bounds (R * wOut) s w h2).2)
  (yBus, s2)

lemma yFlat_eq_flatMap_chunks (s : CircuitState) (R w : ℕ) :
    let yFlat := (s.allocBus (R * w)).1
    let yBus : ℕ → List ℕ := fun k => (yFlat.drop (k * w)).take w
    (∀ k < R, (yBus k).length = w) ∧
    (List.range R).flatMap yBus = yFlat ∧
    (∀ k < R, ∀ u ∈ yBus k, s.nWires ≤ u ∧ u < s.nWires + R * w) := by
  dsimp only
  set yFlat := (s.allocBus (R * w)).1
  have hlenF : yFlat.length = R * w := allocBus_length (R * w) s
  have hchunk : ∀ k < R, ((yFlat.drop (k * w)).take w).length = w := by
    intro k hk
    rw [List.length_take, List.length_drop, hlenF]
    have : k * w + w ≤ R * w := by
      calc k * w + w = (k + 1) * w := by ring
        _ ≤ R * w := Nat.mul_le_mul_right w hk
    omega
  refine ⟨hchunk, ?_, ?_⟩
  · apply List.ext_getElem
    · rw [flatMap_fixed_length R w _ hchunk, hlenF]
    · intro i hi1 hi2
      rw [hlenF] at hi2
      have hw : 0 < w :=
        Nat.pos_of_ne_zero (fun hw0 => by rw [hw0, mul_zero] at hi2; exact Nat.not_lt_zero _ hi2)
      set k := i / w
      set r := i % w
      have hk : k < R := (Nat.div_lt_iff_lt_mul hw).mpr hi2
      have hr : r < w := Nat.mod_lt i hw
      have hi_eq : i = k * w + r := by rw [mul_comm]; exact (Nat.div_add_mod i w).symm
      have h1 : (((List.range R).flatMap (fun k => (yFlat.drop (k * w)).take w)).drop (k * w)).take w =
          (yFlat.drop (k * w)).take w :=
        drop_take_flatMap_fixed _ hchunk k hk
      have hget := congrArg (fun l => l[r]?) h1
      simp only [List.getElem?_take, List.getElem?_drop, ite_eq_left hr] at hget
      have hlt1 : k * w + r < ((List.range R).flatMap (fun k => (yFlat.drop (k * w)).take w)).length := by
        rwa [← hi_eq]
      have hlt2 : k * w + r < yFlat.length := by rwa [← hi_eq, hlenF]
      simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
      simpa [hi_eq] using hget
  · intro k hk u hu
    have huF : u ∈ yFlat := List.mem_of_mem_drop (List.mem_of_mem_take hu)
    exact allocBus_bounds (R * w) s u huF

lemma allocDftLayer_spec {p R wIn wOut ω scale : ℕ}
    (hp : 0 < p) (hpw : p ≤ 2 ^ wOut)
    (s : CircuitState) (xBus : ℕ → List ℕ)
    (hxLen : ∀ j < R, (xBus j).length = wIn)
    (hxBnd : ∀ j < R, ∀ w ∈ xBus j, w < s.nWires) :
    let res := allocDftLayer p R wIn wOut ω scale s xBus hxLen hxBnd
    (∀ k < R, (res.1 k).length = wOut) ∧
    (∀ k < R, ∀ w ∈ res.1 k, w < res.2.nWires) ∧
    res.2.edgeCount = s.edgeCount + (R * wIn + R * wOut) ∧
    res.2.maxGateArity ≤ max s.maxGateArity (R * wIn + R * wOut) ∧
    s.nWires ≤ res.2.nWires ∧
    ∃ gs, res.2.gates = s.gates ++ gs ∧
      (∀ g ∈ gs, g.kind.isIndicator = true) ∧
      (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
      (∀ val, GatesSat gs val →
        ∀ k : Fin R, busVal (res.1 k.val) val < p ∧
          busVal (res.1 k.val) val =
            (scale * ∑ j : Fin R, busVal (xBus j.val) val * ω ^ (j.val * k.val)) % p) ∧
      (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
        ∀ i < res.2.nWires, v₁ i = v₂ i) := by
  dsimp only [allocDftLayer]
  have hy := yFlat_eq_flatMap_chunks s R wOut
  set yFlat := (s.allocBus (R * wOut)).1
  set s1 := (s.allocBus (R * wOut)).2
  set yBus : ℕ → List ℕ := fun k => (yFlat.drop (k * wOut)).take wOut
  set xFlat := (List.range R).flatMap xBus
  set g0 : GateSpec := ⟨.dftModEq p R wIn wOut ω scale, xFlat ++ yFlat⟩
  have hxFlatLen : xFlat.length = R * wIn := flatMap_fixed_length R wIn xBus hxLen
  have hyFlatLen : yFlat.length = R * wOut := allocBus_length (R * wOut) s
  have hsat_iff : ∀ val, GatesSat [g0] val ↔
      ∀ k : Fin R, busVal (yBus k.val) val < p ∧
        busVal (yBus k.val) val =
          (scale * ∑ j : Fin R, busVal (xBus j.val) val * ω ^ (j.val * k.val)) % p := by
    intro val
    simp only [GatesSat, List.mem_singleton, forall_eq, g0, gatePred]
    rw [← hy.2.1]
    exact dftModHolds_concat xBus yBus hxLen hy.1 val
  refine ⟨hy.1, fun k hk w hw => (hy.2.2 k hk w hw).2, ?_, ?_, Nat.le_add_right _ _,
    [g0], rfl, fun g hg => by rw [List.mem_singleton] at hg; subst hg; rfl, ?_, ?_, ?_⟩
  · simp only [addGate, edgeCount, allocBus, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append,
      List.length_map, List.length_range, add_zero]
    rw [flatMap_fixed_length R wIn xBus hxLen]
  · apply addGate_maxGateArity_le _ _ _ _ (by rw [allocBus_maxGateArity]; exact le_max_left _ _)
    change (xFlat ++ yFlat).length ≤ max s.maxGateArity (R * wIn + R * wOut)
    rw [List.length_append, hxFlatLen, hyFlatLen]; exact le_max_right _ _
  · intro val
    let target : ℕ → ℕ := fun k =>
      (scale * ∑ j : Fin R, busVal (xBus j.val) val * ω ^ (j.val * k)) % p
    let val' : ℕ → Bool := fun i =>
      if i < s.nWires then val i
      else if wOut = 0 then false
      else (target ((i - s.nWires) / wOut)).testBit ((i - s.nWires) % wOut)
    have hval'_old : ∀ i < s.nWires, val' i = val i := fun i hi => by simp [val', hi]
    refine ⟨val', hval'_old, ?_⟩
    rw [hsat_iff]
    intro k
    have hx_agree : ∀ j : Fin R, busVal (xBus j.val) val' = busVal (xBus j.val) val :=
      fun j => busVal_congr (fun w hw => hval'_old w (hxBnd j.val j.isLt w hw))
    simp_rw [hx_agree]
    have hlt_p : target k.val < p := Nat.mod_lt _ hp
    have hlt_2w : target k.val < 2 ^ wOut := lt_of_lt_of_le hlt_p hpw
    have hy_val : busVal (yBus k.val) val' = target k.val := by
      have hmap : (yBus k.val).map val' = (List.range wOut).map (fun r => (target k.val).testBit r) := by
        have hyk_len : (yBus k.val).length = wOut := hy.1 k.val k.isLt
        apply List.ext_getElem
        · simp [hyk_len]
        · intro r hr1 hr2
          have hr : r < wOut := by simpa [hyk_len] using hr1
          have hwOut_pos : 0 < wOut := by omega
          have hwOut_ne : wOut ≠ 0 := by omega
          simp only [List.getElem_map, List.getElem_range]
          have hget : (yBus k.val)[r]'(by rw [hy.1 k.val k.isLt]; exact hr) = s.nWires + (k.val * wOut + r) := by
            have hk_lt : k.val * wOut + r < R * wOut := by
              calc k.val * wOut + r < k.val * wOut + wOut := by omega
                _ = (k.val + 1) * wOut := by ring
                _ ≤ R * wOut := Nat.mul_le_mul_right wOut k.isLt
            simp only [yBus, List.getElem_take, List.getElem_drop]
            exact allocBus_getElem (R * wOut) s (k.val * wOut + r) hk_lt
          rw [hget]
          simp only [val', show ¬ (s.nWires + (k.val * wOut + r) < s.nWires) by omega,
            ite_eq_right hwOut_ne, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [mul_comm k.val wOut, Nat.mul_add_div hwOut_pos, Nat.div_eq_of_lt hr, add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      unfold busVal; rw [hmap]; exact bitsToNatList_of_testBit wOut (target k.val) hlt_2w
    rw [hy_val]
    exact ⟨hlt_p, rfl⟩
  · intro val hsat; exact (hsat_iff val).mp hsat
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    by_cases h0 : i < s.nWires
    · exact heq i h0
    · have h1 := (hsat_iff v₁).mp hsat1
      have h2 := (hsat_iff v₂).mp hsat2
      have hi_lt : i - s.nWires < R * wOut := by change i < s.nWires + R * wOut at hi; omega
      have hwOut_pos : 0 < wOut :=
        Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hi_lt; exact Nat.not_lt_zero _ hi_lt)
      set k := (i - s.nWires) / wOut
      set r := (i - s.nWires) % wOut
      have hk : k < R := (Nat.div_lt_iff_lt_mul hwOut_pos).mpr hi_lt
      have hr : r < wOut := Nat.mod_lt _ hwOut_pos
      have hi_eq : i = (yBus k)[r]'(by rw [hy.1 k hk]; exact hr) := by
        simp only [yBus, List.getElem_take, List.getElem_drop]
        have hk_lt : k * wOut + r < R * wOut := by
          have : k * wOut + r = i - s.nWires := by rw [mul_comm]; exact Nat.div_add_mod _ _
          omega
        rw [allocBus_getElem (R * wOut) s (k * wOut + r) hk_lt]
        have : k * wOut + r = i - s.nWires := by rw [mul_comm]; exact Nat.div_add_mod _ _
        omega
      have hx_agree : ∀ j : Fin R, busVal (xBus j.val) v₁ = busVal (xBus j.val) v₂ :=
        fun j => busVal_congr (fun w hw => heq w (hxBnd j.val j.isLt w hw))
      have hy_eq : busVal (yBus k) v₁ = busVal (yBus k) v₂ := by
        rw [(h1 ⟨k, hk⟩).2, (h2 ⟨k, hk⟩).2]
        simp_rw [hx_agree]
      rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hy_eq
      have hbits := bitsToNat_injective (yBus k).length hy_eq
      have hbit := congrFun hbits ⟨r, by rw [hy.1 k hk]; exact hr⟩
      rw [hi_eq]
      simpa [List.get_eq_getElem] using hbit


/-! ### 4.3 Six-Layer Cooley–Tukey Linear-Edge FFT Multiplication Gadget (`fftMulGadget`) -/

/-- Clean structurally-recursive builder for looping `k` independent `dftModEq` layers.
Only minimal wire-shape invariants are carried in the `def`; semantics, edge count, and arity
are proved separately in opaque `dftLoopAux_spec`. -/
def dftLoopAux (p R_inner wIn wOut ω scale : ℕ)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState) :
    (k : ℕ) →
    (hInLen : ∀ o < k, ∀ i < R_inner, (inBus o i).length = wIn) →
    (hInBnd : ∀ o < k, ∀ i < R_inner, ∀ u ∈ inBus o i, u < s.nWires) →
    { res : (ℕ → ℕ → List ℕ) × CircuitState //
      s.nWires ≤ res.2.nWires ∧
      (∀ o < k, ∀ j < R_inner, (res.1 o j).length = wOut) ∧
      (∀ o < k, ∀ j < R_inner, ∀ u ∈ res.1 o j, u < res.2.nWires) }
  | 0, _, _ =>
    ⟨(fun _ _ => [], s), le_rfl, (fun _ h => by omega), (fun _ h => by omega)⟩
  | k + 1, hInLen, hInBnd =>
    let prev := dftLoopAux p R_inner wIn wOut ω scale inBus s k
      (fun o ho => hInLen o (Nat.lt_succ_of_lt ho))
      (fun o ho => hInBnd o (Nat.lt_succ_of_lt ho))
    let s1 := prev.val.2
    have hs01 : s.nWires ≤ s1.nWires := prev.property.1
    let step := allocDftLayer p R_inner wIn wOut ω scale s1 (inBus k)
      (hInLen k (Nat.lt_succ_self k))
      (fun i hi u hu => lt_of_lt_of_le (hInBnd k (Nat.lt_succ_self k) i hi u hu) hs01)
    let outBus : ℕ → ℕ → List ℕ := fun o j => if o = k then step.1 j else prev.val.1 o j
    ⟨(outBus, step.2), by
      have hstep_len : ∀ j < R_inner, (step.1 j).length = wOut :=
        (yFlat_eq_flatMap_chunks s1 R_inner wOut).1
      have hstep_bnd : ∀ j < R_inner, ∀ u ∈ step.1 j, u < step.2.nWires :=
        fun j hj u hu => (yFlat_eq_flatMap_chunks s1 R_inner wOut).2.2 j hj u hu |>.2
      have hs12 : s1.nWires ≤ step.2.nWires := Nat.le_add_right _ _
      refine ⟨le_trans hs01 hs12, ?_, ?_⟩
      · intro o ho j hj
        by_cases hok : o = k
        · simp [outBus, hok, hstep_len j hj]
        · simp [outBus, hok, prev.property.2.1 o (by omega) j hj]
      · intro o ho j hj u hu
        by_cases hok : o = k
        · simp only [outBus, ite_eq_left hok] at hu; exact hstep_bnd j hj u hu
        · simp only [outBus, ite_eq_right hok] at hu
          exact lt_of_lt_of_le (prev.property.2.2 o (by omega) j hj u hu) hs12⟩

theorem dftLoopAux_spec (p R_inner wIn wOut ω scale : ℕ)
    (inBus : ℕ → ℕ → List ℕ) (s : CircuitState) (k : ℕ)
    (hInLen : ∀ o < k, ∀ i < R_inner, (inBus o i).length = wIn)
    (hInBnd : ∀ o < k, ∀ i < R_inner, ∀ u ∈ inBus o i, u < s.nWires) :
    let res := (dftLoopAux p R_inner wIn wOut ω scale inBus s k hInLen hInBnd).val
    res.2.edgeCount = s.edgeCount + k * (R_inner * wIn + R_inner * wOut) ∧
    res.2.maxGateArity ≤ max s.maxGateArity (R_inner * wIn + R_inner * wOut) ∧
    (0 < p → p ≤ 2 ^ wOut →
      ∃ gs, res.2.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val →
          ∀ (o : ℕ) (_ho : o < k) (j : Fin R_inner),
            busVal (res.1 o j.val) val < p ∧
            busVal (res.1 o j.val) val =
              (scale * ∑ i : Fin R_inner, busVal (inBus o i.val) val * ω ^ (i.val * j.val)) % p) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.2.nWires, v₁ i = v₂ i)) := by
  induction k with
  | zero =>
    refine ⟨by simp [dftLoopAux], by simp [dftLoopAux], fun _ _ => ⟨[], by simp [dftLoopAux],
      (fun _ h => by cases h), (fun val => ⟨val, fun _ _ => rfl, fun _ h => by cases h⟩),
      (fun _ _ _ h => by omega), (fun v₁ v₂ heq _ _ i hi => heq i hi)⟩⟩
  | succ k ih =>
    have ih' := ih (fun o ho => hInLen o (Nat.lt_succ_of_lt ho)) (fun o ho => hInBnd o (Nat.lt_succ_of_lt ho))
    dsimp only [dftLoopAux]
    set prev := dftLoopAux p R_inner wIn wOut ω scale inBus s k
      (fun o ho => hInLen o (Nat.lt_succ_of_lt ho)) (fun o ho => hInBnd o (Nat.lt_succ_of_lt ho))
    set s1 := prev.val.2
    have hs01 : s.nWires ≤ s1.nWires := prev.property.1
    set step := allocDftLayer p R_inner wIn wOut ω scale s1 (inBus k)
      (hInLen k (Nat.lt_succ_self k))
      (fun i hi u hu => lt_of_lt_of_le (hInBnd k (Nat.lt_succ_self k) i hi u hu) hs01)
    have hstep_edge : step.2.edgeCount = s1.edgeCount + (R_inner * wIn + R_inner * wOut) := by
      simp only [step, allocDftLayer, addGate, edgeCount, allocBus, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append,
        flatMap_fixed_length R_inner wIn (inBus k) (hInLen k (Nat.lt_succ_self k)),
        List.length_map, List.length_range, add_zero]
    have hstep_arity : step.2.maxGateArity ≤ max s1.maxGateArity (R_inner * wIn + R_inner * wOut) := by
      dsimp only [step, allocDftLayer]
      apply addGate_maxGateArity_le _ _ _ _ (by rw [allocBus_maxGateArity]; exact le_max_left _ _)
      simp only [List.length_append,
        flatMap_fixed_length R_inner wIn (inBus k) (hInLen k (Nat.lt_succ_self k)),
        allocBus_length, le_max_right]
    refine ⟨by rw [hstep_edge, ih'.1]; ring,
      le_trans hstep_arity (max_le ih'.2.1 (le_max_right _ _)), ?_⟩
    intro hp hpw
    obtain ⟨g1, hg1, hind1, hex1, hval1, huniq1⟩ := ih'.2.2 hp hpw
    have hs := allocDftLayer_spec (p := p) (R := R_inner) (wIn := wIn) (wOut := wOut)
      (ω := ω) (scale := scale) hp hpw s1 (inBus k) (hInLen k (Nat.lt_succ_self k))
      (fun i hi u hu => lt_of_lt_of_le (hInBnd k (Nat.lt_succ_self k) i hi u hu) hs01)
    obtain ⟨g2, hg2, hind2, hex2, hval2, huniq2⟩ := hs.2.2.2.2.2
    refine ⟨g1 ++ g2, by rw [hg2, hg1, List.append_assoc], ?_, ?_, ?_, ?_⟩
    · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
    · intro val
      obtain ⟨v1, hv1_eq, hv1_sat⟩ := hex1 val
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := hex2 v1
      refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi), ?_⟩
      rw [gatesSat_append]
      refine ⟨fun g hg => ?_, hv2_sat⟩
      have hmap : g.wires.map v2 = g.wires.map v1 :=
        List.map_congr_left (fun u hu => hv2_eq u (s1.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) u hu))
      rw [hmap]; exact hv1_sat g hg
    · intro val hsat o ho j
      rw [gatesSat_append] at hsat
      by_cases hok : o = k
      · subst hok; simpa using hval2 val hsat.2 j
      · simp only [ite_eq_right hok]; exact hval1 val hsat.1 o (by omega) j
    · intro v₁ v₂ heq hsat1 hsat2 i hi
      rw [gatesSat_append] at hsat1 hsat2
      exact huniq2 v₁ v₂ (huniq1 v₁ v₂ heq hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi

/-- Helper: structurally-recursive loop of `k` pointwise twiddle scalings. -/
def twiddleLoopAux (p R₁ R₂ w : ℕ) (twiddle : ℕ → ℕ → ℕ)
    (inBus : ℕ → ℕ → List ℕ)
    (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (s : CircuitState)
    (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires) :
    (k : ℕ) → (hk : k ≤ R₁ * R₂) →
    { res : (ℕ → ℕ → List ℕ) × CircuitState //
      s.nWires ≤ res.2.nWires ∧
      (∀ k₁ < R₁, ∀ j₂ < R₂, k₁ * R₂ + j₂ < k → (res.1 k₁ j₂).length = w) ∧
      (∀ k₁ < R₁, ∀ j₂ < R₂, k₁ * R₂ + j₂ < k → ∀ u ∈ res.1 k₁ j₂, u < res.2.nWires) }
  | 0, _ =>
    ⟨(fun _ _ => [], s), le_rfl, (fun _ _ _ _ h => by omega), (fun _ _ _ _ h => by omega)⟩
  | k + 1, hk =>
    let prev := twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd k (by omega)
    let s1 := prev.val.2
    have hs01 : s.nWires ≤ s1.nWires := prev.property.1
    have hR₂pos : 0 < R₂ := by
      by_contra h0; have : R₂ = 0 := by omega
      rw [this, mul_zero] at hk; omega
    let k₁₀ := k / R₂
    let j₂₀ := k % R₂
    have hk₁₀ : k₁₀ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hj₂₀ : j₂₀ < R₂ := Nat.mod_lt k hR₂pos
    let step := allocDftLayer p 1 w w 1 (twiddle k₁₀ j₂₀) s1 (fun _ => inBus k₁₀ j₂₀)
      (fun _ _ => hInLen k₁₀ hk₁₀ j₂₀ hj₂₀)
      (fun _ _ u hu => lt_of_lt_of_le (hInBnd k₁₀ hk₁₀ j₂₀ hj₂₀ u hu) hs01)
    let outBus : ℕ → ℕ → List ℕ := fun a b => if a = k₁₀ ∧ b = j₂₀ then step.1 0 else prev.val.1 a b
    ⟨(outBus, step.2), by
      have hstep_len : (step.1 0).length = w := (yFlat_eq_flatMap_chunks s1 1 w).1 0 (by omega)
      have hstep_bnd : ∀ u ∈ step.1 0, u < step.2.nWires :=
        fun u hu => ((yFlat_eq_flatMap_chunks s1 1 w).2.2 0 (by omega) u hu).2
      have hs12 : s1.nWires ≤ step.2.nWires := Nat.le_add_right _ _
      have hidx_eq : ∀ a b, b < R₂ → (a = k₁₀ ∧ b = j₂₀ ↔ a * R₂ + b = k) := by
        intro a b hb
        constructor
        · rintro ⟨rfl, rfl⟩; dsimp [k₁₀, j₂₀]; rw [mul_comm]; exact Nat.div_add_mod k R₂
        · intro h
          have hdiv := congrArg (· / R₂) h
          have hmod := congrArg (· % R₂) h
          rw [mul_comm a R₂, Nat.mul_add_div hR₂pos, Nat.div_eq_of_lt hb, add_zero] at hdiv
          rw [mul_comm a R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hmod
          exact ⟨hdiv, hmod⟩
      refine ⟨le_trans hs01 hs12, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hcur : a = k₁₀ ∧ b = j₂₀
        · simp [outBus, hcur, hstep_len]
        · have hlt : a * R₂ + b < k := by
            have hne : a * R₂ + b ≠ k := fun h => hcur ((hidx_eq a b hb).mpr h)
            omega
          simp [outBus, hcur, prev.property.2.1 a ha b hb hlt]
      · intro a ha b hb hab u hu
        by_cases hcur : a = k₁₀ ∧ b = j₂₀
        · simp only [outBus, ite_eq_left hcur] at hu; exact hstep_bnd u hu
        · have hlt : a * R₂ + b < k := by
            have hne : a * R₂ + b ≠ k := fun h => hcur ((hidx_eq a b hb).mpr h)
            omega
          simp only [outBus, ite_eq_right hcur] at hu
          exact lt_of_lt_of_le (prev.property.2.2 a ha b hb hlt u hu) hs12⟩

theorem twiddleLoopAux_spec (p R₁ R₂ w : ℕ) (twiddle : ℕ → ℕ → ℕ)
    (inBus : ℕ → ℕ → List ℕ)
    (hInLen : ∀ k₁ < R₁, ∀ j₂ < R₂, (inBus k₁ j₂).length = w)
    (s : CircuitState)
    (hInBnd : ∀ k₁ < R₁, ∀ j₂ < R₂, ∀ u ∈ inBus k₁ j₂, u < s.nWires)
    (k : ℕ) (hk : k ≤ R₁ * R₂) :
    let res := (twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd k hk).val
    res.2.edgeCount = s.edgeCount + k * (2 * w) ∧
    res.2.maxGateArity ≤ max s.maxGateArity (2 * w) ∧
    (0 < p → p ≤ 2 ^ w → 0 < R₂ →
      ∃ gs, res.2.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool, ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val →
          ∀ k₁ < R₁, ∀ j₂ < R₂, k₁ * R₂ + j₂ < k →
            busVal (res.1 k₁ j₂) val < p ∧
            busVal (res.1 k₁ j₂) val = (twiddle k₁ j₂ * busVal (inBus k₁ j₂) val) % p) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.2.nWires, v₁ i = v₂ i)) := by
  induction k with
  | zero =>
    refine ⟨by simp [twiddleLoopAux], by simp [twiddleLoopAux], fun _ _ _ => ⟨[], by simp [twiddleLoopAux],
      (fun _ h => by cases h), (fun val => ⟨val, fun _ _ => rfl, fun _ h => by cases h⟩),
      (fun _ _ _ _ _ _ h => by omega), (fun v₁ v₂ heq _ _ i hi => heq i hi)⟩⟩
  | succ k ih =>
    have ih' := ih (by omega)
    dsimp only [twiddleLoopAux]
    set prev := twiddleLoopAux p R₁ R₂ w twiddle inBus hInLen s hInBnd k (by omega)
    set s1 := prev.val.2
    have hs01 : s.nWires ≤ s1.nWires := prev.property.1
    have hR₂pos : 0 < R₂ := by
      by_contra h0; have : R₂ = 0 := by omega
      rw [this, mul_zero] at hk; omega
    set k₁₀ := k / R₂
    set j₂₀ := k % R₂
    have hk₁₀ : k₁₀ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hj₂₀ : j₂₀ < R₂ := Nat.mod_lt k hR₂pos
    set step := allocDftLayer p 1 w w 1 (twiddle k₁₀ j₂₀) s1 (fun _ => inBus k₁₀ j₂₀)
      (fun _ _ => hInLen k₁₀ hk₁₀ j₂₀ hj₂₀)
      (fun _ _ u hu => lt_of_lt_of_le (hInBnd k₁₀ hk₁₀ j₂₀ hj₂₀ u hu) hs01)
    have hstep_edge : step.2.edgeCount = s1.edgeCount + 2 * w := by
      simp only [step, allocDftLayer, addGate, edgeCount, allocBus, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append,
        flatMap_fixed_length 1 w (fun _ => inBus k₁₀ j₂₀) (fun _ _ => hInLen k₁₀ hk₁₀ j₂₀ hj₂₀),
        List.length_map, List.length_range, add_zero]; ring
    have hstep_arity : step.2.maxGateArity ≤ max s1.maxGateArity (2 * w) := by
      dsimp only [step, allocDftLayer]
      apply addGate_maxGateArity_le _ _ _ _ (by rw [allocBus_maxGateArity]; exact le_max_left _ _)
      have hlen : ((List.range 1).flatMap (fun _ => inBus k₁₀ j₂₀) ++ (s1.allocBus (1 * w)).1).length = 2 * w := by
        simp [hInLen k₁₀ hk₁₀ j₂₀ hj₂₀, allocBus_length]; ring
      change ((List.range 1).flatMap (fun _ => inBus k₁₀ j₂₀) ++ (s1.allocBus (1 * w)).1).length ≤ _
      rw [hlen]; exact le_max_right _ _
    have hidx_eq : ∀ a b, b < R₂ → (a = k₁₀ ∧ b = j₂₀ ↔ a * R₂ + b = k) := by
      intro a b hb
      constructor
      · rintro ⟨rfl, rfl⟩; dsimp [k₁₀, j₂₀]; rw [mul_comm]; exact Nat.div_add_mod k R₂
      · intro h
        have hdiv := congrArg (· / R₂) h
        have hmod := congrArg (· % R₂) h
        rw [mul_comm a R₂, Nat.mul_add_div hR₂pos, Nat.div_eq_of_lt hb, add_zero] at hdiv
        rw [mul_comm a R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hmod
        exact ⟨hdiv, hmod⟩
    refine ⟨by rw [hstep_edge, ih'.1]; ring,
      le_trans hstep_arity (max_le ih'.2.1 (le_max_right _ _)), ?_⟩
    intro hp hpw _
    obtain ⟨g1, hg1, hind1, hex1, hval1, huniq1⟩ := ih'.2.2 hp hpw hR₂pos
    have hs := allocDftLayer_spec (p := p) (R := 1) (wIn := w) (wOut := w) (ω := 1)
      (scale := twiddle k₁₀ j₂₀) hp hpw s1 (fun _ => inBus k₁₀ j₂₀)
      (fun _ _ => hInLen k₁₀ hk₁₀ j₂₀ hj₂₀)
      (fun _ _ u hu => lt_of_lt_of_le (hInBnd k₁₀ hk₁₀ j₂₀ hj₂₀ u hu) hs01)
    obtain ⟨g2, hg2, hind2, hex2, hval2, huniq2⟩ := hs.2.2.2.2.2
    refine ⟨g1 ++ g2, by rw [hg2, hg1, List.append_assoc], ?_, ?_, ?_, ?_⟩
    · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
    · intro val
      obtain ⟨v1, hv1_eq, hv1_sat⟩ := hex1 val
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := hex2 v1
      refine ⟨v2, fun i hi => (hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi), ?_⟩
      rw [gatesSat_append]
      refine ⟨fun g hg => ?_, hv2_sat⟩
      have hmap : g.wires.map v2 = g.wires.map v1 :=
        List.map_congr_left (fun u hu => hv2_eq u (s1.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) u hu))
      rw [hmap]; exact hv1_sat g hg
    · intro val hsat a ha b hb hab
      rw [gatesSat_append] at hsat
      by_cases hcur : a = k₁₀ ∧ b = j₂₀
      · rcases hcur with ⟨rfl, rfl⟩
        simpa [k₁₀, j₂₀, step] using hval2 val hsat.2 0
      · have hlt : a * R₂ + b < k := by
          have hne : a * R₂ + b ≠ k := fun h => hcur ((hidx_eq a b hb).mpr h)
          omega
        simp only [show ¬(a = k / R₂ ∧ b = k % R₂) from hcur, ↓reduceIte]
        exact hval1 val hsat.1 a ha b hb hlt
    · intro v₁ v₂ heq hsat1 hsat2 i hi
      rw [gatesSat_append] at hsat1 hsat2
      exact huniq2 v₁ v₂ (huniq1 v₁ v₂ heq hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi

/-- Helper: structurally-recursive loop of `k` pointwise modular multiplications `mulModEq p w`. -/
def pointwiseMulLoopAux (p R₁ R₂ w : ℕ)
    (aBus bBus : ℕ → ℕ → List ℕ)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (s : CircuitState)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires) :
    (k : ℕ) → (hk : k ≤ R₁ * R₂) →
    { res : (ℕ → ℕ → List ℕ) × CircuitState //
      s.nWires ≤ res.2.nWires ∧
      (∀ k₁ < R₁, ∀ k₂ < R₂, k₁ * R₂ + k₂ < k → (res.1 k₁ k₂).length = w) ∧
      (∀ k₁ < R₁, ∀ k₂ < R₂, k₁ * R₂ + k₂ < k → ∀ u ∈ res.1 k₁ k₂, u < res.2.nWires) }
  | 0, _ =>
    ⟨(fun _ _ => [], s), le_rfl, (fun _ _ _ _ h => by omega), (fun _ _ _ _ h => by omega)⟩
  | k + 1, hk =>
    let prev := pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k (by omega)
    let s1 := prev.val.2
    have hs01 : s.nWires ≤ s1.nWires := prev.property.1
    have hR₂pos : 0 < R₂ := by
      by_contra h0; have : R₂ = 0 := by omega
      rw [this, mul_zero] at hk; omega
    let k₁₀ := k / R₂
    let k₂₀ := k % R₂
    have hk₁₀ : k₁₀ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hk₂₀ : k₂₀ < R₂ := Nat.mod_lt k hR₂pos
    let cBus := (s1.allocBus w).1
    let s2 := (s1.allocBus w).2
    let wires := aBus k₁₀ k₂₀ ++ bBus k₁₀ k₂₀ ++ cBus
    let s3 := s2.addGate ⟨.mulModEq p w, wires⟩
      (by simp [wires, cBus, GateKind.arity, haLen k₁₀ hk₁₀ k₂₀ hk₂₀, hbLen k₁₀ hk₁₀ k₂₀ hk₂₀, allocBus_length]; ring)
      (by
        intro u hu
        simp only [wires, List.mem_append] at hu
        rcases hu with (h1 | h2) | h3
        · exact lt_of_lt_of_le (haBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u h1) (le_trans hs01 (Nat.le_add_right _ _))
        · exact lt_of_lt_of_le (hbBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u h2) (le_trans hs01 (Nat.le_add_right _ _))
        · exact (allocBus_bounds w s1 u h3).2)
    let outBus : ℕ → ℕ → List ℕ := fun a b => if a = k₁₀ ∧ b = k₂₀ then cBus else prev.val.1 a b
    ⟨(outBus, s3), by
      have hcLen : cBus.length = w := allocBus_length w s1
      have hcBnd : ∀ u ∈ cBus, u < s3.nWires := fun u hu => (allocBus_bounds w s1 u hu).2
      have hs13 : s1.nWires ≤ s3.nWires := Nat.le_add_right _ _
      have hidx_eq : ∀ a b, b < R₂ → (a = k₁₀ ∧ b = k₂₀ ↔ a * R₂ + b = k) := by
        intro a b hb
        constructor
        · rintro ⟨rfl, rfl⟩; dsimp [k₁₀, k₂₀]; rw [mul_comm]; exact Nat.div_add_mod k R₂
        · intro h
          have hdiv := congrArg (· / R₂) h
          have hmod := congrArg (· % R₂) h
          rw [mul_comm a R₂, Nat.mul_add_div hR₂pos, Nat.div_eq_of_lt hb, add_zero] at hdiv
          rw [mul_comm a R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hmod
          exact ⟨hdiv, hmod⟩
      refine ⟨le_trans hs01 hs13, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hcur : a = k₁₀ ∧ b = k₂₀
        · simp [outBus, hcur, hcLen]
        · have hlt : a * R₂ + b < k := by
            have hne : a * R₂ + b ≠ k := fun h => hcur ((hidx_eq a b hb).mpr h)
            omega
          simp [outBus, hcur, prev.property.2.1 a ha b hb hlt]
      · intro a ha b hb hab u hu
        by_cases hcur : a = k₁₀ ∧ b = k₂₀
        · simp only [outBus, ite_eq_left hcur] at hu; exact hcBnd u hu
        · have hlt : a * R₂ + b < k := by
            have hne : a * R₂ + b ≠ k := fun h => hcur ((hidx_eq a b hb).mpr h)
            omega
          simp only [outBus, ite_eq_right hcur] at hu
          exact lt_of_lt_of_le (prev.property.2.2 a ha b hb hlt u hu) hs13⟩

theorem pointwiseMulLoopAux_spec (p R₁ R₂ w : ℕ)
    (aBus bBus : ℕ → ℕ → List ℕ)
    (haLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (aBus k₁ k₂).length = w)
    (hbLen : ∀ k₁ < R₁, ∀ k₂ < R₂, (bBus k₁ k₂).length = w)
    (s : CircuitState)
    (haBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ aBus k₁ k₂, u < s.nWires)
    (hbBnd : ∀ k₁ < R₁, ∀ k₂ < R₂, ∀ u ∈ bBus k₁ k₂, u < s.nWires)
    (k : ℕ) (hk : k ≤ R₁ * R₂) :
    let res := (pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k hk).val
    res.2.edgeCount = s.edgeCount + k * (3 * w) ∧
    res.2.maxGateArity ≤ max s.maxGateArity (3 * w) ∧
    (0 < p → p ≤ 2 ^ w → 0 < R₂ →
      ∃ gs, res.2.gates = s.gates ++ gs ∧
        (∀ g ∈ gs, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool,
          (∀ k₁ < R₁, ∀ k₂ < R₂, k₁ * R₂ + k₂ < k →
            busVal (aBus k₁ k₂) val < p ∧ busVal (bBus k₁ k₂) val < p) →
          ∃ val', (∀ i < s.nWires, val' i = val i) ∧ GatesSat gs val') ∧
        (∀ val, GatesSat gs val →
          ∀ k₁ < R₁, ∀ k₂ < R₂, k₁ * R₂ + k₂ < k →
            busVal (res.1 k₁ k₂) val < p ∧
            busVal (res.1 k₁ k₂) val = (busVal (aBus k₁ k₂) val * busVal (bBus k₁ k₂) val) % p) ∧
        (∀ v₁ v₂, (∀ i < s.nWires, v₁ i = v₂ i) → GatesSat gs v₁ → GatesSat gs v₂ →
          ∀ i < res.2.nWires, v₁ i = v₂ i)) := by
  induction k with
  | zero =>
    refine ⟨by simp [pointwiseMulLoopAux], by simp [pointwiseMulLoopAux], fun _ _ _ => ⟨[], by simp [pointwiseMulLoopAux],
      (fun _ h => by cases h), (fun val _ => ⟨val, fun _ _ => rfl, fun _ h => by cases h⟩),
      (fun _ _ _ _ _ _ h => by omega), (fun v₁ v₂ heq _ _ i hi => heq i hi)⟩⟩
  | succ k ih =>
    have ih' := ih (by omega)
    dsimp only [pointwiseMulLoopAux]
    set prev := pointwiseMulLoopAux p R₁ R₂ w aBus bBus haLen hbLen s haBnd hbBnd k (by omega)
    set s1 := prev.val.2
    have hs01 : s.nWires ≤ s1.nWires := prev.property.1
    have hR₂pos : 0 < R₂ := by
      by_contra h0; have : R₂ = 0 := by omega
      rw [this, mul_zero] at hk; omega
    set k₁₀ := k / R₂
    set k₂₀ := k % R₂
    have hk₁₀ : k₁₀ < R₁ := (Nat.div_lt_iff_lt_mul hR₂pos).mpr (by omega)
    have hk₂₀ : k₂₀ < R₂ := Nat.mod_lt k hR₂pos
    set cBus := (s1.allocBus w).1
    set s2 := (s1.allocBus w).2
    set wires := aBus k₁₀ k₂₀ ++ bBus k₁₀ k₂₀ ++ cBus
    have hcLen : cBus.length = w := allocBus_length w s1
    have hlw : wires.length = 3 * w := by
      simp [wires, haLen k₁₀ hk₁₀ k₂₀ hk₂₀, hbLen k₁₀ hk₁₀ k₂₀ hk₂₀, hcLen]; ring
    have hidx_eq : ∀ a b, b < R₂ → (a = k₁₀ ∧ b = k₂₀ ↔ a * R₂ + b = k) := by
      intro a b hb
      constructor
      · rintro ⟨rfl, rfl⟩; dsimp [k₁₀, k₂₀]; rw [mul_comm]; exact Nat.div_add_mod k R₂
      · intro h
        have hdiv := congrArg (· / R₂) h
        have hmod := congrArg (· % R₂) h
        rw [mul_comm a R₂, Nat.mul_add_div hR₂pos, Nat.div_eq_of_lt hb, add_zero] at hdiv
        rw [mul_comm a R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hmod
        exact ⟨hdiv, hmod⟩
    have hpred : ∀ val, gatePred (.mulModEq p w) (wires.map val) ↔
        busVal (aBus k₁₀ k₂₀) val < p ∧ busVal (bBus k₁₀ k₂₀) val < p ∧
        busVal cBus val < p ∧
        (busVal (aBus k₁₀ k₂₀) val * busVal (bBus k₁₀ k₂₀) val) % p = busVal cBus val := by
      intro val
      have hLa := haLen k₁₀ hk₁₀ k₂₀ hk₂₀
      have hLb := hbLen k₁₀ hk₁₀ k₂₀ hk₂₀
      have htake : (wires.map val).take w = (aBus k₁₀ k₂₀).map val := by
        have hlen1 : ((aBus k₁₀ k₂₀).map val).length = w := by rw [List.length_map, hLa]
        change ((aBus k₁₀ k₂₀ ++ bBus k₁₀ k₂₀ ++ cBus).map val).take w = (aBus k₁₀ k₂₀).map val
        rw [List.map_append, List.map_append, List.append_assoc, List.take_append,
            List.take_of_length_le (le_of_eq hlen1), hlen1, Nat.sub_self, List.take_zero, List.append_nil]
      have hmid : ((wires.map val).drop w).take w = (bBus k₁₀ k₂₀).map val := by
        have hlen1 : ((aBus k₁₀ k₂₀).map val).length = w := by rw [List.length_map, hLa]
        have hlen2 : ((bBus k₁₀ k₂₀).map val).length = w := by rw [List.length_map, hLb]
        change (((aBus k₁₀ k₂₀ ++ bBus k₁₀ k₂₀ ++ cBus).map val).drop w).take w = (bBus k₁₀ k₂₀).map val
        rw [List.map_append, List.map_append, List.append_assoc, List.drop_append,
            List.drop_eq_nil_of_le (le_of_eq hlen1), List.nil_append, hlen1, Nat.sub_self,
            List.drop_zero, List.take_append, List.take_of_length_le (le_of_eq hlen2), hlen2,
            Nat.sub_self, List.take_zero, List.append_nil]
      have hlast : (wires.map val).drop (2 * w) = cBus.map val := by
        have hlen12 : ((aBus k₁₀ k₂₀ ++ bBus k₁₀ k₂₀).map val).length = 2 * w := by
          rw [List.length_map, List.length_append, hLa, hLb]; omega
        change ((aBus k₁₀ k₂₀ ++ bBus k₁₀ k₂₀ ++ cBus).map val).drop (2 * w) = cBus.map val
        rw [List.map_append, List.drop_append, List.drop_eq_nil_of_le (le_of_eq hlen12),
            List.nil_append, hlen12, Nat.sub_self, List.drop_zero]
      unfold gatePred; dsimp only; rw [htake, hmid, hlast]
      have hlw' : (wires.map val).length = 3 * w := by simp [hlw]
      simp only [hlw', true_and]; rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [addGate, edgeCount, allocBus, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change s1.edgeCount + wires.length = s.edgeCount + (k + 1) * (3 * w)
      rw [ih'.1, hlw]; ring
    · apply addGate_maxGateArity_le _ _ _ _ (by rw [allocBus_maxGateArity]; exact ih'.2.1)
      change wires.length ≤ max s.maxGateArity (3 * w)
      rw [hlw]; exact le_max_right _ _
    · intro hp hpw _
      obtain ⟨g1, hg1, hind1, hex1, hval1, huniq1⟩ := ih'.2.2 hp hpw hR₂pos
      set g0 : GateSpec := ⟨.mulModEq p w, wires⟩
      refine ⟨g1 ++ [g0], by
        dsimp only [addGate, allocBus, g0, wires, cBus, s1, k₁₀, k₂₀]
        rw [hg1, List.append_assoc], ?_, ?_, ?_, ?_⟩
      · intro g hg; rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl; exact hind1 g h; rfl
      · intro val hltp
        obtain ⟨v1, hv1_eq, hv1_sat⟩ := hex1 val (fun a ha b hb hlt => hltp a ha b hb (by omega))
        let prod := (busVal (aBus k₁₀ k₂₀) v1 * busVal (bBus k₁₀ k₂₀) v1) % p
        let v2 : ℕ → Bool := fun i => if i < s1.nWires then v1 i else prod.testBit (i - s1.nWires)
        have hv2_old : ∀ i < s1.nWires, v2 i = v1 i := fun i hi => by simp [v2, hi]
        have hc_val : busVal cBus v2 = prod := by
          have hmap : cBus.map v2 = (List.range w).map (fun r => prod.testBit r) := by
            apply List.ext_getElem; · simp [hcLen]
            · intro r hr1 hr2
              have hr : r < w := by simpa [hcLen] using hr1
              simp only [List.getElem_map, List.getElem_range]
              rw [allocBus_getElem w s1 r hr]; simp [v2]
          unfold busVal; rw [hmap]
          exact bitsToNatList_of_testBit w prod (lt_of_lt_of_le (Nat.mod_lt _ hp) hpw)
        refine ⟨v2, fun i hi => (hv2_old i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi), ?_⟩
        rw [gatesSat_append]
        refine ⟨fun g hg => ?_, ?_⟩
        · have hmap : g.wires.map v2 = g.wires.map v1 :=
            List.map_congr_left (fun u hu => hv2_old u (s1.hBounds g (by rw [hg1]; exact List.mem_append_right _ hg) u hu))
          rw [hmap]; exact hv1_sat g hg
        · intro g hg; rw [List.mem_singleton] at hg; subst hg
          rw [hpred]
          have ha_eq : busVal (aBus k₁₀ k₂₀) v2 = busVal (aBus k₁₀ k₂₀) val :=
            busVal_congr (fun u hu => (hv2_old u (lt_of_lt_of_le (haBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu) hs01)).trans
              (hv1_eq u (haBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu)))
          have hb_eq : busVal (bBus k₁₀ k₂₀) v2 = busVal (bBus k₁₀ k₂₀) val :=
            busVal_congr (fun u hu => (hv2_old u (lt_of_lt_of_le (hbBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu) hs01)).trans
              (hv1_eq u (hbBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu)))
          have ha_v1 : busVal (aBus k₁₀ k₂₀) v1 = busVal (aBus k₁₀ k₂₀) val :=
            busVal_congr (fun u hu => hv1_eq u (haBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu))
          have hb_v1 : busVal (bBus k₁₀ k₂₀) v1 = busVal (bBus k₁₀ k₂₀) val :=
            busVal_congr (fun u hu => hv1_eq u (hbBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu))
          have hkp := hltp k₁₀ hk₁₀ k₂₀ hk₂₀ (by rw [← (hidx_eq k₁₀ k₂₀ hk₂₀).mp ⟨rfl, rfl⟩]; omega)
          rw [hc_val, ha_eq, hb_eq]
          exact ⟨hkp.1, hkp.2, Nat.mod_lt _ hp, by simp [prod, ha_v1, hb_v1]⟩
      · intro val hsat a ha b hb hab
        rw [gatesSat_append] at hsat
        by_cases hcur : a = k₁₀ ∧ b = k₂₀
        · rcases hcur with ⟨rfl, rfl⟩
          have h0 := (hpred val).mp (hsat.2 g0 (List.mem_singleton_self _))
          simp only [show k₁₀ = k / R₂ ∧ k₂₀ = k % R₂ from ⟨rfl, rfl⟩]
          exact ⟨h0.2.2.1, h0.2.2.2.symm⟩
        · have hlt : a * R₂ + b < k := by
            have hne : a * R₂ + b ≠ k := fun h => hcur ((hidx_eq a b hb).mpr h)
            omega
          simp only [show ¬(a = k / R₂ ∧ b = k % R₂) from hcur, ↓reduceIte]
          exact hval1 val hsat.1 a ha b hb hlt
      · intro v₁ v₂ heq hsat1 hsat2 i hi
        rw [gatesSat_append] at hsat1 hsat2
        have h1s := huniq1 v₁ v₂ heq hsat1.1 hsat2.1
        by_cases h0 : i < s1.nWires
        · exact h1s i h0
        · have hr : i - s1.nWires < w := by change i < s1.nWires + w at hi; omega
          have hi_eq : i = cBus[i - s1.nWires]'(by omega) := by
            rw [allocBus_getElem w s1 (i - s1.nWires) hr]; omega
          have hm1 := (hpred v₁).mp (hsat1.2 g0 (List.mem_singleton_self _))
          have hm2 := (hpred v₂).mp (hsat2.2 g0 (List.mem_singleton_self _))
          have ha_eq : busVal (aBus k₁₀ k₂₀) v₁ = busVal (aBus k₁₀ k₂₀) v₂ :=
            busVal_congr (fun u hu => heq u (haBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu))
          have hb_eq : busVal (bBus k₁₀ k₂₀) v₁ = busVal (bBus k₁₀ k₂₀) v₂ :=
            busVal_congr (fun u hu => heq u (hbBnd k₁₀ hk₁₀ k₂₀ hk₂₀ u hu))
          have hc_eq : busVal cBus v₁ = busVal cBus v₂ := by
            rw [← hm1.2.2.2, ← hm2.2.2.2, ha_eq, hb_eq]
          rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hc_eq
          have hbit := congrFun (bitsToNat_injective cBus.length hc_eq) ⟨i - s1.nWires, by omega⟩
          rw [hi_eq]; simpa [List.get_eq_getElem] using hbit


end PrimeDirichletTM2.BTNMath
