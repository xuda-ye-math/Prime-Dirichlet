import PrimeDirichletTM2.BTNMath.ExactPowerGadget

/-!
# Lemma 4(b) (`lem:power-gadget`) — Modular Reduction and Modular Powering Gadgets

Implements `modReduceGadget`, `mulModGadget`, `powerModAux`, and `powerModGadget` with explicit
strict remainder comparators (`u < N` and `u' < N`), proving unit multiplicity (`ExtendsUniquely`),
`O(M (1 + log j))` edge increment, and `O(√(M log M))` max gate arity.
-/

namespace PrimeDirichletTM2.BTNMath

open CircuitState

private lemma mod_gatesSat_pres {sa sb : CircuitState} {gs : List GateSpec} {va vb : ℕ → Bool}
    (hgs : sb.gates = sa.gates ++ gs) (hab : ∀ i < sb.nWires, vb i = va i)
    (hsat : GatesSat gs va) : GatesSat gs vb := by
  intro g hg
  have hmap : g.wires.map vb = g.wires.map va :=
    List.map_congr_left (fun u hu => hab u (sb.hBounds g (by rw [hgs]; exact List.mem_append_right _ hg) u hu))
  rw [hmap]; exact hsat g hg

private lemma mod_eqBusGadget_extends_busVal (s : CircuitState) (xs ys : List ℕ)
    (hlen : xs.length = ys.length) (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    ExtendsUniquely s (eqBusGadget s xs ys hlen hxs hys) (fun val => busVal xs val = busVal ys val) := by
  have heq := (eqBusGadget_spec s xs ys hlen hxs hys).1
  refine ⟨heq.1, ?_⟩
  rcases heq.2 with ⟨gs, hgs, hind, hex, huniq⟩
  refine ⟨gs, hgs, hind, fun val => ?_, huniq⟩
  rw [← hex val]
  constructor
  · intro hval
    have h1 := bitsToNat_natToBits xs.length (busVal xs val) (busVal_lt xs val)
    have h2 : natToBits xs.length (busVal xs val) = fun i => val (xs.get i) := by
      rw [busVal_eq_bitsToNat]; exact natToBits_bitsToNat xs.length _
    have h3 : natToBits ys.length (busVal ys val) = fun i => val (ys.get i) := by
      rw [busVal_eq_bitsToNat]; exact natToBits_bitsToNat ys.length _
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi_x : i < xs.length := by simpa using hi1
    have hi_y : i < ys.length := by simpa using hi2
    have hbit : natToBits xs.length (busVal xs val) ⟨i, hi_x⟩ =
        natToBits ys.length (busVal ys val) ⟨i, hi_y⟩ := by simp [natToBits, hval]
    rw [h2, h3] at hbit
    simpa [List.getElem_map, List.get_eq_getElem] using hbit
  · intro hmap; dsimp only at hmap ⊢; unfold busVal; rw [hmap]

/-- Single-step modular reduction gadget (`modReduceGadget`): for `1 ≤ N < 2 ^ W` and `W`-bit buses
`ys, rs`, enforces `busVal rs val < N ∧ busVal rs val = busVal ys val % N` with unit multiplicity
(using `1` call to `mulGadget`, `1` `2W`-bit `addGadget`, `1` `W`-bit `ltGadget`). -/
noncomputable def modReduceGadget (N : ℕ) (s : CircuitState) (ys rs : List ℕ)
    (hlen : ys.length = rs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hrs : ∀ w ∈ rs, w < s.nWires) : CircuitState :=
  let W := ys.length
  let p1 := s.allocBus W; let nBus := p1.1; let s1 := p1.2
  have hn_len : nBus.length = W := allocBus_length W s; have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  let s2 := clampConstGadget s1 nBus hn_lt1 N; have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 nBus hn_lt1 N).1.1
  let p3 := s2.allocBus W; let qBus := p3.1; let s3 := p3.2
  have hq_len : qBus.length = W := allocBus_length W s2; have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  let p4 := s3.allocBus (2 * W); let qnBus := p4.1; let s4 := p4.2
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s3; have hs34 : s3.nWires ≤ s4.nWires := Nat.le_add_right _ _
  have hqn_lt4 : ∀ u ∈ qnBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  let p5 := s4.allocBus W; let z1 := p5.1; let s5 := p5.2
  have hz1_len : z1.length = W := allocBus_length W s4; have hs45 : s4.nWires ≤ s5.nWires := Nat.le_add_right _ _
  have hz1_lt5 : ∀ u ∈ z1, u < s5.nWires := fun u hu => (allocBus_bounds W s4 u hu).2
  let s6 := clampConstGadget s5 z1 hz1_lt5 0; have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 z1 hz1_lt5 0).1.1
  let p7 := s6.allocBus W; let z2 := p7.1; let s7 := p7.2
  have hz2_len : z2.length = W := allocBus_length W s6; have hs67 : s6.nWires ≤ s7.nWires := Nat.le_add_right _ _
  have hz2_lt7 : ∀ u ∈ z2, u < s7.nWires := fun u hu => (allocBus_bounds W s6 u hu).2
  let s8 := clampConstGadget s7 z2 hz2_lt7 0; have hs78 : s7.nWires ≤ s8.nWires := (clampConstGadget_spec s7 z2 hz2_lt7 0).1.1
  have hq_lt8 : ∀ u ∈ qBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))
  have hn_lt8 : ∀ u ∈ nBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))))
  have hqn_lt8 : ∀ u ∈ qnBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hqn_lt4 u hu) (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78)))
  let s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq_lt8 hn_lt8 hqn_lt8
  have hs89 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 qBus nBus qnBus _ _ hq_lt8 hn_lt8 hqn_lt8
  have hs09 : s.nWires ≤ s9.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 (le_trans hs78 hs89)))))))
  have hqn_lt9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn_lt8 u hu) hs89
  have hrz1_lt9 : ∀ u ∈ rs ++ z1, u < s9.nWires := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with h | h
    · exact lt_of_lt_of_le (hrs u h) hs09
    · exact lt_of_lt_of_le (hz1_lt5 u h) (le_trans hs56 (le_trans hs67 (le_trans hs78 hs89)))
  have hyz2_lt9 : ∀ u ∈ ys ++ z2, u < s9.nWires := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with h | h
    · exact lt_of_lt_of_le (hys u h) hs09
    · exact lt_of_lt_of_le (hz2_lt7 u h) (le_trans hs78 hs89)
  let s10 := addGadget s9 qnBus (rs ++ z1) (ys ++ z2)
    (by rw [hqn_len, List.length_append, ← hlen, hz1_len]; omega)
    (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn_lt9 hrz1_lt9 hyz2_lt9
  have hs910 : s9.nWires ≤ s10.nWires := (addGadget_spec s9 qnBus (rs ++ z1) (ys ++ z2) _ _ hqn_lt9 hrz1_lt9 hyz2_lt9).1.1
  have hrs_lt10 : ∀ u ∈ rs, u < s10.nWires := fun u hu => lt_of_lt_of_le (hrs u hu) (le_trans hs09 hs910)
  have hn_lt10 : ∀ u ∈ nBus, u < s10.nWires := fun u hu => lt_of_lt_of_le (hn_lt8 u hu) (le_trans hs89 hs910)
  ltGadget s10 rs nBus (by rw [← hlen, hn_len]) hrs_lt10 hn_lt10

private lemma modReduceGadget_nWires_le (N : ℕ) (s : CircuitState) (ys rs : List ℕ)
    (hlen : ys.length = rs.length) (hys : ∀ w ∈ ys, w < s.nWires) (hrs : ∀ w ∈ rs, w < s.nWires) :
    s.nWires ≤ (modReduceGadget N s ys rs hlen hys hrs).nWires := by
  unfold modReduceGadget
  have ha : ∀ (t : CircuitState) (m : ℕ), t.nWires ≤ (t.allocBus m).2.nWires := fun _ _ => Nat.le_add_right _ _
  exact le_trans (ha _ _) (le_trans (clampConstGadget_spec _ _ _ N).1.1
    (le_trans (ha _ _) (le_trans (ha _ _) (le_trans (ha _ _)
    (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (ha _ _)
    (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (mulGadget_nWires_le _ _ _ _ _ _ _ _ _)
    (le_trans (addGadget_spec _ _ _ _ _ _ _ _ _).1.1 (orderGadget_spec true _ _ _ _ _ _).1.1)))))))))

/-- Specification of `modReduceGadget`: for `1 ≤ N < 2 ^ W`, enforces `r < N ∧ r = y % N`
with unit multiplicity, `1` `mulGadget` call + `19 * W + 4` edges, and max gate arity `≤ max s.maxGateArity B_Δ`. -/
private lemma modReduceGadget_spec (C_E : ℕ) (B_Δ : ℝ) (hB_Δ : (6 : ℝ) ≤ B_Δ)
    (hmul : ∀ (s : CircuitState) (xs ys zs : List ℕ)
        (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
        (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
        (hzs : ∀ w ∈ zs, w < s.nWires),
        xs.length = W_fixed →
        (mulGadget s xs ys zs hxy hxz hxs hys hzs).edgeCount ≤ s.edgeCount + C_E * W_fixed + 30 ∧
        ((mulGadget s xs ys zs hxy hxz hxs hys hzs).maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) B_Δ)
    (N : ℕ) (hN : 1 ≤ N) (hN_lt : N < 2 ^ W_fixed)
    (s : CircuitState) (ys rs : List ℕ) (hW : ys.length = W_fixed) (hlen : ys.length = rs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hrs : ∀ w ∈ rs, w < s.nWires) :
    let s' := modReduceGadget N s ys rs hlen hys hrs
    ExtendsUniquely s s' (fun val => busVal rs val < N ∧ busVal rs val = busVal ys val % N) ∧
    s'.edgeCount ≤ s.edgeCount + (C_E + 19) * W_fixed + 40 ∧
    (s'.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
  unfold modReduceGadget
  set W := ys.length
  set p1 := s.allocBus W; set nBus := p1.1; set s1 := p1.2
  have hn_len : nBus.length = W := allocBus_length W s; have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  set s2 := clampConstGadget s1 nBus hn_lt1 N; have hclN := clampConstGadget_spec s1 nBus hn_lt1 N
  have hs12 : s1.nWires ≤ s2.nWires := hclN.1.1
  set p3 := s2.allocBus W; set qBus := p3.1; set s3 := p3.2
  have hq_len : qBus.length = W := allocBus_length W s2; have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  set p4 := s3.allocBus (2 * W); set qnBus := p4.1; set s4 := p4.2
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s3; have hs34 : s3.nWires ≤ s4.nWires := Nat.le_add_right _ _
  have hqn_lt4 : ∀ u ∈ qnBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  set p5 := s4.allocBus W; set z1 := p5.1; set s5 := p5.2
  have hz1_len : z1.length = W := allocBus_length W s4; have hs45 : s4.nWires ≤ s5.nWires := Nat.le_add_right _ _
  have hz1_lt5 : ∀ u ∈ z1, u < s5.nWires := fun u hu => (allocBus_bounds W s4 u hu).2
  set s6 := clampConstGadget s5 z1 hz1_lt5 0; have hclZ1 := clampConstGadget_spec s5 z1 hz1_lt5 0
  have hs56 : s5.nWires ≤ s6.nWires := hclZ1.1.1
  set p7 := s6.allocBus W; set z2 := p7.1; set s7 := p7.2
  have hz2_len : z2.length = W := allocBus_length W s6; have hs67 : s6.nWires ≤ s7.nWires := Nat.le_add_right _ _
  have hz2_lt7 : ∀ u ∈ z2, u < s7.nWires := fun u hu => (allocBus_bounds W s6 u hu).2
  set s8 := clampConstGadget s7 z2 hz2_lt7 0; have hclZ2 := clampConstGadget_spec s7 z2 hz2_lt7 0
  have hs78 : s7.nWires ≤ s8.nWires := hclZ2.1.1
  have hq_lt8 : ∀ u ∈ qBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))
  have hn_lt8 : ∀ u ∈ nBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))))
  have hqn_lt8 : ∀ u ∈ qnBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hqn_lt4 u hu) (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78)))
  set s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq_lt8 hn_lt8 hqn_lt8
  have hmul_ext := mulGadget_extendsUniquely s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq_lt8 hn_lt8 hqn_lt8
  have hmul_sz := hmul s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq_lt8 hn_lt8 hqn_lt8 (by rw [hq_len, hW])
  have hs89 : s8.nWires ≤ s9.nWires := hmul_ext.1
  have hs09 : s.nWires ≤ s9.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 (le_trans hs78 hs89)))))))
  have hqn_lt9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn_lt8 u hu) hs89
  have hrz1_lt9 : ∀ u ∈ rs ++ z1, u < s9.nWires := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with h | h
    · exact lt_of_lt_of_le (hrs u h) hs09
    · exact lt_of_lt_of_le (hz1_lt5 u h) (le_trans hs56 (le_trans hs67 (le_trans hs78 hs89)))
  have hyz2_lt9 : ∀ u ∈ ys ++ z2, u < s9.nWires := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with h | h
    · exact lt_of_lt_of_le (hys u h) hs09
    · exact lt_of_lt_of_le (hz2_lt7 u h) (le_trans hs78 hs89)
  set s10 := addGadget s9 qnBus (rs ++ z1) (ys ++ z2)
    (by rw [hqn_len, List.length_append, ← hlen, hz1_len]; omega)
    (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn_lt9 hrz1_lt9 hyz2_lt9
  have hadd := addGadget_spec s9 qnBus (rs ++ z1) (ys ++ z2)
    (by rw [hqn_len, List.length_append, ← hlen, hz1_len]; omega)
    (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn_lt9 hrz1_lt9 hyz2_lt9
  have hs910 : s9.nWires ≤ s10.nWires := hadd.1.1
  have hrs_lt10 : ∀ u ∈ rs, u < s10.nWires := fun u hu => lt_of_lt_of_le (hrs u hu) (le_trans hs09 hs910)
  have hn_lt10 : ∀ u ∈ nBus, u < s10.nWires := fun u hu => lt_of_lt_of_le (hn_lt8 u hu) (le_trans hs89 hs910)
  set s11 := ltGadget s10 rs nBus (by rw [← hlen, hn_len]) hrs_lt10 hn_lt10
  have hlt := orderGadget_spec true s10 rs nBus (by rw [← hlen, hn_len]) hrs_lt10 hn_lt10
  -- Note `clampConstGadget` does not allocate wires: `s2.nWires = s1.nWires`, `s6.nWires = s5.nWires`, `s8.nWires = s7.nWires`.
  have hcomb711 : ExtendsUniquely s7 s11
      (fun val =>
        ((busVal z2 val = 0 ∧ busVal qBus val * busVal nBus val = busVal qnBus val) ∧
          busVal qnBus val + busVal (rs ++ z1) val = busVal (ys ++ z2) val) ∧
          busVal rs val < busVal nBus val) := by
    have h79 : ExtendsUniquely s7 s9
        (fun val => busVal z2 val = 0 ∧ busVal qBus val * busVal nBus val = busVal qnBus val) := by
      refine hclZ2.1.trans hmul_ext ?_
      intro v₁ v₂ h12; dsimp only
      rw [busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67))))),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67))))))),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hqn_lt4 u hu) (le_trans hs45 (le_trans hs56 hs67))))]
    have h710 := h79.trans hadd.1 (by
      intro v₁ v₂ h12; dsimp only
      have hqn := busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hqn_lt4 u hu) (le_trans hs45 (le_trans hs56 hs67))))
      have hrz : busVal (rs ++ z1) v₁ = busVal (rs ++ z1) v₂ := by
        apply busVal_congr; intro u hu; rw [List.mem_append] at hu
        rcases hu with h | h
        · exact h12 u (lt_of_lt_of_le (hrs u h) (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))))
        · exact h12 u (lt_of_lt_of_le (hz1_lt5 u h) (le_trans hs56 hs67))
      have hyz : busVal (ys ++ z2) v₁ = busVal (ys ++ z2) v₂ := by
        apply busVal_congr; intro u hu; rw [List.mem_append] at hu
        rcases hu with h | h
        · exact h12 u (lt_of_lt_of_le (hys u h) (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))))
        · exact h12 u (hz2_lt7 u h)
      rw [hqn, hrz, hyz])
    exact h710.trans hlt.1 (by
      intro v₁ v₂ h12; dsimp only
      rw [busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hrs u hu) (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))))),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))))])
  rcases hclN.1 with ⟨_, g12, hg12, hind12, hex12, huniq12⟩
  rcases hclZ1.1 with ⟨_, g56, hg56, hind56, hex56, huniq56⟩
  rcases hcomb711 with ⟨hs711, g711, hg711, hind711, hex711, huniq711⟩
  have hN_lt_W : N < 2 ^ W := by rwa [hW]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs711)))))),
      g12 ++ (g56 ++ g711), ?_, ?_, ?_, ?_⟩
    · rw [hg711]; change s6.gates ++ g711 = s.gates ++ (g12 ++ (g56 ++ g711))
      rw [hg56]; change (s2.gates ++ g56) ++ g711 = s.gates ++ (g12 ++ (g56 ++ g711))
      rw [hg12]; change ((s.gates ++ g12) ++ g56) ++ g711 = s.gates ++ (g12 ++ (g56 ++ g711))
      simp [List.append_assoc]
    · intro g hg; rw [List.mem_append, List.mem_append] at hg
      rcases hg with h | h | h
      · exact hind12 g h
      · exact hind56 g h
      · exact hind711 g h
    · intro val
      constructor
      · rintro ⟨hr_lt, hr_mod⟩
        have hq_lt : busVal ys val / N < 2 ^ W :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (busVal_lt ys val)
        have hqn_lt : (busVal ys val / N) * N < 2 ^ (2 * W) := by
          calc (busVal ys val / N) * N < 2 ^ W * 2 ^ W := Nat.mul_lt_mul'' hq_lt hN_lt_W
            _ = 2 ^ (2 * W) := by rw [← pow_add, two_mul]
        obtain ⟨v1, hv1_eq, hv1_N⟩ := exists_val_with_allocBus s W val N hN_lt_W
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex12 v1).mp hv1_N
        obtain ⟨v3, hv3_eq, hv3_q⟩ := exists_val_with_allocBus s2 W v2 (busVal ys val / N) hq_lt
        obtain ⟨v4, hv4_eq, hv4_qn⟩ := exists_val_with_allocBus s3 (2 * W) v3 ((busVal ys val / N) * N) hqn_lt
        obtain ⟨v5, hv5_eq, hv5_z1⟩ := exists_val_with_allocBus s4 W v4 0 (Nat.two_pow_pos W)
        obtain ⟨v6, hv6_eq, hv6_sat⟩ := (hex56 v5).mp hv5_z1
        obtain ⟨v7, hv7_eq, hv7_z2⟩ := exists_val_with_allocBus s6 W v6 0 (Nat.two_pow_pos W)
        have hv7_N : busVal nBus v7 = N := by
          rw [busVal_congr (fun u hu =>
            (hv7_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56)))))).trans
            ((hv6_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45))))).trans
            ((hv5_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 hs34)))).trans
            ((hv4_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 hs23))).trans
            ((hv3_eq u (lt_of_lt_of_le (hn_lt1 u hu) hs12)).trans (hv2_eq u (hn_lt1 u hu))))))), hv1_N]
        have hv7_q : busVal qBus v7 = busVal ys val / N := by
          rw [busVal_congr (fun u hu =>
            (hv7_eq u (lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 hs56)))).trans
            ((hv6_eq u (lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 hs45))).trans
            ((hv5_eq u (lt_of_lt_of_le (hq_lt3 u hu) hs34)).trans (hv4_eq u (hq_lt3 u hu))))), hv3_q]
        have hv7_qn : busVal qnBus v7 = (busVal ys val / N) * N := by
          rw [busVal_congr (fun u hu =>
            (hv7_eq u (lt_of_lt_of_le (hqn_lt4 u hu) (le_trans hs45 hs56))).trans
            ((hv6_eq u (lt_of_lt_of_le (hqn_lt4 u hu) hs45)).trans (hv5_eq u (hqn_lt4 u hu)))), hv4_qn]
        have hv7_z1 : busVal z1 v7 = 0 := by
          rw [busVal_congr (fun u hu => (hv7_eq u (lt_of_lt_of_le (hz1_lt5 u hu) hs56)).trans (hv6_eq u (hz1_lt5 u hu))), hv5_z1]
        have hv7_0 : ∀ i < s.nWires, v7 i = val i := fun i hi =>
          (hv7_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56))))))).trans
          ((hv6_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45)))))).trans
          ((hv5_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))).trans
          ((hv4_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 hs23)))).trans
          ((hv3_eq i (lt_of_lt_of_le hi (le_trans hs01 hs12))).trans
          ((hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi))))))
        have hv7_ys : busVal ys v7 = busVal ys val := busVal_congr (fun u hu => hv7_0 u (hys u hu))
        have hv7_rs : busVal rs v7 = busVal rs val := busVal_congr (fun u hu => hv7_0 u (hrs u hu))
        have hp7 : ((busVal z2 v7 = 0 ∧ busVal qBus v7 * busVal nBus v7 = busVal qnBus v7) ∧
            busVal qnBus v7 + busVal (rs ++ z1) v7 = busVal (ys ++ z2) v7) ∧
            busVal rs v7 < busVal nBus v7 := by
          refine ⟨⟨⟨hv7_z2, by rw [hv7_q, hv7_N, hv7_qn]⟩, ?_⟩, by rw [hv7_rs, hv7_N]; exact hr_lt⟩
          rw [busVal_append, busVal_append, hv7_qn, hv7_rs, hv7_z1, hv7_ys, hv7_z2, hr_mod]
          simp only [mul_zero, add_zero]
          simpa [Nat.mul_comm] using Nat.div_add_mod (busVal ys val) N
        obtain ⟨v11, hv11_eq, hv11_sat⟩ := (hex711 v7).mp hp7
        refine ⟨v11, fun i hi => (hv11_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))))).trans (hv7_0 i hi), ?_⟩
        rw [gatesSat_append, gatesSat_append]
        refine ⟨mod_gatesSat_pres hg12 (fun u hu2 =>
            (hv11_eq u (lt_of_lt_of_le hu2 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))).trans
            ((hv7_eq u (lt_of_lt_of_le hu2 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56))))).trans
            ((hv6_eq u (lt_of_lt_of_le hu2 (le_trans hs23 (le_trans hs34 hs45)))).trans
            ((hv5_eq u (lt_of_lt_of_le hu2 (le_trans hs23 hs34))).trans
            ((hv4_eq u (lt_of_lt_of_le hu2 hs23)).trans (hv3_eq u hu2)))))) hv2_sat,
          mod_gatesSat_pres hg56 (fun u hu6 => (hv11_eq u (lt_of_lt_of_le hu6 hs67)).trans (hv7_eq u hu6)) hv6_sat,
          hv11_sat⟩
      · rintro ⟨v11, hv11_eq, hsat⟩
        rw [gatesSat_append, gatesSat_append] at hsat
        have hN_v := (hex12 v11).mpr ⟨v11, fun _ _ => rfl, hsat.1⟩
        have hz1_v := (hex56 v11).mpr ⟨v11, fun _ _ => rfl, hsat.2.1⟩
        have h711_v := (hex711 v11).mpr ⟨v11, fun _ _ => rfl, hsat.2.2⟩
        have hys_eq : busVal ys v11 = busVal ys val := busVal_congr (fun u hu => hv11_eq u (hys u hu))
        have hrs_eq : busVal rs v11 = busVal rs val := busVal_congr (fun u hu => hv11_eq u (hrs u hu))
        have hN_val : busVal nBus v11 = N := hN_v
        have hz1_val : busVal z1 v11 = 0 := hz1_v
        have hlt_r : busVal rs val < N := by rw [← hrs_eq, ← hN_val]; exact h711_v.2
        have hdiv_eq : busVal qBus v11 * N + busVal rs val = busVal ys val := by
          have h := h711_v.1.2
          rw [busVal_append, busVal_append, ← h711_v.1.1.2, hN_val, hz1_val, h711_v.1.1.1, hrs_eq, hys_eq] at h
          simpa only [mul_zero, add_zero] using h
        refine ⟨hlt_r, ?_⟩
        rw [← hdiv_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
    · intro v₁ v₂ heq hsat1 hsat2
      rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
      have hN1 : busVal nBus v₁ = N := (hex12 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1⟩
      have hN2 : busVal nBus v₂ = N := (hex12 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1⟩
      have hv1 := eq_on_allocBus_of_busVal_eq s W v₁ v₂ heq (hN1.trans hN2.symm)
      have hv2 := huniq12 v₁ v₂ hv1 hsat1.1 hsat2.1
      have hz1_1 : busVal z1 v₁ = 0 := (hex56 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2.1⟩
      have hz1_2 : busVal z1 v₂ = 0 := (hex56 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2.1⟩
      have h711_1 := (hex711 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2.2⟩
      have h711_2 := (hex711 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2.2⟩
      have hys_eq : busVal ys v₁ = busVal ys v₂ := busVal_congr (fun u hu => heq u (hys u hu))
      have hrs_eq : busVal rs v₁ = busVal rs v₂ := busVal_congr (fun u hu => heq u (hrs u hu))
      have he1 : busVal qBus v₁ * N + busVal rs v₁ = busVal ys v₁ := by
        have h := h711_1.1.2
        rw [busVal_append, busVal_append, ← h711_1.1.1.2, hN1, hz1_1, h711_1.1.1.1] at h
        simpa only [mul_zero, add_zero] using h
      have he2 : busVal qBus v₂ * N + busVal rs v₂ = busVal ys v₂ := by
        have h := h711_2.1.2
        rw [busVal_append, busVal_append, ← h711_2.1.1.2, hN2, hz1_2, h711_2.1.1.1] at h
        simpa only [mul_zero, add_zero] using h
      have hq_eq : busVal qBus v₁ = busVal qBus v₂ := by
        have : busVal qBus v₁ * N = busVal qBus v₂ * N := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) this
      have hv3 := eq_on_allocBus_of_busVal_eq s2 W v₁ v₂ hv2 hq_eq
      have hqn_eq : busVal qnBus v₁ = busVal qnBus v₂ := by
        rw [← h711_1.1.1.2, ← h711_2.1.1.2, hq_eq, hN1, hN2]
      have hv4 := eq_on_allocBus_of_busVal_eq s3 (2 * W) v₁ v₂ hv3 hqn_eq
      have hv5 := eq_on_allocBus_of_busVal_eq s4 W v₁ v₂ hv4 (hz1_1.trans hz1_2.symm)
      have hv6 := huniq56 v₁ v₂ hv5 hsat1.2.1 hsat2.2.1
      have hv7 := eq_on_allocBus_of_busVal_eq s6 W v₁ v₂ hv6 (h711_1.1.1.1.trans h711_2.1.1.1.symm)
      exact huniq711 v₁ v₂ hv7 hsat1.2.2 hsat2.2.2
  · have he2 : s2.edgeCount ≤ s.edgeCount + W_fixed + 1 := by
      have h := hclN.2.1; rw [allocBus_edgeCount, hn_len, hW] at h; exact h
    have he6 : s6.edgeCount ≤ s2.edgeCount + W_fixed + 1 := by
      have h := hclZ1.2.1; rw [allocBus_edgeCount, allocBus_edgeCount, allocBus_edgeCount, hz1_len, hW] at h; exact h
    have he8 : s8.edgeCount ≤ s6.edgeCount + W_fixed + 1 := by
      have h := hclZ2.2.1; rw [allocBus_edgeCount, hz2_len, hW] at h; exact h
    have he9 : s9.edgeCount ≤ s8.edgeCount + C_E * W_fixed + 30 := hmul_sz.1
    have he10 : s10.edgeCount = s9.edgeCount + 5 * (2 * W_fixed) + 4 := by
      have h : s10.edgeCount = s9.edgeCount + 5 * qnBus.length + 4 := hadd.2.1; rw [hqn_len, hW] at h; exact h
    have he11 : s11.edgeCount = s10.edgeCount + 6 * W_fixed + 3 := by
      have h : s11.edgeCount = s10.edgeCount + 6 * rs.length + 3 := hlt.2.1; rw [← hlen, hW] at h; exact h
    rw [Nat.add_mul]; omega
  · have ha2 : (s2.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 1 := by
      have h := hclN.2.2; rw [allocBus_maxGateArity] at h; exact_mod_cast h
    have ha6 : (s6.maxGateArity : ℝ) ≤ max (s2.maxGateArity : ℝ) 1 := by
      have h := hclZ1.2.2; rw [allocBus_maxGateArity, allocBus_maxGateArity, allocBus_maxGateArity] at h; exact_mod_cast h
    have ha8 : (s8.maxGateArity : ℝ) ≤ max (s6.maxGateArity : ℝ) 1 := by
      have h := hclZ2.2.2; rw [allocBus_maxGateArity] at h; exact_mod_cast h
    have ha8' : (s8.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
      le_trans ha8 (max_le (le_trans ha6 (max_le (le_trans ha2 (max_le (le_max_left _ _)
        (le_trans (by linarith) (le_max_right _ _)))) (le_trans (by linarith) (le_max_right _ _))))
        (le_trans (by linarith) (le_max_right _ _)))
    have ha9 : (s9.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := le_trans hmul_sz.2 (max_le ha8' (le_max_right _ _))
    have ha10 : (s10.maxGateArity : ℝ) ≤ max (s9.maxGateArity : ℝ) 5 := by exact_mod_cast hadd.2.2
    have ha10' : (s10.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
      le_trans ha10 (max_le ha9 (le_trans (by linarith) (le_max_right _ _)))
    have ha11 : (s11.maxGateArity : ℝ) ≤ max (s10.maxGateArity : ℝ) 6 := by exact_mod_cast hlt.2.2
    exact le_trans ha11 (max_le ha10' (le_trans (by linarith) (le_max_right _ _)))

/-- Single-step modular multiplication gadget (`mulModGadget`): for `1 ≤ N < 2 ^ W` and `W`-bit
buses `as, bs, cs`, enforces `a < N → b < N → c < N ∧ (a * b) % N = c` (in fact enforces
`c < N ∧ ∃ q < 2^W, q * N + c = a * b`, which for `a, b < N` is equivalent to `c < N ∧ c = (a * b) % N`
with unique `q = (a * b) / N < N < 2^W`). -/
noncomputable def mulModGadget (N : ℕ) (s : CircuitState) (as bs cs : List ℕ)
    (hab : as.length = bs.length) (hac : as.length = cs.length)
    (has : ∀ w ∈ as, w < s.nWires) (hbs : ∀ w ∈ bs, w < s.nWires) (hcs : ∀ w ∈ cs, w < s.nWires) :
    CircuitState :=
  let W := as.length
  let p1 := s.allocBus W; let nBus := p1.1; let s1 := p1.2
  have hn_len : nBus.length = W := allocBus_length W s; have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  let s2 := clampConstGadget s1 nBus hn_lt1 N; have hs12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 nBus hn_lt1 N).1.1
  let p3 := s2.allocBus W; let qBus := p3.1; let s3 := p3.2
  have hq_len : qBus.length = W := allocBus_length W s2; have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  let p4 := s3.allocBus (2 * W); let abBus := p4.1; let s4 := p4.2
  have hab_len : abBus.length = 2 * W := allocBus_length (2 * W) s3; have hs34 : s3.nWires ≤ s4.nWires := Nat.le_add_right _ _
  have hab_lt4 : ∀ u ∈ abBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  let p5 := s4.allocBus (2 * W); let qnBus := p5.1; let s5 := p5.2
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s4; have hs45 : s4.nWires ≤ s5.nWires := Nat.le_add_right _ _
  have hqn_lt5 : ∀ u ∈ qnBus, u < s5.nWires := fun u hu => (allocBus_bounds (2 * W) s4 u hu).2
  let p6 := s5.allocBus W; let z1 := p6.1; let s6 := p6.2
  have hz1_len : z1.length = W := allocBus_length W s5; have hs56 : s5.nWires ≤ s6.nWires := Nat.le_add_right _ _
  have hz1_lt6 : ∀ u ∈ z1, u < s6.nWires := fun u hu => (allocBus_bounds W s5 u hu).2
  let s7 := clampConstGadget s6 z1 hz1_lt6 0; have hs67 : s6.nWires ≤ s7.nWires := (clampConstGadget_spec s6 z1 hz1_lt6 0).1.1
  have hs07 : s.nWires ≤ s7.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))
  have has7 : ∀ u ∈ as, u < s7.nWires := fun u hu => lt_of_lt_of_le (has u hu) hs07
  have hbs7 : ∀ u ∈ bs, u < s7.nWires := fun u hu => lt_of_lt_of_le (hbs u hu) hs07
  have hab7 : ∀ u ∈ abBus, u < s7.nWires :=
    fun u hu => lt_of_lt_of_le (hab_lt4 u hu) (le_trans hs45 (le_trans hs56 hs67))
  let s8 := mulGadget s7 as bs abBus hab (by rw [hab_len]) has7 hbs7 hab7
  have hs78 : s7.nWires ≤ s8.nWires := mulGadget_nWires_le s7 as bs abBus _ _ has7 hbs7 hab7
  have hq8 : ∀ u ∈ qBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))
  have hn8 : ∀ u ∈ nBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))))
  have hqn8 : ∀ u ∈ qnBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hqn_lt5 u hu) (le_trans hs56 (le_trans hs67 hs78))
  let s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hs89 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 qBus nBus qnBus _ _ hq8 hn8 hqn8
  have hqn9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn8 u hu) hs89
  have hab9 : ∀ u ∈ abBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hab7 u hu) (le_trans hs78 hs89)
  have hcz9 : ∀ u ∈ cs ++ z1, u < s9.nWires := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with h | h
    · exact lt_of_lt_of_le (hcs u h) (le_trans hs07 (le_trans hs78 hs89))
    · exact lt_of_lt_of_le (hz1_lt6 u h) (le_trans hs67 (le_trans hs78 hs89))
  let s10 := addGadget s9 qnBus (cs ++ z1) abBus
    (by rw [hqn_len, List.length_append, ← hac, hz1_len]; omega)
    (by rw [hqn_len, hab_len]) hqn9 hcz9 hab9
  have hs910 : s9.nWires ≤ s10.nWires := (addGadget_spec s9 qnBus (cs ++ z1) abBus _ _ hqn9 hcz9 hab9).1.1
  have hcs10 : ∀ u ∈ cs, u < s10.nWires :=
    fun u hu => lt_of_lt_of_le (hcs u hu) (le_trans hs07 (le_trans hs78 (le_trans hs89 hs910)))
  have hn10 : ∀ u ∈ nBus, u < s10.nWires := fun u hu => lt_of_lt_of_le (hn8 u hu) (le_trans hs89 hs910)
  ltGadget s10 cs nBus (by rw [← hac, hn_len]) hcs10 hn10

private lemma mulModGadget_nWires_le (N : ℕ) (s : CircuitState) (as bs cs : List ℕ)
    (hab : as.length = bs.length) (hac : as.length = cs.length)
    (has : ∀ w ∈ as, w < s.nWires) (hbs : ∀ w ∈ bs, w < s.nWires) (hcs : ∀ w ∈ cs, w < s.nWires) :
    s.nWires ≤ (mulModGadget N s as bs cs hab hac has hbs hcs).nWires := by
  unfold mulModGadget
  have ha : ∀ (t : CircuitState) (m : ℕ), t.nWires ≤ (t.allocBus m).2.nWires := fun _ _ => Nat.le_add_right _ _
  exact le_trans (ha _ _) (le_trans (clampConstGadget_spec _ _ _ N).1.1
    (le_trans (ha _ _) (le_trans (ha _ _) (le_trans (ha _ _) (le_trans (ha _ _)
    (le_trans (clampConstGadget_spec _ _ _ 0).1.1 (le_trans (mulGadget_nWires_le _ _ _ _ _ _ _ _ _)
    (le_trans (mulGadget_nWires_le _ _ _ _ _ _ _ _ _)
    (le_trans (addGadget_spec _ _ _ _ _ _ _ _ _).1.1 (orderGadget_spec true _ _ _ _ _ _).1.1)))))))))

private lemma mulModGadget_spec (C_E : ℕ) (B_Δ : ℝ) (hB_Δ : (6 : ℝ) ≤ B_Δ)
    (hmul : ∀ (s : CircuitState) (xs ys zs : List ℕ)
        (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
        (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
        (hzs : ∀ w ∈ zs, w < s.nWires),
        xs.length = W_fixed →
        (mulGadget s xs ys zs hxy hxz hxs hys hzs).edgeCount ≤ s.edgeCount + C_E * W_fixed + 30 ∧
        ((mulGadget s xs ys zs hxy hxz hxs hys hzs).maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) B_Δ)
    (N : ℕ) (hN : 1 ≤ N) (hN_lt : N < 2 ^ W_fixed)
    (s : CircuitState) (as bs cs : List ℕ) (hW : as.length = W_fixed)
    (hab : as.length = bs.length) (hac : as.length = cs.length)
    (has : ∀ w ∈ as, w < s.nWires) (hbs : ∀ w ∈ bs, w < s.nWires) (hcs : ∀ w ∈ cs, w < s.nWires) :
    let s' := mulModGadget N s as bs cs hab hac has hbs hcs
    ExtendsUniquely s s'
      (fun val => busVal cs val < N ∧
        (busVal as val * busVal bs val) / N < 2 ^ W_fixed ∧
        busVal cs val = (busVal as val * busVal bs val) % N) ∧
    s'.edgeCount ≤ s.edgeCount + (2 * C_E + 18) * W_fixed + 69 ∧
    (s'.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
  unfold mulModGadget
  set W := as.length
  set p1 := s.allocBus W; set nBus := p1.1; set s1 := p1.2
  have hn_len : nBus.length = W := allocBus_length W s; have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hn_lt1 : ∀ u ∈ nBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  set s2 := clampConstGadget s1 nBus hn_lt1 N; have hclN := clampConstGadget_spec s1 nBus hn_lt1 N
  have hs12 : s1.nWires ≤ s2.nWires := hclN.1.1
  set p3 := s2.allocBus W; set qBus := p3.1; set s3 := p3.2
  have hq_len : qBus.length = W := allocBus_length W s2; have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hq_lt3 : ∀ u ∈ qBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  set p4 := s3.allocBus (2 * W); set abBus := p4.1; set s4 := p4.2
  have hab_len : abBus.length = 2 * W := allocBus_length (2 * W) s3; have hs34 : s3.nWires ≤ s4.nWires := Nat.le_add_right _ _
  have hab_lt4 : ∀ u ∈ abBus, u < s4.nWires := fun u hu => (allocBus_bounds (2 * W) s3 u hu).2
  set p5 := s4.allocBus (2 * W); set qnBus := p5.1; set s5 := p5.2
  have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s4; have hs45 : s4.nWires ≤ s5.nWires := Nat.le_add_right _ _
  have hqn_lt5 : ∀ u ∈ qnBus, u < s5.nWires := fun u hu => (allocBus_bounds (2 * W) s4 u hu).2
  set p6 := s5.allocBus W; set z1 := p6.1; set s6 := p6.2
  have hz1_len : z1.length = W := allocBus_length W s5; have hs56 : s5.nWires ≤ s6.nWires := Nat.le_add_right _ _
  have hz1_lt6 : ∀ u ∈ z1, u < s6.nWires := fun u hu => (allocBus_bounds W s5 u hu).2
  set s7 := clampConstGadget s6 z1 hz1_lt6 0; have hclZ := clampConstGadget_spec s6 z1 hz1_lt6 0
  have hs67 : s6.nWires ≤ s7.nWires := hclZ.1.1
  have hs07 : s.nWires ≤ s7.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 hs67)))))
  have has7 : ∀ u ∈ as, u < s7.nWires := fun u hu => lt_of_lt_of_le (has u hu) hs07
  have hbs7 : ∀ u ∈ bs, u < s7.nWires := fun u hu => lt_of_lt_of_le (hbs u hu) hs07
  have hab7 : ∀ u ∈ abBus, u < s7.nWires :=
    fun u hu => lt_of_lt_of_le (hab_lt4 u hu) (le_trans hs45 (le_trans hs56 hs67))
  set s8 := mulGadget s7 as bs abBus hab (by rw [hab_len]) has7 hbs7 hab7
  have hmul1_ext := mulGadget_extendsUniquely s7 as bs abBus hab (by rw [hab_len]) has7 hbs7 hab7
  have hmul1_sz := hmul s7 as bs abBus hab (by rw [hab_len]) has7 hbs7 hab7 hW
  have hs78 : s7.nWires ≤ s8.nWires := hmul1_ext.1
  have hq8 : ∀ u ∈ qBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))
  have hn8 : ∀ u ∈ nBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 (le_trans hs56 (le_trans hs67 hs78))))))
  have hqn8 : ∀ u ∈ qnBus, u < s8.nWires :=
    fun u hu => lt_of_lt_of_le (hqn_lt5 u hu) (le_trans hs56 (le_trans hs67 hs78))
  set s9 := mulGadget s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hmul2_ext := mulGadget_extendsUniquely s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
  have hmul2_sz := hmul s8 qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8 (by rw [hq_len, hW])
  have hs89 : s8.nWires ≤ s9.nWires := hmul2_ext.1
  have hqn9 : ∀ u ∈ qnBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hqn8 u hu) hs89
  have hab9 : ∀ u ∈ abBus, u < s9.nWires := fun u hu => lt_of_lt_of_le (hab7 u hu) (le_trans hs78 hs89)
  have hcz9 : ∀ u ∈ cs ++ z1, u < s9.nWires := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with h | h
    · exact lt_of_lt_of_le (hcs u h) (le_trans hs07 (le_trans hs78 hs89))
    · exact lt_of_lt_of_le (hz1_lt6 u h) (le_trans hs67 (le_trans hs78 hs89))
  set s10 := addGadget s9 qnBus (cs ++ z1) abBus
    (by rw [hqn_len, List.length_append, ← hac, hz1_len]; omega)
    (by rw [hqn_len, hab_len]) hqn9 hcz9 hab9
  have hadd := addGadget_spec s9 qnBus (cs ++ z1) abBus
    (by rw [hqn_len, List.length_append, ← hac, hz1_len]; omega)
    (by rw [hqn_len, hab_len]) hqn9 hcz9 hab9
  have hs910 : s9.nWires ≤ s10.nWires := hadd.1.1
  have hcs10 : ∀ u ∈ cs, u < s10.nWires :=
    fun u hu => lt_of_lt_of_le (hcs u hu) (le_trans hs07 (le_trans hs78 (le_trans hs89 hs910)))
  have hn10 : ∀ u ∈ nBus, u < s10.nWires := fun u hu => lt_of_lt_of_le (hn8 u hu) (le_trans hs89 hs910)
  set s11 := ltGadget s10 cs nBus (by rw [← hac, hn_len]) hcs10 hn10
  have hlt := orderGadget_spec true s10 cs nBus (by rw [← hac, hn_len]) hcs10 hn10
  have hs06 : s.nWires ≤ s6.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56))))
  have hcomb611 : ExtendsUniquely s6 s11
      (fun val =>
        (((busVal z1 val = 0 ∧ busVal as val * busVal bs val = busVal abBus val) ∧
          busVal qBus val * busVal nBus val = busVal qnBus val) ∧
          busVal qnBus val + busVal (cs ++ z1) val = busVal abBus val) ∧
          busVal cs val < busVal nBus val) := by
    have h68 := hclZ.1.trans hmul1_ext (by
      intro v₁ v₂ h12; dsimp only
      rw [busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (has u hu) hs06)),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hbs u hu) hs06)),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hab_lt4 u hu) (le_trans hs45 hs56)))])
    have h69 := h68.trans hmul2_ext (by
      intro v₁ v₂ h12; dsimp only
      rw [busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 (le_trans hs45 hs56)))),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56)))))),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hqn_lt5 u hu) hs56))])
    have h610 := h69.trans hadd.1 (by
      intro v₁ v₂ h12; dsimp only
      have hcz : busVal (cs ++ z1) v₁ = busVal (cs ++ z1) v₂ := by
        apply busVal_congr; intro u hu; rw [List.mem_append] at hu
        rcases hu with h | h
        · exact h12 u (lt_of_lt_of_le (hcs u h) hs06)
        · exact h12 u (hz1_lt6 u h)
      rw [busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hqn_lt5 u hu) hs56)),
          hcz, busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hab_lt4 u hu) (le_trans hs45 hs56)))])
    exact h610.trans hlt.1 (by
      intro v₁ v₂ h12; dsimp only
      rw [busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hcs u hu) hs06)),
          busVal_congr (fun u hu => h12 u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56))))))])
  rcases hclN.1 with ⟨_, g12, hg12, hind12, hex12, huniq12⟩
  rcases hcomb611 with ⟨hs611, g611, hg611, hind611, hex611, huniq611⟩
  have hN_lt_W : N < 2 ^ W := by rwa [hW]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨le_trans hs06 hs611, g12 ++ g611, ?_, ?_, ?_, ?_⟩
    · rw [hg611]; change s2.gates ++ g611 = s.gates ++ (g12 ++ g611)
      rw [hg12]; change (s.gates ++ g12) ++ g611 = s.gates ++ (g12 ++ g611)
      rw [List.append_assoc]
    · intro g hg; rw [List.mem_append] at hg
      rcases hg with h | h
      · exact hind12 g h
      · exact hind611 g h
    · intro val
      constructor
      · rintro ⟨hc_lt, hq_lt, hc_mod⟩
        have hq_lt_W : (busVal as val * busVal bs val) / N < 2 ^ W := by rwa [hW]
        have hab_lt : busVal as val * busVal bs val < 2 ^ (2 * W) := by
          calc busVal as val * busVal bs val < 2 ^ W * 2 ^ W :=
                Nat.mul_lt_mul'' (busVal_lt as val) (by rw [hab]; exact busVal_lt bs val)
            _ = 2 ^ (2 * W) := by rw [← pow_add, two_mul]
        have hqn_lt : ((busVal as val * busVal bs val) / N) * N < 2 ^ (2 * W) := by
          calc ((busVal as val * busVal bs val) / N) * N < 2 ^ W * 2 ^ W :=
                Nat.mul_lt_mul'' hq_lt_W hN_lt_W
            _ = 2 ^ (2 * W) := by rw [← pow_add, two_mul]
        obtain ⟨v1, hv1_eq, hv1_N⟩ := exists_val_with_allocBus s W val N hN_lt_W
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex12 v1).mp hv1_N
        obtain ⟨v3, hv3_eq, hv3_q⟩ := exists_val_with_allocBus s2 W v2 ((busVal as val * busVal bs val) / N) hq_lt_W
        obtain ⟨v4, hv4_eq, hv4_ab⟩ := exists_val_with_allocBus s3 (2 * W) v3 (busVal as val * busVal bs val) hab_lt
        obtain ⟨v5, hv5_eq, hv5_qn⟩ := exists_val_with_allocBus s4 (2 * W) v4 (((busVal as val * busVal bs val) / N) * N) hqn_lt
        obtain ⟨v6, hv6_eq, hv6_z1⟩ := exists_val_with_allocBus s5 W v5 0 (Nat.two_pow_pos W)
        have hv6_N : busVal nBus v6 = N := by
          rw [busVal_congr (fun u hu =>
            (hv6_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45))))).trans
            ((hv5_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 (le_trans hs23 hs34)))).trans
            ((hv4_eq u (lt_of_lt_of_le (hn_lt1 u hu) (le_trans hs12 hs23))).trans
            ((hv3_eq u (lt_of_lt_of_le (hn_lt1 u hu) hs12)).trans (hv2_eq u (hn_lt1 u hu)))))), hv1_N]
        have hv6_q : busVal qBus v6 = (busVal as val * busVal bs val) / N := by
          rw [busVal_congr (fun u hu =>
            (hv6_eq u (lt_of_lt_of_le (hq_lt3 u hu) (le_trans hs34 hs45))).trans
            ((hv5_eq u (lt_of_lt_of_le (hq_lt3 u hu) hs34)).trans (hv4_eq u (hq_lt3 u hu)))), hv3_q]
        have hv6_ab : busVal abBus v6 = busVal as val * busVal bs val := by
          rw [busVal_congr (fun u hu => (hv6_eq u (lt_of_lt_of_le (hab_lt4 u hu) hs45)).trans (hv5_eq u (hab_lt4 u hu))), hv4_ab]
        have hv6_qn : busVal qnBus v6 = ((busVal as val * busVal bs val) / N) * N := by
          rw [busVal_congr (fun u hu => hv6_eq u (hqn_lt5 u hu)), hv5_qn]
        have hv6_0 : ∀ i < s.nWires, v6 i = val i := fun i hi =>
          (hv6_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45)))))).trans
          ((hv5_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))).trans
          ((hv4_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 hs23)))).trans
          ((hv3_eq i (lt_of_lt_of_le hi (le_trans hs01 hs12))).trans
          ((hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi)))))
        have hv6_as : busVal as v6 = busVal as val := busVal_congr (fun u hu => hv6_0 u (has u hu))
        have hv6_bs : busVal bs v6 = busVal bs val := busVal_congr (fun u hu => hv6_0 u (hbs u hu))
        have hv6_cs : busVal cs v6 = busVal cs val := busVal_congr (fun u hu => hv6_0 u (hcs u hu))
        have hp6 : (((busVal z1 v6 = 0 ∧ busVal as v6 * busVal bs v6 = busVal abBus v6) ∧
            busVal qBus v6 * busVal nBus v6 = busVal qnBus v6) ∧
            busVal qnBus v6 + busVal (cs ++ z1) v6 = busVal abBus v6) ∧
            busVal cs v6 < busVal nBus v6 := by
          refine ⟨⟨⟨⟨hv6_z1, by rw [hv6_as, hv6_bs, hv6_ab]⟩, by rw [hv6_q, hv6_N, hv6_qn]⟩, ?_⟩,
            by rw [hv6_cs, hv6_N]; exact hc_lt⟩
          rw [busVal_append, hv6_qn, hv6_cs, hv6_z1, hv6_ab, mul_zero, add_zero, hc_mod]
          simpa [Nat.mul_comm] using Nat.div_add_mod (busVal as val * busVal bs val) N
        obtain ⟨v11, hv11_eq, hv11_sat⟩ := (hex611 v6).mp hp6
        refine ⟨v11, fun i hi => (hv11_eq i (lt_of_lt_of_le hi hs06)).trans (hv6_0 i hi), ?_⟩
        rw [gatesSat_append]
        refine ⟨mod_gatesSat_pres hg12 (fun u hu2 =>
          (hv11_eq u (lt_of_lt_of_le hu2 (le_trans hs23 (le_trans hs34 (le_trans hs45 hs56))))).trans
          ((hv6_eq u (lt_of_lt_of_le hu2 (le_trans hs23 (le_trans hs34 hs45)))).trans
          ((hv5_eq u (lt_of_lt_of_le hu2 (le_trans hs23 hs34))).trans
          ((hv4_eq u (lt_of_lt_of_le hu2 hs23)).trans (hv3_eq u hu2))))) hv2_sat, hv11_sat⟩
      · rintro ⟨v11, hv11_eq, hsat⟩
        rw [gatesSat_append] at hsat
        have hN_val : busVal nBus v11 = N := (hex12 v11).mpr ⟨v11, fun _ _ => rfl, hsat.1⟩
        have h611_v := (hex611 v11).mpr ⟨v11, fun _ _ => rfl, hsat.2⟩
        have has_eq : busVal as v11 = busVal as val := busVal_congr (fun u hu => hv11_eq u (has u hu))
        have hbs_eq : busVal bs v11 = busVal bs val := busVal_congr (fun u hu => hv11_eq u (hbs u hu))
        have hcs_eq : busVal cs v11 = busVal cs val := busVal_congr (fun u hu => hv11_eq u (hcs u hu))
        have hlt_c : busVal cs val < N := by rw [← hcs_eq, ← hN_val]; exact h611_v.2
        have hdiv_eq : busVal qBus v11 * N + busVal cs val = busVal as val * busVal bs val := by
          have h := h611_v.1.2
          rw [busVal_append, ← h611_v.1.1.2, ← h611_v.1.1.1.2, hN_val, h611_v.1.1.1.1,
              mul_zero, add_zero, has_eq, hbs_eq, hcs_eq] at h
          exact h
        have hq_val : busVal qBus v11 = (busVal as val * busVal bs val) / N := by
          rw [← hdiv_eq, Nat.mul_comm, Nat.mul_add_div (by omega : 0 < N),
              Nat.div_eq_of_lt hlt_c, add_zero]
        refine ⟨hlt_c, ?_, ?_⟩
        · rw [← hq_val, ← hW, ← hq_len]; exact busVal_lt qBus v11
        · rw [← hdiv_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_c]
    · intro v₁ v₂ heq hsat1 hsat2
      rw [gatesSat_append] at hsat1 hsat2
      have hN1 : busVal nBus v₁ = N := (hex12 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1⟩
      have hN2 : busVal nBus v₂ = N := (hex12 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1⟩
      have hv1 := eq_on_allocBus_of_busVal_eq s W v₁ v₂ heq (hN1.trans hN2.symm)
      have hv2 := huniq12 v₁ v₂ hv1 hsat1.1 hsat2.1
      have h611_1 := (hex611 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2⟩
      have h611_2 := (hex611 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2⟩
      have has_eq : busVal as v₁ = busVal as v₂ := busVal_congr (fun u hu => heq u (has u hu))
      have hbs_eq : busVal bs v₁ = busVal bs v₂ := busVal_congr (fun u hu => heq u (hbs u hu))
      have hcs_eq : busVal cs v₁ = busVal cs v₂ := busVal_congr (fun u hu => heq u (hcs u hu))
      have hab_eq : busVal abBus v₁ = busVal abBus v₂ := by
        rw [← h611_1.1.1.1.2, ← h611_2.1.1.1.2, has_eq, hbs_eq]
      have he1 : busVal qBus v₁ * N + busVal cs v₁ = busVal abBus v₁ := by
        have h := h611_1.1.2
        rw [busVal_append, ← h611_1.1.1.2, hN1, h611_1.1.1.1.1, mul_zero, add_zero] at h; exact h
      have he2 : busVal qBus v₂ * N + busVal cs v₂ = busVal abBus v₂ := by
        have h := h611_2.1.2
        rw [busVal_append, ← h611_2.1.1.2, hN2, h611_2.1.1.1.1, mul_zero, add_zero] at h; exact h
      have hq_eq : busVal qBus v₁ = busVal qBus v₂ := by
        have : busVal qBus v₁ * N = busVal qBus v₂ * N := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) this
      have hv3 := eq_on_allocBus_of_busVal_eq s2 W v₁ v₂ hv2 hq_eq
      have hv4 := eq_on_allocBus_of_busVal_eq s3 (2 * W) v₁ v₂ hv3 hab_eq
      have hqn_eq : busVal qnBus v₁ = busVal qnBus v₂ := by
        rw [← h611_1.1.1.2, ← h611_2.1.1.2, hq_eq, hN1, hN2]
      have hv5 := eq_on_allocBus_of_busVal_eq s4 (2 * W) v₁ v₂ hv4 hqn_eq
      have hv6 := eq_on_allocBus_of_busVal_eq s5 W v₁ v₂ hv5 (h611_1.1.1.1.1.trans h611_2.1.1.1.1.symm)
      exact huniq611 v₁ v₂ hv6 hsat1.2 hsat2.2
  · have he2 : s2.edgeCount ≤ s.edgeCount + W_fixed + 1 := by
      have h := hclN.2.1; rw [allocBus_edgeCount, hn_len, hW] at h; exact h
    have he7 : s7.edgeCount ≤ s2.edgeCount + W_fixed + 1 := by
      have h := hclZ.2.1; rw [allocBus_edgeCount, allocBus_edgeCount, allocBus_edgeCount, allocBus_edgeCount, hz1_len, hW] at h; exact h
    have he8 : s8.edgeCount ≤ s7.edgeCount + C_E * W_fixed + 30 := hmul1_sz.1
    have he9 : s9.edgeCount ≤ s8.edgeCount + C_E * W_fixed + 30 := hmul2_sz.1
    have he10 : s10.edgeCount = s9.edgeCount + 5 * (2 * W_fixed) + 4 := by
      have h : s10.edgeCount = s9.edgeCount + 5 * qnBus.length + 4 := hadd.2.1; rw [hqn_len, hW] at h; exact h
    have he11 : s11.edgeCount = s10.edgeCount + 6 * W_fixed + 3 := by
      have h : s11.edgeCount = s10.edgeCount + 6 * cs.length + 3 := hlt.2.1; rw [← hac, hW] at h; exact h
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  · have ha2 : (s2.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 1 := by
      have h := hclN.2.2; rw [allocBus_maxGateArity] at h; exact_mod_cast h
    have ha7 : (s7.maxGateArity : ℝ) ≤ max (s2.maxGateArity : ℝ) 1 := by
      have h := hclZ.2.2; rw [allocBus_maxGateArity, allocBus_maxGateArity, allocBus_maxGateArity, allocBus_maxGateArity] at h; exact_mod_cast h
    have ha7' : (s7.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
      le_trans ha7 (max_le (le_trans ha2 (max_le (le_max_left _ _)
        (le_trans (by linarith) (le_max_right _ _)))) (le_trans (by linarith) (le_max_right _ _)))
    have ha8 : (s8.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := le_trans hmul1_sz.2 (max_le ha7' (le_max_right _ _))
    have ha9 : (s9.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := le_trans hmul2_sz.2 (max_le ha8 (le_max_right _ _))
    have ha10 : (s10.maxGateArity : ℝ) ≤ max (s9.maxGateArity : ℝ) 5 := by exact_mod_cast hadd.2.2
    have ha10' : (s10.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
      le_trans ha10 (max_le ha9 (le_trans (by linarith) (le_max_right _ _)))
    have ha11 : (s11.maxGateArity : ℝ) ≤ max (s10.maxGateArity : ℝ) 6 := by exact_mod_cast hlt.2.2
    exact le_trans ha11 (max_le ha10' (le_trans (by linarith) (le_max_right _ _)))

/-- Auxiliary binary modular exponentiation on an already-reduced input `rBus < N`:
enforces `busVal zs val < N ∧ busVal zs val = busVal rs val ^ j % N` (given `busVal rs val < N`). -/
noncomputable def powerModAux (j : ℕ) (hj : 1 ≤ j) (N : ℕ) (s : CircuitState) (rs zs : List ℕ)
    (hlen : rs.length = zs.length)
    (hrs : ∀ w ∈ rs, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    { s' : CircuitState // s.nWires ≤ s'.nWires } :=
  let W := rs.length
  if hj1 : j = 1 then
    ⟨eqBusGadget s rs zs hlen hrs hzs, (eqBusGadget_spec s rs zs hlen hrs hzs).1.1⟩
  else
    let k := j / 2
    have hk1 : 1 ≤ k := by omega
    have hk_lt : k < j := Nat.div_lt_self (by omega) (by decide)
    let p1 := s.allocBus W; let tBus := p1.1; let s1 := p1.2
    have ht_len : tBus.length = W := allocBus_length W s
    have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
    have hrs1 : ∀ u ∈ rs, u < s1.nWires := fun u hu => lt_of_lt_of_le (hrs u hu) hs01
    have ht1 : ∀ u ∈ tBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
    let r2 := powerModAux k hk1 N s1 rs tBus ht_len.symm hrs1 ht1
    let s2 := r2.1
    have hs12 : s1.nWires ≤ s2.nWires := r2.2
    have hrs2 : ∀ u ∈ rs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hrs1 u hu) hs12
    have hzs2 : ∀ u ∈ zs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hzs u hu) (le_trans hs01 hs12)
    have ht2 : ∀ u ∈ tBus, u < s2.nWires := fun u hu => lt_of_lt_of_le (ht1 u hu) hs12
    if hpar : j % 2 = 0 then
      let s3 := mulModGadget N s2 tBus tBus zs rfl (by rw [ht_len]; exact hlen) ht2 ht2 hzs2
      have hs23 : s2.nWires ≤ s3.nWires := mulModGadget_nWires_le N s2 tBus tBus zs _ _ ht2 ht2 hzs2
      ⟨s3, le_trans hs01 (le_trans hs12 hs23)⟩
    else
      let p3 := s2.allocBus W; let t2Bus := p3.1; let s3 := p3.2
      have ht2_len : t2Bus.length = W := allocBus_length W s2
      have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
      have ht_lt3 : ∀ u ∈ tBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (ht2 u hu) hs23
      have ht2_lt3 : ∀ u ∈ t2Bus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
      let s4 := mulModGadget N s3 tBus tBus t2Bus rfl (by rw [ht_len, ht2_len]) ht_lt3 ht_lt3 ht2_lt3
      have hs34 : s3.nWires ≤ s4.nWires := mulModGadget_nWires_le N s3 tBus tBus t2Bus _ _ ht_lt3 ht_lt3 ht2_lt3
      have ht2_lt4 : ∀ u ∈ t2Bus, u < s4.nWires := fun u hu => lt_of_lt_of_le (ht2_lt3 u hu) hs34
      have hrs4 : ∀ u ∈ rs, u < s4.nWires := fun u hu => lt_of_lt_of_le (hrs2 u hu) (le_trans hs23 hs34)
      have hzs4 : ∀ u ∈ zs, u < s4.nWires := fun u hu => lt_of_lt_of_le (hzs2 u hu) (le_trans hs23 hs34)
      let s5 := mulModGadget N s4 t2Bus rs zs (by rw [ht2_len]) (by rw [ht2_len]; exact hlen) ht2_lt4 hrs4 hzs4
      have hs45 : s4.nWires ≤ s5.nWires := mulModGadget_nWires_le N s4 t2Bus rs zs _ _ ht2_lt4 hrs4 hzs4
      ⟨s5, le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45)))⟩
termination_by j
decreasing_by exact hk_lt

private lemma powerModAux_spec (C_E : ℕ) (B_Δ : ℝ) (hB_Δ : (6 : ℝ) ≤ B_Δ)
    (hmul : ∀ (s : CircuitState) (xs ys zs : List ℕ)
        (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
        (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
        (hzs : ∀ w ∈ zs, w < s.nWires),
        xs.length = W_fixed →
        (mulGadget s xs ys zs hxy hxz hxs hys hzs).edgeCount ≤ s.edgeCount + C_E * W_fixed + 30 ∧
        ((mulGadget s xs ys zs hxy hxz hxs hys hzs).maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) B_Δ)
    (N : ℕ) (hN : 1 ≤ N) (hN_lt : N < 2 ^ W_fixed)
    (j : ℕ) (hj : 1 ≤ j) (s : CircuitState) (rs zs : List ℕ)
    (hW : rs.length = W_fixed) (hlen : rs.length = zs.length)
    (hrs : ∀ w ∈ rs, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    let s' := (powerModAux j hj N s rs zs hlen hrs hzs).1
    (s.nWires ≤ s'.nWires ∧
      ∃ newGates : List GateSpec,
        s'.gates = s.gates ++ newGates ∧
        (∀ g ∈ newGates, g.kind.isIndicator = true) ∧
        (∀ val : ℕ → Bool, busVal rs val < N →
          ((busVal zs val < N ∧ busVal zs val = busVal rs val ^ j % N) ↔
            ∃ val' : ℕ → Bool, (∀ i < s.nWires, val' i = val i) ∧ GatesSat newGates val')) ∧
        (∀ val₁ val₂ : ℕ → Bool,
          (∀ i < s.nWires, val₁ i = val₂ i) →
          busVal rs val₁ < N →
          GatesSat newGates val₁ →
          GatesSat newGates val₂ →
          ∀ i < s'.nWires, val₁ i = val₂ i)) ∧
    s'.edgeCount ≤ s.edgeCount + 2 * W_fixed + Nat.log 2 j * ((4 * C_E + 36) * W_fixed + 138) ∧
    (s'.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
  induction j using Nat.strongRecOn generalizing s rs zs with
  | ind j ih =>
    rw [powerModAux]
    by_cases hj1 : j = 1
    · rw [dite_eq_left hj1]; subst hj1
      have heq_sz := eqBusGadget_spec s rs zs hlen hrs hzs
      rcases mod_eqBusGadget_extends_busVal s rs zs hlen hrs hzs with ⟨hw, gs, hgs, hind, hex, huniq⟩
      refine ⟨⟨hw, gs, hgs, hind, ?_, fun v₁ v₂ h _ hs1 hs2 => huniq v₁ v₂ h hs1 hs2⟩, ?_, ?_⟩
      · intro val hr_lt
        rw [← hex val, pow_one, Nat.mod_eq_of_lt hr_lt]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hr_lt, h.symm⟩⟩
      · have h1 := heq_sz.2.1; rw [hW] at h1
        simp only [Nat.log_one_right, zero_mul, add_zero]; omega
      · have h2 : ((eqBusGadget s rs zs hlen hrs hzs).maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 2 := by
          exact_mod_cast heq_sz.2.2
        exact le_trans h2 (max_le_max_left _ (by linarith))
    · rw [dite_eq_right hj1]
      set W := rs.length
      set k := j / 2
      have hk1 : 1 ≤ k := by omega
      have hk_lt : k < j := Nat.div_lt_self (by omega) (by decide)
      have hlog : Nat.log 2 j = Nat.log 2 k + 1 := Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      set p1 := s.allocBus W; set tBus := p1.1; set s1 := p1.2
      have ht_len : tBus.length = W := allocBus_length W s
      have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
      have hrs1 : ∀ u ∈ rs, u < s1.nWires := fun u hu => lt_of_lt_of_le (hrs u hu) hs01
      have ht1 : ∀ u ∈ tBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
      have hrec := ih k hk_lt hk1 s1 rs tBus hW ht_len.symm hrs1 ht1
      set s2 := (powerModAux k hk1 N s1 rs tBus ht_len.symm hrs1 ht1).1
      rcases hrec.1 with ⟨hs12, g12, hg12, hind12, hex12, huniq12⟩
      have hrs2 : ∀ u ∈ rs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hrs1 u hu) hs12
      have hzs2 : ∀ u ∈ zs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hzs u hu) (le_trans hs01 hs12)
      have ht2 : ∀ u ∈ tBus, u < s2.nWires := fun u hu => lt_of_lt_of_le (ht1 u hu) hs12
      have hN_lt_W : N < 2 ^ W := by rwa [hW]
      by_cases hpar : j % 2 = 0
      · rw [dite_eq_left hpar]
        set s3 := mulModGadget N s2 tBus tBus zs rfl (by rw [ht_len]; exact hlen) ht2 ht2 hzs2
        have hmm := mulModGadget_spec C_E B_Δ hB_Δ hmul N hN hN_lt s2 tBus tBus zs (by rw [ht_len, hW]) rfl (by rw [ht_len]; exact hlen) ht2 ht2 hzs2
        rcases hmm.1 with ⟨hs23, g23, hg23, hind23, hex23, huniq23⟩
        refine ⟨⟨le_trans hs01 (le_trans hs12 hs23), g12 ++ g23, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hg23, hg12]; change (s.gates ++ g12) ++ g23 = s.gates ++ (g12 ++ g23); rw [List.append_assoc]
        · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exacts [hind12 g h, hind23 g h]
        · intro val hr_lt
          constructor
          · rintro ⟨hz_lt, hz_mod⟩
            have htk_ltN : busVal rs val ^ k % N < N := Nat.mod_lt _ (by omega)
            obtain ⟨v1, hv1_eq, hv1_t⟩ := exists_val_with_allocBus s W val (busVal rs val ^ k % N) (lt_trans htk_ltN hN_lt_W)
            have hv1_rs : busVal rs v1 = busVal rs val := busVal_congr (fun u hu => hv1_eq u (hrs u hu))
            obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex12 v1 (hv1_rs ▸ hr_lt)).mp ⟨hv1_t ▸ htk_ltN, by rw [hv1_rs, hv1_t]⟩
            have hv2_t : busVal tBus v2 = busVal rs val ^ k % N := by
              rw [busVal_congr (fun u hu => hv2_eq u (ht1 u hu)), hv1_t]
            have hv2_zs : busVal zs v2 = busVal zs val := by
              rw [busVal_congr (fun u hu => (hv2_eq u (lt_of_lt_of_le (hzs u hu) hs01)).trans (hv1_eq u (hzs u hu)))]
            have hdiv_lt : (busVal tBus v2 * busVal tBus v2) / N < 2 ^ W_fixed := by
              have hprod : busVal tBus v2 * busVal tBus v2 < N * N := by
                rw [hv2_t]; exact Nat.mul_lt_mul'' htk_ltN htk_ltN
              exact lt_trans (Nat.div_lt_of_lt_mul hprod) hN_lt
            have hmod_eq : busVal zs v2 = (busVal tBus v2 * busVal tBus v2) % N := by
              rw [hv2_zs, hv2_t, hz_mod, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, show k + k = j by omega]
            obtain ⟨v3, hv3_eq, hv3_sat⟩ := (hex23 v2).mp ⟨hv2_zs ▸ hz_lt, hdiv_lt, hmod_eq⟩
            refine ⟨v3, fun i hi => (hv3_eq i (lt_of_lt_of_le hi (le_trans hs01 hs12))).trans
              ((hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi)), ?_⟩
            rw [gatesSat_append]
            exact ⟨mod_gatesSat_pres hg12 hv3_eq hv2_sat, hv3_sat⟩
          · rintro ⟨v3, hv3_eq, hsat⟩
            rw [gatesSat_append] at hsat
            have hrs_eq : busVal rs v3 = busVal rs val := busVal_congr (fun u hu => hv3_eq u (hrs u hu))
            have hzs_eq : busVal zs v3 = busVal zs val := busVal_congr (fun u hu => hv3_eq u (hzs u hu))
            have h12 := (hex12 v3 (hrs_eq ▸ hr_lt)).mpr ⟨v3, fun _ _ => rfl, hsat.1⟩
            have h23 := (hex23 v3).mpr ⟨v3, fun _ _ => rfl, hsat.2⟩
            refine ⟨hzs_eq ▸ h23.1, ?_⟩
            rw [← hzs_eq, h23.2.2, h12.2, hrs_eq, Nat.mul_mod_mod, Nat.mod_mul_mod,
                ← pow_add, show k + k = j by omega]
        · intro v₁ v₂ heq hr_lt hsat1 hsat2
          rw [gatesSat_append] at hsat1 hsat2
          have hrs_eq : busVal rs v₁ = busVal rs v₂ := busVal_congr (fun u hu => heq u (hrs u hu))
          have h12_1 := (hex12 v₁ hr_lt).mpr ⟨v₁, fun _ _ => rfl, hsat1.1⟩
          have h12_2 := (hex12 v₂ (hrs_eq ▸ hr_lt)).mpr ⟨v₂, fun _ _ => rfl, hsat2.1⟩
          have hv1 := eq_on_allocBus_of_busVal_eq s W v₁ v₂ heq (by rw [h12_1.2, h12_2.2, hrs_eq])
          have hv2 := huniq12 v₁ v₂ hv1 hr_lt hsat1.1 hsat2.1
          exact huniq23 v₁ v₂ hv2 hsat1.2 hsat2.2
        · have he2 : s2.edgeCount ≤ s.edgeCount + 2 * W_fixed + Nat.log 2 k * ((4 * C_E + 36) * W_fixed + 138) := by
            have h := hrec.2.1; rw [show s1.edgeCount = s.edgeCount from allocBus_edgeCount W s] at h; exact h
          have he3 : s3.edgeCount ≤ s2.edgeCount + (2 * C_E + 18) * W_fixed + 69 := hmm.2.1
          change s3.edgeCount ≤ _; rw [hlog, Nat.add_mul, one_mul]
          have hstep : (2 * C_E + 18) * W_fixed + 69 ≤ (4 * C_E + 36) * W_fixed + 138 := by
            have := Nat.mul_le_mul_right W_fixed (show 2 * C_E + 18 ≤ 4 * C_E + 36 by omega); omega
          omega
        · have ha1 : (s1.maxGateArity : ℝ) = (s.maxGateArity : ℝ) := by exact_mod_cast allocBus_maxGateArity W s
          have ha2 := hrec.2.2; rw [ha1] at ha2
          exact le_trans hmm.2.2 (max_le ha2 (le_max_right _ _))
      · -- Odd `j = 2 * k + 1`
        rw [dite_eq_right hpar]
        set p3 := s2.allocBus W; set t2Bus := p3.1; set s3 := p3.2
        have ht2_len : t2Bus.length = W := allocBus_length W s2
        have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
        have ht_lt3 : ∀ u ∈ tBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (ht2 u hu) hs23
        have ht2_lt3 : ∀ u ∈ t2Bus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
        set s4 := mulModGadget N s3 tBus tBus t2Bus rfl (by rw [ht_len, ht2_len]) ht_lt3 ht_lt3 ht2_lt3
        have hmm1 := mulModGadget_spec C_E B_Δ hB_Δ hmul N hN hN_lt s3 tBus tBus t2Bus
          (by rw [ht_len, hW]) rfl (by rw [ht_len, ht2_len]) ht_lt3 ht_lt3 ht2_lt3
        rcases hmm1.1 with ⟨hs34, g34, hg34, hind34, hex34, huniq34⟩
        have ht2_lt4 : ∀ u ∈ t2Bus, u < s4.nWires := fun u hu => lt_of_lt_of_le (ht2_lt3 u hu) hs34
        have hrs4 : ∀ u ∈ rs, u < s4.nWires := fun u hu => lt_of_lt_of_le (hrs2 u hu) (le_trans hs23 hs34)
        have hzs4 : ∀ u ∈ zs, u < s4.nWires := fun u hu => lt_of_lt_of_le (hzs2 u hu) (le_trans hs23 hs34)
        set s5 := mulModGadget N s4 t2Bus rs zs (by rw [ht2_len]) (by rw [ht2_len]; exact hlen) ht2_lt4 hrs4 hzs4
        have hmm2 := mulModGadget_spec C_E B_Δ hB_Δ hmul N hN hN_lt s4 t2Bus rs zs
          (by rw [ht2_len, hW]) (by rw [ht2_len]) (by rw [ht2_len]; exact hlen) ht2_lt4 hrs4 hzs4
        rcases hmm2.1 with ⟨hs45, g45, hg45, hind45, hex45, huniq45⟩
        refine ⟨⟨le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45))),
          g12 ++ (g34 ++ g45), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hg45, hg34]; change (s2.gates ++ g34) ++ g45 = s.gates ++ (g12 ++ (g34 ++ g45))
          rw [hg12]; change ((s.gates ++ g12) ++ g34) ++ g45 = s.gates ++ (g12 ++ (g34 ++ g45))
          simp [List.append_assoc]
        · intro g hg; rw [List.mem_append, List.mem_append] at hg
          rcases hg with h | h | h; exacts [hind12 g h, hind34 g h, hind45 g h]
        · intro val hr_lt
          constructor
          · rintro ⟨hz_lt, hz_mod⟩
            have htk_ltN : busVal rs val ^ k % N < N := Nat.mod_lt _ (by omega)
            have ht2k_ltN : busVal rs val ^ (2 * k) % N < N := Nat.mod_lt _ (by omega)
            obtain ⟨v1, hv1_eq, hv1_t⟩ := exists_val_with_allocBus s W val (busVal rs val ^ k % N) (lt_trans htk_ltN hN_lt_W)
            have hv1_rs : busVal rs v1 = busVal rs val := busVal_congr (fun u hu => hv1_eq u (hrs u hu))
            obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex12 v1 (hv1_rs ▸ hr_lt)).mp ⟨hv1_t ▸ htk_ltN, by rw [hv1_rs, hv1_t]⟩
            obtain ⟨v3, hv3_eq, hv3_t2⟩ := exists_val_with_allocBus s2 W v2 (busVal rs val ^ (2 * k) % N) (lt_trans ht2k_ltN hN_lt_W)
            have hv3_t : busVal tBus v3 = busVal rs val ^ k % N := by
              rw [busVal_congr (fun u hu => (hv3_eq u (ht2 u hu)).trans (hv2_eq u (ht1 u hu))), hv1_t]
            have hdiv1 : (busVal tBus v3 * busVal tBus v3) / N < 2 ^ W_fixed := by
              have hprod : busVal tBus v3 * busVal tBus v3 < N * N := by
                rw [hv3_t]; exact Nat.mul_lt_mul'' htk_ltN htk_ltN
              exact lt_trans (Nat.div_lt_of_lt_mul hprod) hN_lt
            have hmod1 : busVal t2Bus v3 = (busVal tBus v3 * busVal tBus v3) % N := by
              rw [hv3_t2, hv3_t, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, show k + k = 2 * k by omega]
            obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hex34 v3).mp ⟨hv3_t2 ▸ ht2k_ltN, hdiv1, hmod1⟩
            have hv4_t2 : busVal t2Bus v4 = busVal rs val ^ (2 * k) % N := by
              rw [busVal_congr (fun u hu => hv4_eq u (ht2_lt3 u hu)), hv3_t2]
            have hv4_rs : busVal rs v4 = busVal rs val := by
              rw [busVal_congr (fun u hu => (hv4_eq u (lt_of_lt_of_le (hrs2 u hu) hs23)).trans
                ((hv3_eq u (hrs2 u hu)).trans ((hv2_eq u (hrs1 u hu)).trans (hv1_eq u (hrs u hu)))))]
            have hv4_zs : busVal zs v4 = busVal zs val := by
              rw [busVal_congr (fun u hu => (hv4_eq u (lt_of_lt_of_le (hzs2 u hu) hs23)).trans
                ((hv3_eq u (hzs2 u hu)).trans ((hv2_eq u (lt_of_lt_of_le (hzs u hu) hs01)).trans (hv1_eq u (hzs u hu)))))]
            have hdiv2 : (busVal t2Bus v4 * busVal rs v4) / N < 2 ^ W_fixed := by
              have hprod : busVal t2Bus v4 * busVal rs v4 < N * N := by
                rw [hv4_t2, hv4_rs]; exact Nat.mul_lt_mul'' ht2k_ltN hr_lt
              exact lt_trans (Nat.div_lt_of_lt_mul hprod) hN_lt
            have hmod2 : busVal zs v4 = (busVal t2Bus v4 * busVal rs v4) % N := by
              rw [hv4_zs, hv4_t2, hv4_rs, hz_mod, Nat.mod_mul_mod, ← pow_succ, show 2 * k + 1 = j by omega]
            obtain ⟨v5, hv5_eq, hv5_sat⟩ := (hex45 v4).mp ⟨hv4_zs ▸ hz_lt, hdiv2, hmod2⟩
            refine ⟨v5, fun i hi =>
              (hv5_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))).trans
              ((hv4_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 hs23)))).trans
              ((hv3_eq i (lt_of_lt_of_le hi (le_trans hs01 hs12))).trans
              ((hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi)))), ?_⟩
            rw [gatesSat_append, gatesSat_append]
            exact ⟨mod_gatesSat_pres hg12 (fun u hu2 =>
                (hv5_eq u (lt_of_lt_of_le hu2 (le_trans hs23 hs34))).trans
                ((hv4_eq u (lt_of_lt_of_le hu2 hs23)).trans (hv3_eq u hu2))) hv2_sat,
              mod_gatesSat_pres hg34 hv5_eq hv4_sat, hv5_sat⟩
          · rintro ⟨v5, hv5_eq, hsat⟩
            rw [gatesSat_append, gatesSat_append] at hsat
            have hrs_eq : busVal rs v5 = busVal rs val := busVal_congr (fun u hu => hv5_eq u (hrs u hu))
            have hzs_eq : busVal zs v5 = busVal zs val := busVal_congr (fun u hu => hv5_eq u (hzs u hu))
            have h12 := (hex12 v5 (hrs_eq ▸ hr_lt)).mpr ⟨v5, fun _ _ => rfl, hsat.1⟩
            have h34 := (hex34 v5).mpr ⟨v5, fun _ _ => rfl, hsat.2.1⟩
            have h45 := (hex45 v5).mpr ⟨v5, fun _ _ => rfl, hsat.2.2⟩
            refine ⟨hzs_eq ▸ h45.1, ?_⟩
            calc busVal zs val = (busVal t2Bus v5 * busVal rs v5) % N := by rw [← hzs_eq, h45.2.2]
              _ = ((busVal rs val ^ k % N * (busVal rs val ^ k % N)) % N * busVal rs val) % N := by
                  rw [h34.2.2, h12.2, hrs_eq]
              _ = (busVal rs val ^ k * busVal rs val ^ k * busVal rs val) % N := by
                  simp only [Nat.mul_mod, Nat.mod_mod]
              _ = busVal rs val ^ j % N := by rw [← pow_add, ← pow_succ, show k + k + 1 = j by omega]
        · intro v₁ v₂ heq hr_lt hsat1 hsat2
          rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
          have hrs_eq : busVal rs v₁ = busVal rs v₂ := busVal_congr (fun u hu => heq u (hrs u hu))
          have h12_1 := (hex12 v₁ hr_lt).mpr ⟨v₁, fun _ _ => rfl, hsat1.1⟩
          have h12_2 := (hex12 v₂ (hrs_eq ▸ hr_lt)).mpr ⟨v₂, fun _ _ => rfl, hsat2.1⟩
          have hv1 := eq_on_allocBus_of_busVal_eq s W v₁ v₂ heq (by rw [h12_1.2, h12_2.2, hrs_eq])
          have hv2 := huniq12 v₁ v₂ hv1 hr_lt hsat1.1 hsat2.1
          have ht_eq : busVal tBus v₁ = busVal tBus v₂ := by rw [h12_1.2, h12_2.2, hrs_eq]
          have h34_1 := (hex34 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2.1⟩
          have h34_2 := (hex34 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2.1⟩
          have hv3 := eq_on_allocBus_of_busVal_eq s2 W v₁ v₂ hv2 (by rw [h34_1.2.2, h34_2.2.2, ht_eq])
          have hv4 := huniq34 v₁ v₂ hv3 hsat1.2.1 hsat2.2.1
          exact huniq45 v₁ v₂ hv4 hsat1.2.2 hsat2.2.2
        · have he2 : s2.edgeCount ≤ s.edgeCount + 2 * W_fixed + Nat.log 2 k * ((4 * C_E + 36) * W_fixed + 138) := by
            have h := hrec.2.1; rw [show s1.edgeCount = s.edgeCount from allocBus_edgeCount W s] at h; exact h
          have he4 : s4.edgeCount ≤ s2.edgeCount + (2 * C_E + 18) * W_fixed + 69 := by
            have h : s4.edgeCount ≤ s3.edgeCount + (2 * C_E + 18) * W_fixed + 69 := hmm1.2.1
            rw [show s3.edgeCount = s2.edgeCount from allocBus_edgeCount W s2] at h; exact h
          have he5 : s5.edgeCount ≤ s4.edgeCount + (2 * C_E + 18) * W_fixed + 69 := hmm2.2.1
          change s5.edgeCount ≤ _; rw [hlog, Nat.add_mul, one_mul]
          have hstep : 2 * ((2 * C_E + 18) * W_fixed + 69) = (4 * C_E + 36) * W_fixed + 138 := by ring
          omega
        · have ha1 : (s1.maxGateArity : ℝ) = (s.maxGateArity : ℝ) := by exact_mod_cast allocBus_maxGateArity W s
          have ha2 := hrec.2.2; rw [ha1] at ha2
          have ha3 : (s3.maxGateArity : ℝ) = (s2.maxGateArity : ℝ) := by exact_mod_cast allocBus_maxGateArity W s2
          have ha4 : (s4.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
            have h := hmm1.2.2; rw [ha3] at h
            exact le_trans h (max_le ha2 (le_max_right _ _))
          exact le_trans hmm2.2.2 (max_le ha4 (le_max_right _ _))

/-- Modular powering congruence gadget (`powerModGadget`): for `j ≥ 1` and `1 ≤ N < 2 ^ W`,
enforces `busVal ys val ^ j ≡ k [MOD N]` with unit multiplicity, `O(W * (1 + log j))` edges,
and `O(√(W log W))` max gate arity. -/
noncomputable def powerModGadget (j : ℕ) (hj : 1 ≤ j) (N k : ℕ) (s : CircuitState) (ys : List ℕ)
    (hys : ∀ w ∈ ys, w < s.nWires) : CircuitState :=
  let W := ys.length
  let p1 := s.allocBus W; let rBus := p1.1; let s1 := p1.2
  have hr_len : rBus.length = W := allocBus_length W s; have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hys1 : ∀ u ∈ ys, u < s1.nWires := fun u hu => lt_of_lt_of_le (hys u hu) hs01
  have hr1 : ∀ u ∈ rBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  let s2 := modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1
  have hs12 : s1.nWires ≤ s2.nWires := modReduceGadget_nWires_le N s1 ys rBus hr_len.symm hys1 hr1
  let p3 := s2.allocBus W; let zBus := p3.1; let s3 := p3.2
  have hz_len : zBus.length = W := allocBus_length W s2; have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hr3 : ∀ u ∈ rBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (hr1 u hu) (le_trans hs12 hs23)
  have hz3 : ∀ u ∈ zBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  let r4 := powerModAux j hj N s3 rBus zBus (by rw [hr_len, hz_len]) hr3 hz3; let s4 := r4.1
  have hz4 : ∀ u ∈ zBus, u < s4.nWires := fun u hu => lt_of_lt_of_le (hz3 u hu) r4.2
  clampConstGadget s4 zBus hz4 (k % N)

/-- **Lemma 4 (`lem:power-gadget`, modular powering)**: under `Model.UnconditionalLinnik5`, there
exist uniform constants `C_E, C_Δ ≥ 1` such that for every `j ≥ 1`, `1 ≤ N < 2 ^ W`, and `k : ℕ`,
`powerModGadget` enforces `busVal ys val ^ j ≡ k [MOD N]` with unit multiplicity, at most
`s.edgeCount + C_E * W * (Nat.log 2 j + 1) + 138 * Nat.log 2 j + 41` edges, and max gate arity at
most `max s.maxGateArity (C_Δ * √(W * log (W + 2)) + 96)`. -/
theorem powerModGadget_spec (hL : Model.UnconditionalLinnik5) :
    ∃ (C_E C_Δ : ℕ), 1 ≤ C_E ∧ 1 ≤ C_Δ ∧
      ∀ (j : ℕ) (hj : 1 ≤ j) (N k : ℕ), 1 ≤ N → ∀ (s : CircuitState) (ys : List ℕ),
        N < 2 ^ ys.length → ∀ (hys : ∀ w ∈ ys, w < s.nWires),
        let W := ys.length
        let s' := powerModGadget j hj N k s ys hys
        ExtendsUniquely s s' (fun val => busVal ys val ^ j ≡ k [MOD N]) ∧
        s'.edgeCount ≤ s.edgeCount + C_E * W * (Nat.log 2 j + 1) + 138 * Nat.log 2 j + 41 ∧
        (s'.maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) ((C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) + 96) := by
  obtain ⟨C₀, C_Δ, hC₀, hCΔ, hmul⟩ := mulGadget_spec hL
  refine ⟨4 * C₀ + 36, C_Δ, by omega, hCΔ, fun j hj N k hN s ys hN_lt hys => ?_⟩
  set W := ys.length
  set B_Δ : ℝ := (C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) + 96
  have hB : (6 : ℝ) ≤ B_Δ := by
    have : 0 ≤ (C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by positivity
    dsimp [B_Δ]; linarith
  have hmulW : ∀ (s0 : CircuitState) (a b c : List ℕ)
      (hab : a.length = b.length) (hac : 2 * a.length = c.length)
      (ha : ∀ w ∈ a, w < s0.nWires) (hb : ∀ w ∈ b, w < s0.nWires) (hc : ∀ w ∈ c, w < s0.nWires),
      a.length = W →
      (mulGadget s0 a b c hab hac ha hb hc).edgeCount ≤ s0.edgeCount + C₀ * W + 30 ∧
      ((mulGadget s0 a b c hab hac ha hb hc).maxGateArity : ℝ) ≤ max (s0.maxGateArity : ℝ) B_Δ := by
    intro s0 a b c hab hac ha hb hc haW
    have h := hmul s0 a b c hab hac ha hb hc
    rw [haW] at h
    exact ⟨h.2.1, h.2.2⟩
  unfold powerModGadget
  set p1 := s.allocBus W; set rBus := p1.1; set s1 := p1.2
  have hr_len : rBus.length = W := allocBus_length W s; have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
  have hys1 : ∀ u ∈ ys, u < s1.nWires := fun u hu => lt_of_lt_of_le (hys u hu) hs01
  have hr1 : ∀ u ∈ rBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  set s2 := modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1
  have hred := modReduceGadget_spec C₀ B_Δ hB hmulW N hN hN_lt s1 ys rBus rfl hr_len.symm hys1 hr1
  rcases hred.1 with ⟨hs12, g12, hg12, hind12, hex12, huniq12⟩
  set p3 := s2.allocBus W; set zBus := p3.1; set s3 := p3.2
  have hz_len : zBus.length = W := allocBus_length W s2; have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
  have hr3 : ∀ u ∈ rBus, u < s3.nWires := fun u hu => lt_of_lt_of_le (hr1 u hu) (le_trans hs12 hs23)
  have hz3 : ∀ u ∈ zBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  have hpow := powerModAux_spec C₀ B_Δ hB hmulW N hN hN_lt j hj s3 rBus zBus hr_len (by rw [hr_len, hz_len]) hr3 hz3
  set s4 := (powerModAux j hj N s3 rBus zBus (by rw [hr_len, hz_len]) hr3 hz3).1
  rcases hpow.1 with ⟨hs34, g34, hg34, hind34, hex34, huniq34⟩
  have hz4 : ∀ u ∈ zBus, u < s4.nWires := fun u hu => lt_of_lt_of_le (hz3 u hu) hs34
  set s5 := clampConstGadget s4 zBus hz4 (k % N); have hcl := clampConstGadget_spec s4 zBus hz4 (k % N)
  rcases hcl.1 with ⟨hs45, g45, hg45, hind45, hex45, huniq45⟩
  have hk_lt_W : k % N < 2 ^ W := lt_trans (Nat.mod_lt k (by omega)) hN_lt
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 hs45))),
      g12 ++ (g34 ++ g45), ?_, ?_, ?_, ?_⟩
    · rw [hg45, hg34]; change (s2.gates ++ g34) ++ g45 = s.gates ++ (g12 ++ (g34 ++ g45))
      rw [hg12]; change ((s.gates ++ g12) ++ g34) ++ g45 = s.gates ++ (g12 ++ (g34 ++ g45))
      simp [List.append_assoc]
    · intro g hg; rw [List.mem_append, List.mem_append] at hg
      rcases hg with h | h | h; exacts [hind12 g h, hind34 g h, hind45 g h]
    · intro val
      change (busVal ys val ^ j % N = k % N) ↔ _
      constructor
      · intro hmod
        have hr_ltN : busVal ys val % N < N := Nat.mod_lt _ (by omega)
        obtain ⟨v1, hv1_eq, hv1_r⟩ := exists_val_with_allocBus s W val (busVal ys val % N) (lt_trans hr_ltN hN_lt)
        have hv1_ys : busVal ys v1 = busVal ys val := busVal_congr (fun u hu => hv1_eq u (hys u hu))
        obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex12 v1).mp ⟨hv1_r ▸ hr_ltN, by rw [hv1_ys, hv1_r]⟩
        obtain ⟨v3, hv3_eq, hv3_z⟩ := exists_val_with_allocBus s2 W v2 (k % N) hk_lt_W
        have hv3_r : busVal rBus v3 = busVal ys val % N := by
          rw [busVal_congr (fun u hu => (hv3_eq u (lt_of_lt_of_le (hr1 u hu) hs12)).trans (hv2_eq u (hr1 u hu))), hv1_r]
        have hr_pow : busVal rBus v3 ^ j % N = k % N := by
          rw [hv3_r, ← Nat.pow_mod, hmod]
        obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hex34 v3 (hv3_r ▸ hr_ltN)).mp
          ⟨hv3_z ▸ Nat.mod_lt k (by omega), by rw [hv3_z, hr_pow]⟩
        have hv4_z : busVal zBus v4 = k % N := by
          rw [busVal_congr (fun u hu => hv4_eq u (hz3 u hu)), hv3_z]
        obtain ⟨v5, hv5_eq, hv5_sat⟩ := (hex45 v4).mp hv4_z
        refine ⟨v5, fun i hi =>
          (hv5_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34))))).trans
          ((hv4_eq i (lt_of_lt_of_le hi (le_trans hs01 (le_trans hs12 hs23)))).trans
          ((hv3_eq i (lt_of_lt_of_le hi (le_trans hs01 hs12))).trans
          ((hv2_eq i (lt_of_lt_of_le hi hs01)).trans (hv1_eq i hi)))), ?_⟩
        rw [gatesSat_append, gatesSat_append]
        exact ⟨mod_gatesSat_pres hg12 (fun u hu2 =>
            (hv5_eq u (lt_of_lt_of_le hu2 (le_trans hs23 hs34))).trans
            ((hv4_eq u (lt_of_lt_of_le hu2 hs23)).trans (hv3_eq u hu2))) hv2_sat,
          mod_gatesSat_pres hg34 hv5_eq hv4_sat, hv5_sat⟩
      · rintro ⟨v5, hv5_eq, hsat⟩
        rw [gatesSat_append, gatesSat_append] at hsat
        have hys_eq : busVal ys v5 = busVal ys val := busVal_congr (fun u hu => hv5_eq u (hys u hu))
        have h12 := (hex12 v5).mpr ⟨v5, fun _ _ => rfl, hsat.1⟩
        have h34 := (hex34 v5 h12.1).mpr ⟨v5, fun _ _ => rfl, hsat.2.1⟩
        have h45 := (hex45 v5).mpr ⟨v5, fun _ _ => rfl, hsat.2.2⟩
        rw [← h45, h34.2, h12.2, hys_eq, ← Nat.pow_mod]
    · intro v₁ v₂ heq hsat1 hsat2
      rw [gatesSat_append, gatesSat_append] at hsat1 hsat2
      have hys_eq : busVal ys v₁ = busVal ys v₂ := busVal_congr (fun u hu => heq u (hys u hu))
      have h12_1 := (hex12 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1⟩
      have h12_2 := (hex12 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1⟩
      have hv1 := eq_on_allocBus_of_busVal_eq s W v₁ v₂ heq (by rw [h12_1.2, h12_2.2, hys_eq])
      have hv2 := huniq12 v₁ v₂ hv1 hsat1.1 hsat2.1
      have h45_1 := (hex45 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.2.2⟩
      have h45_2 := (hex45 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.2.2⟩
      have hv3 := eq_on_allocBus_of_busVal_eq s2 W v₁ v₂ hv2 (h45_1.trans h45_2.symm)
      have hv4 := huniq34 v₁ v₂ hv3 h12_1.1 hsat1.2.1 hsat2.2.1
      exact huniq45 v₁ v₂ hv4 hsat1.2.2 hsat2.2.2
  · have he2 : s2.edgeCount ≤ s.edgeCount + (C₀ + 19) * W + 40 := by
      have h : s2.edgeCount ≤ s1.edgeCount + (C₀ + 19) * W + 40 := hred.2.1
      rw [show s1.edgeCount = s.edgeCount from allocBus_edgeCount W s] at h; exact h
    have he4 : s4.edgeCount ≤ s2.edgeCount + 2 * W + Nat.log 2 j * ((4 * C₀ + 36) * W + 138) := by
      have h : s4.edgeCount ≤ s3.edgeCount + 2 * W + Nat.log 2 j * ((4 * C₀ + 36) * W + 138) := hpow.2.1
      rw [show s3.edgeCount = s2.edgeCount from allocBus_edgeCount W s2] at h; exact h
    have he5 : s5.edgeCount ≤ s4.edgeCount + W + 1 := by
      have h : s5.edgeCount ≤ s4.edgeCount + zBus.length + 1 := hcl.2.1; rw [hz_len] at h; exact h
    change s5.edgeCount ≤ _
    have h1 : (C₀ + 19) * W + 2 * W + W ≤ (4 * C₀ + 36) * W := by
      have : (C₀ + 19) * W + 2 * W + W = (C₀ + 22) * W := by ring
      rw [this]; exact Nat.mul_le_mul_right W (by omega)
    have h2 : (4 * C₀ + 36) * W * (Nat.log 2 j + 1) + 138 * Nat.log 2 j =
        (4 * C₀ + 36) * W + Nat.log 2 j * ((4 * C₀ + 36) * W + 138) := by ring
    omega
  · have ha1 : (s1.maxGateArity : ℝ) = (s.maxGateArity : ℝ) := by exact_mod_cast allocBus_maxGateArity W s
    have ha2 := hred.2.2; rw [ha1] at ha2
    have ha3 : (s3.maxGateArity : ℝ) = (s2.maxGateArity : ℝ) := by exact_mod_cast allocBus_maxGateArity W s2
    have ha4 : (s4.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
      have h := hpow.2.2; rw [ha3] at h; exact le_trans h (max_le ha2 (le_max_right _ _))
    have ha5 : (s5.maxGateArity : ℝ) ≤ max (s4.maxGateArity : ℝ) 1 := by exact_mod_cast hcl.2.2
    exact le_trans ha5 (max_le ha4 (le_trans (by linarith) (le_max_right _ _)))

end PrimeDirichletTM2.BTNMath
