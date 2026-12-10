import PrimeDirichletTM2.BTNMath.FFTMul

/-!
# Lemma 4(a) (`lem:power-gadget`) — Linear-Edge Exact Powering Gadget (`ExactPowerGadget`)

For any `M ≥ 2` and `1 ≤ j ≤ M`, enforces `y ^ j = z` on `M`-bit unsigned integers `y, z < 2^M`
with unit multiplicity (`ExtendsUniquely`), `O(M)` edges **independent of `j`**, and max gate arity
`O(√(M log M))`.

Uses the tight prefix bit-width `B := M / j + 1`, clamping the upper `M - B` bits of `y` to `0`,
binary exponentiation with dynamic widths `W_i = B * e_i` obeying `∑ W_i ≤ 4 * M`, and equating
the lower `M` bits of `v_{t-1} = y^j` to `z` while clamping the upper `B * j - M` bits to `0`.
-/

namespace PrimeDirichletTM2.BTNMath

open CircuitState

/-! ### Reusable Bus Helpers -/

/-- Assign a freshly allocated `W`-bit bus `(s.allocBus W).1` to value `v < 2^W` without changing
any wire `< s.nWires`. -/
lemma exists_val_with_allocBus (s : CircuitState) (W : ℕ) (val : ℕ → Bool)
    (v : ℕ) (hv : v < 2 ^ W) :
    ∃ val' : ℕ → Bool,
      (∀ i < s.nWires, val' i = val i) ∧
      busVal (s.allocBus W).1 val' = v := by
  refine ⟨fun i => if i < s.nWires then val i else v.testBit (i - s.nWires), ?_, ?_⟩
  · intro i hi; simp [hi]
  · unfold busVal
    have hmap : (s.allocBus W).1.map (fun i => if i < s.nWires then val i else v.testBit (i - s.nWires)) =
        (List.range W).map (fun j => v.testBit j) := by
      apply List.ext_getElem
      · simp [allocBus]
      · intro i hi1 _
        rw [List.getElem_map, List.getElem_map, allocBus_getElem W s i (by simpa [allocBus] using hi1)]
        simp [show ¬ (s.nWires + i < s.nWires) by omega]
    rw [hmap]
    exact bitsToNatList_of_testBit W v hv

/-- Two assignments agreeing on `< s.nWires` and on `busVal (s.allocBus W).1` agree on
all wires `< (s.allocBus W).2.nWires`. -/
lemma eq_on_allocBus_of_busVal_eq (s : CircuitState) (W : ℕ) (v₁ v₂ : ℕ → Bool)
    (hpre : ∀ i < s.nWires, v₁ i = v₂ i)
    (hbus : busVal (s.allocBus W).1 v₁ = busVal (s.allocBus W).1 v₂) :
    ∀ i < (s.allocBus W).2.nWires, v₁ i = v₂ i := by
  intro i hi
  by_cases hlt : i < s.nWires
  · exact hpre i hlt
  · have hsub : i - s.nWires < W := by change i < s.nWires + W at hi; omega
    have hjeq : i = (s.allocBus W).1[i - s.nWires]'(by rw [allocBus_length]; exact hsub) := by
      rw [allocBus_getElem W s (i - s.nWires) hsub]; omega
    rw [hjeq]
    rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at hbus
    have hbit := congrFun (bitsToNat_injective (s.allocBus W).1.length hbus)
      ⟨i - s.nWires, by rw [allocBus_length]; exact hsub⟩
    simpa [List.get_eq_getElem] using hbit

private lemma gatesSat_pres {sa sb : CircuitState} {gs : List GateSpec} {va vb : ℕ → Bool}
    (hgs : sb.gates = sa.gates ++ gs) (hab : ∀ i < sb.nWires, vb i = va i)
    (hsat : GatesSat gs va) : GatesSat gs vb := by
  intro g hg
  have hmap : g.wires.map vb = g.wires.map va :=
    List.map_congr_left (fun u hu => hab u (sb.hBounds g (by rw [hgs]; exact List.mem_append_right _ hg) u hu))
  rw [hmap]; exact hsat g hg

private lemma map_eq_iff_busVal_eq {xs ys : List ℕ} (hlen : xs.length = ys.length) (val : ℕ → Bool) :
    xs.map val = ys.map val ↔ busVal xs val = busVal ys val := by
  constructor
  · intro h; unfold busVal; rw [h]
  · intro h
    rw [busVal_eq_bitsToNat, busVal_eq_bitsToNat] at h
    have h1 : bitsToNat xs.length (fun i : Fin xs.length => val (xs.get i)) =
        bitsToNat xs.length (fun i : Fin xs.length => val (ys.get (i.cast hlen))) := by
      rw [h]; unfold bitsToNat
      refine Finset.sum_bij (fun i _ => i.cast hlen.symm) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro b _; exact ⟨b.cast hlen, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; rfl
    have hfn := bitsToNat_injective xs.length h1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < xs.length := by simpa using hi1
      have hpt := congrFun hfn ⟨i, hi⟩
      simpa [List.get_eq_getElem] using hpt

private lemma eqBusGadget_extends_busVal (s : CircuitState) (xs ys : List ℕ)
    (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires) :
    ExtendsUniquely s (eqBusGadget s xs ys hlen hxs hys)
      (fun val => busVal xs val = busVal ys val) := by
  have h := (eqBusGadget_spec s xs ys hlen hxs hys).1
  have heq : (fun val => xs.map val = ys.map val) = (fun val => busVal xs val = busVal ys val) := by
    funext val; exact propext (map_eq_iff_busVal_eq hlen val)
  rwa [heq] at h

private lemma pow_lt_two_pow_mul {y B e : ℕ} (he : 1 ≤ e) (hy : y < 2 ^ B) : y ^ e < 2 ^ (B * e) := by
  calc y ^ e < (2 ^ B) ^ e := Nat.pow_lt_pow_left hy (by omega)
    _ = 2 ^ (B * e) := (pow_mul 2 B e).symm

/-! ### Dynamic-Width Binary Exponentiation Core (`exactPowerAux`) -/

/-- Dynamic-width binary exponentiation core: given a `B`-bit base bus `yLow` and a `B * e`-bit
output bus `vs` (`B ≥ 1, e ≥ 1`), builds a `CircuitState` extension enforcing
`busVal vs val = (busVal yLow val) ^ e` using intermediate widths `W_i = B * e_i`. -/
noncomputable def exactPowerAux (B e : ℕ) (hB : 1 ≤ B) (he : 1 ≤ e) (s : CircuitState)
    (yLow vs : List ℕ) (hyLen : yLow.length = B) (hvLen : vs.length = B * e)
    (hyBnd : ∀ u ∈ yLow, u < s.nWires) (hvBnd : ∀ u ∈ vs, u < s.nWires) :
    { s' : CircuitState // s.nWires ≤ s'.nWires } :=
  if he1 : e = 1 then
    let s' := eqBusGadget s yLow vs (by rw [hyLen, hvLen, he1, mul_one]) hyBnd hvBnd
    ⟨s', (eqBusGadget_spec s yLow vs _ hyBnd hvBnd).1.1⟩
  else
    let k := e / 2
    have hk1 : 1 ≤ k := by omega
    have hke : k < e := by omega
    let p1 := s.allocBus (B * k); let prev := p1.1; let s1 := p1.2
    have hs01 : s.nWires ≤ s1.nWires := Nat.le_add_right _ _
    have hprevLen : prev.length = B * k := allocBus_length (B * k) s
    have hprevBnd : ∀ u ∈ prev, u < s1.nWires := fun u hu => (allocBus_bounds (B * k) s u hu).2
    let rec1 := exactPowerAux B k hB hk1 s1 yLow prev hyLen hprevLen
      (fun u hu => lt_of_lt_of_le (hyBnd u hu) hs01) hprevBnd
    let s2 := rec1.val
    have hs12 : s1.nWires ≤ s2.nWires := rec1.property
    have hs02 : s.nWires ≤ s2.nWires := le_trans hs01 hs12
    if hpar : e % 2 = 0 then
      have hv2 : 2 * prev.length = vs.length := by
        rw [hprevLen, hvLen]; have : e = 2 * k := by omega
        rw [this]; ring
      let s3 := mulGadget s2 prev prev vs rfl hv2
        (fun u hu => lt_of_lt_of_le (hprevBnd u hu) hs12)
        (fun u hu => lt_of_lt_of_le (hprevBnd u hu) hs12)
        (fun u hu => lt_of_lt_of_le (hvBnd u hu) hs02)
      ⟨s3, le_trans hs02 (mulGadget_nWires_le s2 prev prev vs _ _ _ _ _)⟩
    else
      let p2 := s2.allocBus (2 * (B * k)); let sq := p2.1; let s3 := p2.2
      have hs23 : s2.nWires ≤ s3.nWires := Nat.le_add_right _ _
      have hsqLen : sq.length = 2 * (B * k) := allocBus_length _ s2
      have hsqBnd : ∀ u ∈ sq, u < s3.nWires := fun u hu => (allocBus_bounds _ s2 u hu).2
      let s4 := mulGadget s3 prev prev sq rfl (by rw [hprevLen, hsqLen])
        (fun u hu => lt_of_lt_of_le (hprevBnd u hu) (le_trans hs12 hs23))
        (fun u hu => lt_of_lt_of_le (hprevBnd u hu) (le_trans hs12 hs23)) hsqBnd
      have hs34 : s3.nWires ≤ s4.nWires := mulGadget_nWires_le s3 prev prev sq _ _ _ _ _
      let padW := 2 * (B * k) - B
      have hB_le : B ≤ 2 * (B * k) := by nlinarith
      let p3 := s4.allocBus padW; let yPad := p3.1; let s5 := p3.2
      let p4 := s5.allocBus padW; let vPad := p4.1; let s6 := p4.2
      have hypBnd : ∀ u ∈ yPad, u < s6.nWires := fun u hu =>
        lt_of_lt_of_le (allocBus_bounds padW s4 u hu).2 (Nat.le_add_right _ _)
      have hvpBnd : ∀ u ∈ vPad, u < s6.nWires := fun u hu => (allocBus_bounds padW s5 u hu).2
      let s7 := clampConstGadget s6 yPad hypBnd 0
      have hs67 : s6.nWires ≤ s7.nWires := (clampConstGadget_spec s6 yPad hypBnd 0).1.1
      let s8 := clampConstGadget s7 vPad (fun u hu => lt_of_lt_of_le (hvpBnd u hu) hs67) 0
      have hs78 : s7.nWires ≤ s8.nWires := (clampConstGadget_spec s7 vPad _ 0).1.1
      have hs48 : s4.nWires ≤ s8.nWires :=
        le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_trans hs67 hs78)
      have hs08 : s.nWires ≤ s8.nWires := le_trans hs02 (le_trans hs23 (le_trans hs34 hs48))
      let yExt := yLow ++ yPad
      let vExt := vs ++ vPad
      have hyExtLen : sq.length = yExt.length := by
        simp only [yExt, List.length_append, hsqLen, hyLen, yPad, p3, allocBus_length, padW]; omega
      have hvExtLen : 2 * sq.length = vExt.length := by
        have he_eq : e = 2 * k + 1 := by omega
        have hBe : B * e = 2 * (B * k) + B := by rw [he_eq]; ring
        simp only [vExt, List.length_append, hsqLen, hvLen, hBe, vPad, p4, allocBus_length, padW]; omega
      have hsqBnd8 : ∀ u ∈ sq, u < s8.nWires := fun u hu => lt_of_lt_of_le (hsqBnd u hu) (le_trans hs34 hs48)
      have hyExtBnd : ∀ u ∈ yExt, u < s8.nWires := fun u hu => by
        rw [List.mem_append] at hu; rcases hu with h | h
        · exact lt_of_lt_of_le (hyBnd u h) hs08
        · exact lt_of_lt_of_le (hypBnd u h) (le_trans hs67 hs78)
      have hvExtBnd : ∀ u ∈ vExt, u < s8.nWires := fun u hu => by
        rw [List.mem_append] at hu; rcases hu with h | h
        · exact lt_of_lt_of_le (hvBnd u h) hs08
        · exact lt_of_lt_of_le (hvpBnd u h) (le_trans hs67 hs78)
      let s9 := mulGadget s8 sq yExt vExt hyExtLen hvExtLen hsqBnd8 hyExtBnd hvExtBnd
      ⟨s9, le_trans hs08 (mulGadget_nWires_le s8 sq yExt vExt _ _ _ _ _)⟩
termination_by e

/-- Helper lemma: even step (`e = 2 * k`) semantics and uniqueness for `exactPowerAux`. -/
private lemma exactPowerAux_even_step {B k : ℕ} (hk : 1 ≤ k) {s s2 s3 : CircuitState}
    {yLow prev vs : List ℕ}
    (hyLen : yLow.length = B)
    (hyBnd : ∀ u ∈ yLow, u < s.nWires) (hvBnd : ∀ u ∈ vs, u < s.nWires)
    (hprev : prev = (s.allocBus (B * k)).1)
    (hrec : ExtendsUniquely (s.allocBus (B * k)).2 s2 (fun val => busVal yLow val ^ k = busVal prev val))
    (hmul : ExtendsUniquely s2 s3 (fun val => busVal prev val * busVal prev val = busVal vs val)) :
    ExtendsUniquely s s3 (fun val => busVal yLow val ^ (2 * k) = busVal vs val) := by
  set s1 := (s.allocBus (B * k)).2
  rcases hrec with ⟨hw12, g1, hg1, hind1, hex1, huniq1⟩
  rcases hmul with ⟨hw23, g2, hg2, hind2, hex2, huniq2⟩
  have hs02 : s.nWires ≤ s2.nWires := le_trans (Nat.le_add_right _ _) hw12
  refine ⟨le_trans hs02 hw23, g1 ++ g2, by rw [hg2, hg1]; change s.gates ++ g1 ++ g2 = _; simp [List.append_assoc],
    ?_, ?_, ?_⟩
  · intro g hg; rw [List.mem_append] at hg; rcases hg with h | h; exact hind1 g h; exact hind2 g h
  · intro val
    constructor
    · intro hpow
      have hy_lt : busVal yLow val < 2 ^ B := by simpa [hyLen] using busVal_lt yLow val
      obtain ⟨v1, hv1_old, hv1_prev⟩ := exists_val_with_allocBus s (B * k) val (busVal yLow val ^ k) (pow_lt_two_pow_mul hk hy_lt)
      rw [← hprev] at hv1_prev
      have hrec_v1 : busVal yLow v1 ^ k = busVal prev v1 := by
        rw [busVal_congr (fun u hu => hv1_old u (hyBnd u hu)), hv1_prev]
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex1 v1).mp hrec_v1
      have hmul_v2 : busVal prev v2 * busVal prev v2 = busVal vs v2 := by
        have hpv : busVal prev v2 = busVal yLow val ^ k := by
          rw [busVal_congr (fun u hu => hv2_eq u (by rw [hprev] at hu; exact (allocBus_bounds _ s u hu).2)), hv1_prev]
        have hzv : busVal vs v2 = busVal vs val :=
          busVal_congr (fun u hu => (hv2_eq u (lt_of_lt_of_le (hvBnd u hu) (Nat.le_add_right _ _))).trans (hv1_old u (hvBnd u hu)))
        rw [hpv, hzv, ← hpow, two_mul, pow_add]
      obtain ⟨v3, hv3_eq, hv3_sat⟩ := (hex2 v2).mp hmul_v2
      refine ⟨v3, fun i hi => (hv3_eq i (lt_of_lt_of_le hi hs02)).trans
        ((hv2_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv1_old i hi)), ?_⟩
      rw [gatesSat_append]; exact ⟨gatesSat_pres hg1 hv3_eq hv2_sat, hv3_sat⟩
    · rintro ⟨v3, hv3_old, hsat⟩
      rw [gatesSat_append] at hsat
      have h1 : busVal yLow v3 ^ k = busVal prev v3 := (hex1 v3).mpr ⟨v3, fun _ _ => rfl, hsat.1⟩
      have h2 : busVal prev v3 * busVal prev v3 = busVal vs v3 := (hex2 v3).mpr ⟨v3, fun _ _ => rfl, hsat.2⟩
      rw [← h1, ← pow_add, ← two_mul, busVal_congr (fun u hu => hv3_old u (hyBnd u hu)),
          busVal_congr (fun u hu => hv3_old u (hvBnd u hu))] at h2
      exact h2
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    rw [gatesSat_append] at hsat1 hsat2
    have h1 := (hex1 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1⟩
    have h2 := (hex1 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1⟩
    have hprev_eq : busVal (s.allocBus (B * k)).1 v₁ = busVal (s.allocBus (B * k)).1 v₂ := by
      rw [← hprev, ← h1, ← h2, busVal_congr (fun u hu => heq u (hyBnd u hu))]
    have heq1 := eq_on_allocBus_of_busVal_eq s (B * k) v₁ v₂ heq hprev_eq
    exact huniq2 v₁ v₂ (huniq1 v₁ v₂ heq1 hsat1.1 hsat2.1) hsat1.2 hsat2.2 i hi

/-- Helper lemma: odd step (`e = 2 * k + 1`) semantics and uniqueness for `exactPowerAux`. -/
private lemma exactPowerAux_odd_step {B k padW : ℕ} (hk : 1 ≤ k) {s s2 s4 s7 s8 s9 : CircuitState}
    {yLow prev sq yPad vPad vs : List ℕ}
    (hyLen : yLow.length = B)
    (hyBnd : ∀ u ∈ yLow, u < s.nWires) (hvBnd : ∀ u ∈ vs, u < s.nWires)
    (hprev : prev = (s.allocBus (B * k)).1)
    (hsq : sq = (s2.allocBus (2 * (B * k))).1)
    (hyPad : yPad = (s4.allocBus padW).1)
    (hvPad : vPad = ((s4.allocBus padW).2.allocBus padW).1)
    (hrec : ExtendsUniquely (s.allocBus (B * k)).2 s2 (fun val => busVal yLow val ^ k = busVal prev val))
    (hsqG : ExtendsUniquely (s2.allocBus (2 * (B * k))).2 s4 (fun val => busVal prev val * busVal prev val = busVal sq val))
    (hclY : ExtendsUniquely ((s4.allocBus padW).2.allocBus padW).2 s7 (fun val => busVal yPad val = 0))
    (hclV : ExtendsUniquely s7 s8 (fun val => busVal vPad val = 0))
    (hmul : ExtendsUniquely s8 s9 (fun val => busVal sq val * busVal (yLow ++ yPad) val = busVal (vs ++ vPad) val)) :
    ExtendsUniquely s s9 (fun val => busVal yLow val ^ (2 * k + 1) = busVal vs val) := by
  set s1 := (s.allocBus (B * k)).2; set s3 := (s2.allocBus (2 * (B * k))).2
  set s5 := (s4.allocBus padW).2; set s6 := (s5.allocBus padW).2
  rcases hrec with ⟨hw12, g1, hg1, hind1, hex1, huniq1⟩
  rcases hsqG with ⟨hw34, g2, hg2, hind2, hex2, huniq2⟩
  rcases hclY with ⟨hw67, g3, hg3, hind3, hex3, huniq3⟩
  rcases hclV with ⟨hw78, g4, hg4, hind4, hex4, huniq4⟩
  rcases hmul with ⟨hw89, g5, hg5, hind5, hex5, huniq5⟩
  have hs02 : s.nWires ≤ s2.nWires := le_trans (Nat.le_add_right _ _) hw12
  have hs24 : s2.nWires ≤ s4.nWires := le_trans (Nat.le_add_right _ _) hw34
  have hs46 : s4.nWires ≤ s6.nWires := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hs68 : s6.nWires ≤ s8.nWires := le_trans hw67 hw78
  have hs08 : s.nWires ≤ s8.nWires := le_trans hs02 (le_trans hs24 (le_trans hs46 hs68))
  refine ⟨le_trans hs08 hw89, g1 ++ g2 ++ g3 ++ g4 ++ g5, ?_, ?_, ?_, ?_⟩
  · rw [hg5, hg4, hg3]; change s4.gates ++ g3 ++ g4 ++ g5 = _
    rw [hg2]; change s2.gates ++ g2 ++ g3 ++ g4 ++ g5 = _
    rw [hg1]; change s.gates ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 = _; simp [List.append_assoc]
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with (((h | h) | h) | h) | h
    · exact hind1 g h
    · exact hind2 g h
    · exact hind3 g h
    · exact hind4 g h
    · exact hind5 g h
  · intro val
    constructor
    · intro hpow
      have hy_lt : busVal yLow val < 2 ^ B := by simpa [hyLen] using busVal_lt yLow val
      obtain ⟨v1, hv1_old, hv1_p⟩ := exists_val_with_allocBus s (B * k) val (busVal yLow val ^ k) (pow_lt_two_pow_mul hk hy_lt)
      rw [← hprev] at hv1_p
      obtain ⟨v2, hv2_eq, hv2_sat⟩ := (hex1 v1).mp (by
        change busVal yLow v1 ^ k = busVal prev v1
        rw [busVal_congr (fun u hu => hv1_old u (hyBnd u hu)), hv1_p])
      have hv2_0 : ∀ i < s.nWires, v2 i = val i := fun i hi =>
        (hv2_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv1_old i hi)
      have hv2_p : busVal prev v2 = busVal yLow val ^ k := by
        rw [busVal_congr (fun u hu => hv2_eq u (by rw [hprev] at hu; exact (allocBus_bounds _ s u hu).2)), hv1_p]
      have hsq_lt : busVal yLow val ^ (2 * k) < 2 ^ (2 * (B * k)) := by
        rw [show 2 * (B * k) = B * (2 * k) by ring]; exact pow_lt_two_pow_mul (by omega) hy_lt
      obtain ⟨v3, hv3_eq, hv3_sq⟩ := exists_val_with_allocBus s2 (2 * (B * k)) v2 (busVal yLow val ^ (2 * k)) hsq_lt
      rw [← hsq] at hv3_sq
      obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hex2 v3).mp (by
        change busVal prev v3 * busVal prev v3 = busVal sq v3
        have hp3 : busVal prev v3 = busVal yLow val ^ k := by
          rw [busVal_congr (fun u hu => hv3_eq u (lt_of_lt_of_le (by rw [hprev] at hu; exact (allocBus_bounds _ s u hu).2) hw12)), hv2_p]
        rw [hp3, hv3_sq, two_mul, pow_add])
      have hv4_2 : ∀ i < s2.nWires, v4 i = v2 i := fun i hi =>
        (hv4_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv3_eq i hi)
      have hv4_sq : busVal sq v4 = busVal yLow val ^ (2 * k) := by
        rw [busVal_congr (fun u hu => hv4_eq u (by rw [hsq] at hu; exact (allocBus_bounds _ s2 u hu).2)), hv3_sq]
      obtain ⟨v5, hv5_eq, hv5_yp⟩ := exists_val_with_allocBus s4 padW v4 0 (Nat.two_pow_pos padW)
      rw [← hyPad] at hv5_yp
      obtain ⟨v6, hv6_eq, hv6_vp⟩ := exists_val_with_allocBus s5 padW v5 0 (Nat.two_pow_pos padW)
      rw [← hvPad] at hv6_vp
      obtain ⟨v7, hv7_eq, hv7_sat⟩ := (hex3 v6).mp (by
        change busVal yPad v6 = 0
        rw [busVal_congr (fun u hu => hv6_eq u (by rw [hyPad] at hu; exact (allocBus_bounds _ s4 u hu).2)), hv5_yp])
      obtain ⟨v8, hv8_eq, hv8_sat⟩ := (hex4 v7).mp (by
        change busVal vPad v7 = 0
        rw [busVal_congr (fun u hu => hv7_eq u (by rw [hvPad] at hu; exact (allocBus_bounds _ s5 u hu).2)), hv6_vp])
      have hv8_6 : ∀ i < s6.nWires, v8 i = v6 i := fun i hi =>
        (hv8_eq i (lt_of_lt_of_le hi hw67)).trans (hv7_eq i hi)
      have hv8_4 : ∀ i < s4.nWires, v8 i = v4 i := fun i hi =>
        (hv8_6 i (lt_of_lt_of_le hi hs46)).trans ((hv6_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv5_eq i hi))
      have hv8_0 : ∀ i < s.nWires, v8 i = val i := fun i hi =>
        (hv8_4 i (lt_of_lt_of_le hi (le_trans hs02 hs24))).trans ((hv4_2 i (lt_of_lt_of_le hi hs02)).trans (hv2_0 i hi))
      have hsq8 : busVal sq v8 = busVal yLow val ^ (2 * k) := by
        rw [busVal_congr (fun u hu => hv8_4 u (lt_of_lt_of_le (by rw [hsq] at hu; exact (allocBus_bounds _ s2 u hu).2) hw34)), hv4_sq]
      have hy8 : busVal yLow v8 = busVal yLow val := busVal_congr (fun u hu => hv8_0 u (hyBnd u hu))
      have hyp8 : busVal yPad v8 = 0 := by
        rw [busVal_congr (fun u hu => (hv8_6 u (lt_of_lt_of_le (by rw [hyPad] at hu; exact (allocBus_bounds _ s4 u hu).2) (Nat.le_add_right _ _))).trans
          (hv6_eq u (by rw [hyPad] at hu; exact (allocBus_bounds _ s4 u hu).2))), hv5_yp]
      have hv8 : busVal vs v8 = busVal vs val := busVal_congr (fun u hu => hv8_0 u (hvBnd u hu))
      have hvp8 : busVal vPad v8 = 0 := by
        rw [busVal_congr (fun u hu => hv8_6 u (by rw [hvPad] at hu; exact (allocBus_bounds _ s5 u hu).2)), hv6_vp]
      have hmul_v8 : busVal sq v8 * busVal (yLow ++ yPad) v8 = busVal (vs ++ vPad) v8 := by
        rw [busVal_append, busVal_append, hsq8, hy8, hyp8, hv8, hvp8, mul_zero, add_zero, mul_zero, add_zero, ← hpow, pow_succ]
      obtain ⟨v9, hv9_eq, hv9_sat⟩ := (hex5 v8).mp hmul_v8
      refine ⟨v9, fun i hi => (hv9_eq i (lt_of_lt_of_le hi hs08)).trans (hv8_0 i hi), ?_⟩
      simp only [gatesSat_append]
      exact ⟨⟨⟨⟨gatesSat_pres hg1 (fun i hi => (hv9_eq i (lt_of_lt_of_le hi (le_trans hs24 (le_trans hs46 hs68)))).trans
          ((hv8_4 i (lt_of_lt_of_le hi hs24)).trans (hv4_2 i hi))) hv2_sat,
        gatesSat_pres hg2 (fun i hi => (hv9_eq i (lt_of_lt_of_le hi (le_trans hs46 hs68))).trans (hv8_4 i hi)) hv4_sat⟩,
        gatesSat_pres hg3 (fun i hi => (hv9_eq i (lt_of_lt_of_le hi hw78)).trans (hv8_eq i hi)) hv7_sat⟩,
        gatesSat_pres hg4 hv9_eq hv8_sat⟩, hv9_sat⟩
    · rintro ⟨v9, hv9_old, hsat⟩
      simp only [gatesSat_append] at hsat
      have h1 : busVal yLow v9 ^ k = busVal prev v9 := (hex1 v9).mpr ⟨v9, fun _ _ => rfl, hsat.1.1.1.1⟩
      have h2 : busVal prev v9 * busVal prev v9 = busVal sq v9 := (hex2 v9).mpr ⟨v9, fun _ _ => rfl, hsat.1.1.1.2⟩
      have h3 : busVal yPad v9 = 0 := (hex3 v9).mpr ⟨v9, fun _ _ => rfl, hsat.1.1.2⟩
      have h4 : busVal vPad v9 = 0 := (hex4 v9).mpr ⟨v9, fun _ _ => rfl, hsat.1.2⟩
      have h5 : busVal sq v9 * busVal (yLow ++ yPad) v9 = busVal (vs ++ vPad) v9 := (hex5 v9).mpr ⟨v9, fun _ _ => rfl, hsat.2⟩
      rw [busVal_append, busVal_append, h3, h4, mul_zero, add_zero, mul_zero, add_zero, ← h2, ← h1,
          ← pow_add, ← two_mul, ← pow_succ,
          busVal_congr (fun u hu => hv9_old u (hyBnd u hu)),
          busVal_congr (fun u hu => hv9_old u (hvBnd u hu))] at h5
      exact h5
  · intro v₁ v₂ heq hsat1 hsat2 i hi
    simp only [gatesSat_append] at hsat1 hsat2
    have hprev_eq : busVal (s.allocBus (B * k)).1 v₁ = busVal (s.allocBus (B * k)).1 v₂ := by
      rw [← hprev, ← (hex1 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1.1.1⟩,
          ← (hex1 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1.1.1⟩,
          busVal_congr (fun u hu => heq u (hyBnd u hu))]
    have e2 := huniq1 v₁ v₂ (eq_on_allocBus_of_busVal_eq s (B * k) v₁ v₂ heq hprev_eq) hsat1.1.1.1.1 hsat2.1.1.1.1
    have hsq_eq : busVal (s2.allocBus (2 * (B * k))).1 v₁ = busVal (s2.allocBus (2 * (B * k))).1 v₂ := by
      rw [← hsq, ← (hex2 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1.1.2⟩,
          ← (hex2 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1.1.2⟩,
          busVal_congr (fun u hu => e2 u (lt_of_lt_of_le (by rw [hprev] at hu; exact (allocBus_bounds _ s u hu).2) hw12))]
    have e4 := huniq2 v₁ v₂ (eq_on_allocBus_of_busVal_eq s2 (2 * (B * k)) v₁ v₂ e2 hsq_eq) hsat1.1.1.1.2 hsat2.1.1.1.2
    have hyp_eq : busVal (s4.allocBus padW).1 v₁ = busVal (s4.allocBus padW).1 v₂ := by
      rw [← hyPad, (hex3 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1.2⟩, (hex3 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1.2⟩]
    have e5 := eq_on_allocBus_of_busVal_eq s4 padW v₁ v₂ e4 hyp_eq
    have hvp_eq : busVal (s5.allocBus padW).1 v₁ = busVal (s5.allocBus padW).1 v₂ := by
      rw [← hvPad, (hex4 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.2⟩, (hex4 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.2⟩]
    have e6 := eq_on_allocBus_of_busVal_eq s5 padW v₁ v₂ e5 hvp_eq
    exact huniq5 v₁ v₂ (huniq4 v₁ v₂ (huniq3 v₁ v₂ e6 hsat1.1.1.2 hsat2.1.1.2) hsat1.1.2 hsat2.1.2) hsat1.2 hsat2.2 i hi

/-- Inductive specification of `exactPowerAux`: linear edge bound `(3 * C_E + 70) * B * e`
and uniform max-arity bound `B_Δ` across all widths `≤ B * e`. -/
private lemma exactPowerAux_spec (C_E : ℕ) (B_Δ : ℝ) (hB_Δ : (6 : ℝ) ≤ B_Δ) (W_max : ℕ)
    (hmul : ∀ (s : CircuitState) (xs ys zs : List ℕ)
        (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
        (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
        (hzs : ∀ w ∈ zs, w < s.nWires),
        xs.length ≤ W_max →
        let s' := mulGadget s xs ys zs hxy hxz hxs hys hzs
        s'.edgeCount ≤ s.edgeCount + C_E * xs.length + 30 ∧
        (s'.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ)
    (B e : ℕ) (hB : 1 ≤ B) (he : 1 ≤ e) (hBe_max : B * e ≤ W_max)
    (s : CircuitState) (yLow vs : List ℕ)
    (hyLen : yLow.length = B) (hvLen : vs.length = B * e)
    (hyBnd : ∀ u ∈ yLow, u < s.nWires) (hvBnd : ∀ u ∈ vs, u < s.nWires) :
    let s' := (exactPowerAux B e hB he s yLow vs hyLen hvLen hyBnd hvBnd).val
    ExtendsUniquely s s' (fun val => busVal yLow val ^ e = busVal vs val) ∧
    s'.edgeCount ≤ s.edgeCount + (3 * C_E + 70) * (B * e) ∧
    (s'.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
  induction e using Nat.strong_induction_on generalizing s vs with
  | h e ih =>
    unfold exactPowerAux
    by_cases he1 : e = 1
    · rw [dite_eq_left he1]; subst he1
      have heq := eqBusGadget_spec s yLow vs (by rw [hyLen, hvLen, mul_one]) hyBnd hvBnd
      have hext := eqBusGadget_extends_busVal s yLow vs (by rw [hyLen, hvLen, mul_one]) hyBnd hvBnd
      refine ⟨?_, ?_, ?_⟩
      · simpa only [pow_one] using hext
      · have h1 := heq.2.1; nlinarith
      · have h1 : ((eqBusGadget s yLow vs (by rw [hyLen, hvLen, mul_one]) hyBnd hvBnd).maxGateArity : ℝ) ≤
            max (s.maxGateArity : ℝ) 2 := by exact_mod_cast heq.2.2
        exact le_trans h1 (max_le_max_left _ (by linarith))
    · rw [dite_eq_right he1]
      set k := e / 2
      have hk1 : 1 ≤ k := by omega
      have hke : k < e := by omega
      have hBk_pos : 1 ≤ B * k := Nat.mul_pos hB hk1
      have h2Bk_le : 2 * (B * k) ≤ B * e := by
        calc 2 * (B * k) = B * (2 * k) := by ring
          _ ≤ B * e := Nat.mul_le_mul_left B (by omega)
      set prev := (s.allocBus (B * k)).1; set s1 := (s.allocBus (B * k)).2
      have hprevLen : prev.length = B * k := allocBus_length (B * k) s
      have hprevBnd : ∀ u ∈ prev, u < s1.nWires := fun u hu => (allocBus_bounds (B * k) s u hu).2
      have hrec := ih k hke hk1 (by omega) s1 prev hprevLen
        (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd
      set rec1 := exactPowerAux B k hB hk1 s1 yLow prev hyLen hprevLen
        (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd
      set s2 := rec1.val
      by_cases hpar : e % 2 = 0
      · rw [dite_eq_left hpar]
        have he_eq : e = 2 * k := by omega
        have hv2 : 2 * prev.length = vs.length := by rw [hprevLen, hvLen, he_eq]; ring
        have hprevBnd2 : ∀ u ∈ prev, u < s2.nWires := fun u hu => lt_of_lt_of_le (hprevBnd u hu) rec1.property
        have hvBnd2 : ∀ u ∈ vs, u < s2.nWires := fun u hu => lt_of_lt_of_le (hvBnd u hu) (le_trans (Nat.le_add_right _ _) rec1.property)
        have hmul_ext := mulGadget_extendsUniquely s2 prev prev vs rfl hv2 hprevBnd2 hprevBnd2 hvBnd2
        have hmul_b := hmul s2 prev prev vs rfl hv2 hprevBnd2 hprevBnd2 hvBnd2 (by rw [hprevLen]; omega)
        refine ⟨?_, ?_, ?_⟩
        · have hstep := exactPowerAux_even_step hk1 hyLen hyBnd hvBnd rfl hrec.1 hmul_ext
          rwa [← he_eq] at hstep
        · have h1 : s2.edgeCount ≤ s.edgeCount + (3 * C_E + 70) * (B * k) := by
            simpa [s2, rec1, s1, allocBus_edgeCount] using hrec.2.1
          have h2 : (mulGadget s2 prev prev vs rfl hv2 hprevBnd2 hprevBnd2 hvBnd2).edgeCount ≤
              s2.edgeCount + C_E * (B * k) + 30 := by
            have := hmul_b.1
            have hce : C_E * prev.length = C_E * (B * k) := congrArg (C_E * ·) hprevLen
            omega
          have hstep : C_E * (B * k) + 30 ≤ (3 * C_E + 70) * (B * k) := by
            have h1' : C_E * (B * k) + 30 * (B * k) ≤ (3 * C_E + 70) * (B * k) := by nlinarith
            have h30 : 30 ≤ 30 * (B * k) := Nat.le_mul_of_pos_right 30 hBk_pos
            omega
          have hdbl : (3 * C_E + 70) * (B * k) + (3 * C_E + 70) * (B * k) ≤ (3 * C_E + 70) * (B * e) := by
            calc (3 * C_E + 70) * (B * k) + (3 * C_E + 70) * (B * k)
                = (3 * C_E + 70) * (2 * (B * k)) := by ring
              _ ≤ (3 * C_E + 70) * (B * e) := Nat.mul_le_mul_left _ h2Bk_le
          exact le_trans h2 (by omega)
        · have h1 : (s2.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
            simpa [s2, rec1, s1, allocBus_maxGateArity] using hrec.2.2
          exact le_trans hmul_b.2 (max_le h1 (le_max_right _ _))
      · rw [dite_eq_right hpar]
        have he_eq : e = 2 * k + 1 := by omega
        set sq := (s2.allocBus (2 * (B * k))).1; set s3 := (s2.allocBus (2 * (B * k))).2
        have hsqLen : sq.length = 2 * (B * k) := allocBus_length _ s2
        have hsqBnd : ∀ u ∈ sq, u < s3.nWires := fun u hu => (allocBus_bounds _ s2 u hu).2
        have hprevBnd3 : ∀ u ∈ prev, u < s3.nWires := fun u hu =>
          lt_of_lt_of_le (hprevBnd u hu) (le_trans rec1.property (Nat.le_add_right _ _))
        have hsq_ext := mulGadget_extendsUniquely s3 prev prev sq rfl (by rw [hprevLen, hsqLen]) hprevBnd3 hprevBnd3 hsqBnd
        have hsq_b := hmul s3 prev prev sq rfl (by rw [hprevLen, hsqLen]) hprevBnd3 hprevBnd3 hsqBnd (by rw [hprevLen]; omega)
        set s4 := mulGadget s3 prev prev sq rfl (by rw [hprevLen, hsqLen]) hprevBnd3 hprevBnd3 hsqBnd
        set padW := 2 * (B * k) - B
        set yPad := (s4.allocBus padW).1; set s5 := (s4.allocBus padW).2
        set vPad := (s5.allocBus padW).1; set s6 := (s5.allocBus padW).2
        have hypBnd : ∀ u ∈ yPad, u < s6.nWires := fun u hu =>
          lt_of_lt_of_le (allocBus_bounds padW s4 u hu).2 (Nat.le_add_right _ _)
        have hvpBnd : ∀ u ∈ vPad, u < s6.nWires := fun u hu => (allocBus_bounds padW s5 u hu).2
        have hclY := clampConstGadget_spec s6 yPad hypBnd 0
        set s7 := clampConstGadget s6 yPad hypBnd 0
        have hclV := clampConstGadget_spec s7 vPad (fun u hu => lt_of_lt_of_le (hvpBnd u hu) hclY.1.1) 0
        set s8 := clampConstGadget s7 vPad (fun u hu => lt_of_lt_of_le (hvpBnd u hu) hclY.1.1) 0
        have hs48 : s4.nWires ≤ s8.nWires :=
          le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_trans hclY.1.1 hclV.1.1)
        have hs08 : s.nWires ≤ s8.nWires :=
          le_trans (le_trans (Nat.le_add_right _ _) rec1.property) (le_trans (Nat.le_add_right _ _) (le_trans hsq_ext.1 hs48))
        have hB_le : B ≤ 2 * (B * k) := by nlinarith
        have hyExtLen : sq.length = (yLow ++ yPad).length := by
          simp only [List.length_append, hsqLen, hyLen, yPad, allocBus_length, padW]; omega
        have hvExtLen : 2 * sq.length = (vs ++ vPad).length := by
          have hBe : B * e = 2 * (B * k) + B := by rw [he_eq]; ring
          simp only [List.length_append, hsqLen, hvLen, hBe, vPad, allocBus_length, padW]; omega
        have hsqBnd8 : ∀ u ∈ sq, u < s8.nWires := fun u hu => lt_of_lt_of_le (hsqBnd u hu) (le_trans hsq_ext.1 hs48)
        have hyExtBnd : ∀ u ∈ yLow ++ yPad, u < s8.nWires := fun u hu => by
          rw [List.mem_append] at hu; rcases hu with h | h
          · exact lt_of_lt_of_le (hyBnd u h) hs08
          · exact lt_of_lt_of_le (hypBnd u h) (le_trans hclY.1.1 hclV.1.1)
        have hvExtBnd : ∀ u ∈ vs ++ vPad, u < s8.nWires := fun u hu => by
          rw [List.mem_append] at hu; rcases hu with h | h
          · exact lt_of_lt_of_le (hvBnd u h) hs08
          · exact lt_of_lt_of_le (hvpBnd u h) (le_trans hclY.1.1 hclV.1.1)
        have hm2_ext := mulGadget_extendsUniquely s8 sq (yLow ++ yPad) (vs ++ vPad) hyExtLen hvExtLen hsqBnd8 hyExtBnd hvExtBnd
        have hm2_b := hmul s8 sq (yLow ++ yPad) (vs ++ vPad) hyExtLen hvExtLen hsqBnd8 hyExtBnd hvExtBnd (by rw [hsqLen]; omega)
        refine ⟨?_, ?_, ?_⟩
        · have hstep := exactPowerAux_odd_step hk1 hyLen hyBnd hvBnd rfl rfl rfl rfl
            hrec.1 hsq_ext hclY.1 hclV.1 hm2_ext
          rwa [← he_eq] at hstep
        · have e2 : s2.edgeCount ≤ s.edgeCount + (3 * C_E + 70) * (B * k) := by
            simpa [s2, rec1, s1, allocBus_edgeCount] using hrec.2.1
          have e4 : s4.edgeCount ≤ s2.edgeCount + C_E * (B * k) + 30 := by
            have h0 := hsq_b.1
            have : s3.edgeCount = s2.edgeCount := allocBus_edgeCount _ s2
            change s4.edgeCount ≤ s3.edgeCount + C_E * prev.length + 30 at h0
            rw [this, hprevLen] at h0; exact h0
          have e7 : s7.edgeCount ≤ s4.edgeCount + padW + 1 := by
            simpa [s7, s6, s5, yPad, allocBus_edgeCount, allocBus_length] using hclY.2.1
          have e8 : s8.edgeCount ≤ s7.edgeCount + padW + 1 := by
            simpa [s8, vPad, allocBus_length] using hclV.2.1
          have e9 : (mulGadget s8 sq (yLow ++ yPad) (vs ++ vPad) hyExtLen hvExtLen hsqBnd8 hyExtBnd hvExtBnd).edgeCount ≤
              s8.edgeCount + C_E * (2 * (B * k)) + 30 := by
            have h0 := hm2_b.1
            have hce : C_E * sq.length = C_E * (2 * (B * k)) := congrArg (C_E * ·) hsqLen
            omega
          have hpad_le : padW ≤ 2 * (B * k) := Nat.sub_le _ _
          have h62 : 62 ≤ 62 * (B * k) := Nat.le_mul_of_pos_right 62 hBk_pos
          have hstep_eq : C_E * (B * k) + C_E * (2 * (B * k)) + 2 * (2 * (B * k)) + 62 * (B * k) ≤
              (3 * C_E + 70) * (B * k) := by
            have : C_E * (B * k) + C_E * (2 * (B * k)) + 2 * (2 * (B * k)) + 62 * (B * k) =
                (3 * C_E + 66) * (B * k) := by ring
            rw [this]; exact Nat.mul_le_mul_right (B * k) (by omega)
          have hdbl : (3 * C_E + 70) * (B * k) + (3 * C_E + 70) * (B * k) ≤ (3 * C_E + 70) * (B * e) := by
            calc (3 * C_E + 70) * (B * k) + (3 * C_E + 70) * (B * k)
                = (3 * C_E + 70) * (2 * (B * k)) := by ring
              _ ≤ (3 * C_E + 70) * (B * e) := Nat.mul_le_mul_left _ h2Bk_le
          exact le_trans e9 (by omega)
        · have a2 : (s2.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ := by
            simpa [s2, rec1, s1, allocBus_maxGateArity] using hrec.2.2
          have a4 : (s4.maxGateArity : ℝ) ≤ max (s2.maxGateArity : ℝ) B_Δ := by
            simpa [s4, s3, allocBus_maxGateArity] using hsq_b.2
          have a7 : (s7.maxGateArity : ℝ) ≤ max (s4.maxGateArity : ℝ) 1 := by
            exact_mod_cast (by simpa [s7, s6, s5, allocBus_maxGateArity] using hclY.2.2 : s7.maxGateArity ≤ max s4.maxGateArity 1)
          have a8 : (s8.maxGateArity : ℝ) ≤ max (s7.maxGateArity : ℝ) 1 := by
            exact_mod_cast (by simpa [s8] using hclV.2.2 : s8.maxGateArity ≤ max s7.maxGateArity 1)
          have a8' : (s8.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
            le_trans a8 (max_le (le_trans a7 (max_le (le_trans a4 (max_le a2 (le_max_right _ _)))
              (le_trans (by linarith : (1 : ℝ) ≤ B_Δ) (le_max_right _ _))))
              (le_trans (by linarith : (1 : ℝ) ≤ B_Δ) (le_max_right _ _)))
          exact le_trans hm2_b.2 (max_le a8' (le_max_right _ _))

/-! ### Top-Level Linear-Edge Exact Powering Gadget (Lemma 4(a)) -/

/-- **Lemma 4(a) (`lem:power-gadget`, exact powering)**: for `M = ys.length ≥ 2` and `1 ≤ j ≤ M`,
enforces `busVal ys val ^ j = busVal zs val` with `O(M)` edges independent of `j` and max gate
arity `O(√(M log M))`. -/
noncomputable def exactPowerGadget (j : ℕ) (hj1 : 1 ≤ j) (s : CircuitState) (ys zs : List ℕ)
    (hM : 2 ≤ ys.length) (_hjM : j ≤ ys.length) (hlen : ys.length = zs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) : CircuitState :=
  if hj : j = 1 then
    eqBusGadget s ys zs hlen hys hzs
  else
    let M := ys.length
    let B := M / j + 1
    have hB1 : 1 ≤ B := Nat.succ_pos _
    have hBM : B ≤ M := by
      have hdiv : ys.length / j < ys.length := Nat.div_lt_self (by omega) (by omega)
      dsimp only [B, M]; omega
    have hMBj : M < B * j := by
      have hdm := Nat.div_add_mod M j
      have hmod := Nat.mod_lt M (by omega : 0 < j)
      have h1 : B * j = j * (M / j) + j := by dsimp [B]; ring
      omega
    let yLow := ys.take B
    let yHigh := ys.drop B
    have hyLowLen : yLow.length = B := by rw [List.length_take, Nat.min_eq_left hBM]
    have hyHighBnd : ∀ u ∈ yHigh, u < s.nWires := fun u hu => hys u (List.mem_of_mem_drop hu)
    let s1 := clampConstGadget s yHigh hyHighBnd 0
    have hs01 : s.nWires ≤ s1.nWires := (clampConstGadget_spec s yHigh hyHighBnd 0).1.1
    let p := s1.allocBus (B * j); let vFin := p.1; let s2 := p.2
    have hs12 : s1.nWires ≤ s2.nWires := Nat.le_add_right _ _
    have hvFinLen : vFin.length = B * j := allocBus_length (B * j) s1
    have hvFinBnd : ∀ u ∈ vFin, u < s2.nWires := fun u hu => (allocBus_bounds (B * j) s1 u hu).2
    let recF := exactPowerAux B j hB1 hj1 s2 yLow vFin hyLowLen hvFinLen
      (fun u hu => lt_of_lt_of_le (hys u (List.mem_of_mem_take hu)) (le_trans hs01 hs12)) hvFinBnd
    let s3 := recF.val
    have hs23 : s2.nWires ≤ s3.nWires := recF.property
    have hs03 : s.nWires ≤ s3.nWires := le_trans hs01 (le_trans hs12 hs23)
    let vLo := vFin.take M
    let vHi := vFin.drop M
    have hvLoLen : vLo.length = zs.length := by
      rw [List.length_take, hvFinLen, Nat.min_eq_left (le_of_lt hMBj)]; exact hlen
    let s4 := eqBusGadget s3 vLo zs hvLoLen
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_take hu)) hs23)
      (fun u hu => lt_of_lt_of_le (hzs u hu) hs03)
    have hs34 : s3.nWires ≤ s4.nWires := (eqBusGadget_spec s3 vLo zs _ _ _).1.1
    clampConstGadget s4 vHi
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_drop hu)) (le_trans hs23 hs34)) 0

/-- Helper: `√((2 * M) * log (2 * M + 2)) ≤ 2 * √(M * log (M + 2))` for `M ≥ 2`. -/
private lemma sqrt_two_mul_log_le {M : ℕ} (hM : 2 ≤ M) :
    Real.sqrt (((2 * M : ℕ) : ℝ) * Real.log (((2 * M : ℕ) : ℝ) + 2)) ≤
      2 * Real.sqrt ((M : ℝ) * Real.log ((M : ℝ) + 2)) := by
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog_le : Real.log ((2 * M : ℕ) + 2 : ℝ) ≤ 2 * Real.log ((M : ℝ) + 2) := by
    have hsq : ((2 * M : ℕ) : ℝ) + 2 ≤ ((M : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    calc Real.log (((2 * M : ℕ) : ℝ) + 2)
        ≤ Real.log (((M : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log ((M : ℝ) + 2) := by rw [Real.log_pow]; norm_num
  have hprod : ((2 * M : ℕ) : ℝ) * Real.log (((2 * M : ℕ) : ℝ) + 2) ≤
      4 * ((M : ℝ) * Real.log ((M : ℝ) + 2)) := by
    have hlog_nn : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith)
    push_cast at hlog_le ⊢; nlinarith
  calc Real.sqrt (((2 * M : ℕ) : ℝ) * Real.log (((2 * M : ℕ) : ℝ) + 2))
      ≤ Real.sqrt (4 * ((M : ℝ) * Real.log ((M : ℝ) + 2))) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt 4 * Real.sqrt ((M : ℝ) * Real.log ((M : ℝ) + 2)) := Real.sqrt_mul (by norm_num) _
    _ = 2 * Real.sqrt ((M : ℝ) * Real.log ((M : ℝ) + 2)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Lemma 4(a) (`lem:power-gadget`)**: under `Model.UnconditionalLinnik5`, there exist uniform
constants `C_E, C_Δ ≥ 1` such that for all `M ≥ 2`, `1 ≤ j ≤ M`, and `M`-bit buses `ys, zs`,
`exactPowerGadget` enforces `y ^ j = z` with unit multiplicity, at most `C_E * M` added edges
(**independent of `j`**), and max gate arity at most
`max s.maxGateArity (C_Δ * √(M * log (M + 2)) + 96)`. -/
theorem exactPowerGadget_spec (hL : Model.UnconditionalLinnik5) :
    ∃ (C_E C_Δ : ℕ), 1 ≤ C_E ∧ 1 ≤ C_Δ ∧
      ∀ (j : ℕ) (hj1 : 1 ≤ j) (s : CircuitState) (ys zs : List ℕ)
        (hM : 2 ≤ ys.length) (hjM : j ≤ ys.length) (hlen : ys.length = zs.length)
        (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires),
        let M := ys.length
        let s' := exactPowerGadget j hj1 s ys zs hM hjM hlen hys hzs
        ExtendsUniquely s s' (fun val => busVal ys val ^ j = busVal zs val) ∧
        s'.edgeCount ≤ s.edgeCount + C_E * M ∧
        (s'.maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) ((C_Δ : ℝ) * Real.sqrt ((M : ℝ) * Real.log ((M : ℝ) + 2)) + 96) := by
  obtain ⟨C₀, C_Δ0, hC₀, hCΔ0, hmul0⟩ := mulGadget_spec hL
  refine ⟨6 * C₀ + 150, 2 * C_Δ0, by omega, by omega, fun j hj1 s ys zs hM hjM hlen hys hzs => ?_⟩
  set M := ys.length
  set B_Δ : ℝ := ((2 * C_Δ0 : ℕ) : ℝ) * Real.sqrt ((M : ℝ) * Real.log ((M : ℝ) + 2)) + 96
  have hB_Δ : (6 : ℝ) ≤ B_Δ := by
    have : 0 ≤ ((2 * C_Δ0 : ℕ) : ℝ) * Real.sqrt ((M : ℝ) * Real.log ((M : ℝ) + 2)) := by positivity
    dsimp [B_Δ]; linarith
  unfold exactPowerGadget
  by_cases hj : j = 1
  · rw [dite_eq_left hj]; subst hj
    have heq := eqBusGadget_spec s ys zs hlen hys hzs
    have hext := eqBusGadget_extends_busVal s ys zs hlen hys hzs
    refine ⟨by simpa only [pow_one] using hext, by have := heq.2.1; nlinarith, ?_⟩
    have h1 : ((eqBusGadget s ys zs hlen hys hzs).maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 2 := by
      exact_mod_cast heq.2.2
    exact le_trans h1 (max_le_max_left _ (by linarith))
  · rw [dite_eq_right hj]
    set B := M / j + 1
    have hB1 : 1 ≤ B := Nat.succ_pos _
    have hBM : B ≤ M := by
      have hdiv : M / j < M := Nat.div_lt_self (by omega) (by omega)
      dsimp only [B]; omega
    have hMBj : M < B * j := by
      have hdm := Nat.div_add_mod M j; have hmod := Nat.mod_lt M (by omega : 0 < j)
      have h1 : B * j = j * (M / j) + j := by dsimp [B]; ring
      omega
    have hBj_le : B * j ≤ 2 * M := by
      have hdm := Nat.div_add_mod M j
      have h1 : B * j = j * (M / j) + j := by dsimp [B]; ring
      omega
    set yLow := ys.take B; set yHigh := ys.drop B
    have hyLowLen : yLow.length = B := by rw [List.length_take, Nat.min_eq_left hBM]
    have hyHighBnd : ∀ u ∈ yHigh, u < s.nWires := fun u hu => hys u (List.mem_of_mem_drop hu)
    have hclY := clampConstGadget_spec s yHigh hyHighBnd 0
    set s1 := clampConstGadget s yHigh hyHighBnd 0
    set vFin := (s1.allocBus (B * j)).1; set s2 := (s1.allocBus (B * j)).2
    have hvFinLen : vFin.length = B * j := allocBus_length (B * j) s1
    have hvFinBnd : ∀ u ∈ vFin, u < s2.nWires := fun u hu => (allocBus_bounds (B * j) s1 u hu).2
    have hmul_le : ∀ (t : CircuitState) (a b c : List ℕ) (hab : a.length = b.length)
        (hac : 2 * a.length = c.length) (ha : ∀ w ∈ a, w < t.nWires) (hb : ∀ w ∈ b, w < t.nWires)
        (hc : ∀ w ∈ c, w < t.nWires), a.length ≤ 2 * M →
        let t' := mulGadget t a b c hab hac ha hb hc
        t'.edgeCount ≤ t.edgeCount + C₀ * a.length + 30 ∧ (t'.maxGateArity : ℝ) ≤ max (t.maxGateArity : ℝ) B_Δ := by
      intro t a b c hab hac ha hb hc hale
      have h := hmul0 t a b c hab hac ha hb hc
      refine ⟨h.2.1, le_trans h.2.2 (max_le_max_left _ ?_)⟩
      have hle_r : (a.length : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hale
      have hlog_mono : Real.log ((a.length : ℝ) + 2) ≤ Real.log (((2 * M : ℕ) : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hsq_mono : Real.sqrt ((a.length : ℝ) * Real.log ((a.length : ℝ) + 2)) ≤
          Real.sqrt (((2 * M : ℕ) : ℝ) * Real.log (((2 * M : ℕ) : ℝ) + 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul hle_r hlog_mono (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a.length])) (by positivity))
      have h2 := sqrt_two_mul_log_le hM
      have hCΔ_nn : (0 : ℝ) ≤ (C_Δ0 : ℝ) := by positivity
      dsimp only [B_Δ]; push_cast; nlinarith
    have hrec := exactPowerAux_spec C₀ B_Δ hB_Δ (2 * M) hmul_le B j hB1 hj1 hBj_le s2 yLow vFin hyLowLen hvFinLen
      (fun u hu => lt_of_lt_of_le (hys u (List.mem_of_mem_take hu)) (le_trans hclY.1.1 (Nat.le_add_right _ _))) hvFinBnd
    set recF := exactPowerAux B j hB1 hj1 s2 yLow vFin hyLowLen hvFinLen
      (fun u hu => lt_of_lt_of_le (hys u (List.mem_of_mem_take hu)) (le_trans hclY.1.1 (Nat.le_add_right _ _))) hvFinBnd
    set s3 := recF.val
    set vLo := vFin.take M; set vHi := vFin.drop M
    have hvLoLen : vLo.length = zs.length := by rw [List.length_take, hvFinLen, Nat.min_eq_left (le_of_lt hMBj), hlen]
    have heqZ := eqBusGadget_spec s3 vLo zs hvLoLen
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_take hu)) recF.property)
      (fun u hu => lt_of_lt_of_le (hzs u hu) (le_trans hclY.1.1 (le_trans (Nat.le_add_right _ _) recF.property)))
    have heqZ_ext := eqBusGadget_extends_busVal s3 vLo zs hvLoLen
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_take hu)) recF.property)
      (fun u hu => lt_of_lt_of_le (hzs u hu) (le_trans hclY.1.1 (le_trans (Nat.le_add_right _ _) recF.property)))
    set s4 := eqBusGadget s3 vLo zs hvLoLen _ _
    have hclV := clampConstGadget_spec s4 vHi
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_drop hu)) (le_trans recF.property heqZ.1.1)) 0
    set s5 := clampConstGadget s4 vHi _ 0
    rcases hclY.1 with ⟨hw01, g1, hg1, hind1, hex1, huniq1⟩
    rcases hrec.1 with ⟨hw23, g2, hg2, hind2, hex2, huniq2⟩
    rcases heqZ_ext with ⟨hw34, g3, hg3, hind3, hex3, huniq3⟩
    rcases hclV.1 with ⟨hw45, g4, hg4, hind4, hex4, huniq4⟩
    have hs13 : s1.nWires ≤ s3.nWires := le_trans (Nat.le_add_right _ _) hw23
    have hs03 : s.nWires ≤ s3.nWires := le_trans hw01 hs13
    have hs35 : s3.nWires ≤ s5.nWires := le_trans hw34 hw45
    refine ⟨⟨le_trans hs03 hs35, g1 ++ g2 ++ g3 ++ g4, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hg4, hg3, hg2]; change s1.gates ++ g2 ++ g3 ++ g4 = _
      rw [hg1]; simp [List.append_assoc]
    · intro g hg; simp only [List.mem_append] at hg
      rcases hg with ((h | h) | h) | h; exact hind1 g h; exact hind2 g h; exact hind3 g h; exact hind4 g h
    · intro val
      constructor
      · intro hpow
        have hz_lt : busVal zs val < 2 ^ M := by simpa [hlen] using busVal_lt zs val
        have hy_ltB : busVal ys val < 2 ^ B := by
          by_contra hge; push Not at hge
          have h1 : (2 ^ B) ^ j ≤ busVal ys val ^ j := Nat.pow_le_pow_left hge j
          rw [← pow_mul] at h1
          have h2 : 2 ^ M < 2 ^ (B * j) := Nat.pow_lt_pow_right (by norm_num) hMBj
          omega
        have hys_split : busVal ys val = busVal yLow val + 2 ^ B * busVal yHigh val := by
          conv_lhs => rw [← List.take_append_drop B ys]
          rw [busVal_append, hyLowLen]
        have hyHigh0 : busVal yHigh val = 0 := by
          rcases Nat.eq_zero_or_pos (busVal yHigh val) with h0 | hpos
          · exact h0
          · have : 2 ^ B ≤ 2 ^ B * busVal yHigh val := Nat.le_mul_of_pos_right _ hpos
            rw [hys_split] at hy_ltB; omega
        have hyLow_eq : busVal yLow val = busVal ys val := by
          rw [hys_split, hyHigh0, mul_zero, add_zero]
        obtain ⟨v1, hv1_eq, hv1_sat⟩ := (hex1 val).mp hyHigh0
        have hvFin_lt : busVal zs val < 2 ^ (B * j) := lt_trans hz_lt (Nat.pow_lt_pow_right (by norm_num) hMBj)
        obtain ⟨v2, hv2_eq, hv2_vFin⟩ := exists_val_with_allocBus s1 (B * j) v1 (busVal zs val) hvFin_lt
        have hv2_0 : ∀ i < s.nWires, v2 i = val i := fun i hi =>
          (hv2_eq i (lt_of_lt_of_le hi hw01)).trans (hv1_eq i hi)
        obtain ⟨v3, hv3_eq, hv3_sat⟩ := (hex2 v2).mp (by
          change busVal yLow v2 ^ j = busVal vFin v2
          rw [busVal_congr (fun u hu => hv2_0 u (hys u (List.mem_of_mem_take hu))), hyLow_eq, hpow, hv2_vFin])
        have hv3_vFin : busVal vFin v3 = busVal zs val := by
          rw [busVal_congr (fun u hu => hv3_eq u (hvFinBnd u hu)), hv2_vFin]
        have hvFin_split : busVal vFin v3 = busVal vLo v3 + 2 ^ M * busVal vHi v3 := by
          conv_lhs => rw [← List.take_append_drop M vFin]
          rw [busVal_append, List.length_take, hvFinLen, Nat.min_eq_left (le_of_lt hMBj)]
        have hvHi0 : busVal vHi v3 = 0 := by
          rcases Nat.eq_zero_or_pos (busVal vHi v3) with h0 | hpos
          · exact h0
          · have : 2 ^ M ≤ 2 ^ M * busVal vHi v3 := Nat.le_mul_of_pos_right _ hpos
            rw [← hv3_vFin, hvFin_split] at hz_lt; omega
        have hv3_0 : ∀ i < s.nWires, v3 i = val i := fun i hi =>
          (hv3_eq i (lt_of_lt_of_le hi (le_trans hw01 (Nat.le_add_right _ _)))).trans (hv2_0 i hi)
        have hvLo_eq : busVal vLo v3 = busVal zs v3 := by
          rw [busVal_congr (fun u hu => hv3_0 u (hzs u hu)), ← hv3_vFin, hvFin_split, hvHi0, mul_zero, add_zero]
        obtain ⟨v4, hv4_eq, hv4_sat⟩ := (hex3 v3).mp hvLo_eq
        obtain ⟨v5, hv5_eq, hv5_sat⟩ := (hex4 v4).mp (by
          change busVal vHi v4 = 0
          rw [busVal_congr (fun u hu => hv4_eq u (lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_drop hu)) hw23)), hvHi0])
        refine ⟨v5, fun i hi => (hv5_eq i (lt_of_lt_of_le hi (le_trans hs03 hw34))).trans
          ((hv4_eq i (lt_of_lt_of_le hi hs03)).trans (hv3_0 i hi)), ?_⟩
        simp only [gatesSat_append]
        exact ⟨⟨⟨gatesSat_pres hg1 (fun i hi => (hv5_eq i (lt_of_lt_of_le hi (le_trans hs13 hw34))).trans
            ((hv4_eq i (lt_of_lt_of_le hi hs13)).trans ((hv3_eq i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hv2_eq i hi)))) hv1_sat,
          gatesSat_pres hg2 (fun i hi => (hv5_eq i (lt_of_lt_of_le hi hw34)).trans (hv4_eq i hi)) hv3_sat⟩,
          gatesSat_pres hg3 hv5_eq hv4_sat⟩, hv5_sat⟩
      · rintro ⟨v5, hv5_old, hsat⟩
        simp only [gatesSat_append] at hsat
        have hyH : busVal yHigh v5 = 0 := (hex1 v5).mpr ⟨v5, fun _ _ => rfl, hsat.1.1.1⟩
        have hrec5 : busVal yLow v5 ^ j = busVal vFin v5 := (hex2 v5).mpr ⟨v5, fun _ _ => rfl, hsat.1.1.2⟩
        have hvL : busVal vLo v5 = busVal zs v5 := (hex3 v5).mpr ⟨v5, fun _ _ => rfl, hsat.1.2⟩
        have hvH : busVal vHi v5 = 0 := (hex4 v5).mpr ⟨v5, fun _ _ => rfl, hsat.2⟩
        have hys5 : busVal ys v5 = busVal yLow v5 := by
          conv_lhs => rw [← List.take_append_drop B ys]
          rw [busVal_append, hyH, mul_zero, add_zero]
        have hvFin5 : busVal vFin v5 = busVal zs v5 := by
          conv_lhs => rw [← List.take_append_drop M vFin]
          rw [busVal_append, hvL, hvH, mul_zero, add_zero]
        rw [← busVal_congr (fun u hu => hv5_old u (hys u hu)), ← busVal_congr (fun u hu => hv5_old u (hzs u hu)),
            hys5, hrec5, hvFin5]
    · intro v₁ v₂ heq hsat1 hsat2 i hi
      simp only [gatesSat_append] at hsat1 hsat2
      have e1 := huniq1 v₁ v₂ heq hsat1.1.1.1 hsat2.1.1.1
      have hv_eq : busVal (s1.allocBus (B * j)).1 v₁ = busVal (s1.allocBus (B * j)).1 v₂ := by
        rw [← (hex2 v₁).mpr ⟨v₁, fun _ _ => rfl, hsat1.1.1.2⟩,
            ← (hex2 v₂).mpr ⟨v₂, fun _ _ => rfl, hsat2.1.1.2⟩,
            busVal_congr (fun u hu => heq u (hys u (List.mem_of_mem_take hu)))]
      have e2 := eq_on_allocBus_of_busVal_eq s1 (B * j) v₁ v₂ e1 hv_eq
      have e3 := huniq2 v₁ v₂ e2 hsat1.1.1.2 hsat2.1.1.2
      exact huniq4 v₁ v₂ (huniq3 v₁ v₂ e3 hsat1.1.2 hsat2.1.2) hsat1.2 hsat2.2 i hi
    · have e1 : s1.edgeCount ≤ s.edgeCount + (M - B) + 1 := by
        simpa [s1, yHigh, List.length_drop] using hclY.2.1
      have e3 : s3.edgeCount ≤ s1.edgeCount + (3 * C₀ + 70) * (B * j) := by
        simpa [s3, recF, s2, allocBus_edgeCount] using hrec.2.1
      have e4 : s4.edgeCount = s3.edgeCount + 2 * M := by
        have hlenL : vLo.length = M := by rw [List.length_take, hvFinLen, Nat.min_eq_left (le_of_lt hMBj)]
        simpa [s4, hlenL] using heqZ.2.1
      have e5 : s5.edgeCount ≤ s4.edgeCount + (B * j - M) + 1 := by
        simpa [s5, vHi, List.length_drop, hvFinLen] using hclV.2.1
      have hsub1 : M - B ≤ M := Nat.sub_le _ _
      have hsub2 : B * j - M ≤ M := by omega
      have hmul_bj : (3 * C₀ + 70) * (B * j) ≤ (6 * C₀ + 140) * M := by
        calc (3 * C₀ + 70) * (B * j) ≤ (3 * C₀ + 70) * (2 * M) := Nat.mul_le_mul_left _ hBj_le
          _ = (6 * C₀ + 140) * M := by ring
      have h6 : (6 * C₀ + 150) * M = (6 * C₀ + 140) * M + 10 * M := by ring
      change s5.edgeCount ≤ s.edgeCount + (6 * C₀ + 150) * M
      omega
    · have a1 : (s1.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) 1 := by exact_mod_cast hclY.2.2
      have a3 : (s3.maxGateArity : ℝ) ≤ max (s1.maxGateArity : ℝ) B_Δ := by
        simpa [s3, recF, s2, allocBus_maxGateArity] using hrec.2.2
      have a4 : (s4.maxGateArity : ℝ) ≤ max (s3.maxGateArity : ℝ) 2 := by exact_mod_cast heqZ.2.2
      have a5 : (s5.maxGateArity : ℝ) ≤ max (s4.maxGateArity : ℝ) 1 := by exact_mod_cast hclV.2.2
      have h1B : (1 : ℝ) ≤ B_Δ := le_trans (by norm_num) hB_Δ
      have h2B : (2 : ℝ) ≤ B_Δ := le_trans (by norm_num) hB_Δ
      have a3' : (s3.maxGateArity : ℝ) ≤ max (s.maxGateArity : ℝ) B_Δ :=
        le_trans a3 (max_le (le_trans a1 (max_le (le_max_left _ _) (le_trans h1B (le_max_right _ _)))) (le_max_right _ _))
      exact le_trans a5 (max_le (le_trans a4 (max_le a3' (le_trans h2B (le_max_right _ _))))
        (le_trans h1B (le_max_right _ _)))

end PrimeDirichletTM2.BTNMath
