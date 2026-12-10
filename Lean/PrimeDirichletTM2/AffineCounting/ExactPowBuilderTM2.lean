import PrimeDirichletTM2.AffineCounting.FFTTableTM2

/-!
# Constructive `PTM2` Builder for Paper Lemma 5(a) Exact Powering Gadget (`ExactPowBuilderTM2`)

Builds the exact linear-edge powering gadget `BTNMath.exactPowerGadget` (`O(M)` edges independent
of exponent `1 ≤ j ≤ M`, degree `O(√(M log M))`) as a genuine polynomial-time/space `PTM2`
(`ptmExactPower`) using a precomputed `FFTTable` (`fftTable N`, `2 * ys.length ≤ N`):
1. Two-phase iterative mirror (`rawExactPowPhase1`, `rawExactPowPhase2`, `rawExactPowAux`)
   matching the recursion of `BTNMath.exactPowerAux` wire-for-wire and gate-for-gate.
2. `ptmExactPowPhase1`, `ptmExactPowPhase2`, and `ptmExactPower` (`attribute [irreducible]`).
3. `rawExactPower_eq`: proves `rawExactPower` matches `stateToRaw (exactPowerGadget ...)` for
   all `2 ≤ ys.length`, `1 ≤ j ≤ ys.length`, `2 * ys.length ≤ N`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Pure Two-Phase Iterative Mirror of `exactPowerAux` & `exactPowerGadget` -/

abbrev PowFrame := Bool × (List ℕ × List ℕ)
abbrev powFrameEnc : PowFrame → List Bool :=
  pairBitEnc boolBitEnc (pairBitEnc natListBitEnc natListBitEnc)
abbrev powFrameListEnc : List PowFrame → List Bool := listBitEnc powFrameEnc
private def dummyPowFrame : PowFrame := (false, ([], []))

abbrev powP1St := (ℕ × (ℕ × ℕ)) × (List ℕ × List PowFrame)
abbrev powP1StEnc : powP1St → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natListBitEnc powFrameListEnc)
abbrev powP1Out := (ℕ × List ℕ) × List PowFrame
abbrev powP1OutEnc : powP1Out → List Bool :=
  pairBitEnc (pairBitEnc natEnc natListBitEnc) powFrameListEnc

/-- Phase 1 (pure): unwinds `e → e/2 → ... → 1`, allocating `prev` buses and pushing frames. -/
def rawExactPowPhase1 (e B n : ℕ) (vs : List ℕ) (frames : List PowFrame) : powP1Out :=
  if e ≤ 1 then
    ((n, vs), frames)
  else
    let k := e / 2
    let prev := (List.range (vs.take (B * k)).length).map (fun i => n + i)
    let n' := n + prev.length
    rawExactPowPhase1 k B n' prev ((decide (e % 2 = 0), (prev, vs)) :: frames)
termination_by e

/-- One frame unwinding step of Phase 2 (pure). -/
def rawPowFrameStep (s : RawState) (yLow : List ℕ) (fr : PowFrame) (tbl : FFTTable) : RawState :=
  let isEven := fr.1
  let prev := fr.2.1
  let targetVs := fr.2.2
  if isEven then
    rawMulAny s prev prev targetVs tbl
  else
    let sqRef := prev ++ prev
    let sq := (List.range sqRef.length).map (fun i => s.1 + i)
    let s3 : RawState := (s.1 + sq.length, s.2)
    let s4 := rawMulAny s3 prev prev sq tbl
    let padRef := sq.drop yLow.length
    let yPad := (List.range padRef.length).map (fun i => s4.1 + i)
    let vPad := (List.range padRef.length).map (fun i => s4.1 + padRef.length + i)
    let s6 : RawState := (s4.1 + padRef.length + padRef.length, s4.2)
    let s7 := rawClampConst s6 yPad 0
    let s8 := rawClampConst s7 vPad 0
    rawMulAny s8 sq (yLow ++ yPad) (targetVs ++ vPad) tbl

/-- Phase 2 (pure): folds `frames` from innermost (`k = 1`) back out to top-level `vs`. -/
def rawExactPowPhase2 (s : RawState) (yLow : List ℕ) (tbl : FFTTable) : List PowFrame → RawState
  | [] => s
  | fr :: rest => rawExactPowPhase2 (rawPowFrameStep s yLow fr tbl) yLow tbl rest

/-- Complete raw mirror of `exactPowerAux`. -/
def rawExactPowAux (B e : ℕ) (s : RawState) (yLow vs : List ℕ) (tbl : FFTTable) : RawState :=
  let p1 := rawExactPowPhase1 e B s.1 vs []
  let sBase := rawEqBus (p1.1.1, s.2) yLow p1.1.2
  rawExactPowPhase2 sBase yLow tbl p1.2

/-- Complete raw mirror of `BTNMath.exactPowerGadget`. -/
def rawExactPower (j : ℕ) (s : RawState) (ys zs : List ℕ) (tbl : FFTTable) : RawState :=
  if j = 1 then
    rawEqBus s ys zs
  else
    let M := ys.length
    let B := M / j + 1
    let yLow := ys.take B
    let yHigh := ys.drop B
    let s1 := rawClampConst s yHigh 0
    let vFinRef := (ys ++ ys).take (B * j)
    let vFin := (List.range vFinRef.length).map (fun i => s1.1 + i)
    let s2 : RawState := (s1.1 + vFin.length, s1.2)
    let s3 := rawExactPowAux B j s2 yLow vFin tbl
    let vLo := vFin.take M
    let vHi := vFin.drop M
    let s4 := rawEqBus s3 vLo zs
    rawClampConst s4 vHi 0

/-! ## Section 2: Exact Equivalence with `BTNMath.exactPowerAux` & `exactPowerGadget` -/

private lemma rawExactPowPhase1_acc (e B n : ℕ) (vs : List ℕ) (acc : List PowFrame) :
    rawExactPowPhase1 e B n vs acc =
      let r := rawExactPowPhase1 e B n vs []
      (r.1, r.2 ++ acc) := by
  induction e using Nat.strong_induction_on generalizing n vs acc with
  | h e ih =>
    unfold rawExactPowPhase1
    by_cases h1 : e ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]; simp
    · rw [ite_eq_right h1, ite_eq_right h1]
      have hke : e / 2 < e := Nat.div_lt_self (by omega) (by omega)
      set prev := (List.range (vs.take (B * (e / 2))).length).map (fun i => n + i)
      set fr : PowFrame := (decide (e % 2 = 0), (prev, vs))
      rw [ih (e / 2) hke (n + prev.length) prev (fr :: acc)]
      rw [ih (e / 2) hke (n + prev.length) prev [fr]]
      simp [List.append_assoc]

private lemma rawExactPowPhase2_append (s : RawState) (yLow : List ℕ) (tbl : FFTTable)
    (fs1 fs2 : List PowFrame) :
    rawExactPowPhase2 s yLow tbl (fs1 ++ fs2) =
      rawExactPowPhase2 (rawExactPowPhase2 s yLow tbl fs1) yLow tbl fs2 := by
  induction fs1 generalizing s with
  | nil => rfl
  | cons fr rest ih => simp only [List.cons_append, rawExactPowPhase2]; exact ih _

private lemma rawExactPowAux_eq (B e : ℕ) (hB : 1 ≤ B) (he : 1 ≤ e) (s : CircuitState)
    (yLow vs : List ℕ) (N : ℕ) (hBeN : 2 * (B * (e / 2)) ≤ N)
    (hyLen : yLow.length = B) (hvLen : vs.length = B * e)
    (hyBnd : ∀ u ∈ yLow, u < s.nWires) (hvBnd : ∀ u ∈ vs, u < s.nWires) :
    rawExactPowAux B e (stateToRaw s) yLow vs (fftTable N) =
      stateToRaw (exactPowerAux B e hB he s yLow vs hyLen hvLen hyBnd hvBnd).val := by
  induction e using Nat.strong_induction_on generalizing s vs with
  | h e ih =>
    unfold rawExactPowAux exactPowerAux
    by_cases he1 : e = 1
    · rw [dite_eq_left he1]; dsimp only
      have hle1 : e ≤ 1 := by omega
      rw [rawExactPowPhase1, ite_eq_left hle1]; dsimp only
      simp only [rawExactPowPhase2]
      exact rawEqBus_eq s yLow vs (by rw [hyLen, hvLen, he1, mul_one]) hyBnd hvBnd
    · rw [dite_eq_right he1]; dsimp only
      have hgt1 : ¬ e ≤ 1 := by omega
      set k := e / 2
      have hk1 : 1 ≤ k := by omega
      have hke : k < e := by omega
      have hBk_le : B * k ≤ vs.length := by
        rw [hvLen]; exact Nat.mul_le_mul_left B (by omega)
      have htakeLen : (vs.take (B * k)).length = B * k := by
        rw [List.length_take, Nat.min_eq_left hBk_le]
      set prev := (s.allocBus (B * k)).1; set s1 := (s.allocBus (B * k)).2
      have hprev_eq : (List.range (vs.take (B * k)).length).map (fun i => (stateToRaw s).1 + i) = prev := by
        rw [htakeLen]; rfl
      have hprevLen : prev.length = B * k := allocBus_length (B * k) s
      have hprevBnd : ∀ u ∈ prev, u < s1.nWires := fun u hu => (allocBus_bounds (B * k) s u hu).2
      have hphase1 : rawExactPowPhase1 e B (stateToRaw s).1 vs [] =
          let r := rawExactPowPhase1 k B (stateToRaw s1).1 prev []
          (r.1, r.2 ++ [(decide (e % 2 = 0), (prev, vs))]) := by
        rw [rawExactPowPhase1, ite_eq_right hgt1]; dsimp only
        rw [hprev_eq, hprevLen]
        have hs1_nw : (stateToRaw s).1 + B * k = (stateToRaw s1).1 := rfl
        rw [hs1_nw, rawExactPowPhase1_acc]
      rw [hphase1]; dsimp only
      rw [rawExactPowPhase2_append]
      have h2k_N : 2 * (B * (k / 2)) ≤ N := by
        have : k / 2 ≤ k := Nat.div_le_self k 2
        exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B this)) hBeN
      have hrec_raw : rawExactPowAux B k (stateToRaw s1) yLow prev (fftTable N) =
          stateToRaw (exactPowerAux B k hB hk1 s1 yLow prev hyLen hprevLen
            (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd).val :=
        ih k hke hk1 s1 prev h2k_N hprevLen
          (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd
      have hrec_eq : rawExactPowPhase2
          (rawEqBus ((rawExactPowPhase1 k B (stateToRaw s1).1 prev []).1.1, (stateToRaw s).2) yLow
            (rawExactPowPhase1 k B (stateToRaw s1).1 prev []).1.2)
          yLow (fftTable N) (rawExactPowPhase1 k B (stateToRaw s1).1 prev []).2 =
          stateToRaw (exactPowerAux B k hB hk1 s1 yLow prev hyLen hprevLen
            (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd).val := by
        have hgs : (stateToRaw s).2 = (stateToRaw s1).2 := rfl
        rw [hgs]; exact hrec_raw
      rw [hrec_eq]
      set rec1 := exactPowerAux B k hB hk1 s1 yLow prev hyLen hprevLen
        (fun u hu => lt_of_lt_of_le (hyBnd u hu) (Nat.le_add_right _ _)) hprevBnd
      set s2 := rec1.val
      simp only [rawExactPowPhase2, rawPowFrameStep]
      by_cases hpar : e % 2 = 0
      · rw [dite_eq_left hpar]; dsimp only
        rw [ite_eq_left (decide_eq_true hpar)]
        have hv2 : 2 * prev.length = vs.length := by
          have heq : e = 2 * k := by omega
          rw [hprevLen, hvLen, heq]; ring
        exact rawMulAny_eq s2 prev prev vs N (by rw [hprevLen]; omega) rfl hv2
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) rec1.property)
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) rec1.property)
          (fun u hu => lt_of_lt_of_le (hvBnd u hu) (le_trans (Nat.le_add_right _ _) rec1.property))
      · rw [dite_eq_right hpar]; dsimp only
        rw [ite_eq_right (by simp [hpar])]
        set sq := (s2.allocBus (2 * (B * k))).1; set s3 := (s2.allocBus (2 * (B * k))).2
        have hsqRefLen : (prev ++ prev).length = 2 * (B * k) := by rw [List.length_append, hprevLen]; ring
        have hsq_eq : (List.range (prev ++ prev).length).map (fun i => (stateToRaw s2).1 + i) = sq := by
          rw [hsqRefLen]; rfl
        have hsqLen : sq.length = 2 * (B * k) := allocBus_length _ s2
        have hsqBnd : ∀ u ∈ sq, u < s3.nWires := fun u hu => (allocBus_bounds _ s2 u hu).2
        have hs3_eq : (((stateToRaw s2).1 + sq.length, (stateToRaw s2).2) : RawState) = stateToRaw s3 := by
          rw [hsqLen]; rfl
        rw [hsq_eq, hs3_eq]
        have hm1 := rawMulAny_eq s3 prev prev sq N (by rw [hprevLen]; omega) rfl (by rw [hprevLen, hsqLen])
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) (le_trans rec1.property (Nat.le_add_right _ _)))
          (fun u hu => lt_of_lt_of_le (hprevBnd u hu) (le_trans rec1.property (Nat.le_add_right _ _))) hsqBnd
        rw [hm1]
        set s4 := mulGadget s3 prev prev sq rfl (by rw [hprevLen, hsqLen]) _ _ hsqBnd
        set padW := 2 * (B * k) - B
        have hpadLen : (sq.drop yLow.length).length = padW := by rw [List.length_drop, hsqLen, hyLen]
        set yPad := (s4.allocBus padW).1; set s5 := (s4.allocBus padW).2
        set vPad := (s5.allocBus padW).1; set s6 := (s5.allocBus padW).2
        have hyp_eq : (List.range (sq.drop yLow.length).length).map (fun i => (stateToRaw s4).1 + i) = yPad := by
          rw [hpadLen]; rfl
        have hvp_eq : (List.range (sq.drop yLow.length).length).map (fun i => (stateToRaw s4).1 + (sq.drop yLow.length).length + i) = vPad := by
          rw [hpadLen]; rfl
        have hs6_eq : (((stateToRaw s4).1 + (sq.drop yLow.length).length + (sq.drop yLow.length).length, (stateToRaw s4).2) : RawState) = stateToRaw s6 := by
          rw [hpadLen]; rfl
        rw [hyp_eq, hvp_eq, hs6_eq]
        have hypBnd : ∀ u ∈ yPad, u < s6.nWires := fun u hu =>
          lt_of_lt_of_le (allocBus_bounds padW s4 u hu).2 (Nat.le_add_right _ _)
        have hvpBnd : ∀ u ∈ vPad, u < s6.nWires := fun u hu => (allocBus_bounds padW s5 u hu).2
        rw [rawClampConst_eq s6 yPad hypBnd 0]
        set s7 := clampConstGadget s6 yPad hypBnd 0
        have hs67 : s6.nWires ≤ s7.nWires := (clampConstGadget_spec s6 yPad hypBnd 0).1.1
        rw [rawClampConst_eq s7 vPad (fun u hu => lt_of_lt_of_le (hvpBnd u hu) hs67) 0]
        set s8 := clampConstGadget s7 vPad _ 0
        have hB_le : B ≤ 2 * (B * k) := by nlinarith
        have hyExtLen : sq.length = (yLow ++ yPad).length := by
          simp only [List.length_append, hsqLen, hyLen, yPad, allocBus_length, padW]; omega
        have hvExtLen : 2 * sq.length = (vs ++ vPad).length := by
          have heq : e = 2 * k + 1 := by omega
          have hBe : B * e = 2 * (B * k) + B := by rw [heq]; ring
          simp only [List.length_append, hsqLen, hvLen, hBe, vPad, allocBus_length, padW]; omega
        exact rawMulAny_eq s8 sq (yLow ++ yPad) (vs ++ vPad) N (by rw [hsqLen]; exact hBeN)
          hyExtLen hvExtLen _ _ _

theorem rawExactPower_eq (j : ℕ) (hj1 : 1 ≤ j) (s : CircuitState) (ys zs : List ℕ)
    (N : ℕ) (hMN : 2 * ys.length ≤ N)
    (hM : 2 ≤ ys.length) (hjM : j ≤ ys.length) (hlen : ys.length = zs.length)
    (hys : ∀ w ∈ ys, w < s.nWires) (hzs : ∀ w ∈ zs, w < s.nWires) :
    rawExactPower j (stateToRaw s) ys zs (fftTable N) =
      stateToRaw (exactPowerGadget j hj1 s ys zs hM hjM hlen hys hzs) := by
  unfold rawExactPower exactPowerGadget
  by_cases hj : j = 1
  · rw [ite_eq_left hj, dite_eq_left hj]
    exact rawEqBus_eq s ys zs hlen hys hzs
  · rw [ite_eq_right hj, dite_eq_right hj]; dsimp only
    set M := ys.length; set B := M / j + 1
    have hB1 : 1 ≤ B := Nat.succ_pos _
    have hBM : B ≤ M := by
      have := Nat.div_lt_self (by omega : 0 < M) (by omega : 1 < j); dsimp only [B]; omega
    have hBj_le_2M : B * j ≤ 2 * M := by
      have hdm := Nat.div_add_mod M j
      have h1 : B * j = j * (M / j) + j := by dsimp only [B]; ring
      omega
    have hMBj : M < B * j := by
      have hdm := Nat.div_add_mod M j; have hmod := Nat.mod_lt M (by omega : 0 < j)
      have h1 : B * j = j * (M / j) + j := by dsimp only [B]; ring
      omega
    set yLow := ys.take B; set yHigh := ys.drop B
    have hyHighBnd : ∀ u ∈ yHigh, u < s.nWires := fun u hu => hys u (List.mem_of_mem_drop hu)
    rw [rawClampConst_eq s yHigh hyHighBnd 0]
    set s1 := clampConstGadget s yHigh hyHighBnd 0
    have hs01 : s.nWires ≤ s1.nWires := (clampConstGadget_spec s yHigh hyHighBnd 0).1.1
    have hvRefLen : ((ys ++ ys).take (B * j)).length = B * j := by
      rw [List.length_take, List.length_append, Nat.min_eq_left (by omega)]
    set vFin := (s1.allocBus (B * j)).1; set s2 := (s1.allocBus (B * j)).2
    have hvFin_eq : (List.range ((ys ++ ys).take (B * j)).length).map (fun i => (stateToRaw s1).1 + i) = vFin := by
      rw [hvRefLen]; rfl
    have hvFinLen : vFin.length = B * j := allocBus_length (B * j) s1
    have hs2_eq : (((stateToRaw s1).1 + vFin.length, (stateToRaw s1).2) : RawState) = stateToRaw s2 := by
      rw [hvFinLen]; rfl
    rw [hvFin_eq, hs2_eq]
    have h2Bj2 : 2 * (B * (j / 2)) ≤ N := by
      have h1 : 2 * (j / 2) ≤ j := Nat.mul_div_le j 2
      have h2 : 2 * (B * (j / 2)) = B * (2 * (j / 2)) := by ring
      rw [h2]; exact le_trans (Nat.mul_le_mul_left B h1) (le_trans hBj_le_2M hMN)
    have hyLowLen : yLow.length = B := by rw [List.length_take, Nat.min_eq_left hBM]
    have hvFinBnd : ∀ u ∈ vFin, u < s2.nWires := fun u hu => (allocBus_bounds (B * j) s1 u hu).2
    rw [rawExactPowAux_eq B j hB1 hj1 s2 yLow vFin N h2Bj2 hyLowLen hvFinLen
      (fun u hu => lt_of_lt_of_le (hys u (List.mem_of_mem_take hu)) (le_trans hs01 (Nat.le_add_right _ _))) hvFinBnd]
    set recF := exactPowerAux B j hB1 hj1 s2 yLow vFin hyLowLen hvFinLen _ hvFinBnd
    set s3 := recF.val
    have hvLoLen : (vFin.take M).length = zs.length := by
      rw [List.length_take, hvFinLen, Nat.min_eq_left (le_of_lt hMBj), hlen]
    have hvLoBnd : ∀ u ∈ vFin.take M, u < s3.nWires :=
      fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_take hu)) recF.property
    have hzs3 : ∀ u ∈ zs, u < s3.nWires :=
      fun u hu => lt_of_lt_of_le (hzs u hu) (le_trans hs01 (le_trans (Nat.le_add_right _ _) recF.property))
    rw [rawEqBus_eq s3 (vFin.take M) zs hvLoLen hvLoBnd hzs3]
    set s4 := eqBusGadget s3 (vFin.take M) zs hvLoLen hvLoBnd hzs3
    have hs34 : s3.nWires ≤ s4.nWires := (eqBusGadget_spec s3 (vFin.take M) zs hvLoLen hvLoBnd hzs3).1.1
    exact rawClampConst_eq s4 (vFin.drop M)
      (fun u hu => lt_of_lt_of_le (hvFinBnd u (List.mem_of_mem_drop hu)) (le_trans recF.property hs34)) 0

/-! ## Section 3: `PTM2` Builders for Phase 1, Phase 2, and `exactPowerGadget` -/

private lemma natLog2_le_natEnc_len (n : ℕ) : Nat.log 2 n ≤ (natEnc n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n < 2
    · interval_cases n <;> simp
    · have hpos : 0 < n := by omega
      have hdiv : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
      have hlen : (natEnc n).length = (natEnc (n / 2)).length + 1 := by
        have hne : n ≠ 0 := by omega
        rw [natEnc_cons_div_mod hne, List.length_cons]
      have hrec := ih (n / 2) hdiv
      omega

private lemma natListBitEnc_len_le_of_bound (xs : List ℕ) (B : ℕ)
    (hB : ∀ x ∈ xs, (natEnc x).length ≤ B) :
    (natListBitEnc xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp [natListBitEnc, listBitEnc_nil_len]
  | cons x xs ih =>
    rw [natListBitEnc, listBitEnc_cons_len]
    have hx := hB x (by simp)
    have hxs := ih (fun u hu => hB u (by simp [hu]))
    simp only [List.length_cons, Nat.add_mul, one_mul]
    change 2 * (natEnc x).length + 2 + (natListBitEnc xs).length ≤ _
    omega

private lemma list_len_le_listBitEnc_len {α : Type} (ea : α → List Bool) (xs : List α) :
    xs.length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp [listBitEnc_nil_len]
  | cons x xs ih => rw [listBitEnc_cons_len]; simp only [List.length_cons]; omega

private lemma natListBitEnc_range_le (start len : ℕ) :
    (natListBitEnc ((List.range len).map (fun i => start + i))).length ≤
      len * (2 * ((natEnc start).length + len + 2) + 2) := by
  have h := natListBitEnc_len_le_of_bound ((List.range len).map (fun i => start + i))
    ((natEnc start).length + len + 2) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have h1 := le_trans (natEnc_length_mono (show start + i ≤ start + len by omega)) (natEnc_length_add_le start len)
      have h2 := natEnc_length_le_self len
      omega)
  simpa only [List.length_map, List.length_range] using h

private noncomputable def ptmP1Step :
    PTM2 powP1StEnc (sumBitEnc powP1StEnc powP1OutEnc)
      (fun p =>
        if p.1.1 ≤ 1 then Sum.inr ((p.1.2.2, p.2.1), p.2.2)
        else
          let prev := (List.range (p.2.1.take (p.1.2.1 * (p.1.1 / 2))).length).map (fun i => p.1.2.2 + i)
          Sum.inl ((p.1.1 / 2, (p.1.2.1, p.1.2.2 + prev.length)),
            (prev, (decide (p.1.1 % 2 = 0), (prev, p.2.1)) :: p.2.2))) := by
  let hE := pairBitEnc natEnc nat2Enc
  let rE := pairBitEnc natListBitEnc powFrameListEnc
  let mH := PTM2.fst hE rE; let mR := PTM2.snd hE rE
  let mE := mH.comp (PTM2.fst natEnc nat2Enc)
  let mBN := mH.comp (PTM2.snd natEnc nat2Enc)
  let mB := mBN.comp (PTM2.fst natEnc natEnc)
  let mN := mBN.comp (PTM2.snd natEnc natEnc)
  let mVs := mR.comp (PTM2.fst natListBitEnc powFrameListEnc)
  let mFrs := mR.comp (PTM2.snd natListBitEnc powFrameListEnc)
  let mDone := (mE.pair (PTM2.const powP1StEnc natEnc 1)).comp PTM2.natLe
  let mOut := ((mN.pair mVs).pair mFrs).comp (PTM2.inr powP1StEnc powP1OutEnc)
  let mK := (mE.pair (PTM2.const powP1StEnc natEnc 2)).comp PTM2.natDiv
  let mBk := (mB.pair mK).comp PTM2.natMul
  let mTake := (mVs.pair mBk).comp ptmNatTake
  let mPrev := (mN.pair mTake).comp ptmRangeFromLike
  let mPrevLen := mPrev.comp (PTM2.listLength natEnc 0)
  let mN' := (mN.pair mPrevLen).comp PTM2.natAdd
  let mEven := (mE.comp PTM2.natMod2).comp PTM2.boolNot
  let mFr : PTM2 powP1StEnc powFrameEnc (fun p =>
      let prev := (List.range (p.2.1.take (p.1.2.1 * (p.1.1 / 2))).length).map (fun i => p.1.2.2 + i)
      (decide (p.1.1 % 2 = 0), (prev, p.2.1))) :=
    (mEven.pair (mPrev.pair mVs)).weaken (fun p => by
      have hmod : (!(decide (p.1.1 % 2 = 1))) = decide (p.1.1 % 2 = 0) := by
        have hlt : p.1.1 % 2 < 2 := Nat.mod_lt _ (by decide)
        cases h : p.1.1 % 2 with
        | zero => simp
        | succ k =>
          have hk : k = 0 := by omega
          subst hk; simp
      exact Prod.ext hmod rfl)
  let mFrs' := (mFr.pair mFrs).comp (PTM2.listCons powFrameEnc)
  let mNext := ((mK.pair (mB.pair mN')).pair (mPrev.pair mFrs')).comp (PTM2.inl powP1StEnc powP1OutEnc)
  exact (mDone.cond mOut mNext).weaken (fun p => by
    by_cases h : p.1.1 ≤ 1 <;> simp [h])
attribute [irreducible] ptmP1Step

private noncomputable def ptmExactPowPhase1 : PTM2 powP1StEnc powP1OutEnc
    (fun p => rawExactPowPhase1 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let Φ : powP1St → powP1St → ℕ := fun _ q => if q.1.1 ≤ 1 then 0 else Nat.log 2 q.1.1 + 1
  let I : powP1St → powP1St → Prop := fun p0 q =>
    rawExactPowPhase1 q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 =
      rawExactPowPhase1 p0.1.1 p0.1.2.1 p0.1.2.2 p0.2.1 p0.2.2 ∧
    q.1.1 ≤ p0.1.1 ∧ q.1.2.1 = p0.1.2.1 ∧
    q.2.1.length ≤ p0.2.1.length ∧
    let steps := Φ p0 p0 - Φ p0 q
    q.1.2.2 ≤ p0.1.2.2 + steps * p0.2.1.length ∧
    (natListBitEnc q.2.1).length ≤ (natListBitEnc p0.2.1).length +
      p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) ∧
    (powFrameListEnc q.2.2).length ≤ (powFrameListEnc p0.2.2).length +
      steps * (2 * (2 * (natListBitEnc p0.2.1).length +
        4 * p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) + 20) + 2)
  refine PTM2.loop (fun p => rawExactPowPhase1 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ptmP1Step I Φ
    (fun p0 => ⟨rfl, le_rfl, rfl, le_rfl, by simp, by omega, by simp⟩)
    (fun p0 q ⟨hinv, hele, hBeq, hvlen, hnle, hvenc, hfrenc⟩ => by
      by_cases h1 : q.1.1 ≤ 1
      · simp only [h1, ↓reduceIte]
        rw [← hinv, rawExactPowPhase1, ite_eq_left h1]
      · simp only [h1, ↓reduceIte]
        have hgt : 2 ≤ q.1.1 := by omega
        set prev := (List.range (q.2.1.take (q.1.2.1 * (q.1.1 / 2))).length).map (fun i => q.1.2.2 + i)
        set q' : powP1St := ((q.1.1 / 2, (q.1.2.1, q.1.2.2 + prev.length)),
          (prev, (decide (q.1.1 % 2 = 0), (prev, q.2.1)) :: q.2.2))
        have hΦlt : Φ p0 q' < Φ p0 q := by
          dsimp only [Φ, q']
          by_cases hdiv1 : q.1.1 / 2 ≤ 1
          · rw [ite_eq_left hdiv1, ite_eq_right h1]; omega
          · rw [ite_eq_right hdiv1, ite_eq_right h1]
            have hlog : Nat.log 2 q.1.1 = Nat.log 2 (q.1.1 / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by decide) hgt
            omega
        have hΦle : Φ p0 q ≤ Φ p0 p0 := by
          dsimp only [Φ]
          by_cases hp1 : p0.1.1 ≤ 1
          · omega
          · rw [ite_eq_right h1, ite_eq_right hp1]
            exact Nat.add_le_add_right (Nat.log_mono_right hele) 1
        have hprevLen_eq : prev.length = (q.2.1.take (q.1.2.1 * (q.1.1 / 2))).length := by simp [prev]
        have hprevLen : prev.length ≤ q.2.1.length := by
          rw [hprevLen_eq, List.length_take]; exact Nat.min_le_right _ _
        have hprevLen0 : prev.length ≤ p0.2.1.length := le_trans hprevLen hvlen
        have hsteps_inc : (Φ p0 p0 - Φ p0 q) + 1 ≤ Φ p0 p0 - Φ p0 q' := by omega
        have hn_next : q.1.2.2 + prev.length ≤ p0.1.2.2 + (Φ p0 p0 - Φ p0 q') * p0.2.1.length := by
          have hmul : (Φ p0 p0 - Φ p0 q + 1) * p0.2.1.length ≤ (Φ p0 p0 - Φ p0 q') * p0.2.1.length :=
            Nat.mul_le_mul_right _ hsteps_inc
          rw [Nat.add_mul, one_mul] at hmul; omega
        have hn_enc : (natEnc q.1.2.2).length + prev.length + 2 ≤
            (natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4 := by
          have h1' : q.1.2.2 ≤ p0.1.2.2 + Φ p0 p0 * p0.2.1.length := by
            have := Nat.mul_le_mul_right p0.2.1.length (Nat.sub_le (Φ p0 p0) (Φ p0 q)); omega
          have h2' := le_trans (natEnc_length_mono h1') (natEnc_length_add_le p0.1.2.2 (Φ p0 p0 * p0.2.1.length))
          have h3' := natEnc_length_le_self (Φ p0 p0 * p0.2.1.length)
          rw [Nat.add_mul, one_mul]; omega
        have hprevEnc : (natListBitEnc prev).length ≤
            p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) := by
          refine le_trans (natListBitEnc_range_le q.1.2.2 (q.2.1.take (q.1.2.1 * (q.1.1 / 2))).length) ?_
          exact Nat.mul_le_mul (by omega) (by omega)
        have hfrEnc : (powFrameEnc (decide (q.1.1 % 2 = 0), (prev, q.2.1))).length ≤
            2 * (natListBitEnc p0.2.1).length +
              4 * p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) + 20 := by
          have hb1 : (boolBitEnc (decide (q.1.1 % 2 = 0))).length = 1 := rfl
          simp only [powFrameEnc, pairBitEnc_length, hb1]
          have h4 : 4 * p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) =
              4 * (p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2)) := by ring
          omega
        refine ⟨⟨?_, by dsimp only [q']; omega, hBeq, hprevLen0, hn_next, le_trans hprevEnc (Nat.le_add_left _ _), ?_⟩, hΦlt⟩
        · have hstep_eq : rawExactPowPhase1 q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 =
              rawExactPowPhase1 (q.1.1 / 2) q.1.2.1 (q.1.2.2 + prev.length) prev
                ((decide (q.1.1 % 2 = 0), (prev, q.2.1)) :: q.2.2) := by
            rw [rawExactPowPhase1, ite_eq_right h1]
          exact hstep_eq.symm.trans hinv
        · set Bfr := 2 * (2 * (natListBitEnc p0.2.1).length +
            4 * p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) + 20) + 2
          have hmul : ((Φ p0 p0 - Φ p0 q) + 1) * Bfr ≤ (Φ p0 p0 - Φ p0 q') * Bfr :=
            Nat.mul_le_mul_right Bfr hsteps_inc
          rw [Nat.add_mul, one_mul] at hmul
          have hBfr : 2 * (powFrameEnc (decide (q.1.1 % 2 = 0), (prev, q.2.1))).length + 2 ≤ Bfr := by
            dsimp only [Bfr]; omega
          have hcons : (powFrameListEnc ((decide (q.1.1 % 2 = 0), (prev, q.2.1)) :: q.2.2)).length =
              2 * (powFrameEnc (decide (q.1.1 % 2 = 0), (prev, q.2.1))).length + 2 + (powFrameListEnc q.2.2).length :=
            listBitEnc_cons_len powFrameEnc _ _
          dsimp only [q'] at hmul ⊢
          rw [hcons]; omega)
    ⟨2, 1, fun p0 => by
      dsimp only [Φ]
      have hlog := natLog2_le_natEnc_len p0.1.1
      have heL : (natEnc p0.1.1).length ≤ (powP1StEnc p0).length := by
        simp only [powP1StEnc, nat2Enc, pairBitEnc_length]; omega
      simp only [pow_one]; split_ifs <;> omega⟩
    ⟨1000, 4, fun p0 q ⟨_, hele, hBeq, _, hnle, hvenc, hfrenc⟩ => by
      set L := (powP1StEnc p0).length
      have hL_e : (natEnc p0.1.1).length ≤ L := by simp only [L, nat2Enc, pairBitEnc_length]; omega
      have hL_b : (natEnc p0.1.2.1).length ≤ L := by simp only [L, nat2Enc, pairBitEnc_length]; omega
      have hL_n : (natEnc p0.1.2.2).length ≤ L := by simp only [L, nat2Enc, pairBitEnc_length]; omega
      have hL_vs : (natListBitEnc p0.2.1).length ≤ L := by simp only [L, pairBitEnc_length]; omega
      have hL_fr : (powFrameListEnc p0.2.2).length ≤ L := by simp only [L, pairBitEnc_length]; omega
      have hvs_len : p0.2.1.length ≤ L := le_trans (list_len_le_listBitEnc_len natEnc p0.2.1) hL_vs
      have hΦ0 : Φ p0 p0 ≤ L + 1 := by
        dsimp only [Φ]; have := natLog2_le_natEnc_len p0.1.1; split_ifs <;> omega
      have hqe : (natEnc q.1.1).length ≤ L := le_trans (natEnc_length_mono hele) hL_e
      have hqb : (natEnc q.1.2.1).length ≤ L := by rw [hBeq]; exact hL_b
      have hqn : (natEnc q.1.2.2).length ≤ (L + 1) ^ 2 + L + 1 := by
        have h1 : q.1.2.2 ≤ p0.1.2.2 + (L + 1) * L := by
          have := Nat.mul_le_mul_right p0.2.1.length (le_trans (Nat.sub_le (Φ p0 p0) (Φ p0 q)) hΦ0)
          have := Nat.mul_le_mul_left (L + 1) hvs_len
          omega
        have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le p0.1.2.2 ((L + 1) * L))
        have h3 := natEnc_length_le_self ((L + 1) * L)
        have hsq : (L + 1) * L ≤ (L + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left (L + 1) (Nat.le_succ L)
        omega
      have hT : p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) ≤
          20 * (L + 1) ^ 3 := by
        have h1 : (Φ p0 p0 + 1) * p0.2.1.length ≤ (L + 2) * L := Nat.mul_le_mul (by omega) hvs_len
        have h2 : 2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2 ≤ 20 * (L + 1) ^ 2 := by
          have hsq : (L + 2) * L ≤ 2 * (L + 1) ^ 2 := by nlinarith only []
          have h12 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hL2 : L ≤ (L + 1) ^ 2 := by nlinarith only []
          omega
        calc _ ≤ (L + 1) * (20 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h2
          _ = 20 * (L + 1) ^ 3 := by ring
      have hfr_b : (powFrameListEnc q.2.2).length ≤ 250 * (L + 1) ^ 4 := by
        have hst : Φ p0 p0 - Φ p0 q ≤ L + 1 := by omega
        have hmul := Nat.mul_le_mul hst (show 2 * (2 * (natListBitEnc p0.2.1).length +
            4 * p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) + 20) + 2 ≤
            220 * (L + 1) ^ 3 by
          have h13 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hL3 : L ≤ (L + 1) ^ 3 := le_trans (Nat.le_succ L) (by simpa [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos L) (show 1 ≤ 3 by decide))
          have h4T : 4 * p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2) =
              4 * (p0.2.1.length * (2 * ((natEnc p0.1.2.2).length + (Φ p0 p0 + 1) * p0.2.1.length + 4) + 2)) := by ring
          omega)
        have hr : (L + 1) * (220 * (L + 1) ^ 3) = 220 * (L + 1) ^ 4 := by ring
        have hL4 : L ≤ (L + 1) ^ 4 := le_trans (Nat.le_succ L) (by simpa [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos L) (show 1 ≤ 4 by decide))
        omega
      have hL14 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hL24 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
      have hL34 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
      have hL4 : L ≤ (L + 1) ^ 4 := le_trans (Nat.le_succ L) (by simpa [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos L) (show 1 ≤ 4 by decide))
      simp only [powP1StEnc, nat2Enc, pairBitEnc_length]
      omega⟩
attribute [irreducible] ptmExactPowPhase1

/-! ### Phase 2: `ptmPowFrameStep` & `ptmExactPowPhase2` -/

abbrev powFrIn := ((RawState × List ℕ) × PowFrame) × FFTTable
abbrev powFrInEnc : powFrIn → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc rawStateEnc natListBitEnc) powFrameEnc) fftTableEnc

private noncomputable def ptmPowFrameStep : PTM2 powFrInEnc rawStateEnc
    (fun p => rawPowFrameStep p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let srE := pairBitEnc rawStateEnc natListBitEnc
  let aE := pairBitEnc srE powFrameEnc
  let mA := PTM2.fst aE fftTableEnc; let mTbl := PTM2.snd aE fftTableEnc
  let mSR := mA.comp (PTM2.fst srE powFrameEnc)
  let mFr := mA.comp (PTM2.snd srE powFrameEnc)
  let mS := mSR.comp (PTM2.fst rawStateEnc natListBitEnc)
  let mYLow := mSR.comp (PTM2.snd rawStateEnc natListBitEnc)
  let mIsEven := mFr.comp (PTM2.fst boolBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mPV := mFr.comp (PTM2.snd boolBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mPrev := mPV.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mTgt := mPV.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mEvenBranch := ((mS.pair (mPrev.pair (mPrev.pair mTgt))).pair mTbl).comp ptmMulAny
  let mSqRef := (mPrev.pair mPrev).comp (PTM2.listAppend natEnc 0)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mSq := (mNW.pair mSqRef).comp ptmRangeFromLike
  let mSqLen := mSq.comp (PTM2.listLength natEnc 0)
  let mS3 := ((mNW.pair mSqLen).comp PTM2.natAdd).pair mGs
  let mS4 := ((mS3.pair (mPrev.pair (mPrev.pair mSq))).pair mTbl).comp ptmMulAny
  let mS4NW := mS4.comp (PTM2.fst natEnc rawGateListEnc)
  let mS4Gs := mS4.comp (PTM2.snd natEnc rawGateListEnc)
  let mB := mYLow.comp (PTM2.listLength natEnc 0)
  let mPadRef := (mSq.pair mB).comp ptmNatDrop
  let mPadLen := mPadRef.comp (PTM2.listLength natEnc 0)
  let mYPad := (mS4NW.pair mPadRef).comp ptmRangeFromLike
  let mS4P := (mS4NW.pair mPadLen).comp PTM2.natAdd
  let mVPad := (mS4P.pair mPadRef).comp ptmRangeFromLike
  let mS6 := ((mS4P.pair mPadLen).comp PTM2.natAdd).pair mS4Gs
  let mZero := PTM2.const powFrInEnc natEnc 0
  let mS7 := (mS6.pair (mYPad.pair mZero)).comp ptmClampConst
  let mS8 := (mS7.pair (mVPad.pair mZero)).comp ptmClampConst
  let mYExt := (mYLow.pair mYPad).comp (PTM2.listAppend natEnc 0)
  let mVExt := (mTgt.pair mVPad).comp (PTM2.listAppend natEnc 0)
  let mOddBranch := ((mS8.pair (mSq.pair (mYExt.pair mVExt))).pair mTbl).comp ptmMulAny
  exact (mIsEven.cond mEvenBranch mOddBranch).weaken (fun p => by
    unfold rawPowFrameStep; by_cases h : p.1.2.1 = true <;> simp [h])
attribute [irreducible] ptmPowFrameStep

private lemma rawPowFrameStep_append (n : ℕ) (gs : List RawGate) (yLow : List ℕ) (fr : PowFrame) (tbl : FFTTable) :
    (rawPowFrameStep (n, gs) yLow fr tbl).1 = (rawPowFrameStep (n, []) yLow fr tbl).1 ∧
    (rawPowFrameStep (n, gs) yLow fr tbl).2 = gs ++ (rawPowFrameStep (n, []) yLow fr tbl).2 := by
  unfold rawPowFrameStep; dsimp only
  split_ifs
  · exact rawMulAny_append n gs _ _ _ tbl
  · rcases rawMulAny_append (n + ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => n + i)).length) gs _ _ _ tbl with ⟨a1, a2⟩
    set r4 := rawMulAny (n + ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => n + i)).length, [])
      fr.2.1 fr.2.1 ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => n + i)) tbl
    have hr4 : rawMulAny (n + ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => n + i)).length, gs)
        fr.2.1 fr.2.1 ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => n + i)) tbl = (r4.1, gs ++ r4.2) :=
      Prod.ext a1 a2
    rw [hr4]
    have hcl : ∀ (m : ℕ) (g : List RawGate) (ws : List ℕ),
        (rawClampConst (m, g) ws 0).1 = (rawClampConst (m, []) ws 0).1 ∧
        (rawClampConst (m, g) ws 0).2 = g ++ (rawClampConst (m, []) ws 0).2 := fun m g ws => by
      unfold rawClampConst ltTwoPowBool; simp
    rcases hcl (r4.1 + _ + _) (gs ++ r4.2) _ with ⟨c1a, c1b⟩
    rcases hcl (r4.1 + _ + _) r4.2 _ with ⟨c1a', c1b'⟩
    set r7 := rawClampConst (r4.1 + _ + _, r4.2) _ 0
    have hr7 : rawClampConst (r4.1 + _ + _, gs ++ r4.2) _ 0 = (r7.1, gs ++ r7.2) :=
      Prod.ext (c1a.trans c1a'.symm) (by rw [c1b, c1b', List.append_assoc])
    rw [hr7]
    rcases hcl r7.1 (gs ++ r7.2) _ with ⟨c2a, c2b⟩
    rcases hcl r7.1 r7.2 _ with ⟨c2a', c2b'⟩
    set r8 := rawClampConst r7 _ 0
    have hr8 : rawClampConst (r7.1, gs ++ r7.2) _ 0 = (r8.1, gs ++ r8.2) :=
      Prod.ext (c2a.trans c2a'.symm) (by rw [c2b, c2b', List.append_assoc])
    rw [hr8]
    rcases rawMulAny_append r8.1 (gs ++ r8.2) _ _ _ tbl with ⟨b1, b2⟩
    rcases rawMulAny_append r8.1 r8.2 _ _ _ tbl with ⟨b1', b2'⟩
    exact ⟨b1.trans b1'.symm, by rw [b2, b2', List.append_assoc]⟩

private lemma fftTable_getD_p_len_le (tbl : FFTTable) (k : ℕ) :
    (natEnc (tbl.getD k (0, (0, 0))).1).length ≤ (fftTableEnc tbl).length := by
  have hall : ∀ (L : FFTTable) (e : ℕ × (ℕ × ℕ)), e ∈ L → (natEnc e.1).length ≤ (fftTableEnc L).length := fun L => by
    induction L with
    | nil => intro _ h; cases h
    | cons a as ih =>
      intro e he
      rw [fftTableEnc, listBitEnc_cons_len]
      rcases List.mem_cons.mp he with rfl | h
      · simp only [fftTripleEnc, nat3Enc, pairBitEnc_length]; omega
      · change (natEnc e.1).length ≤ 2 * (fftTripleEnc a).length + 2 + (fftTableEnc as).length
        have := ih e h; omega
  by_cases hlt : k < tbl.length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact hall tbl _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (by omega)]; simp [natEnc_length_zero]

private lemma rawPowFrameStep_fst_le (s : RawState) (yLow : List ℕ) (fr : PowFrame) (tbl : FFTTable) :
    let W := fr.2.1.length
    let P := (fftTableEnc tbl).length
    (rawPowFrameStep s yLow fr tbl).1 ≤ s.1 + 100000 * (W + 1) ^ 2 * (P + 1) ^ 2 + 100 := by
  intro W P
  have hcap : ∀ (xs : List ℕ), xs.length ≤ 2 * W →
      fftCap xs (tbl.getD xs.length (0, (0, 0))).1 ≤ 32 * W * (P + 1) := fun xs hxs => by
    unfold fftCap
    have hp := fftTable_getD_p_len_le tbl xs.length
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hxs) (show (natEnc (tbl.getD xs.length (0, (0, 0))).1).length + 1 ≤ P + 1 by omega)
    have hr : 16 * (2 * W) * (P + 1) = 32 * W * (P + 1) := by ring
    omega
  have hmulB : ∀ (st : RawState) (xs ys zs : List ℕ), xs.length ≤ 2 * W →
      (rawMulAny st xs ys zs tbl).1 ≤ st.1 + 40000 * (W + 1) ^ 2 * (P + 1) ^ 2 + 20 := fun st xs ys zs hxs => by
    have hm := rawMulAny_fst_le st xs ys zs tbl
    dsimp only at hm
    have hc := hcap xs hxs
    have h1 : fftCap xs (tbl.getD xs.length (0, (0, 0))).1 + 1 ≤ 33 * (W + 1) * (P + 1) := by nlinarith
    have h2 : 30 * (fftCap xs (tbl.getD xs.length (0, (0, 0))).1 + 1) ^ 2 ≤ 35000 * (W + 1) ^ 2 * (P + 1) ^ 2 := by
      calc _ ≤ 30 * (33 * (W + 1) * (P + 1)) ^ 2 := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left h1 2)
        _ = 32670 * (W + 1) ^ 2 * (P + 1) ^ 2 := by ring
        _ ≤ _ := by nlinarith
    have h3 : 2 * xs.length ≤ 4 * (W + 1) ^ 2 * (P + 1) ^ 2 := by nlinarith
    have h39 : 35000 * (W + 1) ^ 2 * (P + 1) ^ 2 + 4 * (W + 1) ^ 2 * (P + 1) ^ 2 ≤
        40000 * (W + 1) ^ 2 * (P + 1) ^ 2 := by nlinarith
    omega
  have hcl0 : ∀ (st : RawState) (ws : List ℕ), (rawClampConst st ws 0).1 = st.1 := fun st ws => by
    unfold rawClampConst ltTwoPowBool; simp
  unfold rawPowFrameStep; dsimp only
  split_ifs
  · exact le_trans (hmulB s fr.2.1 fr.2.1 fr.2.2 (by dsimp only [W]; omega)) (by nlinarith)
  · have hsqLen : ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => s.1 + i)).length = 2 * W := by
      simp [W]; omega
    have hpadLe : (((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => s.1 + i)).drop yLow.length).length ≤ 2 * W := by
      rw [List.length_drop, hsqLen]; omega
    refine le_trans (hmulB _ _ _ _ (le_of_eq hsqLen)) ?_
    rw [hcl0, hcl0]
    have hm1 := hmulB (s.1 + ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => s.1 + i)).length, s.2)
      fr.2.1 fr.2.1 ((List.range (fr.2.1 ++ fr.2.1).length).map (fun i => s.1 + i)) (by dsimp only [W]; omega)
    dsimp only at hm1
    have hWsq : W ≤ (W + 1) ^ 2 * (P + 1) ^ 2 :=
      le_trans (by nlinarith only []) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos P)))
    have hring : 100000 * (W + 1) ^ 2 * (P + 1) ^ 2 =
        2 * (40000 * (W + 1) ^ 2 * (P + 1) ^ 2) + 20000 * ((W + 1) ^ 2 * (P + 1) ^ 2) := by ring
    omega

abbrev powP2St := ((RawState × List ℕ) × List PowFrame) × FFTTable
abbrev powP2StEnc : powP2St → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc rawStateEnc natListBitEnc) powFrameListEnc) fftTableEnc

private lemma powFrameListEnc_mem_le (fs : List PowFrame) :
    ∀ fr ∈ fs, (powFrameEnc fr).length ≤ (powFrameListEnc fs).length := by
  induction fs with
  | nil => intro _ h; cases h
  | cons f fs ih =>
    intro fr hfr
    rw [powFrameListEnc, listBitEnc_cons_len]
    rcases List.mem_cons.mp hfr with rfl | h
    · omega
    · change (powFrameEnc fr).length ≤ 2 * (powFrameEnc f).length + 2 + (powFrameListEnc fs).length
      have := ih fr h; omega

private noncomputable def ptmP2Step :
    PTM2 powP2StEnc (sumBitEnc powP2StEnc rawStateEnc)
      (fun p =>
        if p.1.2.isEmpty then Sum.inr p.1.1.1
        else Sum.inl (((rawPowFrameStep p.1.1.1 p.1.1.2 (p.1.2.headD dummyPowFrame) p.2, p.1.1.2), p.1.2.tail), p.2)) := by
  let srE := pairBitEnc rawStateEnc natListBitEnc
  let aE := pairBitEnc srE powFrameListEnc
  let mA := PTM2.fst aE fftTableEnc; let mTbl := PTM2.snd aE fftTableEnc
  let mSR := mA.comp (PTM2.fst srE powFrameListEnc)
  let mFrs := mA.comp (PTM2.snd srE powFrameListEnc)
  let mS := mSR.comp (PTM2.fst rawStateEnc natListBitEnc)
  let mYLow := mSR.comp (PTM2.snd rawStateEnc natListBitEnc)
  let mDone := mFrs.comp (PTM2.listIsNil powFrameEnc)
  let mOut := mS.comp (PTM2.inr powP2StEnc rawStateEnc)
  let mHd := mFrs.comp (PTM2.listHeadD powFrameEnc dummyPowFrame)
  let mTl := mFrs.comp (PTM2.listTail powFrameEnc dummyPowFrame)
  let mS' := ((mSR.pair mHd).pair mTbl).comp ptmPowFrameStep
  let mNext := (((mS'.pair mYLow).pair mTl).pair mTbl).comp (PTM2.inl powP2StEnc rawStateEnc)
  exact (mDone.cond mOut mNext).weaken (fun p => by
    cases p.1.2 <;> simp)
attribute [irreducible] ptmP2Step

private noncomputable def p2Cf : ℕ := Classical.choose ptmPowFrameStep.poly
private noncomputable def p2Df : ℕ := Classical.choose (Classical.choose_spec ptmPowFrameStep.poly)
private lemma p2FrPoly (x : powFrIn) :
    ptmPowFrameStep.spec.timeOf x ≤ p2Cf * ((powFrInEnc x).length + 1) ^ p2Df ∧
    ptmPowFrameStep.spec.spaceOf x ≤ p2Cf * ((powFrInEnc x).length + 1) ^ p2Df :=
  Classical.choose_spec (Classical.choose_spec ptmPowFrameStep.poly) x
attribute [irreducible] p2Cf p2Df

private def p2Δn (p0 : powP2St) : ℕ := 100000 * ((powP2StEnc p0).length + 1) ^ 4 + 100
private noncomputable def p2Δg (p0 : powP2St) : ℕ :=
  p2Cf * (16 * ((natEnc p0.1.1.1.1).length + (powP2StEnc p0).length * p2Δn p0 + 4) +
    8 * (powP2StEnc p0).length + 40) ^ p2Df + 20

private def p2Inv (p0 q : powP2St) : Prop :=
  rawExactPowPhase2 q.1.1.1 q.1.1.2 q.2 q.1.2 = rawExactPowPhase2 p0.1.1.1 p0.1.1.2 p0.2 p0.1.2 ∧
  q.1.1.2 = p0.1.1.2 ∧ q.2 = p0.2 ∧
  q.1.2.length ≤ p0.1.2.length ∧
  (∀ fr ∈ q.1.2, (powFrameEnc fr).length ≤ (powP2StEnc p0).length) ∧
  (powFrameListEnc q.1.2).length ≤ (powFrameListEnc p0.1.2).length ∧
  q.1.1.1.1 ≤ p0.1.1.1.1 + (p0.1.2.length - q.1.2.length) * p2Δn p0 ∧
  (rawGateListEnc q.1.1.1.2).length ≤ (rawGateListEnc p0.1.1.1.2).length +
    (p0.1.2.length - q.1.2.length) * p2Δg p0

private lemma p2Inv_init (p0 : powP2St) : p2Inv p0 p0 :=
  ⟨rfl, rfl, rfl, le_rfl, fun fr hfr => by
    have h1 := powFrameListEnc_mem_le p0.1.2 fr hfr
    have h2 : (powFrameListEnc p0.1.2).length ≤ (powP2StEnc p0).length := by
      simp only [powP2StEnc, pairBitEnc_length]; omega
    omega, le_rfl, by simp, by simp⟩

private lemma p2Inv_step (p0 q : powP2St) (hq : p2Inv p0 q) :
    match (if q.1.2.isEmpty then Sum.inr q.1.1.1
      else Sum.inl (((rawPowFrameStep q.1.1.1 q.1.1.2 (q.1.2.headD dummyPowFrame) q.2, q.1.1.2), q.1.2.tail), q.2)) with
    | .inl q' => p2Inv p0 q' ∧ q'.1.2.length < q.1.2.length
    | .inr out => out = rawExactPowPhase2 p0.1.1.1 p0.1.1.2 p0.2 p0.1.2 := by
  rcases hq with ⟨hinv, hyEq, htblEq, hlen, hmem, hfl, hnle, hgle⟩
  cases hfs : q.1.2 with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    rw [← hinv, hfs]; rfl
  | cons fr rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    have hfrLen : (powFrameEnc fr).length ≤ (powP2StEnc p0).length := hmem fr (by simp [hfs])
    have hW : fr.2.1.length ≤ (powP2StEnc p0).length := by
      have h1 : fr.2.1.length ≤ (natListBitEnc fr.2.1).length := list_len_le_listBitEnc_len natEnc fr.2.1
      have h2 : (natListBitEnc fr.2.1).length ≤ (powFrameEnc fr).length := by
        simp only [powFrameEnc, pairBitEnc_length]; omega
      omega
    have hP : (fftTableEnc q.2).length ≤ (powP2StEnc p0).length := by
      rw [htblEq]; simp only [powP2StEnc, pairBitEnc_length]; omega
    have hstepN : (rawPowFrameStep q.1.1.1 q.1.1.2 fr q.2).1 ≤ q.1.1.1.1 + p2Δn p0 := by
      have hf := rawPowFrameStep_fst_le q.1.1.1 q.1.1.2 fr q.2
      dsimp only at hf
      have h1 : (fr.2.1.length + 1) ^ 2 * ((fftTableEnc q.2).length + 1) ^ 2 ≤ ((powP2StEnc p0).length + 1) ^ 4 := by
        calc _ ≤ ((powP2StEnc p0).length + 1) ^ 2 * ((powP2StEnc p0).length + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
          _ = ((powP2StEnc p0).length + 1) ^ 4 := by ring
      have h2 : 100000 * (fr.2.1.length + 1) ^ 2 * ((fftTableEnc q.2).length + 1) ^ 2 ≤
          100000 * ((powP2StEnc p0).length + 1) ^ 4 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left 100000 h1
      dsimp only [p2Δn]; omega
    have hdiff : p0.1.2.length - rest.length = (p0.1.2.length - (fr :: rest).length) + 1 := by
      rw [hfs] at hlen; simp only [List.length_cons] at hlen ⊢; omega
    have hn_next : (rawPowFrameStep q.1.1.1 q.1.1.2 fr q.2).1 ≤
        p0.1.1.1.1 + (p0.1.2.length - rest.length) * p2Δn p0 := by
      rw [hdiff, Nat.add_mul, one_mul]; rw [hfs] at hnle; omega
    have hq1_enc : (natEnc q.1.1.1.1).length ≤ (natEnc p0.1.1.1.1).length + (powP2StEnc p0).length * p2Δn p0 + 4 := by
      have hlen0 : p0.1.2.length ≤ (powP2StEnc p0).length := by
        have h1 : p0.1.2.length ≤ (powFrameListEnc p0.1.2).length := list_len_le_listBitEnc_len powFrameEnc p0.1.2
        have h2 : (powFrameListEnc p0.1.2).length ≤ (powP2StEnc p0).length := by
          simp only [powP2StEnc, pairBitEnc_length]; omega
        omega
      have h1 : q.1.1.1.1 ≤ p0.1.1.1.1 + (powP2StEnc p0).length * p2Δn p0 := by
        have := Nat.mul_le_mul_right (p2Δn p0) (le_trans (Nat.sub_le p0.1.2.length q.1.2.length) hlen0); omega
      have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le p0.1.1.1.1 ((powP2StEnc p0).length * p2Δn p0))
      have h3 := natEnc_length_le_self ((powP2StEnc p0).length * p2Δn p0)
      omega
    have hdeltaG : (rawGateListEnc (rawPowFrameStep (q.1.1.1.1, []) q.1.1.2 fr q.2).2).length ≤ p2Δg p0 := by
      let arg : powFrIn := ((((q.1.1.1.1, []), q.1.1.2), fr), q.2)
      have hsp := (p2FrPoly arg).2
      have hout := tm2Spec_output_length_le_spaceOf ptmPowFrameStep.spec arg
      have hgl : (rawGateListEnc (rawPowFrameStep (q.1.1.1.1, []) q.1.1.2 fr q.2).2).length ≤
          (rawStateEnc (rawPowFrameStep (q.1.1.1.1, []) q.1.1.2 fr q.2)).length := by
        simp only [rawStateEnc, pairBitEnc_length]; omega
      have hin : (powFrInEnc arg).length + 1 ≤
          16 * ((natEnc p0.1.1.1.1).length + (powP2StEnc p0).length * p2Δn p0 + 4) +
            8 * (powP2StEnc p0).length + 40 := by
        have hyL : (natListBitEnc q.1.1.2).length ≤ (powP2StEnc p0).length := by
          rw [hyEq]; simp only [powP2StEnc, pairBitEnc_length]; omega
        have harg : (powFrInEnc arg).length =
            16 * (natEnc q.1.1.1.1).length + 4 * (natListBitEnc q.1.1.2).length +
            2 * (powFrameEnc fr).length + (fftTableEnc q.2).length + 30 := by
          simp only [arg, powFrInEnc, rawStateEnc, rawGateListEnc, pairBitEnc_length, listBitEnc_nil_len]
          omega
        omega
      have hpow := Nat.pow_le_pow_left hin p2Df
      have hmul := Nat.mul_le_mul_left p2Cf hpow
      dsimp only [p2Δg]; exact le_trans hgl (le_trans hout (le_trans hsp (by omega)))
    have hg_next : (rawGateListEnc (rawPowFrameStep q.1.1.1 q.1.1.2 fr q.2).2).length ≤
        (rawGateListEnc p0.1.1.1.2).length + (p0.1.2.length - rest.length) * p2Δg p0 := by
      have happ : (rawPowFrameStep q.1.1.1 q.1.1.2 fr q.2).2 =
          q.1.1.1.2 ++ (rawPowFrameStep (q.1.1.1.1, []) q.1.1.2 fr q.2).2 :=
        (rawPowFrameStep_append q.1.1.1.1 q.1.1.1.2 q.1.1.2 fr q.2).2
      rw [happ]
      have hcat : (rawGateListEnc (q.1.1.1.2 ++ (rawPowFrameStep (q.1.1.1.1, []) q.1.1.2 fr q.2).2)).length =
          (rawGateListEnc q.1.1.1.2).length + (rawGateListEnc (rawPowFrameStep (q.1.1.1.1, []) q.1.1.2 fr q.2).2).length :=
        listBitEnc_append_len rawGateEnc _ _
      rw [hcat, hdiff, Nat.add_mul, one_mul]; rw [hfs] at hgle; omega
    have hfl_next : (powFrameListEnc rest).length ≤ (powFrameListEnc p0.1.2).length := by
      have hcons : (powFrameListEnc (fr :: rest)).length = 2 * (powFrameEnc fr).length + 2 + (powFrameListEnc rest).length :=
        listBitEnc_cons_len powFrameEnc fr rest
      rw [hfs, hcons] at hfl; omega
    refine ⟨⟨?_, hyEq, htblEq, Nat.le_of_succ_le (by dsimp only; rw [Nat.succ_eq_add_one, ← List.length_cons (a := fr), ← hfs]; exact hlen),
      fun u hu => hmem u (by simp [hfs, hu]), hfl_next, hn_next, hg_next⟩, by simp⟩
    rw [← hinv, hfs]; rfl

private noncomputable def p2SizeC : ℕ := 1000 * (p2Cf + 10) * 4000000 ^ (p2Df + 1)

private lemma p2Inv_size (p0 q : powP2St) (hq : p2Inv p0 q) :
    (powP2StEnc q).length + 1 ≤ p2SizeC * ((powP2StEnc p0).length + 1) ^ (5 * p2Df + 8) := by
  unfold p2SizeC
  rcases hq with ⟨_, hyEq, htblEq, _, _, hfl, hnle, hgle⟩
  set L := (powP2StEnc p0).length
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos _
  have hL_n0 : (natEnc p0.1.1.1.1).length ≤ L := by
    simp only [L, rawStateEnc, pairBitEnc_length]; omega
  have hL_g0 : (rawGateListEnc p0.1.1.1.2).length ≤ L := by
    simp only [L, rawStateEnc, pairBitEnc_length]; omega
  have hL_y : (natListBitEnc q.1.1.2).length ≤ L := by
    rw [hyEq]; simp only [L, pairBitEnc_length]; omega
  have hL_t : (fftTableEnc q.2).length ≤ L := by
    rw [htblEq]; simp only [L, pairBitEnc_length]; omega
  have hL_fr : (powFrameListEnc q.1.2).length ≤ L := by
    have h2 : (powFrameListEnc p0.1.2).length ≤ L := by simp only [L, pairBitEnc_length]; omega
    omega
  have hflen : p0.1.2.length ≤ L := by
    have h1 : p0.1.2.length ≤ (powFrameListEnc p0.1.2).length := list_len_le_listBitEnc_len powFrameEnc p0.1.2
    have h2 : (powFrameListEnc p0.1.2).length ≤ L := by simp only [L, pairBitEnc_length]; omega
    omega
  have hΔn : p2Δn p0 ≤ 200000 * (L + 1) ^ 4 := by
    change 100000 * (L + 1) ^ 4 + 100 ≤ 200000 * (L + 1) ^ 4
    have : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ hL1; omega
  have hL5 : L ≤ (L + 1) ^ 5 :=
    le_trans (Nat.le_succ L) (by simpa [pow_one] using Nat.pow_le_pow_right hL1 (show 1 ≤ 5 by omega))
  have hq1_enc : (natEnc q.1.1.1.1).length ≤ 200001 * (L + 1) ^ 5 + 10 := by
    have h1 : q.1.1.1.1 ≤ p0.1.1.1.1 + L * p2Δn p0 := by
      have := Nat.mul_le_mul_right (p2Δn p0) (le_trans (Nat.sub_le p0.1.2.length q.1.2.length) hflen); omega
    have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le p0.1.1.1.1 (L * p2Δn p0))
    have h3 := natEnc_length_le_self (L * p2Δn p0)
    have h4 : L * p2Δn p0 ≤ 200000 * (L + 1) ^ 5 := by
      calc L * p2Δn p0 ≤ (L + 1) * (200000 * (L + 1) ^ 4) := Nat.mul_le_mul (by omega) hΔn
        _ = 200000 * (L + 1) ^ 5 := by ring
    omega
  have hbase_le : 16 * ((natEnc p0.1.1.1.1).length + L * p2Δn p0 + 4) + 8 * L + 40 ≤
      4000000 * (L + 1) ^ 5 := by
    have h4 : L * p2Δn p0 ≤ 200000 * (L + 1) ^ 5 := by
      calc L * p2Δn p0 ≤ (L + 1) * (200000 * (L + 1) ^ 4) := Nat.mul_le_mul (by omega) hΔn
        _ = 200000 * (L + 1) ^ 5 := by ring
    have h15 : 1 ≤ (L + 1) ^ 5 := Nat.one_le_pow _ _ hL1
    omega
  have hΔg : p2Δg p0 ≤ (p2Cf + 20) * (4000000) ^ p2Df * (L + 1) ^ (5 * p2Df) := by
    change p2Cf * (16 * ((natEnc p0.1.1.1.1).length + L * p2Δn p0 + 4) + 8 * L + 40) ^ p2Df + 20 ≤ _
    have hpow : (16 * ((natEnc p0.1.1.1.1).length + L * p2Δn p0 + 4) + 8 * L + 40) ^ p2Df ≤
        4000000 ^ p2Df * (L + 1) ^ (5 * p2Df) := by
      calc _ ≤ (4000000 * (L + 1) ^ 5) ^ p2Df := Nat.pow_le_pow_left hbase_le p2Df
        _ = 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df) := by rw [mul_pow, ← pow_mul]
    have h1 : 1 ≤ 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hL1)
    have h2 : p2Cf * _ ≤ p2Cf * (4000000 ^ p2Df * (L + 1) ^ (5 * p2Df)) := Nat.mul_le_mul_left p2Cf hpow
    have hr : (p2Cf + 20) * 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df) =
        p2Cf * (4000000 ^ p2Df * (L + 1) ^ (5 * p2Df)) + 20 * (4000000 ^ p2Df * (L + 1) ^ (5 * p2Df)) := by ring
    omega
  have hqg : (rawGateListEnc q.1.1.1.2).length ≤ L + (p2Cf + 20) * 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df + 1) := by
    have h1 : (p0.1.2.length - q.1.2.length) * p2Δg p0 ≤ (L + 1) * ((p2Cf + 20) * 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df)) :=
      Nat.mul_le_mul (by omega) hΔg
    have hr : (L + 1) * ((p2Cf + 20) * 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df)) =
        (p2Cf + 20) * 4000000 ^ p2Df * (L + 1) ^ (5 * p2Df + 1) := by rw [pow_succ]; ring
    omega
  have hpow_le : ∀ e, e ≤ 5 * p2Df + 8 → (L + 1) ^ e ≤ (L + 1) ^ (5 * p2Df + 8) := fun e he =>
    Nat.pow_le_pow_right hL1 he
  have h3p : 4000000 ^ p2Df ≤ 4000000 ^ (p2Df + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ p2Df)
  have h3p1 : 1 ≤ 4000000 ^ (p2Df + 1) := Nat.one_le_pow _ _ (by omega)
  have h3p2 : 4000000 ≤ 4000000 ^ (p2Df + 1) := by
    have := Nat.pow_le_pow_right (show 1 ≤ 4000000 by omega) (show 1 ≤ p2Df + 1 by omega)
    simpa [pow_one] using this
  set M := (p2Cf + 10) * 4000000 ^ (p2Df + 1) * (L + 1) ^ (5 * p2Df + 8)
  have hL_M : L ≤ M := by
    have h1 := hpow_le 1 (by omega); simp only [pow_one] at h1
    have h2 : 1 ≤ (p2Cf + 10) * 4000000 ^ (p2Df + 1) := Nat.mul_pos (by omega) h3p1
    dsimp only [M]; nlinarith only [h1, h2]
  have hq1_M : (natEnc q.1.1.1.1).length ≤ M := by
    have h1 := hpow_le 5 (by omega)
    have h2 : 200011 ≤ (p2Cf + 10) * 4000000 ^ (p2Df + 1) := by nlinarith only [h3p2]
    have h15 : 1 ≤ (L + 1) ^ 5 := Nat.one_le_pow _ _ hL1
    dsimp only [M]; nlinarith only [hq1_enc, h1, h2, h15]
  have hqg_M : (rawGateListEnc q.1.1.1.2).length ≤ 3 * M := by
    have h1 := hpow_le (5 * p2Df + 1) (by omega)
    have h2 : (p2Cf + 20) * 4000000 ^ p2Df ≤ 2 * ((p2Cf + 10) * 4000000 ^ (p2Df + 1)) := by
      have := Nat.mul_le_mul (show p2Cf + 20 ≤ 2 * (p2Cf + 10) by omega) h3p
      nlinarith only [this]
    have h3 := Nat.mul_le_mul h2 h1
    have hr : 2 * ((p2Cf + 10) * 4000000 ^ (p2Df + 1)) * (L + 1) ^ (5 * p2Df + 8) = 2 * M := by dsimp only [M]; ring
    omega
  have h1M : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (by omega) h3p1) (Nat.pow_pos hL1)
  have hKe : 1000 * (p2Cf + 10) * 4000000 ^ (p2Df + 1) * (L + 1) ^ (5 * p2Df + 8) = 1000 * M := by
    dsimp only [M]; ring
  simp only [powP2StEnc, rawStateEnc, pairBitEnc_length]
  omega

attribute [irreducible] p2SizeC

private noncomputable def ptmExactPowPhase2 : PTM2 powP2StEnc rawStateEnc
    (fun p => rawExactPowPhase2 p.1.1.1 p.1.1.2 p.2 p.1.2) :=
  PTM2.loop (fun p : powP2St => rawExactPowPhase2 p.1.1.1 p.1.1.2 p.2 p.1.2) ptmP2Step p2Inv (fun _ q => q.1.2.length)
    p2Inv_init
    (fun p0 q hq => by
      have h := p2Inv_step p0 q hq
      cases hfs : q.1.2 with
      | nil => simp only [hfs, List.isEmpty_nil, ↓reduceIte] at h ⊢; exact h
      | cons fr rest => simp only [hfs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
    ⟨1, 1, fun p0 => by
      have h1 : p0.1.2.length ≤ (powFrameListEnc p0.1.2).length := list_len_le_listBitEnc_len powFrameEnc p0.1.2
      have h2 : (powFrameListEnc p0.1.2).length ≤ (powP2StEnc p0).length := by
        simp only [powP2StEnc, pairBitEnc_length]; omega
      simp only [pow_one, one_mul]; omega⟩
    ⟨p2SizeC, 5 * p2Df + 8, p2Inv_size⟩
attribute [irreducible] ptmExactPowPhase2

/-! ### Top-Level `ptmExactPower` -/

abbrev exactPowIn := ((ℕ × RawState) × (List ℕ × List ℕ)) × FFTTable
abbrev exactPowInEnc : exactPowIn → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc natEnc rawStateEnc) (pairBitEnc natListBitEnc natListBitEnc)) fftTableEnc

/-- Constructive `[irreducible]` `PTM2` builder emitting `BTNMath.exactPowerGadget` for any
exponent `1 ≤ j ≤ M` using a precomputed `FFTTable` (`2 * M ≤ N`). -/
noncomputable def ptmExactPower : PTM2 exactPowInEnc rawStateEnc
    (fun p => rawExactPower p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let jsE := pairBitEnc natEnc rawStateEnc
  let yzE := pairBitEnc natListBitEnc natListBitEnc
  let aE := pairBitEnc jsE yzE
  let mA := PTM2.fst aE fftTableEnc; let mTbl := PTM2.snd aE fftTableEnc
  let mJS := mA.comp (PTM2.fst jsE yzE); let mYZ := mA.comp (PTM2.snd jsE yzE)
  let mJ := mJS.comp (PTM2.fst natEnc rawStateEnc); let mS := mJS.comp (PTM2.snd natEnc rawStateEnc)
  let mYs := mYZ.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mZs := mYZ.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mIs1 := (mJ.pair (PTM2.const exactPowInEnc natEnc 1)).comp PTM2.natEq
  let mEqBranch := (mS.pair (mYs.pair mZs)).comp ptmEqBus
  let mM := mYs.comp (PTM2.listLength natEnc 0)
  let mB := ((mM.pair mJ).comp PTM2.natDiv).comp (PTM2.addConst 1)
  let mYLow := (mYs.pair mB).comp ptmNatTake
  let mYHigh := (mYs.pair mB).comp ptmNatDrop
  let mZero := PTM2.const exactPowInEnc natEnc 0
  let mS1 := (mS.pair (mYHigh.pair mZero)).comp ptmClampConst
  let mS1NW := mS1.comp (PTM2.fst natEnc rawGateListEnc)
  let mS1Gs := mS1.comp (PTM2.snd natEnc rawGateListEnc)
  let mBj := (mB.pair mJ).comp PTM2.natMul
  let mVFinRef := (((mYs.pair mYs).comp (PTM2.listAppend natEnc 0)).pair mBj).comp ptmNatTake
  let mVFin := (mS1NW.pair mVFinRef).comp ptmRangeFromLike
  let mVFinLen := mVFin.comp (PTM2.listLength natEnc 0)
  let mS2NW := (mS1NW.pair mVFinLen).comp PTM2.natAdd
  let mP1 := ((mJ.pair (mB.pair mS2NW)).pair (mVFin.pair (PTM2.listNil exactPowInEnc powFrameEnc))).comp
    ptmExactPowPhase1
  let mP1Base := mP1.comp (PTM2.fst (pairBitEnc natEnc natListBitEnc) powFrameListEnc)
  let mP1Frs := mP1.comp (PTM2.snd (pairBitEnc natEnc natListBitEnc) powFrameListEnc)
  let mBaseNW := mP1Base.comp (PTM2.fst natEnc natListBitEnc)
  let mBaseVs := mP1Base.comp (PTM2.snd natEnc natListBitEnc)
  let mSBase := ((mBaseNW.pair mS1Gs).pair (mYLow.pair mBaseVs)).comp ptmEqBus
  let mS3 := (((mSBase.pair mYLow).pair mP1Frs).pair mTbl).comp ptmExactPowPhase2
  let mVLo := (mVFin.pair mM).comp ptmNatTake
  let mVHi := (mVFin.pair mM).comp ptmNatDrop
  let mS4 := (mS3.pair (mVLo.pair mZs)).comp ptmEqBus
  let mGt1Branch := (mS4.pair (mVHi.pair mZero)).comp ptmClampConst
  exact (mIs1.cond mEqBranch mGt1Branch).weaken (fun p => by
    unfold rawExactPower rawExactPowAux
    by_cases h : p.1.1.1 = 1 <;> simp [h])
attribute [irreducible] ptmExactPower

end PrimeDirichletTM2.TM2.AffineCounting
