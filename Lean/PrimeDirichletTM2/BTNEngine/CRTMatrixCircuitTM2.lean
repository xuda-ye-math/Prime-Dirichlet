import PrimeDirichletTM2.BTNEngine.GateEvalPrimitives
import PrimeDirichletTM2.BTNMath.CRTMatrixChain
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith

/-!
# Polynomial-Time `FinTM2` CRT Matrix-Chain Circuit Constructor (`tmAttachCRTMatrixChain`)

Compiles `BTNMath.attachCRTMatrixChain` onto a deterministic `FinTM2` machine running in
unconditional polynomial time and space:

1. `intModNat` & `tmIntModNat`: signed integer residue `(z : ZMod q).val` for `q > 0`.
2. `stepsOfComplexIntMod`: builds the `List MatrixChainStepSpec` from `(q, P₀, wires, uvs)` via
   `MatrixChainStepSpec.ofComplexIntMod`.
3. `rawTakeBlockAux` / `tmTakeBlock` and `rawBuildBlocksAux` / `tmBuildBlocks`: partitions
   `(wires, uvs)` into contiguous blocks of size `≤ max 1 b_blk` and emits the exact raw
   `GateKind.matrixBlockStep q blk` gates.
4. `tmAttachCRTMatrixChainRaw` (`attribute [irreducible]`, unconditional `PolyTM2`) and the typed
   wrapper `tmAttachCRTMatrixChain : TM2Spec crtAttachValidInEnc circuitDescEnc CRTAttachValidIn.attach`
   (`attribute [irreducible]`, `polyTM2_attachCRTMatrixChain`), agreeing verbatim with
   `BTNMath.attachCRTMatrixChain`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Input Types, Signed Residue, and Pure Mathematical Mirror -/

abbrev IntPair := ℤ × ℤ
abbrev intPairEnc : IntPair → List Bool := pairBitEnc intBitEnc intBitEnc
abbrev intPairListEnc : List IntPair → List Bool := listBitEnc intPairEnc

lemma intPairEnc_len (p : IntPair) :
    (intPairEnc p).length = 2 * (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 5 := by
  simp only [intPairEnc, pairBitEnc_length, ArithSubroutines.intBitEnc_length]; omega

/-- Raw input tuple `((C, (wires, uvs)), ((P₀, b_blk), ((P_lin, q), β)))` for CRT attachment. -/
abbrev CRTAttachRawIn :=
  (RawCircuit × (List ℕ × List IntPair)) × ((ℕ × ℕ) × ((ℕ × ℕ) × Bool))

abbrev crtAttachRawInEnc : CRTAttachRawIn → List Bool :=
  pairBitEnc
    (pairBitEnc rawCircuitEnc (pairBitEnc natListBitEnc intPairListEnc))
    (pairBitEnc nat2Enc (pairBitEnc nat2Enc boolBitEnc))

/-- Typed valid input bundle for `BTNMath.attachCRTMatrixChain`. -/
structure CRTAttachValidIn where
  D : CircuitDesc
  wires : List ℕ
  uvs : List IntPair
  P₀ : ℕ
  b_blk : ℕ
  P_lin : ℕ
  q : ℕ
  β : Bool
  hq : 0 < q
  hb : 1 ≤ b_blk
  hlen : wires.length = uvs.length
  hWires : ∀ w ∈ wires, w < D.nWires

def CRTAttachValidIn.toRaw (x : CRTAttachValidIn) : CRTAttachRawIn :=
  ((circuitDescToRaw x.D, (x.wires, x.uvs)), ((x.P₀, x.b_blk), ((x.P_lin, x.q), x.β)))

def crtAttachValidInEnc (x : CRTAttachValidIn) : List Bool :=
  crtAttachRawInEnc x.toRaw

/-- Nonnegative residue of `z : ℤ` modulo `q : ℕ` (with safe fallback `z.natAbs` when `q = 0`),
matching `(z : ZMod q).val` for every `q > 0`. -/
def intModNat (z : ℤ) (q : ℕ) : ℕ :=
  if q = 0 then z.natAbs
  else if z < 0 then (q - z.natAbs % q) % q
  else z.natAbs % q

lemma intModNat_eq_zmod_val (z : ℤ) {q : ℕ} (hq : 0 < q) :
    intModNat z q = (z : ZMod q).val := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  unfold intModNat
  rw [ite_eq_right (Nat.ne_of_gt hq)]
  by_cases hz : z < 0
  · rw [ite_eq_left hz]
    have hzeq : z = -(z.natAbs : ℤ) := by omega
    have hlt : z.natAbs % q < q := Nat.mod_lt _ hq
    have hcast : (((q - z.natAbs % q) % q : ℕ) : ZMod q) = (z : ZMod q) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod]
      conv_rhs => rw [hzeq]
      simp
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
  · rw [ite_eq_right hz]
    have hzeq : z = (z.natAbs : ℤ) := by omega
    conv_rhs => rw [hzeq, Int.cast_natCast]
    rw [ZMod.val_natCast]

lemma natEnc_intModNat_le (z : ℤ) (q : ℕ) :
    (natEnc (intModNat z q)).length ≤ (natEnc z.natAbs).length + (natEnc q).length := by
  unfold intModNat
  split_ifs
  · omega
  · have h1 := natEnc_length_mod_le (q - z.natAbs % q) q
    have h2 := natEnc_length_sub_le q (z.natAbs % q)
    omega
  · have h1 := natEnc_length_mod_le z.natAbs q
    omega

/-- Build the `List MatrixChainStepSpec` from `(q, P₀, wires, uvs)` via
`MatrixChainStepSpec.ofComplexIntMod`. -/
def stepsOfComplexIntMod (q P₀ : ℕ) : List ℕ → List IntPair → List MatrixChainStepSpec
  | w :: ws, (u, v) :: uvs =>
    MatrixChainStepSpec.ofComplexIntMod q w P₀ u v :: stepsOfComplexIntMod q P₀ ws uvs
  | _, _ => []

lemma stepsOfComplexIntMod_length (q P₀ : ℕ) (wires : List ℕ) (uvs : List IntPair)
    (hlen : wires.length = uvs.length) :
    (stepsOfComplexIntMod q P₀ wires uvs).length = wires.length := by
  induction wires generalizing uvs with
  | nil => cases uvs <;> simp [stepsOfComplexIntMod] at hlen ⊢
  | cons w ws ih =>
    cases uvs with
    | nil => simp at hlen
    | cons uv uvr =>
      simp only [stepsOfComplexIntMod, List.length_cons] at hlen ⊢
      rw [ih uvr (by omega)]

lemma stepsOfComplexIntMod_wires (q P₀ : ℕ) (wires : List ℕ) (uvs : List IntPair) {n : ℕ}
    (hW : ∀ w ∈ wires, w < n) :
    ∀ st ∈ stepsOfComplexIntMod q P₀ wires uvs, st.wire < n := by
  induction wires generalizing uvs with
  | nil => intro _ h; cases h
  | cons w ws ih =>
    cases uvs with
    | nil => intro _ h; cases h
    | cons uv uvr =>
      intro st hst
      simp only [stepsOfComplexIntMod, List.mem_cons] at hst
      rcases hst with rfl | htail
      · exact hW w (List.mem_cons_self ..)
      · exact ih uvr (fun u hu => hW u (List.mem_cons_of_mem _ hu)) st htail

lemma stepsOfComplexIntMod_drop (q P₀ k : ℕ) (wires : List ℕ) (uvs : List IntPair) :
    (stepsOfComplexIntMod q P₀ wires uvs).drop k =
      stepsOfComplexIntMod q P₀ (wires.drop k) (uvs.drop k) := by
  induction k generalizing wires uvs with
  | zero => simp
  | succ k ih =>
    cases wires with
    | nil => simp [stepsOfComplexIntMod]
    | cons w ws =>
      cases uvs with
      | nil => simp [stepsOfComplexIntMod]
      | cons uv uvr => simpa [stepsOfComplexIntMod] using ih ws uvr

lemma stepsOfComplexIntMod_eq_range_map (q P₀ : ℕ) (wires : List ℕ) (uvs : List IntPair)
    (hlen : wires.length = uvs.length) :
    stepsOfComplexIntMod q P₀ wires uvs =
      (List.range wires.length).attach.map (fun ⟨t, ht⟩ =>
        have ht' : t < wires.length := List.mem_range.mp ht
        MatrixChainStepSpec.ofComplexIntMod q (wires[t]'ht') P₀
          ((uvs.map Prod.fst)[t]'(by rw [List.length_map, ← hlen]; exact ht'))
          ((uvs.map Prod.snd)[t]'(by rw [List.length_map, ← hlen]; exact ht'))) := by
  induction wires generalizing uvs with
  | nil => cases uvs <;> simp [stepsOfComplexIntMod] at hlen ⊢
  | cons w ws ih =>
    cases uvs with
    | nil => simp at hlen
    | cons uv uvr =>
      rcases uv with ⟨u, v⟩
      have hlen' : ws.length = uvr.length := by simpa using hlen
      simp only [stepsOfComplexIntMod]
      rw [ih uvr hlen']
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ k => simp

/-- Exact `BTNMath.attachCRTMatrixChain` circuit attached to `x : CRTAttachValidIn`. -/
def CRTAttachValidIn.attach (x : CRTAttachValidIn) : CircuitDesc :=
  let steps := stepsOfComplexIntMod x.q x.P₀ x.wires x.uvs
  let blocks := chunkSteps x.b_blk x.hb steps
  attachCRTMatrixChain x.D x.q blocks
    (chunkSteps_wires x.b_blk x.hb steps (stepsOfComplexIntMod_wires x.q x.P₀ x.wires x.uvs x.hWires))
    x.β x.P_lin

/-- Consume at most `rem` sites from `(wires, uvs)`, emitting flat 9-nat step parameters and
site wires in reverse-accumulated order. -/
def rawTakeBlockAux (q u00 : ℕ) :
    ℕ → List ℕ → List IntPair → List ℕ → List ℕ →
      (List ℕ × List IntPair) × (List ℕ × List ℕ)
  | 0, wires, uvs, pAcc, wAcc => ((wires, uvs), (pAcc.reverse, wAcc.reverse))
  | _ + 1, [], uvs, pAcc, wAcc => (([], uvs), (pAcc.reverse, wAcc.reverse))
  | _ + 1, wires, [], pAcc, wAcc => ((wires, []), (pAcc.reverse, wAcc.reverse))
  | k + 1, w :: ws, (u, v) :: uvr, pAcc, wAcc =>
    let v00 := intModNat u q
    let v01 := intModNat (-v) q
    let v10 := intModNat v q
    rawTakeBlockAux q u00 k ws uvr
      (v00 :: v10 :: v01 :: v00 :: u00 :: 0 :: 0 :: u00 :: w :: pAcc) (w :: wAcc)

private lemma rawTakeBlockAux_eq {q : ℕ} (hq : 0 < q) (P₀ rem : ℕ)
    (wires : List ℕ) (uvs : List IntPair) (hlen : wires.length = uvs.length)
    (pAcc wAcc : List ℕ) :
    rawTakeBlockAux q (2 ^ P₀ % q) rem wires uvs pAcc wAcc =
      ((wires.drop rem, uvs.drop rem),
       (pAcc.reverse ++ ((stepsOfComplexIntMod q P₀ wires uvs).take rem).flatMap matrixStepToNats,
        wAcc.reverse ++ ((stepsOfComplexIntMod q P₀ wires uvs).take rem).map (·.wire))) := by
  induction rem generalizing wires uvs pAcc wAcc with
  | zero => simp [rawTakeBlockAux]
  | succ k ih =>
    cases wires with
    | nil =>
      cases uvs with
      | nil => simp [rawTakeBlockAux, stepsOfComplexIntMod]
      | cons _ _ => simp at hlen
    | cons w ws =>
      cases uvs with
      | nil => simp at hlen
      | cons uv uvr =>
        rcases uv with ⟨u, v⟩
        have hlen' : ws.length = uvr.length := by simpa using hlen
        simp only [rawTakeBlockAux, List.drop_succ_cons, stepsOfComplexIntMod, List.take_succ_cons,
          List.flatMap_cons, List.map_cons]
        rw [ih ws uvr hlen']
        have hu : intModNat u q = (u : ZMod q).val := intModNat_eq_zmod_val u hq
        have hv : intModNat v q = (v : ZMod q).val := intModNat_eq_zmod_val v hq
        have hnv : intModNat (-v) q = ((-v : ℤ) : ZMod q).val := intModNat_eq_zmod_val (-v) hq
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
            matrixStepToNats, MatrixChainStepSpec.ofComplexIntMod, hu, hv, hnv]
        · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
            MatrixChainStepSpec.ofComplexIntMod]

private lemma rawTakeBlockAux_bounds (q u00 rem : ℕ)
    (wires : List ℕ) (uvs : List IntPair) (pAcc wAcc : List ℕ) :
    let res := rawTakeBlockAux q u00 rem wires uvs pAcc wAcc
    let Q := (natEnc q).length + (natEnc u00).length + 1
    res.1.1.length ≤ wires.length ∧
    (0 < rem → wires ≠ [] → uvs ≠ [] → res.1.1.length < wires.length) ∧
    2 * (natListBitEnc res.1.1).length + 2 * (intPairListEnc res.1.2).length +
        (natListBitEnc res.2.1).length + (natListBitEnc res.2.2).length +
        (16 * Q + 32) * res.1.1.length ≤
      2 * (natListBitEnc wires).length + 2 * (intPairListEnc uvs).length +
        (natListBitEnc pAcc).length + (natListBitEnc wAcc).length +
        (16 * Q + 32) * wires.length := by
  induction rem generalizing wires uvs pAcc wAcc with
  | zero =>
    simp only [rawTakeBlockAux, listBitEnc_reverse_len, lt_self_iff_false, false_implies,
      le_refl, and_self]
  | succ k ih =>
    cases wires with
    | nil =>
      simp only [rawTakeBlockAux, listBitEnc_reverse_len, ne_eq, not_true_eq_false, false_implies,
        implies_true, le_refl, and_self]
    | cons w ws =>
      cases uvs with
      | nil =>
        simp only [rawTakeBlockAux, listBitEnc_reverse_len, ne_eq, not_true_eq_false,
          false_implies, implies_true, le_refl, and_self]
      | cons uv uvr =>
        rcases uv with ⟨u, v⟩
        dsimp only [rawTakeBlockAux]
        set v00 := intModNat u q
        set v01 := intModNat (-v) q
        set v10 := intModNat v q
        have hrec := ih ws uvr
          (v00 :: v10 :: v01 :: v00 :: u00 :: 0 :: 0 :: u00 :: w :: pAcc) (w :: wAcc)
        dsimp only at hrec
        refine ⟨le_trans hrec.1 (by simp), fun _ _ _ => lt_of_le_of_lt hrec.1 (by simp), ?_⟩
        set Q := (natEnc q).length + (natEnc u00).length + 1
        have hv00 : (natEnc v00).length ≤ (natEnc u.natAbs).length + (natEnc q).length :=
          natEnc_intModNat_le u q
        have hv10 : (natEnc v10).length ≤ (natEnc v.natAbs).length + (natEnc q).length :=
          natEnc_intModNat_le v q
        have hv01 : (natEnc v01).length ≤ (natEnc v.natAbs).length + (natEnc q).length := by
          simpa only [Int.natAbs_neg] using natEnc_intModNat_le (-v) q
        have hpstep :
            (natListBitEnc (v00 :: v10 :: v01 :: v00 :: u00 :: 0 :: 0 :: u00 :: w :: pAcc)).length =
            (natListBitEnc pAcc).length + 2 * (natEnc w).length + 4 * (natEnc u00).length +
              4 * (natEnc v00).length + 2 * (natEnc v01).length + 2 * (natEnc v10).length + 18 := by
          simp only [natListBitEnc, listBitEnc_cons_len, natEnc_length_zero]; omega
        have hwstep : (natListBitEnc (w :: wAcc)).length =
            (natListBitEnc wAcc).length + 2 * (natEnc w).length + 2 := by
          simp only [natListBitEnc, listBitEnc_cons_len]; omega
        have hwires : (natListBitEnc (w :: ws)).length =
            (natListBitEnc ws).length + 2 * (natEnc w).length + 2 := by
          simp only [natListBitEnc, listBitEnc_cons_len]; omega
        have huvs : (intPairListEnc ((u, v) :: uvr)).length =
            (intPairListEnc uvr).length + 4 * (natEnc u.natAbs).length +
              2 * (natEnc v.natAbs).length + 12 := by
          simp only [intPairListEnc, listBitEnc_cons_len, intPairEnc_len]; omega
        have hmul : (16 * Q + 32) * (w :: ws).length =
            (16 * Q + 32) * ws.length + (16 * Q + 32) := by
          simp only [List.length_cons]; ring
        rw [hpstep, hwstep] at hrec
        rw [hwires, huvs, hmul]
        omega

/-- Iteratively partition `(wires, uvs)` into blocks of size `bEff` (`0 < bEff`) and emit the
raw `GateKind.matrixBlockStep` gates. -/
def rawBuildBlocksAux (q u00 bEff nWires : ℕ)
    (wires : List ℕ) (uvs : List IntPair) (j : ℕ) (accRev : List RawGate) : ℕ × List RawGate :=
  if h : bEff = 0 ∨ wires.isEmpty ∨ uvs.isEmpty then (j, accRev.reverse)
  else
    let res := rawTakeBlockAux q u00 bEff wires uvs [] []
    let g : RawGate := ((10, q :: res.2.1), res.2.2 ++ [nWires + j, nWires + j + 1])
    rawBuildBlocksAux q u00 bEff nWires res.1.1 res.1.2 (j + 1) (g :: accRev)
termination_by wires.length
decreasing_by
  have hb : 0 < bEff := by
    have : bEff ≠ 0 := fun h0 => h (Or.inl h0); omega
  have hw : wires ≠ [] := by
    intro h0; exact h (Or.inr (Or.inl (by simp [h0])))
  have hu : uvs ≠ [] := by
    intro h0; exact h (Or.inr (Or.inr (by simp [h0])))
  exact (rawTakeBlockAux_bounds q u00 bEff wires uvs [] []).2.1 hb hw hu

private lemma rawBuildBlocksAux_eq {q : ℕ} (hq : 0 < q) (P₀ bEff nWires : ℕ) (hb : 1 ≤ bEff)
    (wires : List ℕ) (uvs : List IntPair) (hlen : wires.length = uvs.length)
    (j : ℕ) (accRev : List RawGate) :
    let steps := stepsOfComplexIntMod q P₀ wires uvs
    let blocks := chunkSteps bEff hb steps
    rawBuildBlocksAux q (2 ^ P₀ % q) bEff nWires wires uvs j accRev =
      (j + blocks.length,
       accRev.reverse ++
         (List.range blocks.length).attach.map (fun ⟨i, hi⟩ =>
           let blk := blocks[i]'(List.mem_range.mp hi)
           gateSpecToRaw ⟨.matrixBlockStep q blk,
             blk.map (·.wire) ++ [nWires + (j + i), nWires + (j + i) + 1]⟩)) := by
  induction hn : wires.length using Nat.strongRecOn generalizing wires uvs j accRev with
  | ind n ih =>
    subst hn
    dsimp only
    rw [rawBuildBlocksAux]
    by_cases hw : wires.isEmpty
    · have hw0 : wires = [] := List.isEmpty_iff.mp hw
      subst hw0
      have hu0 : uvs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hu0
      have hcond : bEff = 0 ∨ ([] : List ℕ).isEmpty = true ∨ ([] : List IntPair).isEmpty = true :=
        Or.inr (Or.inl rfl)
      rw [dite_eq_left hcond]
      simp [stepsOfComplexIntMod, chunkSteps]
    · have hw_ne : wires ≠ [] := fun h0 => hw (by simp [h0])
      have hu_ne : uvs ≠ [] := fun h0 => hw_ne (by simp [h0] at hlen; exact hlen)
      have hcond : ¬ (bEff = 0 ∨ wires.isEmpty = true ∨ uvs.isEmpty = true) := by
        rintro (h0 | h1 | h2)
        · omega
        · exact hw h1
        · exact hu_ne (List.isEmpty_iff.mp h2)
      rw [dite_eq_right hcond]
      rw [rawTakeBlockAux_eq hq P₀ bEff wires uvs hlen [] []]
      simp only [List.reverse_nil, List.nil_append]
      set steps := stepsOfComplexIntMod q P₀ wires uvs
      have hst_len : steps.length = wires.length := stepsOfComplexIntMod_length q P₀ wires uvs hlen
      have hst_ne : steps.length ≠ 0 := by
        rw [hst_len]; exact List.length_pos_iff.mpr hw_ne |>.ne'
      have hchunk : chunkSteps bEff hb steps =
          steps.take bEff :: chunkSteps bEff hb (steps.drop bEff) := by
        conv_lhs => unfold chunkSteps
        rw [ite_eq_right hst_ne]
      have hdrop_len : (wires.drop bEff).length < wires.length := by
        have hpos : 0 < wires.length := List.length_pos_iff.mpr hw_ne
        simp only [List.length_drop]; omega
      have hdrop_eq : (wires.drop bEff).length = (uvs.drop bEff).length := by
        simp [hlen]
      have hrec := ih (wires.drop bEff).length hdrop_len (wires.drop bEff) (uvs.drop bEff)
        hdrop_eq (j + 1)
        (((10, q :: (steps.take bEff).flatMap matrixStepToNats),
          (steps.take bEff).map (·.wire) ++ [nWires + j, nWires + j + 1]) :: accRev) rfl
      dsimp only at hrec
      rw [hrec, ← stepsOfComplexIntMod_drop, hchunk]
      set restBlks := chunkSteps bEff hb (steps.drop bEff)
      refine Prod.ext (by simp only [List.length_cons]; omega) ?_
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_attach,
            List.getElem_range, gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams,
            add_zero]
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
            List.getElem_range]
          congr 2
          simp only [add_assoc, add_comm 1 k]

/-- Pure raw mirror of `BTNMath.attachCRTMatrixChain` operating directly on `CRTAttachRawIn`. -/
def rawAttachCRTMatrixChain (x : CRTAttachRawIn) : RawCircuit :=
  let C := x.1.1; let wires := x.1.2.1; let uvs := x.1.2.2
  let P₀ := x.2.1.1; let b_blk := x.2.1.2
  let P_lin := x.2.2.1.1; let q := x.2.2.1.2; let β := x.2.2.2
  let u00 := natPowMod 2 P₀ q
  let bEff := if b_blk = 0 then 1 else b_blk
  let res := rawBuildBlocksAux q u00 bEff C.1.2 wires uvs 0 []
  let B := res.1; let blockGates := res.2
  let startGate : RawGate := ((11, [1, 0]), [C.1.2])
  let endGate : RawGate := ((11, [if β then 0 else 1, if β then 1 else 0]), [C.1.2 + B])
  ((P_lin, C.1.2 + (B + 1)), C.2 ++ (startGate :: (blockGates ++ [endGate])))

/-- Exact agreement between `rawAttachCRTMatrixChain` and `BTNMath.attachCRTMatrixChain`. -/
theorem rawAttachCRTMatrixChain_eq (x : CRTAttachValidIn) :
    rawAttachCRTMatrixChain x.toRaw = circuitDescToRaw x.attach := by
  unfold rawAttachCRTMatrixChain CRTAttachValidIn.toRaw CRTAttachValidIn.attach
    attachCRTMatrixChain circuitDescToRaw
  dsimp only
  have hb0 : x.b_blk ≠ 0 := by have := x.hb; omega
  have hu00 : natPowMod 2 x.P₀ x.q = 2 ^ x.P₀ % x.q := natPowMod_eq_pow_mod (Nat.ne_of_gt x.hq)
  rw [ite_eq_right hb0, hu00]
  have hblk := rawBuildBlocksAux_eq x.hq x.P₀ x.b_blk x.D.nWires x.hb x.wires x.uvs x.hlen 0 []
  dsimp only at hblk
  rw [hblk]
  simp only [zero_add, List.reverse_nil, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.map_map]
  refine Prod.ext rfl ?_
  rfl

/-! ## Section 2: `PTM2` Primitives for Signed Residues (`tmIntModNat`) -/

private lemma polyTM2_intIsNeg : PolyTM2 ArithSubroutines.tmIntIsNeg := by
  refine ⟨10, 1, fun z => ?_⟩
  have h := ArithSubroutines.tmIntIsNeg_cost z
  rw [ArithSubroutines.intBitEnc_length, pow_one]; omega

private lemma polyTM2_intNatAbs : PolyTM2 ArithSubroutines.tmIntNatAbs := by
  refine ⟨12, 1, fun z => ?_⟩
  have h := ArithSubroutines.tmIntNatAbs_cost z
  rw [ArithSubroutines.intBitEnc_length, pow_one]; omega

private lemma polyTM2_intNeg : PolyTM2 ArithSubroutines.tmIntNeg := by
  refine ⟨300, 1, fun z => ?_⟩
  have h := ArithSubroutines.tmIntNeg_cost z
  rw [ArithSubroutines.intBitEnc_length, pow_one]; omega

private noncomputable def ptmIntIsNeg : PTM2 intBitEnc boolBitEnc (fun z => decide (z < 0)) :=
  ⟨ArithSubroutines.tmIntIsNeg, polyTM2_intIsNeg⟩

private noncomputable def ptmIntNatAbs : PTM2 intBitEnc natEnc Int.natAbs :=
  ⟨ArithSubroutines.tmIntNatAbs, polyTM2_intNatAbs⟩

private noncomputable def ptmIntNeg : PTM2 intBitEnc intBitEnc (fun z => -z) :=
  ⟨ArithSubroutines.tmIntNeg, polyTM2_intNeg⟩

private noncomputable def ptmIntModNat :
    PTM2 (pairBitEnc intBitEnc natEnc) natEnc (fun p => intModNat p.1 p.2) :=
  let mZ := PTM2.fst intBitEnc natEnc
  let mQ := PTM2.snd intBitEnc natEnc
  let mAbs := mZ.comp ptmIntNatAbs
  let mRem := (mAbs.pair mQ).comp PTM2.natMod
  let mNegCase := (((mQ.pair mRem).comp PTM2.natSub).pair mQ).comp PTM2.natMod
  ((mQ.comp PTM2.isZero).cond mAbs ((mZ.comp ptmIntIsNeg).cond mNegCase mRem)).weaken
    (fun p => by unfold intModNat; by_cases hq : p.2 = 0 <;> by_cases hz : p.1 < 0 <;> simp [hq, hz])

noncomputable def tmIntModNat :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p => intModNat p.1 p.2) :=
  ptmIntModNat.spec

theorem polyTM2_intModNat : PolyTM2 tmIntModNat := ptmIntModNat.poly
attribute [irreducible] tmIntModNat

/-! ## Section 3: `PTM2` Block Extractor (`tmTakeBlock`) -/

private abbrev TakeBlkSt :=
  ((ℕ × ℕ) × ℕ) × ((List ℕ × List IntPair) × (List ℕ × List ℕ))

private abbrev takeBlkStEnc : TakeBlkSt → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc)
    (pairBitEnc (pairBitEnc natListBitEnc intPairListEnc) (pairBitEnc natListBitEnc natListBitEnc))

private abbrev TakeBlkOut := (List ℕ × List IntPair) × (List ℕ × List ℕ)

private abbrev takeBlkOutEnc : TakeBlkOut → List Bool :=
  pairBitEnc (pairBitEnc natListBitEnc intPairListEnc) (pairBitEnc natListBitEnc natListBitEnc)

private def dummyIntPair : IntPair := (0, 0)

private def takeBlkStepFn (s : TakeBlkSt) : TakeBlkSt ⊕ TakeBlkOut :=
  let q := s.1.1.1; let u00 := s.1.1.2; let rem := s.1.2
  let wires := s.2.1.1; let uvs := s.2.1.2; let pAcc := s.2.2.1; let wAcc := s.2.2.2
  if (decide (rem = 0) || wires.isEmpty) || uvs.isEmpty then
    .inr ((wires, uvs), (pAcc.reverse, wAcc.reverse))
  else
    let w := wires.headD 0
    let uv := uvs.headD dummyIntPair
    let v00 := intModNat uv.1 q
    let v01 := intModNat (-uv.2) q
    let v10 := intModNat uv.2 q
    let pAcc' := v00 :: v10 :: v01 :: v00 :: u00 :: 0 :: 0 :: u00 :: w :: pAcc
    .inl (((q, u00), rem - 1), ((wires.tail, uvs.tail), (pAcc', w :: wAcc)))

private noncomputable def ptmTakeBlkStep :
    PTM2 takeBlkStEnc (sumBitEnc takeBlkStEnc takeBlkOutEnc) takeBlkStepFn :=
  let peCfg := pairBitEnc nat2Enc natEnc
  let peWU := pairBitEnc natListBitEnc intPairListEnc
  let peAcc := pairBitEnc natListBitEnc natListBitEnc
  let mCfg := PTM2.fst peCfg takeBlkOutEnc
  let mDat := PTM2.snd peCfg takeBlkOutEnc
  let mQU := mCfg.comp (PTM2.fst nat2Enc natEnc)
  let mQ := mQU.comp (PTM2.fst natEnc natEnc)
  let mU00 := mQU.comp (PTM2.snd natEnc natEnc)
  let mRem := mCfg.comp (PTM2.snd nat2Enc natEnc)
  let mWU := mDat.comp (PTM2.fst peWU peAcc)
  let mAcc := mDat.comp (PTM2.snd peWU peAcc)
  let mWs := mWU.comp (PTM2.fst natListBitEnc intPairListEnc)
  let mUvs := mWU.comp (PTM2.snd natListBitEnc intPairListEnc)
  let mPAcc := mAcc.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mWAcc := mAcc.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mDone1 := ((mRem.comp PTM2.isZero).pair (mWs.comp (PTM2.listIsNil natEnc))).comp PTM2.boolOr
  let mDone := (mDone1.pair (mUvs.comp (PTM2.listIsNil intPairEnc))).comp PTM2.boolOr
  let mOut := (mWU.pair ((mPAcc.comp (PTM2.listRev natEnc 0)).pair
    (mWAcc.comp (PTM2.listRev natEnc 0)))).comp (PTM2.inr takeBlkStEnc takeBlkOutEnc)
  let mW := mWs.comp (PTM2.listHeadD natEnc 0)
  let mUV := mUvs.comp (PTM2.listHeadD intPairEnc dummyIntPair)
  let mU := mUV.comp (PTM2.fst intBitEnc intBitEnc)
  let mV := mUV.comp (PTM2.snd intBitEnc intBitEnc)
  let mIntMod : PTM2 (pairBitEnc intBitEnc natEnc) natEnc (fun p => intModNat p.1 p.2) :=
    ⟨tmIntModNat, polyTM2_intModNat⟩
  let mV00 := (mU.pair mQ).comp mIntMod
  let mV01 := ((mV.comp ptmIntNeg).pair mQ).comp mIntMod
  let mV10 := (mV.pair mQ).comp mIntMod
  let mZero := PTM2.const takeBlkStEnc natEnc 0
  let p1 := (mW.pair mPAcc).comp (PTM2.listCons natEnc)
  let p2 := (mU00.pair p1).comp (PTM2.listCons natEnc)
  let p3 := (mZero.pair p2).comp (PTM2.listCons natEnc)
  let p4 := (mZero.pair p3).comp (PTM2.listCons natEnc)
  let p5 := (mU00.pair p4).comp (PTM2.listCons natEnc)
  let p6 := (mV00.pair p5).comp (PTM2.listCons natEnc)
  let p7 := (mV01.pair p6).comp (PTM2.listCons natEnc)
  let p8 := (mV10.pair p7).comp (PTM2.listCons natEnc)
  let p9 := (mV00.pair p8).comp (PTM2.listCons natEnc)
  let mWAcc' := (mW.pair mWAcc).comp (PTM2.listCons natEnc)
  let mNext := ((mQU.pair (mRem.comp (PTM2.subConst 1))).pair
    (((mWs.comp (PTM2.listTail natEnc 0)).pair (mUvs.comp (PTM2.listTail intPairEnc dummyIntPair))).pair
      (p9.pair mWAcc'))).comp (PTM2.inl takeBlkStEnc takeBlkOutEnc)
  (mDone.cond mOut mNext).weaken (fun _ => rfl)

private noncomputable def tmTakeBlkStep := ptmTakeBlkStep.spec
private lemma polyTM2_takeBlkStep : PolyTM2 tmTakeBlkStep := ptmTakeBlkStep.poly
attribute [irreducible] tmTakeBlkStep

private noncomputable def ptmTakeBlock :
    PTM2 takeBlkStEnc takeBlkOutEnc
      (fun s => rawTakeBlockAux s.1.1.1 s.1.1.2 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2) :=
  PTM2.loop
    (fun s : TakeBlkSt => rawTakeBlockAux s.1.1.1 s.1.1.2 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2)
    ⟨tmTakeBlkStep, polyTM2_takeBlkStep⟩
    (fun s0 st =>
      st.1.1 = s0.1.1 ∧ st.1.2 ≤ s0.1.2 ∧
      rawTakeBlockAux st.1.1.1 st.1.1.2 st.1.2 st.2.1.1 st.2.1.2 st.2.2.1 st.2.2.2 =
        rawTakeBlockAux s0.1.1.1 s0.1.1.2 s0.1.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2 ∧
      let Q := (natEnc s0.1.1.1).length + (natEnc s0.1.1.2).length + 1
      2 * (natListBitEnc st.2.1.1).length + 2 * (intPairListEnc st.2.1.2).length +
          (natListBitEnc st.2.2.1).length + (natListBitEnc st.2.2.2).length +
          (16 * Q + 32) * st.2.1.1.length ≤
        2 * (natListBitEnc s0.2.1.1).length + 2 * (intPairListEnc s0.2.1.2).length +
          (natListBitEnc s0.2.2.1).length + (natListBitEnc s0.2.2.2).length +
          (16 * Q + 32) * s0.2.1.1.length)
    (fun _ st => st.2.1.1.length)
    (fun _ => ⟨rfl, le_rfl, rfl, le_rfl⟩)
    (fun s0 st ⟨hqu, hrem, hinv, hpot⟩ => by
      dsimp only [takeBlkStepFn]
      cases hr : st.1.2 with
      | zero =>
        simp only [decide_true, Bool.true_or, ↓reduceIte]
        rw [← hinv, hr]; rfl
      | succ k =>
        cases hw : st.2.1.1 with
        | nil =>
          simp only [List.isEmpty_nil, Bool.or_true, Bool.true_or, ↓reduceIte]
          rw [← hinv, hr, hw]; rfl
        | cons w ws =>
          cases hu : st.2.1.2 with
          | nil =>
            simp only [List.isEmpty_nil, Bool.or_true, ↓reduceIte]
            rw [← hinv, hr, hw, hu]; rfl
          | cons uv uvr =>
            rcases uv with ⟨u, v⟩
            simp only [Nat.succ_ne_zero, decide_false, List.isEmpty_cons, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, List.headD_cons, List.tail_cons]
            have hinv' :
                rawTakeBlockAux st.1.1.1 st.1.1.2 k ws uvr
                  (intModNat u st.1.1.1 :: intModNat v st.1.1.1 :: intModNat (-v) st.1.1.1 ::
                    intModNat u st.1.1.1 :: st.1.1.2 :: 0 :: 0 :: st.1.1.2 :: w :: st.2.2.1)
                  (w :: st.2.2.2) =
                rawTakeBlockAux s0.1.1.1 s0.1.1.2 s0.1.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2 := by
              rw [← hinv, hr, hw, hu]; rfl
            refine ⟨⟨hqu, by omega, hinv', ?_⟩, by simp⟩
            set Q := (natEnc s0.1.1.1).length + (natEnc s0.1.1.2).length + 1
            have hqeq : st.1.1.1 = s0.1.1.1 := congrArg Prod.fst hqu
            have hueq : st.1.1.2 = s0.1.1.2 := congrArg Prod.snd hqu
            have hv00 : (natEnc (intModNat u st.1.1.1)).length ≤
                (natEnc u.natAbs).length + (natEnc s0.1.1.1).length := by
              rw [hqeq]; exact natEnc_intModNat_le u s0.1.1.1
            have hv10 : (natEnc (intModNat v st.1.1.1)).length ≤
                (natEnc v.natAbs).length + (natEnc s0.1.1.1).length := by
              rw [hqeq]; exact natEnc_intModNat_le v s0.1.1.1
            have hv01 : (natEnc (intModNat (-v) st.1.1.1)).length ≤
                (natEnc v.natAbs).length + (natEnc s0.1.1.1).length := by
              rw [hqeq]; simpa only [Int.natAbs_neg] using natEnc_intModNat_le (-v) s0.1.1.1
            rw [hw, hu] at hpot
            simp only [natListBitEnc, intPairListEnc, listBitEnc_cons_len, intPairEnc_len,
              natEnc_length_zero, List.length_cons, hueq] at hpot ⊢
            have hmul : (16 * Q + 32) * (ws.length + 1) =
                (16 * Q + 32) * ws.length + (16 * Q + 32) := by ring
            omega)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul natEnc s0.2.1.1
      simp only [takeBlkStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨200, 2, fun s0 st ⟨hqu, hrem, _, hpot⟩ => by
      set L := (takeBlkStEnc s0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc s0.1.1.1).length + (natEnc s0.1.1.2).length + (natEnc s0.1.2).length +
          (natListBitEnc s0.2.1.1).length + (intPairListEnc s0.2.1.2).length +
          (natListBitEnc s0.2.2.1).length + (natListBitEnc s0.2.2.2).length + 1 ≤ L := by
        simp only [L, takeBlkStEnc, nat2Enc, pairBitEnc_length]; omega
      have hwlen : s0.2.1.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc s0.2.1.1
        simp only [natListBitEnc] at h0; omega
      set Q := (natEnc s0.1.1.1).length + (natEnc s0.1.1.2).length + 1
      have hQL : Q ≤ L := by dsimp only [Q]; omega
      have hprod : (16 * Q + 32) * s0.2.1.1.length ≤ 48 * L ^ 2 := by nlinarith only [hQL, hwlen, hL1, hLsq]
      have hremL : (natEnc st.1.2).length ≤ (natEnc s0.1.2).length := natEnc_length_mono hrem
      have hst_len : (takeBlkStEnc st).length ≤
          8 * (natEnc s0.1.1.1).length + 4 * (natEnc s0.1.1.2).length + 2 * (natEnc st.1.2).length +
          4 * (natListBitEnc st.2.1.1).length + 2 * (intPairListEnc st.2.1.2).length +
          2 * (natListBitEnc st.2.2.1).length + (natListBitEnc st.2.2.2).length + 24 := by
        simp only [takeBlkStEnc, nat2Enc, pairBitEnc_length, hqu]; omega
      have hdata : 4 * (natListBitEnc st.2.1.1).length + 2 * (intPairListEnc st.2.1.2).length +
          2 * (natListBitEnc st.2.2.1).length + (natListBitEnc st.2.2.2).length ≤
          2 * (2 * (natListBitEnc s0.2.1.1).length + 2 * (intPairListEnc s0.2.1.2).length +
            (natListBitEnc s0.2.2.1).length + (natListBitEnc s0.2.2.2).length +
            (16 * Q + 32) * s0.2.1.1.length) := by omega
      nlinarith only [hst_len, hdata, h0, hremL, hprod, hL1, hLsq]⟩

private noncomputable def tmTakeBlock := ptmTakeBlock.spec
private lemma polyTM2_takeBlock : PolyTM2 tmTakeBlock := ptmTakeBlock.poly
attribute [irreducible] tmTakeBlock

/-! ## Section 4: `PTM2` Block-Gate Builder (`tmBuildBlocks`) and `tmAttachCRTMatrixChain` -/

private abbrev BuildBlkSt :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((List ℕ × List IntPair) × (ℕ × List RawGate))

private abbrev buildBlkStEnc : BuildBlkSt → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc nat2Enc)
    (pairBitEnc (pairBitEnc natListBitEnc intPairListEnc) (pairBitEnc natEnc rawGateListEnc))

private abbrev BuildBlkOut := ℕ × List RawGate
private abbrev buildBlkOutEnc : BuildBlkOut → List Bool := pairBitEnc natEnc rawGateListEnc

private def buildBlkStepFn (s : BuildBlkSt) : BuildBlkSt ⊕ BuildBlkOut :=
  let q := s.1.1.1; let u00 := s.1.1.2; let bEff := s.1.2.1; let nWires := s.1.2.2
  let wires := s.2.1.1; let uvs := s.2.1.2; let j := s.2.2.1; let accRev := s.2.2.2
  if (decide (bEff = 0) || wires.isEmpty) || uvs.isEmpty then
    .inr (j, accRev.reverse)
  else
    let res := rawTakeBlockAux q u00 bEff wires uvs [] []
    let g : RawGate := ((10, q :: res.2.1), res.2.2 ++ [nWires + j, nWires + j + 1])
    .inl (((q, u00), (bEff, nWires)), ((res.1.1, res.1.2), (j + 1, g :: accRev)))

private noncomputable def ptmBuildBlkStep :
    PTM2 buildBlkStEnc (sumBitEnc buildBlkStEnc buildBlkOutEnc) buildBlkStepFn :=
  let peCfg := pairBitEnc nat2Enc nat2Enc
  let peWU := pairBitEnc natListBitEnc intPairListEnc
  let peDat := pairBitEnc peWU buildBlkOutEnc
  let mCfg := PTM2.fst peCfg peDat
  let mDat := PTM2.snd peCfg peDat
  let mQU := mCfg.comp (PTM2.fst nat2Enc nat2Enc)
  let mBN := mCfg.comp (PTM2.snd nat2Enc nat2Enc)
  let mQ := mQU.comp (PTM2.fst natEnc natEnc)
  let mB := mBN.comp (PTM2.fst natEnc natEnc)
  let mNW := mBN.comp (PTM2.snd natEnc natEnc)
  let mWU := mDat.comp (PTM2.fst peWU buildBlkOutEnc)
  let mJA := mDat.comp (PTM2.snd peWU buildBlkOutEnc)
  let mWs := mWU.comp (PTM2.fst natListBitEnc intPairListEnc)
  let mUvs := mWU.comp (PTM2.snd natListBitEnc intPairListEnc)
  let mJ := mJA.comp (PTM2.fst natEnc rawGateListEnc)
  let mAcc := mJA.comp (PTM2.snd natEnc rawGateListEnc)
  let mDone1 := ((mB.comp PTM2.isZero).pair (mWs.comp (PTM2.listIsNil natEnc))).comp PTM2.boolOr
  let mDone := (mDone1.pair (mUvs.comp (PTM2.listIsNil intPairEnc))).comp PTM2.boolOr
  let mOut := (mJ.pair (mAcc.comp (PTM2.listRev rawGateEnc dummyRawGate))).comp
    (PTM2.inr buildBlkStEnc buildBlkOutEnc)
  let mNilN := PTM2.listNil buildBlkStEnc natEnc
  let mTakeIn := (mQU.pair mB).pair (mWU.pair (mNilN.pair mNilN))
  let mTake : PTM2 takeBlkStEnc takeBlkOutEnc _ := ⟨tmTakeBlock, polyTM2_takeBlock⟩
  let mRes := mTakeIn.comp mTake
  let mResWU := mRes.comp (PTM2.fst peWU (pairBitEnc natListBitEnc natListBitEnc))
  let mResPW := mRes.comp (PTM2.snd peWU (pairBitEnc natListBitEnc natListBitEnc))
  let mBlkP := mResPW.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mBlkW := mResPW.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mWire0 := (mNW.pair mJ).comp PTM2.natAdd
  let mWire1 := mWire0.comp (PTM2.addConst 1)
  let mTailW := (mWire0.pair ((mWire1.pair mNilN).comp (PTM2.listCons natEnc))).comp
    (PTM2.listCons natEnc)
  let mGateW := (mBlkW.pair mTailW).comp (PTM2.listAppend natEnc 0)
  let mGateP := (mQ.pair mBlkP).comp (PTM2.listCons natEnc)
  let mGate := ((PTM2.const buildBlkStEnc natEnc 10).pair mGateP).pair mGateW
  let mNext := (mCfg.pair (mResWU.pair ((mJ.comp (PTM2.addConst 1)).pair
    ((mGate.pair mAcc).comp (PTM2.listCons rawGateEnc))))).comp
    (PTM2.inl buildBlkStEnc buildBlkOutEnc)
  (mDone.cond mOut mNext).weaken (fun _ => rfl)

private noncomputable def tmBuildBlkStep := ptmBuildBlkStep.spec
private lemma polyTM2_buildBlkStep : PolyTM2 tmBuildBlkStep := ptmBuildBlkStep.poly
attribute [irreducible] tmBuildBlkStep

private def buildBlkQ (s0 : BuildBlkSt) : ℕ :=
  (natEnc s0.1.1.1).length + (natEnc s0.1.1.2).length + 1

private def buildBlkWj (s0 : BuildBlkSt) : ℕ :=
  (natEnc (s0.1.2.2 + s0.2.2.1 + s0.2.1.1.length + 1)).length

private def buildBlkM (s0 : BuildBlkSt) : ℕ :=
  72 * buildBlkQ s0 + 8 * buildBlkWj s0 + 250

private lemma buildBlkWj_le (s0 : BuildBlkSt) :
    buildBlkWj s0 ≤ (natEnc s0.1.2.2).length + (natEnc s0.2.2.1).length + s0.2.1.1.length + 4 := by
  have h1 := natEnc_length_add_le (s0.1.2.2 + s0.2.2.1 + s0.2.1.1.length) 1
  have h2 := natEnc_length_add_le (s0.1.2.2 + s0.2.2.1) s0.2.1.1.length
  have h3 := natEnc_length_add_le s0.1.2.2 s0.2.2.1
  have h4 := natEnc_length_le_self s0.2.1.1.length
  have h5 := natEnc_length_one
  unfold buildBlkWj; omega

private lemma buildBlk_gateList_len (q nW j Wj : ℕ) (blkP blkW : List ℕ) (acc : List RawGate)
    (hw0 : (natEnc (nW + j)).length ≤ Wj) (hw1 : (natEnc (nW + j + 1)).length ≤ Wj) :
    (rawGateListEnc (((10, q :: blkP), blkW ++ [nW + j, nW + j + 1]) :: acc)).length ≤
      (rawGateListEnc acc).length + 4 * (natListBitEnc blkP).length +
        2 * (natListBitEnc blkW).length + 8 * (natEnc q).length + 8 * Wj + 112 := by
  have h10 : (natEnc 10).length ≤ 10 := natEnc_length_le_self 10
  simp only [rawGateListEnc, listBitEnc_cons_len, rawGateEnc_len, natListBitEnc,
    listBitEnc_append_len, listBitEnc_nil_len]
  omega

private noncomputable def ptmBuildBlocks :
    PTM2 buildBlkStEnc buildBlkOutEnc
      (fun s => rawBuildBlocksAux s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2) :=
  PTM2.loop
    (fun s : BuildBlkSt =>
      rawBuildBlocksAux s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2)
    ⟨tmBuildBlkStep, polyTM2_buildBlkStep⟩
    (fun s0 st =>
      st.1 = s0.1 ∧
      st.2.1.1.length ≤ s0.2.1.1.length ∧
      st.2.2.1 ≤ s0.2.2.1 + (s0.2.1.1.length - st.2.1.1.length) ∧
      rawBuildBlocksAux st.1.1.1 st.1.1.2 st.1.2.1 st.1.2.2 st.2.1.1 st.2.1.2 st.2.2.1 st.2.2.2 =
        rawBuildBlocksAux s0.1.1.1 s0.1.1.2 s0.1.2.1 s0.1.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2 ∧
      8 * (natListBitEnc st.2.1.1).length + 8 * (intPairListEnc st.2.1.2).length +
          (rawGateListEnc st.2.2.2).length + buildBlkM s0 * st.2.1.1.length ≤
        8 * (natListBitEnc s0.2.1.1).length + 8 * (intPairListEnc s0.2.1.2).length +
          (rawGateListEnc s0.2.2.2).length + buildBlkM s0 * s0.2.1.1.length)
    (fun _ st => st.2.1.1.length)
    (fun _ => ⟨rfl, le_rfl, by omega, rfl, le_rfl⟩)
    (fun s0 st ⟨hcfg, hwle, hjle, hinv, hpot⟩ => by
      dsimp only [buildBlkStepFn]
      by_cases hdone : st.1.2.1 = 0 ∨ st.2.1.1.isEmpty ∨ st.2.1.2.isEmpty
      · have hd : ((decide (st.1.2.1 = 0) || st.2.1.1.isEmpty) || st.2.1.2.isEmpty) = true := by
          rcases hdone with h0 | h1 | h2
          · simp [h0]
          · simp [h1]
          · simp [h2]
        simp only [hd, ↓reduceIte]
        rw [← hinv, rawBuildBlocksAux, dite_eq_left hdone]
      · have hb0 : st.1.2.1 ≠ 0 := fun h => hdone (Or.inl h)
        have hw0 : st.2.1.1 ≠ [] := fun h => hdone (Or.inr (Or.inl (by simp [h])))
        have hu0 : st.2.1.2 ≠ [] := fun h => hdone (Or.inr (Or.inr (by simp [h])))
        have hd : ((decide (st.1.2.1 = 0) || st.2.1.1.isEmpty) || st.2.1.2.isEmpty) = false := by
          have h1 : st.2.1.1.isEmpty = false := by cases h : st.2.1.1 with | nil => exact absurd h hw0 | cons _ _ => rfl
          have h2 : st.2.1.2.isEmpty = false := by cases h : st.2.1.2 with | nil => exact absurd h hu0 | cons _ _ => rfl
          simp [hb0, h1, h2]
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have htb := rawTakeBlockAux_bounds st.1.1.1 st.1.1.2 st.1.2.1 st.2.1.1 st.2.1.2 [] []
        dsimp only at htb
        set res := rawTakeBlockAux st.1.1.1 st.1.1.2 st.1.2.1 st.2.1.1 st.2.1.2 [] []
        have hlt : res.1.1.length < st.2.1.1.length := htb.2.1 (by omega) hw0 hu0
        have hinv' :
            rawBuildBlocksAux st.1.1.1 st.1.1.2 st.1.2.1 st.1.2.2 res.1.1 res.1.2 (st.2.2.1 + 1)
              (((10, st.1.1.1 :: res.2.1), res.2.2 ++ [st.1.2.2 + st.2.2.1, st.1.2.2 + st.2.2.1 + 1]) :: st.2.2.2) =
            rawBuildBlocksAux s0.1.1.1 s0.1.1.2 s0.1.2.1 s0.1.2.2 s0.2.1.1 s0.2.1.2 s0.2.2.1 s0.2.2.2 := by
          rw [← hinv]; conv_rhs => rw [rawBuildBlocksAux, dite_eq_right hdone]
        refine ⟨⟨hcfg, by omega, by omega, hinv', ?_⟩, hlt⟩
        have hqeq : st.1.1.1 = s0.1.1.1 := by rw [hcfg]
        have hueq : st.1.1.2 = s0.1.1.2 := by rw [hcfg]
        have hneq : st.1.2.2 = s0.1.2.2 := by rw [hcfg]
        have hw0L : (natEnc (st.1.2.2 + st.2.2.1)).length ≤ buildBlkWj s0 :=
          natEnc_length_mono (by rw [hneq]; omega)
        have hw1L : (natEnc (st.1.2.2 + st.2.2.1 + 1)).length ≤ buildBlkWj s0 :=
          natEnc_length_mono (by rw [hneq]; omega)
        have hgateL := buildBlk_gateList_len st.1.1.1 st.1.2.2 st.2.2.1 (buildBlkWj s0)
          res.2.1 res.2.2 st.2.2.2 hw0L hw1L
        have hqL_eq : (natEnc st.1.1.1).length = (natEnc s0.1.1.1).length := by rw [hqeq]
        have htb2 :
            2 * (natListBitEnc res.1.1).length + 2 * (intPairListEnc res.1.2).length +
              (natListBitEnc res.2.1).length + (natListBitEnc res.2.2).length +
              (16 * buildBlkQ s0 + 32) * res.1.1.length ≤
            2 * (natListBitEnc st.2.1.1).length + 2 * (intPairListEnc st.2.1.2).length +
              (16 * buildBlkQ s0 + 32) * st.2.1.1.length := by
          have h := htb.2.2
          have hnil : (natListBitEnc []).length = 0 := rfl
          rw [hqeq, hueq, hnil, add_zero, add_zero] at h
          exact h
        have hdiff : st.2.1.1.length = res.1.1.length + (st.2.1.1.length - res.1.1.length) := by omega
        have hge1 : 1 ≤ st.2.1.1.length - res.1.1.length := by omega
        have hsplit : (64 * buildBlkQ s0 + 128) * st.2.1.1.length =
            (64 * buildBlkQ s0 + 128) * res.1.1.length +
              (64 * buildBlkQ s0 + 128) * (st.2.1.1.length - res.1.1.length) := by
          conv_lhs => rw [hdiff, Nat.mul_add]
        have hMsplit : buildBlkM s0 * st.2.1.1.length =
            buildBlkM s0 * res.1.1.length +
              (64 * buildBlkQ s0 + 128) * (st.2.1.1.length - res.1.1.length) +
              (8 * buildBlkQ s0 + 8 * buildBlkWj s0 + 122) * (st.2.1.1.length - res.1.1.length) := by
          conv_lhs => rw [hdiff, Nat.mul_add]
          unfold buildBlkM; ring
        have hWjStep : 8 * buildBlkQ s0 + 8 * buildBlkWj s0 + 122 ≤
            (8 * buildBlkQ s0 + 8 * buildBlkWj s0 + 122) * (st.2.1.1.length - res.1.1.length) :=
          Nat.le_mul_of_pos_right _ hge1
        have hQ4 : 4 * ((16 * buildBlkQ s0 + 32) * res.1.1.length) =
            (64 * buildBlkQ s0 + 128) * res.1.1.length := by ring
        have hQ4' : 4 * ((16 * buildBlkQ s0 + 32) * st.2.1.1.length) =
            (64 * buildBlkQ s0 + 128) * st.2.1.1.length := by ring
        have hQle : 8 * (natEnc s0.1.1.1).length ≤ 8 * buildBlkQ s0 := by
          unfold buildBlkQ; omega
        linarith only [hgateL, hqL_eq, htb2, hsplit, hMsplit, hWjStep, hQ4, hQ4', hQle, hpot])
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul natEnc s0.2.1.1
      simp only [buildBlkStEnc, natListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨600, 2, fun s0 st ⟨hcfg, hwle, hjle, _, hpot⟩ => by
      set L := (buildBlkStEnc s0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have h0 : (natEnc s0.1.1.1).length + (natEnc s0.1.1.2).length +
          (natEnc s0.1.2.1).length + (natEnc s0.1.2.2).length +
          (natListBitEnc s0.2.1.1).length + (intPairListEnc s0.2.1.2).length +
          (natEnc s0.2.2.1).length + (rawGateListEnc s0.2.2.2).length + 1 ≤ L := by
        simp only [L, buildBlkStEnc, nat2Enc, pairBitEnc_length]; omega
      have hwlen : s0.2.1.1.length ≤ L := by
        have := listBitEnc_length_ge_two_mul natEnc s0.2.1.1
        simp only [natListBitEnc] at h0; omega
      have hQL : buildBlkQ s0 ≤ L := by unfold buildBlkQ; omega
      have hWjL : buildBlkWj s0 ≤ 7 * L := by
        have h := buildBlkWj_le s0; linarith only [h, h0, hwlen, hL1]
      have hML : buildBlkM s0 ≤ 400 * L := by
        have : buildBlkM s0 = 72 * buildBlkQ s0 + 8 * buildBlkWj s0 + 250 := rfl
        linarith only [this, hQL, hWjL, hL1]
      have hprod : buildBlkM s0 * s0.2.1.1.length ≤ 400 * L ^ 2 := by nlinarith only [hML, hwlen]
      have hjL : (natEnc st.2.2.1).length ≤ 3 * L := by
        have h1 := natEnc_length_mono hjle
        have h2 := natEnc_length_add_le s0.2.2.1 (s0.2.1.1.length - st.2.1.1.length)
        have h3 := natEnc_length_le_self (s0.2.1.1.length - st.2.1.1.length)
        have h4 : s0.2.1.1.length - st.2.1.1.length ≤ s0.2.1.1.length := Nat.sub_le _ _
        have h5 : max (natEnc s0.2.2.1).length (natEnc (s0.2.1.1.length - st.2.1.1.length)).length ≤
            (natEnc s0.2.2.1).length + s0.2.1.1.length :=
          max_le (Nat.le_add_right _ _) (le_trans (le_trans h3 h4) (Nat.le_add_left _ _))
        linarith only [h1, h2, h5, h0, hwlen, hL1]
      have hst_len : (buildBlkStEnc st).length ≤
          16 * L + 4 * (natListBitEnc st.2.1.1).length + 2 * (intPairListEnc st.2.1.2).length +
          2 * (natEnc st.2.2.1).length + (rawGateListEnc st.2.2.2).length + 30 := by
        simp only [buildBlkStEnc, nat2Enc, pairBitEnc_length, hcfg]; omega
      have hst_data : 4 * (natListBitEnc st.2.1.1).length + 2 * (intPairListEnc st.2.1.2).length +
          (rawGateListEnc st.2.2.2).length ≤ 8 * L + 400 * L ^ 2 := by
        have h1 : 8 * (natListBitEnc s0.2.1.1).length + 8 * (intPairListEnc s0.2.1.2).length +
            (rawGateListEnc s0.2.2.2).length ≤ 8 * L := by omega
        omega
      change (buildBlkStEnc st).length + 1 ≤ 600 * L ^ 2
      omega⟩

private noncomputable def tmBuildBlocks := ptmBuildBlocks.spec
private lemma polyTM2_buildBlocks : PolyTM2 tmBuildBlocks := ptmBuildBlocks.poly
attribute [irreducible] tmBuildBlocks

private noncomputable def ptmAttachCRTMatrixChainRaw :
    PTM2 crtAttachRawInEnc rawCircuitEnc rawAttachCRTMatrixChain :=
  let peL := pairBitEnc rawCircuitEnc (pairBitEnc natListBitEnc intPairListEnc)
  let peR := pairBitEnc nat2Enc (pairBitEnc nat2Enc boolBitEnc)
  let mL := PTM2.fst peL peR; let mR := PTM2.snd peL peR
  let mC := mL.comp (PTM2.fst rawCircuitEnc (pairBitEnc natListBitEnc intPairListEnc))
  let mWU := mL.comp (PTM2.snd rawCircuitEnc (pairBitEnc natListBitEnc intPairListEnc))
  let mPN := mC.comp (PTM2.fst nat2Enc rawGateListEnc)
  let mNW := mPN.comp (PTM2.snd natEnc natEnc)
  let mGs := mC.comp (PTM2.snd nat2Enc rawGateListEnc)
  let mPB := mR.comp (PTM2.fst nat2Enc (pairBitEnc nat2Enc boolBitEnc))
  let mPQB := mR.comp (PTM2.snd nat2Enc (pairBitEnc nat2Enc boolBitEnc))
  let mP0 := mPB.comp (PTM2.fst natEnc natEnc)
  let mBblk := mPB.comp (PTM2.snd natEnc natEnc)
  let mPQ := mPQB.comp (PTM2.fst nat2Enc boolBitEnc)
  let mPlin := mPQ.comp (PTM2.fst natEnc natEnc)
  let mQ := mPQ.comp (PTM2.snd natEnc natEnc)
  let mBeta := mPQB.comp (PTM2.snd nat2Enc boolBitEnc)
  let mU00 := ((PTM2.const crtAttachRawInEnc natEnc 2).pair (mP0.pair mQ)).comp PTM2.natPowMod
  let mBEff := (mBblk.comp PTM2.isZero).cond (PTM2.const crtAttachRawInEnc natEnc 1) mBblk
  let mBuildIn := ((mQ.pair mU00).pair (mBEff.pair mNW)).pair
    (mWU.pair ((PTM2.const crtAttachRawInEnc natEnc 0).pair (PTM2.listNil crtAttachRawInEnc rawGateEnc)))
  let mBuild : PTM2 buildBlkStEnc buildBlkOutEnc _ := ⟨tmBuildBlocks, polyTM2_buildBlocks⟩
  let mRes := mBuildIn.comp mBuild
  let mB := mRes.comp (PTM2.fst natEnc rawGateListEnc)
  let mBlkGs := mRes.comp (PTM2.snd natEnc rawGateListEnc)
  let mNilN := PTM2.listNil crtAttachRawInEnc natEnc
  let mStartGate := ((PTM2.const crtAttachRawInEnc natEnc 11).pair
    (PTM2.const crtAttachRawInEnc natListBitEnc [1, 0])).pair
    ((mNW.pair mNilN).comp (PTM2.listCons natEnc))
  let mEndParams := mBeta.cond (PTM2.const crtAttachRawInEnc natListBitEnc [0, 1])
    (PTM2.const crtAttachRawInEnc natListBitEnc [1, 0])
  let mEndWire := (mNW.pair mB).comp PTM2.natAdd
  let mEndGate := ((PTM2.const crtAttachRawInEnc natEnc 11).pair mEndParams).pair
    ((mEndWire.pair mNilN).comp (PTM2.listCons natEnc))
  let mEndList := (mEndGate.pair (PTM2.listNil crtAttachRawInEnc rawGateEnc)).comp
    (PTM2.listCons rawGateEnc)
  let mTailGs := (mStartGate.pair ((mBlkGs.pair mEndList).comp
    (PTM2.listAppend rawGateEnc dummyRawGate))).comp (PTM2.listCons rawGateEnc)
  let mAllGs := (mGs.pair mTailGs).comp (PTM2.listAppend rawGateEnc dummyRawGate)
  let mNewNW := (mNW.pair (mB.comp (PTM2.addConst 1))).comp PTM2.natAdd
  ((mPlin.pair mNewNW).pair mAllGs).weaken (fun x => by
    unfold rawAttachCRTMatrixChain
    by_cases hb : x.2.1.2 = 0 <;> by_cases hβ : x.2.2.2 <;> simp [hb, hβ])

/-- Unconditional polynomial-time `FinTM2` computing `rawAttachCRTMatrixChain`. -/
noncomputable def tmAttachCRTMatrixChainRaw :
    TM2Spec crtAttachRawInEnc rawCircuitEnc rawAttachCRTMatrixChain :=
  ptmAttachCRTMatrixChainRaw.spec

theorem polyTM2_attachCRTMatrixChainRaw : PolyTM2 tmAttachCRTMatrixChainRaw :=
  ptmAttachCRTMatrixChainRaw.poly

attribute [irreducible] tmAttachCRTMatrixChainRaw

/-- Polynomial-time `FinTM2` computing `BTNMath.attachCRTMatrixChain` verbatim on valid inputs. -/
noncomputable def tmAttachCRTMatrixChain :
    TM2Spec crtAttachValidInEnc circuitDescEnc CRTAttachValidIn.attach where
  tm := tmAttachCRTMatrixChainRaw.tm
  inputAlphabet := tmAttachCRTMatrixChainRaw.inputAlphabet
  outputAlphabet := tmAttachCRTMatrixChainRaw.outputAlphabet
  timeOf x := tmAttachCRTMatrixChainRaw.timeOf x.toRaw
  spaceOf x := tmAttachCRTMatrixChainRaw.spaceOf x.toRaw
  runs x := by
    have h := tmAttachCRTMatrixChainRaw.runs x.toRaw
    rw [circuitDescEnc, ← rawAttachCRTMatrixChain_eq x]
    exact h

theorem polyTM2_attachCRTMatrixChain : PolyTM2 tmAttachCRTMatrixChain := by
  rcases polyTM2_attachCRTMatrixChainRaw with ⟨C, d, h⟩
  exact ⟨C, d, fun x => h x.toRaw⟩

attribute [irreducible] tmAttachCRTMatrixChain

end PrimeDirichletTM2.TM2.BTNEngine
