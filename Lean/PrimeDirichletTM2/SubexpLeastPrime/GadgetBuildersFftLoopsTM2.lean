import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftPrimsTM2

/-!
# FFT Multiplication NTT Loop `PTM2` Machines (`GadgetBuildersFftLoopsTM2`)

Generic single-gate loop combinator `ptmSingleGateLoop` plus irreducible `PTM2` machines for all
six Cooley–Tukey NTT stages:
- `ptmDftL1Loop`, `ptmTwiddleL2Loop`, `ptmDftContigLoop`,
- `ptmPointwiseMulLoop`, `ptmTwiddleL5bLoop`, `ptmDftL5cLoop`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Bit-Length Helpers & `ptmSingleGateLoop` -/

lemma natListBitEnc_mem_len_le {ws : List ℕ} {w : ℕ} (hw : w ∈ ws) :
    (natEnc w).length ≤ (natListBitEnc ws).length := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    simp only [natListBitEnc, listBitEnc_cons_len]
    rcases List.mem_cons.mp hw with rfl | h
    · omega
    · have := ih h; simp only [natListBitEnc] at this; omega

lemma natListBitEnc_append_len (xs ys : List ℕ) :
    (natListBitEnc (xs ++ ys)).length ≤ (natListBitEnc xs).length + (natListBitEnc ys).length := by
  induction xs with
  | nil => simp [natListBitEnc, listBitEnc]
  | cons x xs ih =>
    simp only [List.cons_append, natListBitEnc, listBitEnc_cons_len] at ih ⊢; omega

lemma natListBitEnc_len_of_bits (ws : List ℕ) (Blen : ℕ)
    (hw : ∀ w ∈ ws, (natEnc w).length ≤ Blen) :
    (natListBitEnc ws).length ≤ ws.length * (2 * Blen + 2) + 1 := by
  induction ws with
  | nil => simp [natListBitEnc, listBitEnc]
  | cons w ws ih =>
    have hw0 := hw w (by simp)
    have hws := ih (fun u hu => hw u (by simp [hu]))
    simp only [natListBitEnc, listBitEnc_cons_len, List.length_cons] at hws ⊢
    rw [Nat.add_mul, one_mul]; omega

lemma rawGateEnc_len_of_bits (g : RawGate) (Blen : ℕ)
    (htag : (natEnc g.1.1).length ≤ Blen)
    (hpar : ∀ x ∈ g.1.2, (natEnc x).length ≤ Blen)
    (hw : ∀ w ∈ g.2, (natEnc w).length ≤ Blen) :
    (rawGateEnc g).length ≤ (2 * g.1.2.length + g.2.length + 4) * (2 * Blen + 2) + 8 := by
  have hlp := natListBitEnc_len_of_bits g.1.2 Blen hpar
  have hlw := natListBitEnc_len_of_bits g.2 Blen hw
  simp only [rawGateEnc, pairBitEnc_length]
  have hmul : (2 * g.1.2.length + g.2.length + 4) * (2 * Blen + 2) =
      2 * (g.1.2.length * (2 * Blen + 2)) + g.2.length * (2 * Blen + 2) + 8 * Blen + 8 := by ring
  omega

lemma rangeFromCap_len_le (start len : ℕ) (xs : List ℕ) (p : ℕ) :
    (rangeFromCap start len xs p).length ≤ fftCap xs p := by
  unfold rangeFromCap; split_ifs with h
  · rw [rangeFrom_length]; exact h
  · simp

lemma rangeFromCap_mem_le {start len : ℕ} {xs : List ℕ} {p u : ℕ}
    (hu : u ∈ rangeFromCap start len xs p) : u ≤ start + fftCap xs p := by
  unfold rangeFromCap at hu; split_ifs at hu with h
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi; omega
  · cases hu

lemma natEnc_fftCap_le (xs : List ℕ) (p : ℕ) :
    (natEnc (fftCap xs p)).length ≤ 2 * ((pairBitEnc natListBitEnc natEnc (xs, p)).length + 1) + 8 := by
  set L := (pairBitEnc natListBitEnc natEnc (xs, p)).length + 1
  have hfc : fftCap xs p ≤ 8 * (L * L) := by rw [← sq]; exact fftCap_le_sq xs p
  have hm := natEnc_length_mono hfc
  have hm1 := natEnc_length_mul_le 8 (L * L)
  have hm2 := natEnc_length_mul_le L L
  have hl := natEnc_length_le_self L
  have h8 := natEnc_length_le_self 8
  omega

lemma natEnc_rawState_fst_le (s : RawState) : (natEnc s.1).length ≤ (rawStateEnc s).length := by
  simp only [rawStateEnc, pairBitEnc_length]; omega

lemma natEnc_step_wire_le {s0nw dw k : ℕ} {xs : List ℕ} {p w : ℕ}
    (hw : w ≤ s0nw + k * min dw (fftCap xs p) + fftCap xs p) (hk : k < fftCap xs p) :
    (natEnc w).length ≤ (natEnc s0nw).length + 6 * ((pairBitEnc natListBitEnc natEnc (xs, p)).length + 1) + 27 := by
  have hkm : k * min dw (fftCap xs p) ≤ fftCap xs p * fftCap xs p :=
    Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
  have hwu : w ≤ s0nw + (fftCap xs p * fftCap xs p + fftCap xs p) := by omega
  have hm0 := natEnc_length_mono hwu
  have hm1 := natEnc_length_add_le s0nw (fftCap xs p * fftCap xs p + fftCap xs p)
  have hm2 := natEnc_length_add_le (fftCap xs p * fftCap xs p) (fftCap xs p)
  have hm3 := natEnc_length_mul_le (fftCap xs p) (fftCap xs p)
  have hcapB := natEnc_fftCap_le xs p
  omega

noncomputable def ptmAppendGate :
    PTM2 (pairBitEnc rawStateEnc (pairBitEnc natEnc rawGateEnc)) rawStateEnc
      (fun p => (p.1.1 + p.2.1, p.1.2 ++ [p.2.2])) := by
  let rE := pairBitEnc natEnc rawGateEnc
  let mS := PTM2.fst rawStateEnc rE; let mR := PTM2.snd rawStateEnc rE
  let mN := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mDw := mR.comp (PTM2.fst natEnc rawGateEnc)
  let mG := mR.comp (PTM2.snd natEnc rawGateEnc)
  exact ((mN.pair mDw).comp PTM2.natAdd).pair
    ((mGs.pair (mG.comp (ptmSingleton rawGateEnc))).comp (PTM2.listAppend rawGateEnc dummyRawGate))
attribute [irreducible] ptmAppendGate

abbrev nat6Enc := pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc natEnc
  (pairBitEnc natEnc (pairBitEnc natEnc natEnc))))

noncomputable def ptmList6 :
    PTM2 nat6Enc natListBitEnc
      (fun t => [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]) :=
  let e1 := pairBitEnc natEnc natEnc
  let e2 := pairBitEnc natEnc e1
  let e3 := pairBitEnc natEnc e2
  let e4 := pairBitEnc natEnc e3
  let m1 := PTM2.fst natEnc e4; let r1 := PTM2.snd natEnc e4
  let m2 := r1.comp (PTM2.fst natEnc e3); let r2 := r1.comp (PTM2.snd natEnc e3)
  let m3 := r2.comp (PTM2.fst natEnc e2); let r3 := r2.comp (PTM2.snd natEnc e2)
  let m4 := r3.comp (PTM2.fst natEnc e1); let r4 := r3.comp (PTM2.snd natEnc e1)
  let m5 := r4.comp (PTM2.fst natEnc natEnc); let m6 := r4.comp (PTM2.snd natEnc natEnc)
  (m1.pair ((m2.pair ((m3.pair ((m4.pair ((m5.pair (m6.comp (ptmSingleton natEnc))).comp
    (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc))).comp
    (PTM2.listCons natEnc))).comp (PTM2.listCons natEnc)
attribute [irreducible] ptmList6

private lemma countedIterFrom_singleGate_fst {Ctx : Type} (dw : Ctx → ℕ)
    (gate : ℕ → Ctx → ℕ → RawGate) (ctx : Ctx) :
    ∀ k i0 s0, (countedIterFrom (fun i c s => (s.1 + dw c, s.2 ++ [gate i c s.1])) ctx i0 k s0).1 =
      s0.1 + k * dw ctx
  | 0, i0, s0 => by simp [countedIterFrom]
  | k + 1, i0, s0 => by
    rw [countedIterFrom_succ_right]
    dsimp only
    rw [countedIterFrom_singleGate_fst dw gate ctx k i0 s0, Nat.add_mul, one_mul]; omega

private lemma singleGate_big_arith (Cw Cb Cc E1 E2 E3 : ℕ) (h13 : E1 ≤ E3) (h23 : E2 ≤ E3) (hE3 : 1 ≤ E3) :
    2 * (4 * (Cw + 16) * (Cb + 4) * E1 + 8) + 2 + 2 * (4 * (Cc + 2) * E2) ≤
      80 * (Cw + 16) * (Cb + 4) * (Cc + 2) * E3 := by
  set A := Cw + 16; set B := Cb + 4; set C := Cc + 2
  have hA : 16 ≤ A := by omega
  have hB : 4 ≤ B := by omega
  have hC : 2 ≤ C := by omega
  have h1 : 8 * A * B * E1 ≤ 8 * A * B * C * E3 := by
    calc 8 * A * B * E1 ≤ 8 * A * B * E3 := Nat.mul_le_mul_left _ h13
      _ ≤ 8 * A * B * E3 * C := Nat.le_mul_of_pos_right _ (by omega)
      _ = 8 * A * B * C * E3 := by ring
  have h2 : 8 * C * E2 ≤ 8 * A * B * C * E3 := by
    calc 8 * C * E2 ≤ 8 * C * E3 := Nat.mul_le_mul_left _ h23
      _ ≤ 8 * C * E3 * (A * B) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      _ = 8 * A * B * C * E3 := by ring
  have h3 : 18 ≤ 64 * A * B * C * E3 := by
    have hpos : 1 ≤ A * B * C * E3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hE3
    calc 18 ≤ 64 * (A * B * C * E3) := by omega
      _ = 64 * A * B * C * E3 := by ring
  have hsp : 80 * A * B * C * E3 = 8 * A * B * C * E3 + 8 * A * B * C * E3 + 64 * A * B * C * E3 := by ring
  have hlhs : 2 * (4 * A * B * E1 + 8) + 2 + 2 * (4 * C * E2) = 8 * A * B * E1 + 8 * C * E2 + 18 := by ring
  omega

/-- Generic polynomial single-gate loop combinator: wraps `ptmCountedIter` for loops whose
body is `(s.1 + min (dw ctx) (cap ctx), s.2 ++ [gate i ctx s.1])`. -/
noncomputable def ptmSingleGateLoop {Ctx : Type} (eCtx : Ctx → List Bool)
    (cap dw : Ctx → ℕ) (gate : ℕ → Ctx → ℕ → RawGate)
    (mCap : PTM2 eCtx natEnc cap) (mDw : PTM2 eCtx natEnc dw)
    (mGate : PTM2 (pairBitEnc natEnc (pairBitEnc eCtx natEnc)) rawGateEnc
      (fun p => gate p.1 p.2.1 p.2.2))
    (hCapPoly : ∃ Cc dc, ∀ ctx, cap ctx + 1 ≤ Cc * ((eCtx ctx).length + 1) ^ dc)
    (hGateBound : ∃ Cw dw_exp Cb db, ∀ ctx s0 i0 k, i0 + k < cap ctx →
      let nw := s0.1 + k * min (dw ctx) (cap ctx)
      let g := gate (i0 + k) ctx nw
      let L := (eCtx ctx).length + (rawStateEnc s0).length + 1
      g.1.2.length ≤ 6 ∧ g.2.length ≤ Cw * ((eCtx ctx).length + 1) ^ dw_exp ∧
      (natEnc g.1.1).length ≤ Cb * L ^ db ∧
      (∀ x ∈ g.1.2, (natEnc x).length ≤ Cb * L ^ db) ∧
      (∀ w ∈ g.2, (natEnc w).length ≤ Cb * L ^ db)) :
    PTM2 (pairBitEnc natEnc (pairBitEnc eCtx rawStateEnc)) rawStateEnc
      (fun p => if p.1 ≤ cap p.2.1 then
        countedIter (fun i ctx s => (s.1 + min (dw ctx) (cap ctx), s.2 ++ [gate i ctx s.1]))
          p.2.1 p.2.2 p.1
        else p.2.2) := by
  have hGrow : ∃ Cg dg, ∀ ctx s0 i0 k, i0 + k < cap ctx →
      (rawStateEnc (let cur := countedIterFrom (fun i c s => (s.1 + min (dw c) (cap c), s.2 ++ [gate i c s.1])) ctx i0 k s0
        (cur.1 + min (dw ctx) (cap ctx), cur.2 ++ [gate (i0 + k) ctx cur.1]))).length ≤
        (rawStateEnc (countedIterFrom (fun i c s => (s.1 + min (dw c) (cap c), s.2 ++ [gate i c s.1])) ctx i0 k s0)).length +
          Cg * ((eCtx ctx).length + (rawStateEnc s0).length + 1) ^ dg := by
    clear mCap mDw mGate
    rcases hCapPoly with ⟨Cc, dc, hCc⟩
    rcases hGateBound with ⟨Cw, dw_exp, Cb, db, hGB⟩
    refine ⟨80 * (Cw + 16) * (Cb + 4) * (Cc + 2), dw_exp + db + dc + 2, fun ctx s0 i0 k hk => ?_⟩
    set L := (eCtx ctx).length + (rawStateEnc s0).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hLpow : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => Nat.pow_le_pow_right hL1 hab
    have hS1 := countedIterFrom_singleGate_fst (fun c => min (dw c) (cap c)) gate ctx k i0 s0
    set cur := countedIterFrom (fun i c s => (s.1 + min (dw c) (cap c), s.2 ++ [gate i c s.1])) ctx i0 k s0
    have hcur1 : cur.1 = s0.1 + k * min (dw ctx) (cap ctx) := hS1
    have hgb := hGB ctx s0 i0 k hk
    dsimp only at hgb
    rw [← hcur1] at hgb
    set g := gate (i0 + k) ctx cur.1
    have hge := rawGateEnc_len_of_bits g (Cb * L ^ db) hgb.2.2.1 hgb.2.2.2.1 hgb.2.2.2.2
    have hExt := rawStateEnc_extend_len cur.1 (cur.1 + min (dw ctx) (cap ctx)) cur.2 [g]
    have hCapL : cap ctx ≤ Cc * L ^ dc := by
      have h1 := hCc ctx
      have h2 := Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left (show (eCtx ctx).length + 1 ≤ L by omega) dc)
      omega
    have hNwBound : cur.1 + min (dw ctx) (cap ctx) ≤ s0.1 + (Cc * L ^ dc) * (Cc * L ^ dc) := by
      have hm1 : (k + 1) * min (dw ctx) (cap ctx) ≤ cap ctx * cap ctx :=
        Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
      have hm2 : cap ctx * cap ctx ≤ (Cc * L ^ dc) * (Cc * L ^ dc) := Nat.mul_le_mul hCapL hCapL
      have : cur.1 + min (dw ctx) (cap ctx) = s0.1 + (k + 1) * min (dw ctx) (cap ctx) := by
        rw [hcur1, Nat.add_mul, one_mul]; omega
      omega
    have hNwLen : (natEnc (cur.1 + min (dw ctx) (cap ctx))).length ≤ 4 * (Cc + 2) * L ^ (dc + 1) := by
      have h0 := natEnc_length_mono hNwBound
      have h1 := natEnc_length_add_le s0.1 ((Cc * L ^ dc) * (Cc * L ^ dc))
      have h2 := natEnc_length_mul_le (Cc * L ^ dc) (Cc * L ^ dc)
      have h3 := natEnc_length_mul_le Cc (L ^ dc)
      have h4 : (natEnc s0.1).length ≤ L := by simp only [L, rawStateEnc, pairBitEnc_length]; omega
      have h5 : (natEnc Cc).length ≤ Cc := natEnc_length_le_self Cc
      have h6 : (natEnc (L ^ dc)).length ≤ L ^ dc := natEnc_length_le_self _
      have h7 : L ≤ L ^ (dc + 1) := by simpa using hLpow 1 (dc + 1) (by omega)
      have h8 : L ^ dc ≤ L ^ (dc + 1) := hLpow dc (dc + 1) (by omega)
      have h9 : 1 ≤ L ^ (dc + 1) := Nat.one_le_pow _ _ hL1
      have h10 : 4 * (Cc + 2) * L ^ (dc + 1) = 4 * (Cc * L ^ (dc + 1)) + 8 * L ^ (dc + 1) := by ring
      have h11 : Cc ≤ Cc * L ^ (dc + 1) := Nat.le_mul_of_pos_right Cc h9
      omega
    have hWle : g.2.length ≤ Cw * L ^ dw_exp :=
      le_trans hgb.2.1 (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (show (eCtx ctx).length + 1 ≤ L by omega) dw_exp))
    have h1pow : 1 ≤ L ^ dw_exp := Nat.one_le_pow _ _ hL1
    have h2pow : 1 ≤ L ^ db := Nat.one_le_pow _ _ hL1
    have hP1 : 2 * g.1.2.length + g.2.length + 4 ≤ (Cw + 16) * L ^ dw_exp := by
      have h2 : (Cw + 16) * L ^ dw_exp = Cw * L ^ dw_exp + 16 * L ^ dw_exp := by ring
      omega
    have hP2 : 2 * (Cb * L ^ db) + 2 ≤ 4 * (Cb + 4) * L ^ db := by
      have h2 : 4 * (Cb + 4) * L ^ db = 4 * (Cb * L ^ db) + 16 * L ^ db := by ring
      omega
    have hProd : (2 * g.1.2.length + g.2.length + 4) * (2 * (Cb * L ^ db) + 2) ≤
        4 * (Cw + 16) * (Cb + 4) * L ^ (dw_exp + db) := by
      calc _ ≤ ((Cw + 16) * L ^ dw_exp) * (4 * (Cb + 4) * L ^ db) := Nat.mul_le_mul hP1 hP2
        _ = 4 * (Cw + 16) * (Cb + 4) * (L ^ dw_exp * L ^ db) := by ring
        _ = 4 * (Cw + 16) * (Cb + 4) * L ^ (dw_exp + db) := by rw [← Nat.pow_add]
    have hListLen : (rawGateListEnc [g]).length = 2 * (rawGateEnc g).length + 2 := by
      simp [rawGateListEnc, listBitEnc_cons_len, listBitEnc_nil_len]
    have hBig := singleGate_big_arith Cw Cb Cc (L ^ (dw_exp + db)) (L ^ (dc + 1))
      (L ^ (dw_exp + db + dc + 2)) (hLpow _ _ (by omega)) (hLpow _ _ (by omega)) (Nat.one_le_pow _ _ hL1)
    have hcurEq : (cur.1, cur.2) = cur := rfl
    rw [hcurEq] at hExt
    change (rawStateEnc (cur.1 + min (dw ctx) (cap ctx), cur.2 ++ [g])).length ≤ _
    linarith only [hExt, hListLen, hge, hProd, hNwLen, hBig]
  let mI := PTM2.fst natEnc (pairBitEnc eCtx rawStateEnc)
  let mCS := PTM2.snd natEnc (pairBitEnc eCtx rawStateEnc)
  let mCtx := mCS.comp (PTM2.fst eCtx rawStateEnc)
  let mS := mCS.comp (PTM2.snd eCtx rawStateEnc)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mDwC := ((mCtx.comp mDw).pair (mCtx.comp mCap)).comp ptmNatMin
  let mG := (mI.pair (mCtx.pair mNW)).comp mGate
  let mStep := (mS.pair (mDwC.pair mG)).comp ptmAppendGate
  exact ptmCountedIter eCtx rawStateEnc
    (fun i ctx s => (s.1 + min (dw ctx) (cap ctx), s.2 ++ [gate i ctx s.1]))
    cap mStep mCap hCapPoly hGrow
attribute [irreducible] ptmSingleGateLoop

/-! ## Section 2: `ptmDftL1Loop` (Stage L1) -/

def dftL1XFlat (R₁ R₂ b k : ℕ) (inFull : List ℕ) (ref : List ℕ × ℕ) : List ℕ :=
  if R₁ ≤ fftCap ref.1 ref.2 then
    countedIter (fun j₁ (c : (ℕ × (ℕ × ℕ)) × (List ℕ × (List ℕ × ℕ))) acc =>
      acc ++ (c.2.1.drop ((j₁ * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1)
      ((R₂, (b, k)), (inFull, ref)) [] R₁
  else []

private lemma dftL1XFlat_eq (R₁ R₂ b k : ℕ) (inFull : List ℕ) (ref : List ℕ × ℕ)
    (hcap : R₁ ≤ fftCap ref.1 ref.2) :
    dftL1XFlat R₁ R₂ b k inFull ref =
      (List.range R₁).flatMap (fun j₁ => (inFull.drop ((j₁ * R₂ + k) * b)).take b) := by
  unfold dftL1XFlat; rw [ite_eq_left hcap]
  induction R₁ with
  | zero => rfl
  | succ r ih =>
    rw [countedIter, ih (by omega), List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma dftL1XFlat_len_mem (R₁ R₂ b k : ℕ) (inFull : List ℕ) (ref : List ℕ × ℕ) :
    (dftL1XFlat R₁ R₂ b k inFull ref).length ≤ fftCap ref.1 ref.2 * inFull.length ∧
    (∀ u ∈ dftL1XFlat R₁ R₂ b k inFull ref, u ∈ inFull) := by
  unfold dftL1XFlat; split_ifs with hcap
  · suffices ∀ n, (countedIter (fun j₁ (c : (ℕ × (ℕ × ℕ)) × (List ℕ × (List ℕ × ℕ))) acc =>
        acc ++ (c.2.1.drop ((j₁ * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1)
        ((R₂, (b, k)), (inFull, ref)) [] n).length ≤ n * inFull.length ∧
      (∀ u ∈ countedIter (fun j₁ (c : (ℕ × (ℕ × ℕ)) × (List ℕ × (List ℕ × ℕ))) acc =>
        acc ++ (c.2.1.drop ((j₁ * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1)
        ((R₂, (b, k)), (inFull, ref)) [] n, u ∈ inFull) by
      have h := this R₁; exact ⟨le_trans h.1 (Nat.mul_le_mul_right _ hcap), h.2⟩
    intro n; induction n with
    | zero => simp [countedIter]
    | succ m ih =>
      simp only [countedIter, List.length_append, List.mem_append]
      have htk : ((inFull.drop ((m * R₂ + k) * b)).take b).length ≤ inFull.length := by
        rw [List.length_take, List.length_drop]; omega
      have hmul : (m + 1) * inFull.length = m * inFull.length + inFull.length := by ring
      refine ⟨by omega, fun u hu => ?_⟩
      rcases hu with h1 | h2
      · exact ih.2 u h1
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
  · simp

private abbrev l1XCtxE := pairBitEnc (pairBitEnc natEnc nat2Enc)
  (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natEnc))

private noncomputable def ptmDftL1XFlat :
    PTM2 (pairBitEnc natEnc l1XCtxE) natListBitEnc
      (fun p => dftL1XFlat p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let stepE := pairBitEnc natEnc (pairBitEnc l1XCtxE natListBitEnc)
  let mJ1 := PTM2.fst natEnc (pairBitEnc l1XCtxE natListBitEnc)
  let mCS := PTM2.snd natEnc (pairBitEnc l1XCtxE natListBitEnc)
  let mC := mCS.comp (PTM2.fst l1XCtxE natListBitEnc)
  let mAcc := mCS.comp (PTM2.snd l1XCtxE natListBitEnc)
  let mR2 := (mC.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natListBitEnc refE))).comp
    (PTM2.fst natEnc nat2Enc)
  let mBK := (mC.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natListBitEnc refE))).comp
    (PTM2.snd natEnc nat2Enc)
  let mB := mBK.comp (PTM2.fst natEnc natEnc); let mK := mBK.comp (PTM2.snd natEnc natEnc)
  let mIn := (mC.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natListBitEnc refE))).comp
    (PTM2.fst natListBitEnc refE)
  let mOff := ((((mJ1.pair mR2).comp PTM2.natMul).pair mK).comp PTM2.natAdd).pair mB |>.comp PTM2.natMul
  let mChunk := (mIn.pair (mOff.pair mB)).comp ptmNatDropTake
  let mStep := (mAcc.pair mChunk).comp (PTM2.listAppend natEnc 0)
  let mCap : PTM2 l1XCtxE natEnc (fun c => fftCap c.2.2.1 c.2.2.2) :=
    ((PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natListBitEnc refE)).comp
      (PTM2.snd natListBitEnc refE)).comp ptmFftCap
  let mIter := ptmCountedIter l1XCtxE natListBitEnc
    (fun j₁ (c : (ℕ × (ℕ × ℕ)) × (List ℕ × (List ℕ × ℕ))) acc =>
      acc ++ (c.2.1.drop ((j₁ * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1)
    (fun c => fftCap c.2.2.1 c.2.2.2) mStep mCap
    ⟨9, 2, fun c => by
      set L := (l1XCtxE c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.2.1 c.2.2.2 ≤ 8 * ((refE c.2.2).length + 1) ^ 2 := fftCap_le_sq c.2.2.1 c.2.2.2
      have hsub : (refE c.2.2).length + 1 ≤ L := by simp only [L, l1XCtxE, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
    ⟨1, 1, fun c s0 i0 k _ => by
      have happ := natListBitEnc_append_len
        (countedIterFrom (fun j₁ (c : (ℕ × (ℕ × ℕ)) × (List ℕ × (List ℕ × ℕ))) acc =>
          acc ++ (c.2.1.drop ((j₁ * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1) c i0 k s0)
        ((c.2.1.drop (((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1)
      have hchunk : (natListBitEnc ((c.2.1.drop (((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1)).take c.1.2.1)).length ≤
          (natListBitEnc c.2.1).length := by
        have hsub : ∀ (xs : List ℕ) (a b : ℕ), (natListBitEnc ((xs.drop a).take b)).length ≤ (natListBitEnc xs).length := by
          intro xs a b
          have hd : ∀ (l : List ℕ) n, (natListBitEnc (l.drop n)).length ≤ (natListBitEnc l).length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons x xs ih =>
              intro n; cases n with
              | zero => simp
              | succ m =>
                simp only [List.drop_succ_cons, natListBitEnc, listBitEnc_cons_len]
                have := ih m; simp only [natListBitEnc] at this; omega
          have ht : ∀ (l : List ℕ) n, (natListBitEnc (l.take n)).length ≤ (natListBitEnc l).length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons x xs ih =>
              intro n; cases n with
              | zero => simp [natListBitEnc, listBitEnc]
              | succ m =>
                simp only [List.take_succ_cons, natListBitEnc, listBitEnc_cons_len]
                have := ih m; simp only [natListBitEnc] at this; omega
          exact le_trans (ht _ b) (hd xs a)
        exact hsub c.2.1 _ _
      have hin : (natListBitEnc c.2.1).length ≤ (l1XCtxE c).length + (natListBitEnc s0).length + 1 := by
        simp only [l1XCtxE, pairBitEnc_length]; omega
      simp only [one_mul, pow_one]; omega⟩
  let inE := pairBitEnc natEnc l1XCtxE
  exact (((PTM2.fst natEnc l1XCtxE).pair ((PTM2.snd natEnc l1XCtxE).pair (PTM2.listNil inE natEnc))).comp mIter).weaken
    (fun p => rfl)
attribute [irreducible] ptmDftL1XFlat

abbrev dftL1Ctx := ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (List ℕ × (List ℕ × ℕ))
abbrev dftL1CtxEnc : dftL1Ctx → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
    (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natEnc))

private lemma dftL1CtxEnc_parts (c : dftL1Ctx) :
    (natEnc c.1.1.1).length + (natEnc c.1.1.2.1).length + (natEnc c.1.2.1).length +
      (natEnc c.1.2.2.1).length + (natEnc c.1.2.2.2).length + (natListBitEnc c.2.1).length +
      (pairBitEnc natListBitEnc natEnc c.2.2).length ≤ (dftL1CtxEnc c).length := by
  simp only [dftL1CtxEnc, nat2Enc, pairBitEnc_length]; omega

/-- `PTM2` mirror of `rawDftL1Loop` (exact when `N, R₁, R₁ * w ≤ fftCap ref.1 ref.2`). -/
noncomputable def ptmDftL1Loop :
    PTM2 (pairBitEnc natEnc (pairBitEnc dftL1CtxEnc rawStateEnc)) rawStateEnc
      (fun q =>
        let c := q.2.1
        if q.1 ≤ fftCap c.2.2.1 c.2.2.2 then
          countedIter (fun k (ctx : dftL1Ctx) (s : RawState) =>
            let p := ctx.1.1.1; let R₁ := ctx.1.1.2.1; let R₂ := ctx.1.1.2.2
            let b := ctx.1.2.1; let w := ctx.1.2.2.1; let ω₁ := ctx.1.2.2.2
            let xFlat := dftL1XFlat R₁ R₂ b k ctx.2.1 ctx.2.2
            let yFlat := rangeFromCap s.1 (R₁ * w) ctx.2.2.1 ctx.2.2.2
            (s.1 + min (R₁ * w) (fftCap ctx.2.2.1 ctx.2.2.2),
              s.2 ++ [((8, [p, R₁, b, w, ω₁, 1]), xFlat ++ yFlat)]))
            c q.2.2 q.1
        else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let gE := pairBitEnc natEnc (pairBitEnc dftL1CtxEnc natEnc)
  have hCap : ∃ Cc dc, ∀ c : dftL1Ctx, fftCap c.2.2.1 c.2.2.2 + 1 ≤ Cc * ((dftL1CtxEnc c).length + 1) ^ dc :=
    ⟨9, 2, fun c => by
      set L := (dftL1CtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.2.1 c.2.2.2 ≤ 8 * ((refE c.2.2).length + 1) ^ 2 := fftCap_le_sq c.2.2.1 c.2.2.2
      have hsub : (refE c.2.2).length + 1 ≤ L := by simp only [L, dftL1CtxEnc, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
  have hGB : ∃ Cw dw_exp Cb db, ∀ (c : dftL1Ctx) (s0 : RawState) (i0 k : ℕ), i0 + k < fftCap c.2.2.1 c.2.2.2 →
      let nw := s0.1 + k * min (c.1.1.2.1 * c.1.2.2.1) (fftCap c.2.2.1 c.2.2.2)
      let g : RawGate := ((8, [c.1.1.1, c.1.1.2.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2, 1]),
        dftL1XFlat c.1.1.2.1 c.1.1.2.2 c.1.2.1 (i0 + k) c.2.1 c.2.2 ++
        rangeFromCap nw (c.1.1.2.1 * c.1.2.2.1) c.2.2.1 c.2.2.2)
      g.1.2.length ≤ 6 ∧ g.2.length ≤ Cw * ((dftL1CtxEnc c).length + 1) ^ dw_exp ∧
      (natEnc g.1.1).length ≤ Cb * ((dftL1CtxEnc c).length + (rawStateEnc s0).length + 1) ^ db ∧
      (∀ x ∈ g.1.2, (natEnc x).length ≤ Cb * ((dftL1CtxEnc c).length + (rawStateEnc s0).length + 1) ^ db) ∧
      (∀ w ∈ g.2, (natEnc w).length ≤ Cb * ((dftL1CtxEnc c).length + (rawStateEnc s0).length + 1) ^ db) :=
    ⟨16, 3, 40, 1, fun c s0 i0 k hk => by
      set Lc := (dftL1CtxEnc c).length + 1
      set L := (dftL1CtxEnc c).length + (rawStateEnc s0).length + 1
      have hLc1 : 1 ≤ Lc := Nat.succ_pos _
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hLcL : Lc ≤ L := by omega
      have hLc2 : Lc ^ 2 ≤ Lc ^ 3 := Nat.pow_le_pow_right hLc1 (show 2 ≤ 3 by omega)
      have hPars := dftL1CtxEnc_parts c
      have hLcDef : Lc = (dftL1CtxEnc c).length + 1 := rfl
      have hLDef : L = (dftL1CtxEnc c).length + (rawStateEnc s0).length + 1 := rfl
      have hRefLc : (pairBitEnc natListBitEnc natEnc c.2.2).length + 1 ≤ Lc := by linarith only [hPars, hLcDef]
      have hInLen : c.2.1.length ≤ Lc := by
        have h1 := listBitEnc_length_ge_two_mul natEnc c.2.1
        change 2 * c.2.1.length ≤ (natListBitEnc c.2.1).length at h1
        linarith only [h1, hPars, hLcDef]
      have hfcLc : fftCap c.2.2.1 c.2.2.2 ≤ 8 * Lc ^ 2 :=
        le_trans (fftCap_le_sq c.2.2.1 c.2.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRefLc 2))
      have hX := dftL1XFlat_len_mem c.1.1.2.1 c.1.1.2.2 c.1.2.1 (i0 + k) c.2.1 c.2.2
      have hS0 : (natEnc s0.1).length ≤ L := le_trans (natEnc_rawState_fst_le s0) (Nat.le_succ_of_le (Nat.le_add_left _ _))
      have h8 : (natEnc 8).length ≤ 8 := natEnc_length_le_self 8
      have h1 : (natEnc 1).length ≤ 1 := natEnc_length_le_self 1
      refine ⟨by simp, ?_, by simp only [pow_one]; linarith only [h8, hL1], ?_, ?_⟩
      · rw [List.length_append]
        have hYlen := rangeFromCap_len_le (s0.1 + k * min (c.1.1.2.1 * c.1.2.2.1) (fftCap c.2.2.1 c.2.2.2))
          (c.1.1.2.1 * c.1.2.2.1) c.2.2.1 c.2.2.2
        have hm1 : fftCap c.2.2.1 c.2.2.2 * c.2.1.length ≤ (8 * Lc ^ 2) * Lc := Nat.mul_le_mul hfcLc hInLen
        have hm2 : (8 * Lc ^ 2) * Lc = 8 * Lc ^ 3 := by ring
        linarith only [hX.1, hYlen, hm1, hm2, hfcLc, hLc2]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [pow_one]; linarith only [hPars, h1, hL1, hLDef])
      · intro w hw; rw [List.mem_append] at hw
        rcases hw with hw1 | hw2
        · have hmem := hX.2 w hw1
          have hl := natListBitEnc_mem_len_le hmem
          simp only [pow_one]; linarith only [hl, hPars, hLDef]
        · have hsw := @natEnc_step_wire_le s0.1 (c.1.1.2.1 * c.1.2.2.1) k c.2.2.1 c.2.2.2 w (rangeFromCap_mem_le hw2) (by linarith only [hk])
          simp only [pow_one]; linarith only [hsw, hS0, hRefLc, hLcL, hL1]⟩
  let mK := PTM2.fst natEnc (pairBitEnc dftL1CtxEnc natEnc)
  let mCN := PTM2.snd natEnc (pairBitEnc dftL1CtxEnc natEnc)
  let mC := mCN.comp (PTM2.fst dftL1CtxEnc natEnc)
  let mNW := mCN.comp (PTM2.snd dftL1CtxEnc natEnc)
  let mL := mC.comp (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
    (pairBitEnc natListBitEnc refE))
  let mR := mC.comp (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
    (pairBitEnc natListBitEnc refE))
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mP := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR1 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mBit := mB.comp (PTM2.fst natEnc nat2Enc)
  let mW := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mOm := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mIn := mR.comp (PTM2.fst natListBitEnc refE)
  let mRef := mR.comp (PTM2.snd natListBitEnc refE)
  let mParams := (mP.pair (mR1.pair (mBit.pair (mW.pair (mOm.pair (PTM2.const gE natEnc 1)))))).comp ptmList6
  let mXFlat := (mR1.pair ((mR2.pair (mBit.pair mK)).pair (mIn.pair mRef))).comp ptmDftL1XFlat
  let mYFlat := ((mNW.pair ((mR1.pair mW).comp PTM2.natMul)).pair mRef).comp ptmRangeCapped
  let mGate := ((PTM2.const gE natEnc 8).pair mParams).pair ((mXFlat.pair mYFlat).comp (PTM2.listAppend natEnc 0))
  let mCap : PTM2 dftL1CtxEnc natEnc (fun c => fftCap c.2.2.1 c.2.2.2) :=
    ((PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
      (pairBitEnc natListBitEnc refE)).comp (PTM2.snd natListBitEnc refE)).comp ptmFftCap
  let mDw : PTM2 dftL1CtxEnc natEnc (fun c => c.1.1.2.1 * c.1.2.2.1) :=
    let mL0 := PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
      (pairBitEnc natListBitEnc refE)
    let mR10 := ((mL0.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))).comp
      (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
    let mW0 := ((mL0.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))).comp
      (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
    (mR10.pair mW0).comp PTM2.natMul
  exact ptmSingleGateLoop dftL1CtxEnc (fun c => fftCap c.2.2.1 c.2.2.2)
    (fun c => c.1.1.2.1 * c.1.2.2.1)
    (fun k ctx nw =>
      ((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1, ctx.1.2.2.1, ctx.1.2.2.2, 1]),
        dftL1XFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1 k ctx.2.1 ctx.2.2 ++
        rangeFromCap nw (ctx.1.1.2.1 * ctx.1.2.2.1) ctx.2.2.1 ctx.2.2.2))
    mCap mDw mGate hCap hGB
attribute [irreducible] ptmDftL1Loop

lemma ptmDftL1Loop_eq (p R₁ R₂ b w ω₁ : ℕ) (inFull : List ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hN : N ≤ fftCap ref.1 ref.2) (hR1 : R₁ ≤ fftCap ref.1 ref.2) (hR1w : R₁ * w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter (fun k (ctx : dftL1Ctx) (st : RawState) =>
        let xFlat := dftL1XFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1 k ctx.2.1 ctx.2.2
        let yFlat := rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.2.1) ctx.2.2.1 ctx.2.2.2
        (st.1 + min (ctx.1.1.2.1 * ctx.1.2.2.1) (fftCap ctx.2.2.1 ctx.2.2.2),
          st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1, ctx.1.2.2.1, ctx.1.2.2.2, 1]), xFlat ++ yFlat)]))
        (((p, (R₁, R₂)), (b, (w, ω₁))), (inFull, ref)) s N
      else s) =
    rawDftL1Loop p R₁ R₂ b w ω₁ inFull s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [countedIter, ih (by omega), rawDftL1Loop]
    dsimp only
    rw [dftL1XFlat_eq R₁ R₂ b k inFull ref hR1, min_eq_left hR1w]
    unfold rangeFromCap; simp only [ite_eq_left hR1w]

/-! ## Section 3: `ptmTwiddleL2Loop`, `ptmDftContigLoop`, `ptmPointwiseMulLoop`, `ptmTwiddleL5bLoop` -/

abbrev twL2Ctx := ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (List ℕ × ℕ)
abbrev twL2CtxEnc : twL2Ctx → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
    (pairBitEnc natListBitEnc natEnc)

private lemma twL2CtxEnc_parts (c : twL2Ctx) :
    (natEnc c.1.1.1).length + (natEnc c.1.1.2.1).length + (natEnc c.1.1.2.2).length +
      (natEnc c.1.2.1).length + (natEnc c.1.2.2.1).length + (natEnc c.1.2.2.2).length +
      (pairBitEnc natListBitEnc natEnc c.2).length ≤ (twL2CtxEnc c).length := by
  simp only [twL2CtxEnc, nat2Enc, pairBitEnc_length]; omega

/-- `PTM2` mirror of `rawTwiddleL2Loop` (exact when `N, w ≤ fftCap ref.1 ref.2` and `1 ≤ p`). -/
noncomputable def ptmTwiddleL2Loop :
    PTM2 (pairBitEnc natEnc (pairBitEnc twL2CtxEnc rawStateEnc)) rawStateEnc
      (fun q =>
        let c := q.2.1
        if q.1 ≤ fftCap c.2.1 c.2.2 then
          countedIter (fun k (ctx : twL2Ctx) (s : RawState) =>
            let p := ctx.1.1.1; let R₁ := ctx.1.1.2.1; let R₂ := ctx.1.1.2.2
            let w := ctx.1.2.1; let ρVal := ctx.1.2.2.1; let base1 := ctx.1.2.2.2
            let k₁ := k / R₂; let j₂ := k % R₂
            let tw := min (natPowMod ρVal (k₁ * j₂) p) p
            let xFlat := rangeFromCap (base1 + (j₂ * R₁ + k₁) * w) w ctx.2.1 ctx.2.2
            let yFlat := rangeFromCap s.1 w ctx.2.1 ctx.2.2
            (s.1 + min w (fftCap ctx.2.1 ctx.2.2),
              s.2 ++ [((8, [p, 1, w, w, 1, tw]), xFlat ++ yFlat)]))
            c q.2.2 q.1
        else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let gE := pairBitEnc natEnc (pairBitEnc twL2CtxEnc natEnc)
  have hCap : ∃ Cc dc, ∀ c : twL2Ctx, fftCap c.2.1 c.2.2 + 1 ≤ Cc * ((twL2CtxEnc c).length + 1) ^ dc :=
    ⟨9, 2, fun c => by
      set L := (twL2CtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.1 c.2.2 ≤ 8 * ((refE c.2).length + 1) ^ 2 := fftCap_le_sq c.2.1 c.2.2
      have hsub : (refE c.2).length + 1 ≤ L := by simp only [L, twL2CtxEnc, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
  have hGB : ∃ Cw dw_exp Cb db, ∀ (c : twL2Ctx) (s0 : RawState) (i0 k : ℕ), i0 + k < fftCap c.2.1 c.2.2 →
      let nw := s0.1 + k * min c.1.2.1 (fftCap c.2.1 c.2.2)
      let k₁ := (i0 + k) / c.1.1.2.2; let j₂ := (i0 + k) % c.1.1.2.2
      let g : RawGate := ((8, [c.1.1.1, 1, c.1.2.1, c.1.2.1, 1,
          min (natPowMod c.1.2.2.1 (k₁ * j₂) c.1.1.1) c.1.1.1]),
        rangeFromCap (c.1.2.2.2 + (j₂ * c.1.1.2.1 + k₁) * c.1.2.1) c.1.2.1 c.2.1 c.2.2 ++
        rangeFromCap nw c.1.2.1 c.2.1 c.2.2)
      g.1.2.length ≤ 6 ∧ g.2.length ≤ Cw * ((twL2CtxEnc c).length + 1) ^ dw_exp ∧
      (natEnc g.1.1).length ≤ Cb * ((twL2CtxEnc c).length + (rawStateEnc s0).length + 1) ^ db ∧
      (∀ x ∈ g.1.2, (natEnc x).length ≤ Cb * ((twL2CtxEnc c).length + (rawStateEnc s0).length + 1) ^ db) ∧
      (∀ w ∈ g.2, (natEnc w).length ≤ Cb * ((twL2CtxEnc c).length + (rawStateEnc s0).length + 1) ^ db) :=
    ⟨16, 2, 40, 1, fun c s0 i0 k hk => by
      set Lc := (twL2CtxEnc c).length + 1
      set L := (twL2CtxEnc c).length + (rawStateEnc s0).length + 1
      have hLcL : Lc ≤ L := by omega
      have hPars := twL2CtxEnc_parts c
      have hLcDef : Lc = (twL2CtxEnc c).length + 1 := rfl
      have hLDef : L = (twL2CtxEnc c).length + (rawStateEnc s0).length + 1 := rfl
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hRefLc : (pairBitEnc natListBitEnc natEnc c.2).length + 1 ≤ Lc := by linarith only [hPars, hLcDef]
      have hfcLc : fftCap c.2.1 c.2.2 ≤ 8 * Lc ^ 2 :=
        le_trans (fftCap_le_sq c.2.1 c.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRefLc 2))
      have hcapB := natEnc_fftCap_le c.2.1 c.2.2
      have hS0 : (natEnc s0.1).length ≤ L := le_trans (natEnc_rawState_fst_le s0) (Nat.le_succ_of_le (Nat.le_add_left _ _))
      have h8 : (natEnc 8).length ≤ 8 := natEnc_length_le_self 8
      have h1 : (natEnc 1).length ≤ 1 := natEnc_length_le_self 1
      refine ⟨by simp, ?_, by simp only [pow_one]; linarith only [h8, hL1], ?_, ?_⟩
      · rw [List.length_append]
        have hx := rangeFromCap_len_le (c.1.2.2.2 + ((i0 + k) % c.1.1.2.2 * c.1.1.2.1 + (i0 + k) / c.1.1.2.2) * c.1.2.1)
          c.1.2.1 c.2.1 c.2.2
        have hy := rangeFromCap_len_le (s0.1 + k * min c.1.2.1 (fftCap c.2.1 c.2.2)) c.1.2.1 c.2.1 c.2.2
        linarith only [hx, hy, hfcLc]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [pow_one]; linarith only [hPars, hLDef]
        · simp only [pow_one]; linarith only [h1, hL1]
        · simp only [pow_one]; linarith only [hPars, hLDef]
        · simp only [pow_one]; linarith only [hPars, hLDef]
        · simp only [pow_one]; linarith only [h1, hL1]
        · have hm := natEnc_length_mono (Nat.min_le_right (natPowMod c.1.2.2.1 (((i0 + k) / c.1.1.2.2) * ((i0 + k) % c.1.1.2.2)) c.1.1.1) c.1.1.1)
          simp only [pow_one]; linarith only [hm, hPars, hLDef]
      · intro w hw; rw [List.mem_append] at hw
        rcases hw with hw1 | hw2
        · have hle := rangeFromCap_mem_le hw1
          have hdiv : (i0 + k) / c.1.1.2.2 ≤ fftCap c.2.1 c.2.2 := le_trans (Nat.div_le_self _ _) (by linarith only [hk])
          have hmod : (i0 + k) % c.1.1.2.2 ≤ fftCap c.2.1 c.2.2 := le_trans (Nat.mod_le _ _) (by linarith only [hk])
          have hm0 := natEnc_length_mono hle
          have hm1 := natEnc_length_add_le (c.1.2.2.2 + ((i0 + k) % c.1.1.2.2 * c.1.1.2.1 + (i0 + k) / c.1.1.2.2) * c.1.2.1) (fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le c.1.2.2.2 (((i0 + k) % c.1.1.2.2 * c.1.1.2.1 + (i0 + k) / c.1.1.2.2) * c.1.2.1)
          have hm3 := natEnc_length_mul_le ((i0 + k) % c.1.1.2.2 * c.1.1.2.1 + (i0 + k) / c.1.1.2.2) c.1.2.1
          have hm4 := natEnc_length_add_le ((i0 + k) % c.1.1.2.2 * c.1.1.2.1) ((i0 + k) / c.1.1.2.2)
          have hm5 := natEnc_length_mul_le ((i0 + k) % c.1.1.2.2) c.1.1.2.1
          have hdl := natEnc_length_mono hdiv; have hml := natEnc_length_mono hmod
          simp only [pow_one]
          have hm1' := le_trans hm1 (Nat.add_le_add_right (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)) 1)
          have hm2' := le_trans hm2 (Nat.add_le_add_right (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)) 1)
          have hm4' := le_trans hm4 (Nat.add_le_add_right (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)) 1)
          linarith only [hm0, hm1', hm2', hm3, hm4', hm5, hdl, hml, hcapB, hPars, hRefLc, hLcL, hLDef, hL1]
        · have hsw := @natEnc_step_wire_le s0.1 c.1.2.1 k c.2.1 c.2.2 w (rangeFromCap_mem_le hw2) (by linarith only [hk])
          simp only [pow_one]; linarith only [hsw, hS0, hRefLc, hLcL, hL1]⟩
  let mK := PTM2.fst natEnc (pairBitEnc twL2CtxEnc natEnc)
  let mCN := PTM2.snd natEnc (pairBitEnc twL2CtxEnc natEnc)
  let mC := mCN.comp (PTM2.fst twL2CtxEnc natEnc)
  let mNW := mCN.comp (PTM2.snd twL2CtxEnc natEnc)
  let mL := mC.comp (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE)
  let mRef := mC.comp (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE)
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mP := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR1 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mW := mB.comp (PTM2.fst natEnc nat2Enc)
  let mRho := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mBase := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mK1 := (mK.pair mR2).comp PTM2.natDiv
  let mJ2 := (mK.pair mR2).comp PTM2.natMod
  let mTw := (((mRho.pair (((mK1.pair mJ2).comp PTM2.natMul).pair mP)).comp PTM2.natPowMod).pair mP).comp ptmNatMin
  let mOff := ((((mJ2.pair mR1).comp PTM2.natMul).pair mK1).comp PTM2.natAdd).pair mW |>.comp PTM2.natMul
  let mXFlat := (((mBase.pair mOff).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mYFlat := ((mNW.pair mW).pair mRef).comp ptmRangeCapped
  let mParams := (mP.pair ((PTM2.const gE natEnc 1).pair (mW.pair (mW.pair ((PTM2.const gE natEnc 1).pair mTw))))).comp ptmList6
  let mGate := ((PTM2.const gE natEnc 8).pair mParams).pair ((mXFlat.pair mYFlat).comp (PTM2.listAppend natEnc 0))
  let mCap : PTM2 twL2CtxEnc natEnc (fun c => fftCap c.2.1 c.2.2) :=
    (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE).comp ptmFftCap
  let mDw : PTM2 twL2CtxEnc natEnc (fun c => c.1.2.1) :=
    ((PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE).comp
      (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))).comp (PTM2.fst natEnc nat2Enc)
  exact ptmSingleGateLoop twL2CtxEnc (fun c => fftCap c.2.1 c.2.2) (fun c => c.1.2.1)
    (fun k ctx nw =>
      let k₁ := k / ctx.1.1.2.2; let j₂ := k % ctx.1.1.2.2
      ((8, [ctx.1.1.1, 1, ctx.1.2.1, ctx.1.2.1, 1, min (natPowMod ctx.1.2.2.1 (k₁ * j₂) ctx.1.1.1) ctx.1.1.1]),
        rangeFromCap (ctx.1.2.2.2 + (j₂ * ctx.1.1.2.1 + k₁) * ctx.1.2.1) ctx.1.2.1 ctx.2.1 ctx.2.2 ++
        rangeFromCap nw ctx.1.2.1 ctx.2.1 ctx.2.2))
    mCap mDw mGate hCap hGB
attribute [irreducible] ptmTwiddleL2Loop

lemma ptmTwiddleL2Loop_eq (p R₁ R₂ w ρVal base1 : ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hp : 1 ≤ p) (hN : N ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter (fun k (ctx : twL2Ctx) (st : RawState) =>
        let k₁ := k / ctx.1.1.2.2; let j₂ := k % ctx.1.1.2.2
        ((st.1 + min ctx.1.2.1 (fftCap ctx.2.1 ctx.2.2),
          st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.2.1, ctx.1.2.1, 1,
            min (natPowMod ctx.1.2.2.1 (k₁ * j₂) ctx.1.1.1) ctx.1.1.1]),
            rangeFromCap (ctx.1.2.2.2 + (j₂ * ctx.1.1.2.1 + k₁) * ctx.1.2.1) ctx.1.2.1 ctx.2.1 ctx.2.2 ++
            rangeFromCap st.1 ctx.1.2.1 ctx.2.1 ctx.2.2)])))
        (((p, (R₁, R₂)), (w, (ρVal, base1))), ref) s N
      else s) =
    rawTwiddleL2Loop p R₁ R₂ w ρVal base1 s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [countedIter, ih (by omega), rawTwiddleL2Loop]
    dsimp only
    have htw : min (natPowMod ρVal (k / R₂ * (k % R₂)) p) p = natPowMod ρVal (k / R₂ * (k % R₂)) p := by
      rw [natPowMod_eq_pow_mod (by omega)]
      exact min_eq_left (le_of_lt (Nat.mod_lt _ (by omega)))
    rw [htw, min_eq_left hw]
    unfold rangeFromCap; simp only [ite_eq_left hw]

abbrev dftContigCtx := ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (List ℕ × ℕ)
abbrev dftContigCtxEnc : dftContigCtx → List Bool := twL2CtxEnc

/-- `PTM2` mirror of `rawDftContigLoop` (exact when `N, R₂ * w ≤ fftCap ref.1 ref.2`). -/
noncomputable def ptmDftContigLoop :
    PTM2 (pairBitEnc natEnc (pairBitEnc dftContigCtxEnc rawStateEnc)) rawStateEnc
      (fun q =>
        let c := q.2.1
        if q.1 ≤ fftCap c.2.1 c.2.2 then
          countedIter (fun k (ctx : dftContigCtx) (s : RawState) =>
            let p := ctx.1.1.1; let R₂ := ctx.1.1.2.1; let w := ctx.1.1.2.2
            let ω := ctx.1.2.1; let sc := ctx.1.2.2.1; let baseIn := ctx.1.2.2.2
            let xFlat := rangeFromCap (baseIn + k * (R₂ * w)) (R₂ * w) ctx.2.1 ctx.2.2
            let yFlat := rangeFromCap s.1 (R₂ * w) ctx.2.1 ctx.2.2
            (s.1 + min (R₂ * w) (fftCap ctx.2.1 ctx.2.2),
              s.2 ++ [((8, [p, R₂, w, w, ω, sc]), xFlat ++ yFlat)]))
            c q.2.2 q.1
        else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let gE := pairBitEnc natEnc (pairBitEnc dftContigCtxEnc natEnc)
  have hCap : ∃ Cc dc, ∀ c : dftContigCtx, fftCap c.2.1 c.2.2 + 1 ≤ Cc * ((dftContigCtxEnc c).length + 1) ^ dc :=
    ⟨9, 2, fun c => by
      set L := (dftContigCtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.1 c.2.2 ≤ 8 * ((refE c.2).length + 1) ^ 2 := fftCap_le_sq c.2.1 c.2.2
      have hsub : (refE c.2).length + 1 ≤ L := by simp only [L, dftContigCtxEnc, twL2CtxEnc, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
  have hGB : ∃ Cw dw_exp Cb db, ∀ (c : dftContigCtx) (s0 : RawState) (i0 k : ℕ), i0 + k < fftCap c.2.1 c.2.2 →
      let nw := s0.1 + k * min (c.1.1.2.1 * c.1.1.2.2) (fftCap c.2.1 c.2.2)
      let g : RawGate := ((8, [c.1.1.1, c.1.1.2.1, c.1.1.2.2, c.1.1.2.2, c.1.2.1, c.1.2.2.1]),
        rangeFromCap (c.1.2.2.2 + (i0 + k) * (c.1.1.2.1 * c.1.1.2.2)) (c.1.1.2.1 * c.1.1.2.2) c.2.1 c.2.2 ++
        rangeFromCap nw (c.1.1.2.1 * c.1.1.2.2) c.2.1 c.2.2)
      g.1.2.length ≤ 6 ∧ g.2.length ≤ Cw * ((dftContigCtxEnc c).length + 1) ^ dw_exp ∧
      (natEnc g.1.1).length ≤ Cb * ((dftContigCtxEnc c).length + (rawStateEnc s0).length + 1) ^ db ∧
      (∀ x ∈ g.1.2, (natEnc x).length ≤ Cb * ((dftContigCtxEnc c).length + (rawStateEnc s0).length + 1) ^ db) ∧
      (∀ w ∈ g.2, (natEnc w).length ≤ Cb * ((dftContigCtxEnc c).length + (rawStateEnc s0).length + 1) ^ db) :=
    ⟨16, 2, 40, 1, fun c s0 i0 k hk => by
      set Lc := (dftContigCtxEnc c).length + 1
      set L := (dftContigCtxEnc c).length + (rawStateEnc s0).length + 1
      have hLcL : Lc ≤ L := by omega
      have hPars := twL2CtxEnc_parts c
      have hLcDef : Lc = (twL2CtxEnc c).length + 1 := rfl
      have hLDef : L = (twL2CtxEnc c).length + (rawStateEnc s0).length + 1 := rfl
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hRefLc : (pairBitEnc natListBitEnc natEnc c.2).length + 1 ≤ Lc := by linarith only [hPars, hLcDef]
      have hfcLc : fftCap c.2.1 c.2.2 ≤ 8 * Lc ^ 2 :=
        le_trans (fftCap_le_sq c.2.1 c.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRefLc 2))
      have hcapB := natEnc_fftCap_le c.2.1 c.2.2
      have hS0 : (natEnc s0.1).length ≤ L := le_trans (natEnc_rawState_fst_le s0) (Nat.le_succ_of_le (Nat.le_add_left _ _))
      have h8 : (natEnc 8).length ≤ 8 := natEnc_length_le_self 8
      refine ⟨by simp, ?_, by simp only [pow_one]; linarith only [h8, hL1], ?_, ?_⟩
      · rw [List.length_append]
        have hx := rangeFromCap_len_le (c.1.2.2.2 + (i0 + k) * (c.1.1.2.1 * c.1.1.2.2)) (c.1.1.2.1 * c.1.1.2.2) c.2.1 c.2.2
        have hy := rangeFromCap_len_le (s0.1 + k * min (c.1.1.2.1 * c.1.1.2.2) (fftCap c.2.1 c.2.2)) (c.1.1.2.1 * c.1.1.2.2) c.2.1 c.2.2
        linarith only [hx, hy, hfcLc]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [pow_one]; linarith only [hPars, hLDef])
      · intro w hw; rw [List.mem_append] at hw
        rcases hw with hw1 | hw2
        · have hle := rangeFromCap_mem_le hw1
          have hm0 := natEnc_length_mono hle
          have hm1 := natEnc_length_add_le (c.1.2.2.2 + (i0 + k) * (c.1.1.2.1 * c.1.1.2.2)) (fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le c.1.2.2.2 ((i0 + k) * (c.1.1.2.1 * c.1.1.2.2))
          have hm3 := natEnc_length_mul_le (i0 + k) (c.1.1.2.1 * c.1.1.2.2)
          have hm4 := natEnc_length_mul_le c.1.1.2.1 c.1.1.2.2
          have hik := natEnc_length_mono (show i0 + k ≤ fftCap c.2.1 c.2.2 by linarith only [hk])
          have hm1' := le_trans hm1 (Nat.add_le_add_right (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)) 1)
          have hm2' := le_trans hm2 (Nat.add_le_add_right (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)) 1)
          simp only [pow_one]
          linarith only [hm0, hm1', hm2', hm3, hm4, hik, hcapB, hPars, hRefLc, hLcL, hLDef, hL1]
        · have hsw := @natEnc_step_wire_le s0.1 (c.1.1.2.1 * c.1.1.2.2) k c.2.1 c.2.2 w (rangeFromCap_mem_le hw2) (by linarith only [hk])
          simp only [pow_one]; linarith only [hsw, hS0, hRefLc, hLcL, hL1]⟩
  let mK := PTM2.fst natEnc (pairBitEnc dftContigCtxEnc natEnc)
  let mCN := PTM2.snd natEnc (pairBitEnc dftContigCtxEnc natEnc)
  let mC := mCN.comp (PTM2.fst dftContigCtxEnc natEnc)
  let mNW := mCN.comp (PTM2.snd dftContigCtxEnc natEnc)
  let mL := mC.comp (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE)
  let mRef := mC.comp (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE)
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mP := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mW := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mOm := mB.comp (PTM2.fst natEnc nat2Enc)
  let mSc := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mBase := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mR2W := (mR2.pair mW).comp PTM2.natMul
  let mXFlat := (((mBase.pair ((mK.pair mR2W).comp PTM2.natMul)).comp PTM2.natAdd).pair mR2W).pair mRef |>.comp ptmRangeCapped
  let mYFlat := ((mNW.pair mR2W).pair mRef).comp ptmRangeCapped
  let mParams := (mP.pair (mR2.pair (mW.pair (mW.pair (mOm.pair mSc))))).comp ptmList6
  let mGate := ((PTM2.const gE natEnc 8).pair mParams).pair ((mXFlat.pair mYFlat).comp (PTM2.listAppend natEnc 0))
  let mCap : PTM2 dftContigCtxEnc natEnc (fun c => fftCap c.2.1 c.2.2) :=
    (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE).comp ptmFftCap
  let mDw : PTM2 dftContigCtxEnc natEnc (fun c => c.1.1.2.1 * c.1.1.2.2) :=
    let mA0 := (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) refE).comp
      (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
    (((mA0.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)).pair
      ((mA0.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc))).comp PTM2.natMul
  exact ptmSingleGateLoop dftContigCtxEnc (fun c => fftCap c.2.1 c.2.2)
    (fun c => c.1.1.2.1 * c.1.1.2.2)
    (fun k ctx nw =>
      ((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
        rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
        rangeFromCap nw (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2))
    mCap mDw mGate hCap hGB
attribute [irreducible] ptmDftContigLoop

lemma ptmDftContigLoop_eq (p R₂ w ω sc baseIn : ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hN : N ≤ fftCap ref.1 ref.2) (hR2w : R₂ * w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter (fun k (ctx : dftContigCtx) (st : RawState) =>
        (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
          st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
            rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
            rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
        (((p, (R₂, w)), (ω, (sc, baseIn))), ref) s N
      else s) =
    rawDftContigLoop p R₂ w ω sc baseIn s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [countedIter, ih (by omega), rawDftContigLoop]; dsimp only
    rw [min_eq_left hR2w]; unfold rangeFromCap; simp only [ite_eq_left hR2w]


end PrimeDirichletTM2.TM2.SubexpLeastPrime
