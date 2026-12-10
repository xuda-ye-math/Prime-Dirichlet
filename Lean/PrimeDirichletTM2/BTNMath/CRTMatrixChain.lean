import PrimeDirichletTM2.BTNMath.CircuitIR
import PrimeDirichletTM2.BTNMath.CRTMatrixChainError
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Lemma 6 (`lem:matrix-chain`) — CRT Block-Grouped `2 × 2` Matrix Chain

Formalizes the finalized Lemma 6 of `Paper/main.tex`:
1. `2 × 2` complex matrix embedding `Φ(u + i v)` and reverse-ordered block products modulo `q`.
2. Contiguous block partitioning (`chunkSteps`) into `B = ⌈K / b⌉` blocks of size `≤ b`.
3. `attachCRTMatrixChain` attaching `B` `GateKind.matrixBlockStep q blk` gates and two boundary
   gates over linear modulus precision `P_lin := C_1 * r * M + B * (1 + Nat.clog 2 q) + 2`, with
   exact edge count `|E(G_0)| + K + 2 * B + 2` and normalized max degree `≤ max 3 (max Δ(G_0) (b + 2))`.
4. Exact unreduced contraction identity + no-wrap bound into `ZMod (2 ^ P_lin)` so reducing
   `contraction.val % q` recovers `Z_β mod q` exactly.
5. Signed Chinese Remainder Theorem recovery for `Z_β ∈ (-2^(P - 1), 2^(P - 1))` from pairwise
   coprime moduli `q_1, …, q_{L_q}` with `∏ q_i > 2 ^ P`.
6. Deterministic half-upward tie-breaking rounding error (`|u_t - 2^{P_0} Re(w_t)| ≤ 5/8`,
   `|v_t - 2^{P_0} Im(w_t)| ≤ 5/8`, `‖ŵ_t - w_t‖ < 2^{-P_0}`), telescoping product error, signed
   numerator magnitude bound `|Z_β| < 2^{P - 2}`, and total sum error `≤ 2^{-P_1}`.
-/

namespace PrimeDirichletTM2.BTNMath

open scoped BigOperators

/-! ## Section 1: `2 × 2` Complex Matrix Embedding & Reverse-Ordered Block Product -/

/-- Map `false ↦ 0`, `true ↦ 1` in `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] lemma boolToFin2_false : boolToFin2 false = 0 := rfl
@[simp] lemma boolToFin2_true : boolToFin2 true = 1 := rfl

/-- Multiplicative `2 × 2` matrix embedding `Φ(a + i b) = [[a, -b], [b, a]]` over any ring `R`. -/
def complexMat2 {R : Type*} [Ring R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, -b; b, a]

lemma complexMat2_mul {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    complexMat2 a₁ b₁ * complexMat2 a₂ b₂ =
      complexMat2 (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma complexMat2_one {R : Type*} [Ring R] : complexMat2 (1 : R) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat2]

lemma complexMat2_complex_mul (z₁ z₂ : ℂ) :
    complexMat2 z₁.re z₁.im * complexMat2 z₂.re z₂.im =
      complexMat2 (z₁ * z₂).re (z₁ * z₂).im := by
  rw [complexMat2_mul]; simp [Complex.mul_re, Complex.mul_im]

/-- Reverse-ordered matrix product over `ℤ` for integer steps `A_t(b)`. -/
def matChainProdRevInt (A : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℤ)
    (wires : List ℕ) (w : ℕ → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  match wires with
  | [] => 1
  | _ => (List.range wires.length).foldl
      (fun acc t => A t (w (wires.getD t 0)) * acc) 1

/-- Construct a `MatrixChainStepSpec` from a site wire `wire`, scaling `P₀`, and rounded integer
coordinates `(u, v)` modulo `q`: `0 ↦ 2^{P₀} I₂ mod q`, `1 ↦ Φ(u + i v) mod q`. -/
def MatrixChainStepSpec.ofComplexIntMod (q wire P₀ : ℕ) (u v : ℤ) : MatrixChainStepSpec where
  wire := wire
  u00 := (2 ^ P₀) % q
  u01 := 0
  u10 := 0
  u11 := (2 ^ P₀) % q
  v00 := (u : ZMod q).val
  v01 := ((-v : ℤ) : ZMod q).val
  v10 := (v : ZMod q).val
  v11 := (u : ZMod q).val

/-- The `2 × 2` matrix over `ZMod q` selected by `st` on Boolean bit `b`. -/
def MatrixChainStepSpec.toMatMod (q : ℕ) (st : MatrixChainStepSpec) (b : Bool) :
    Matrix (Fin 2) (Fin 2) (ZMod q) :=
  if !b then
    !![(st.u00 : ZMod q), (st.u01 : ZMod q); (st.u10 : ZMod q), (st.u11 : ZMod q)]
  else
    !![(st.v00 : ZMod q), (st.v01 : ZMod q); (st.v10 : ZMod q), (st.v11 : ZMod q)]

lemma MatrixChainStepSpec.ofComplexIntMod_toMatMod {q : ℕ} (hq : 0 < q)
    (wire P₀ : ℕ) (u v : ℤ) (b : Bool) :
    (MatrixChainStepSpec.ofComplexIntMod q wire P₀ u v).toMatMod q b =
      if !b then complexMat2 ((2 ^ P₀ : ℕ) : ZMod q) 0
      else complexMat2 (u : ZMod q) (v : ZMod q) := by
  let : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  cases b with
  | false =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MatrixChainStepSpec.toMatMod, MatrixChainStepSpec.ofComplexIntMod,
        complexMat2, ZMod.natCast_mod]
  | true =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MatrixChainStepSpec.toMatMod, MatrixChainStepSpec.ofComplexIntMod,
        complexMat2]

/-- Reverse-ordered product `∏^← A_t(x_t) mod q` over `ZMod q`:
for `steps = [s_0, …, s_{k-1}]`, equals `A_{k-1}(x_{k-1}) * ⋯ * A_0(x_0)`. -/
def matChainProdRevMod (q : ℕ) : List MatrixChainStepSpec → (ℕ → Bool) →
    Matrix (Fin 2) (Fin 2) (ZMod q)
  | [], _ => 1
  | st :: rest, w => matChainProdRevMod q rest w * st.toMatMod q (w st.wire)

lemma matChainProdRevMod_append (q : ℕ) (l₁ l₂ : List MatrixChainStepSpec) (w : ℕ → Bool) :
    matChainProdRevMod q (l₁ ++ l₂) w =
      matChainProdRevMod q l₂ w * matChainProdRevMod q l₁ w := by
  induction l₁ with
  | nil => simp [matChainProdRevMod]
  | cons st rest ih =>
    simp only [List.cons_append, matChainProdRevMod, ih, Matrix.mul_assoc]

lemma matrixBlockProdMod_cast (q : ℕ) (steps : List MatrixChainStepSpec)
    (w : ℕ → Bool) :
    let m := matrixBlockProdMod q steps (steps.map (fun st => w st.wire))
    !![(m.1 : ZMod q), (m.2.1 : ZMod q); (m.2.2.1 : ZMod q), (m.2.2.2 : ZMod q)] =
      matChainProdRevMod q steps w := by
  induction steps with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matrixBlockProdMod, matChainProdRevMod, ZMod.natCast_mod]
  | cons st rest ih =>
    simp only [List.map_cons, matrixBlockProdMod, matChainProdRevMod]
    rw [← ih]
    set m := matrixBlockProdMod q rest (rest.map (fun st => w st.wire))
    cases hbit : w st.wire <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [mat2MulMod, MatrixChainStepSpec.toMatMod, Matrix.mul_apply,
          Fin.sum_univ_two, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul])

lemma matrixBlockEntryMod_cast (q : ℕ) (steps : List MatrixChainStepSpec)
    (w : ℕ → Bool) (sIn sOut : Bool) :
    (matrixBlockEntryMod q steps (steps.map (fun st => w st.wire)) sIn sOut : ZMod q) =
      matChainProdRevMod q steps w (boolToFin2 sOut) (boolToFin2 sIn) := by
  have hm := matrixBlockProdMod_cast q steps w
  have hpt := congrFun (congrFun hm (boolToFin2 sOut)) (boolToFin2 sIn)
  cases sOut <;> cases sIn <;> simpa [matrixBlockEntryMod, boolToFin2] using hpt

lemma matrixBlockEntryMod_eq_val {q : ℕ} (hq : 0 < q) (steps : List MatrixChainStepSpec)
    (w : ℕ → Bool) (sIn sOut : Bool) :
    matrixBlockEntryMod q steps (steps.map (fun st => w st.wire)) sIn sOut =
      (matChainProdRevMod q steps w (boolToFin2 sOut) (boolToFin2 sIn)).val := by
  let : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hlt := matrixBlockEntryMod_lt hq steps (steps.map (fun st => w st.wire)) sIn sOut
  rw [← matrixBlockEntryMod_cast q steps w sIn sOut, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma evalGate_matrixBlockStep_eq (P_lin q : ℕ) (blk : List MatrixChainStepSpec)
    (bits : List Bool) (hlen : bits.length = blk.length) (sIn sOut : Bool) :
    evalGate P_lin (.matrixBlockStep q blk) (bits ++ [sIn, sOut]) =
      (matrixBlockEntryMod q blk bits sIn sOut : ZMod (2 ^ P_lin)) := by
  simp only [evalGate, List.length_append, List.length_cons, List.length_nil, hlen, ↓reduceIte]
  rw [List.drop_left' hlen, List.take_left' hlen]

/-- Complex product identity: the reverse-ordered product of `Φ(c_t)` equals `Φ(∏ c_t)`. -/
lemma complexMat2_prod_eq_ofComplex (cs : List ℂ) :
    (cs.foldl (fun acc c => complexMat2 c.re c.im * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      complexMat2 cs.prod.re cs.prod.im := by
  have hgen : ∀ (l : List ℂ) (z : ℂ),
      l.foldl (fun acc c => complexMat2 c.re c.im * acc) (complexMat2 z.re z.im) =
        complexMat2 (l.prod * z).re (l.prod * z).im := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons a as ih =>
      intro z
      simp only [List.foldl_cons, List.prod_cons]
      rw [complexMat2_complex_mul, ih (a * z), mul_comm (as.prod) (a * z), mul_assoc, mul_comm z as.prod]
      ring_nf
  have h1 := hgen cs 1
  simpa [complexMat2_one] using h1

/-- Integer-scaled complex product modulo `q`: for `steps` built via `ofComplexIntMod q _ P₀ u_t v_t`,
`matChainProdRevMod q steps w` equals `complexMat2` of the scaled Gaussian integer product modulo `q`. -/
def scaledGaussianProd (P₀ : ℕ) (us vs : List ℤ) (bits : List Bool) : ℤ × ℤ :=
  match us, vs, bits with
  | u :: ur, v :: vr, b :: br =>
    let (a, c) := scaledGaussianProd P₀ ur vr br
    if !b then ((2 ^ P₀ : ℤ) * a, (2 ^ P₀ : ℤ) * c)
    else (a * u - c * v, a * v + c * u)
  | _, _, _ => (1, 0)

lemma matChainProdRevMod_ofComplexIntMod {q : ℕ} (hq : 0 < q) (P₀ : ℕ)
    (wires : List ℕ) (us vs : List ℤ) (hu : us.length = wires.length) (hv : vs.length = wires.length)
    (w : ℕ → Bool) :
    let steps := (List.range wires.length).attach.map (fun ⟨t, ht⟩ =>
      have ht' : t < wires.length := List.mem_range.mp ht
      MatrixChainStepSpec.ofComplexIntMod q (wires[t]'ht') P₀ (us[t]'(by omega)) (vs[t]'(by omega)))
    let gp := scaledGaussianProd P₀ us vs (wires.map w)
    matChainProdRevMod q steps w = complexMat2 (gp.1 : ZMod q) (gp.2 : ZMod q) := by
  induction wires generalizing us vs with
  | nil =>
    cases us with
    | cons _ _ => simp at hu
    | nil =>
      cases vs with
      | cons _ _ => simp at hv
      | nil => simp [matChainProdRevMod, scaledGaussianProd, complexMat2_one]
  | cons wire wr ih =>
    cases us with
    | nil => simp at hu
    | cons u ur =>
      cases vs with
      | nil => simp at hv
      | cons v vr =>
        have hur : ur.length = wr.length := by simpa using hu
        have hvr : vr.length = wr.length := by simpa using hv
        have hsteps :
            ((List.range (wire :: wr).length).attach.map (fun ⟨t, ht⟩ =>
              have ht' : t < (wire :: wr).length := List.mem_range.mp ht
              MatrixChainStepSpec.ofComplexIntMod q ((wire :: wr)[t]'ht') P₀
                ((u :: ur)[t]'(by omega)) ((v :: vr)[t]'(by omega)))) =
            MatrixChainStepSpec.ofComplexIntMod q wire P₀ u v ::
            ((List.range wr.length).attach.map (fun ⟨t, ht⟩ =>
              have ht' : t < wr.length := List.mem_range.mp ht
              MatrixChainStepSpec.ofComplexIntMod q (wr[t]'ht') P₀
                (ur[t]'(by omega)) (vr[t]'(by omega)))) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            cases i with
            | zero => simp
            | succ k => simp
        dsimp only
        rw [hsteps, matChainProdRevMod, ih ur vr hur hvr]
        rw [MatrixChainStepSpec.ofComplexIntMod_toMatMod hq]
        simp only [List.map_cons, scaledGaussianProd, MatrixChainStepSpec.ofComplexIntMod]
        rcases Bool.eq_false_or_eq_true (w wire) with hbit | hbit <;>
          (simp only [hbit, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte];
           rw [complexMat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat2] <;> ring)

/-! ## Section 2: Contiguous Block Partitioning (`chunkSteps`) -/

/-- Partition `steps` into contiguous blocks of size at most `b` (`1 ≤ b`). -/
def chunkSteps (b : ℕ) (hb : 1 ≤ b) (steps : List MatrixChainStepSpec) :
    List (List MatrixChainStepSpec) :=
  if steps.length = 0 then []
  else steps.take b :: chunkSteps b hb (steps.drop b)
termination_by steps.length
decreasing_by
  simp only [List.length_drop]
  omega

lemma chunkSteps_flatten (b : ℕ) (hb : 1 ≤ b) (steps : List MatrixChainStepSpec) :
    (chunkSteps b hb steps).flatten = steps := by
  induction hn : steps.length using Nat.strongRecOn generalizing steps with
  | ind n ih =>
    unfold chunkSteps
    split_ifs with h
    · exact (List.eq_nil_of_length_eq_zero h).symm
    · simp only [List.flatten_cons]
      have hdrop : (steps.drop b).length < n := by simp; omega
      rw [ih (steps.drop b).length hdrop (steps.drop b) rfl, List.take_append_drop]

lemma chunkSteps_block_length_le (b : ℕ) (hb : 1 ≤ b) (steps : List MatrixChainStepSpec) :
    ∀ blk ∈ chunkSteps b hb steps, blk.length ≤ b := by
  induction hn : steps.length using Nat.strongRecOn generalizing steps with
  | ind n ih =>
    unfold chunkSteps
    split_ifs with h
    · intro _ hmem; cases hmem
    · intro blk hmem
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact List.length_take_le b steps
      · exact ih (steps.drop b).length (by simp; omega) (steps.drop b) rfl blk htail

lemma chunkSteps_sum_length (b : ℕ) (hb : 1 ≤ b) (steps : List MatrixChainStepSpec) :
    ((chunkSteps b hb steps).map List.length).sum = steps.length := by
  rw [← List.length_flatten, chunkSteps_flatten]

lemma chunkSteps_length_le (b : ℕ) (hb : 1 ≤ b) (steps : List MatrixChainStepSpec) :
    (chunkSteps b hb steps).length ≤ (steps.length + b - 1) / b := by
  induction hn : steps.length using Nat.strongRecOn generalizing steps with
  | ind n ih =>
    subst hn
    unfold chunkSteps
    split_ifs with h
    · simp
    · simp only [List.length_cons]
      have hrec := ih (steps.drop b).length (by simp; omega) (steps.drop b) rfl
      simp only [List.length_drop] at hrec
      by_cases hle : steps.length ≤ b
      · have h0 : steps.length - b = 0 := Nat.sub_eq_zero_of_le hle
        rw [h0] at hrec
        have hdiv0 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
        have hdiv1 : 1 ≤ (steps.length + b - 1) / b := Nat.div_pos (by omega) (by omega)
        omega
      · have heq : steps.length + b - 1 = (steps.length - b + b - 1) + b := by omega
        rw [heq, Nat.add_div_right _ (by omega)]
        omega

lemma chunkSteps_wires (b : ℕ) (hb : 1 ≤ b) (steps : List MatrixChainStepSpec) {n : ℕ}
    (hW : ∀ st ∈ steps, st.wire < n) :
    ∀ blk ∈ chunkSteps b hb steps, ∀ st ∈ blk, st.wire < n := by
  intro blk hblk st hst
  exact hW st (by rw [← chunkSteps_flatten b hb steps]; exact List.mem_flatten.mpr ⟨blk, hblk, hst⟩)

/-! ## Section 3: CRT Block-Grouped Matrix Chain Attachment (`attachCRTMatrixChain`) -/

/-- **Lemma 6 (`lem:matrix-chain`, CRT block-grouped attachment)**:
given a base `CircuitDesc` `D`, prime modulus `q`, block partition `blocks` of `K` matrix sites,
row selector `β : Bool` (`false` = Re, `true` = Im), and linear bit-precision `P_lin`, allocates
`B + 1` state wires `ξ_0, …, ξ_B` (where `B = blocks.length`) and attaches:
- `startGate` fixing `ξ_0 = false` (`0`),
- `B` `GateKind.matrixBlockStep q blk` gates on `blk.map (·.wire) ++ [ξ_j, ξ_{j+1}]`,
- `endGate` fixing `ξ_B = β`. -/
def attachCRTMatrixChain (D : CircuitDesc) (q : ℕ) (blocks : List (List MatrixChainStepSpec))
    (hWires : ∀ blk ∈ blocks, ∀ st ∈ blk, st.wire < D.nWires)
    (β : Bool) (P_lin : ℕ) : CircuitDesc :=
  let B := blocks.length
  let startGate : GateSpec := ⟨.chainBoundary 1 0, [D.nWires]⟩
  let blockGates : List GateSpec :=
    (List.range B).attach.map (fun ⟨j, hj⟩ =>
      have hjB : j < B := List.mem_range.mp hj
      let blk := blocks[j]'hjB
      ⟨.matrixBlockStep q blk, blk.map (·.wire) ++ [D.nWires + j, D.nWires + j + 1]⟩)
  let endGate : GateSpec :=
    ⟨.chainBoundary (if β then 0 else 1) (if β then 1 else 0), [D.nWires + B]⟩
  { P := P_lin
    nWires := D.nWires + (B + 1)
    gates := D.gates ++ (startGate :: (blockGates ++ [endGate]))
    hArity := by
      intro g hg
      rw [List.mem_append] at hg
      rcases hg with hD | hnew
      · exact D.hArity g hD
      · rw [List.mem_cons, List.mem_append, List.mem_singleton] at hnew
        rcases hnew with rfl | hblk | rfl
        · rfl
        · rcases List.mem_map.mp hblk with ⟨⟨j, hj⟩, _, rfl⟩
          simp [GateKind.arity]
        · rfl
    hBounds := by
      intro g hg w hw
      rw [List.mem_append] at hg
      rcases hg with hD | hnew
      · exact lt_of_lt_of_le (D.hBounds g hD w hw) (Nat.le_add_right _ _)
      · rw [List.mem_cons, List.mem_append, List.mem_singleton] at hnew
        rcases hnew with rfl | hblk | rfl
        · simp only [startGate, List.mem_singleton] at hw; omega
        · rcases List.mem_map.mp hblk with ⟨⟨j, hj⟩, _, rfl⟩
          have hjB : j < B := List.mem_range.mp hj
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with ⟨st, hst, rfl⟩ | rfl | rfl
          · exact lt_of_lt_of_le (hWires _ (List.getElem_mem hjB) st hst) (Nat.le_add_right _ _)
          · omega
          · omega
        · simp only [endGate, List.mem_singleton] at hw; omega }

lemma attachCRTMatrixChain_edgeCount (D : CircuitDesc) (q : ℕ)
    (blocks : List (List MatrixChainStepSpec))
    (hWires : ∀ blk ∈ blocks, ∀ st ∈ blk, st.wire < D.nWires) (β : Bool) (P_lin : ℕ) :
    (attachCRTMatrixChain D q blocks hWires β P_lin).edgeCount =
      D.edgeCount + (blocks.map List.length).sum + 2 * blocks.length + 2 := by
  unfold attachCRTMatrixChain CircuitDesc.edgeCount
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, List.length_cons, List.length_nil]
  have hblk :
      (((List.range blocks.length).attach.map (fun ⟨j, hj⟩ =>
        (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj)),
          (blocks[j]'(List.mem_range.mp hj)).map (fun st : MatrixChainStepSpec => st.wire) ++
            [D.nWires + j, D.nWires + j + 1]⟩ : GateSpec))).map (fun g => g.wires.length)).sum =
      (blocks.map List.length).sum + 2 * blocks.length := by
    have hmap :
        (((List.range blocks.length).attach.map (fun ⟨j, hj⟩ =>
          (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj)),
            (blocks[j]'(List.mem_range.mp hj)).map (fun st : MatrixChainStepSpec => st.wire) ++
              [D.nWires + j, D.nWires + j + 1]⟩ : GateSpec))).map (fun g => g.wires.length)) =
        blocks.map (fun blk => blk.length + 2) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [hmap]
    clear hmap hWires
    induction blocks with
    | nil => simp
    | cons blk rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hD : (D.gates.map (fun g => g.wires.length)).sum = D.edgeCount := rfl
  rw [hblk, hD]; omega

private lemma foldl_max_le_of_forall {α : Type*} (l : List α) (f : α → ℕ) (a B : ℕ)
    (ha : a ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max a (f x)) (max_le ha (hl x (List.mem_cons_self ..)))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

lemma attachCRTMatrixChain_maxGateArity_le (D : CircuitDesc) (q : ℕ)
    (blocks : List (List MatrixChainStepSpec))
    (hWires : ∀ blk ∈ blocks, ∀ st ∈ blk, st.wire < D.nWires) (β : Bool) (P_lin b : ℕ)
    (hBlk : ∀ blk ∈ blocks, blk.length ≤ b) :
    (attachCRTMatrixChain D q blocks hWires β P_lin).maxGateArity ≤
      max D.maxGateArity (b + 2) := by
  unfold attachCRTMatrixChain CircuitDesc.maxGateArity
  rw [List.foldl_append]
  apply foldl_max_le_of_forall
  · exact le_max_left _ _
  · intro g hg
    rw [List.mem_cons, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hblk | rfl
    · simp only [List.length_cons, List.length_nil]; omega
    · rcases List.mem_map.mp hblk with ⟨⟨j, hj⟩, _, rfl⟩
      have hlen := hBlk _ (List.getElem_mem (List.mem_range.mp hj))
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      exact le_trans (by omega : (blocks[j]'(List.mem_range.mp hj)).length + 2 ≤ b + 2)
        (le_max_right _ _)
    · simp only [List.length_cons, List.length_nil]; omega

lemma attachCRTMatrixChain_allWiresUsed (D : CircuitDesc) (q : ℕ)
    (blocks : List (List MatrixChainStepSpec))
    (hWires : ∀ blk ∈ blocks, ∀ st ∈ blk, st.wire < D.nWires) (β : Bool) (P_lin : ℕ)
    (hCov : D.AllWiresUsed) :
    (attachCRTMatrixChain D q blocks hWires β P_lin).AllWiresUsed := by
  intro w hw
  change w < D.nWires + (blocks.length + 1) at hw
  unfold attachCRTMatrixChain CircuitDesc.wireFanout
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  by_cases hlt : w < D.nWires
  · have hD := hCov w hlt
    unfold CircuitDesc.wireFanout at hD; omega
  · by_cases hw0 : w = D.nWires
    · subst hw0; simp; omega
    · by_cases hwB : w = D.nWires + blocks.length
      · subst hwB; simp; omega
      · have hj : w - D.nWires < blocks.length := by omega
        have hmem :
            (⟨.matrixBlockStep q (blocks[w - D.nWires]'hj),
              (blocks[w - D.nWires]'hj).map MatrixChainStepSpec.wire ++ [D.nWires + (w - D.nWires), D.nWires + (w - D.nWires) + 1]⟩ :
              GateSpec) ∈
            (List.range blocks.length).attach.map (fun ⟨j, hj'⟩ =>
              (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj')),
                (blocks[j]'(List.mem_range.mp hj')).map MatrixChainStepSpec.wire ++ [D.nWires + j, D.nWires + j + 1]⟩ :
                  GateSpec)) :=
          List.mem_map.mpr ⟨⟨w - D.nWires, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩
        have hcnt_pos : 1 ≤ ((blocks[w - D.nWires]'hj).map MatrixChainStepSpec.wire ++
            [D.nWires + (w - D.nWires), D.nWires + (w - D.nWires) + 1]).count w := by
          apply List.count_pos_iff.mpr
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          right; left; omega
        have hle_sum :
            ((blocks[w - D.nWires]'hj).map MatrixChainStepSpec.wire ++
              [D.nWires + (w - D.nWires), D.nWires + (w - D.nWires) + 1]).count w ≤
            (((List.range blocks.length).attach.map (fun ⟨j, hj'⟩ =>
              (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj')),
                (blocks[j]'(List.mem_range.mp hj')).map (fun st : MatrixChainStepSpec => st.wire) ++ [D.nWires + j, D.nWires + j + 1]⟩ :
                  GateSpec))).map (fun g => g.wires.count w)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        change 1 ≤ (D.gates.map (fun g => g.wires.count w)).sum +
          ([D.nWires].count w +
            ((((List.range blocks.length).attach.map (fun ⟨j, hj'⟩ =>
              (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj')),
                (blocks[j]'(List.mem_range.mp hj')).map (fun st : MatrixChainStepSpec => st.wire) ++ [D.nWires + j, D.nWires + j + 1]⟩ :
                  GateSpec))).map (fun g => g.wires.count w)).sum +
            ([D.nWires + blocks.length].count w + 0)))
        omega

/-- Combined size & degree theorem after `normalizeFanout` for `chunkSteps b hb steps`. -/
theorem attachCRTMatrixChain_normalizeFanout_bounds (D : CircuitDesc) (q : ℕ)
    (steps : List MatrixChainStepSpec) (b : ℕ) (hb : 1 ≤ b)
    (hWires : ∀ st ∈ steps, st.wire < D.nWires) (β : Bool) (P_lin : ℕ) :
    let blocks := chunkSteps b hb steps
    let D' := attachCRTMatrixChain D q blocks (chunkSteps_wires b hb steps hWires) β P_lin
    D'.normalizeFanout.edgeCount ≤
      3 * (D.edgeCount + steps.length + 2 * ((steps.length + b - 1) / b) + 2) ∧
    (D'.normalizeFanout.toConcreteBTN).maxDegree ≤ max 3 (max D.maxGateArity (b + 2)) := by
  intro blocks D'
  constructor
  · have h1 : D'.normalizeFanout.edgeCount ≤ 3 * D'.edgeCount := D'.normalizeFanout_edgeCount_le
    have h2 : D'.edgeCount = D.edgeCount + (blocks.map List.length).sum + 2 * blocks.length + 2 :=
      attachCRTMatrixChain_edgeCount D q blocks (chunkSteps_wires b hb steps hWires) β P_lin
    have h3 : (blocks.map List.length).sum = steps.length := chunkSteps_sum_length b hb steps
    have h4 : blocks.length ≤ (steps.length + b - 1) / b := chunkSteps_length_le b hb steps
    omega
  · have h1 : (D'.normalizeFanout.toConcreteBTN).maxDegree ≤ max 3 D'.maxGateArity :=
      D'.normalizeFanout_maxDegree_le
    have h2 : D'.maxGateArity ≤ max D.maxGateArity (b + 2) :=
      attachCRTMatrixChain_maxGateArity_le D q blocks (chunkSteps_wires b hb steps hWires)
        β P_lin b (chunkSteps_block_length_le b hb steps)
    exact le_trans h1 (max_le_max_left 3 h2)

/-! ## Section 4: Exact Algebraic Contraction Identity & No-Wrap Bound -/

/-- Support `D` of an indicator base circuit `D_0`: all wire assignments satisfying every base gate. -/
def baseSupport (D : CircuitDesc) : Finset (Fin D.nWires → Bool) :=
  Finset.univ.filter (fun w => ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g))

/-- Extend a finite wire assignment `w : Fin D.nWires → Bool` by `false` outside `D.nWires`. -/
def extendWire (D : CircuitDesc) (w : Fin D.nWires → Bool) (i : ℕ) : Bool :=
  if h : i < D.nWires then w ⟨i, h⟩ else false

/-- Exact unreduced nonnegative integer contraction sum `Z_unred^{(q, β)} ∈ ℕ` of
`attachCRTMatrixChain D q blocks hWires β P_lin`. -/
def unredContractionNat (D : CircuitDesc) (q : ℕ) (blocks : List (List MatrixChainStepSpec))
    (β : Bool) : ℕ :=
  ∑ w ∈ baseSupport D,
    ∑ ξ : Fin (blocks.length + 1) → Bool,
      if ξ 0 = false ∧ ξ (Fin.last blocks.length) = β then
        ∏ j : Fin blocks.length,
          matrixBlockEntryMod q (blocks.get j)
            ((blocks.get j).map (fun st => extendWire D w st.wire))
            (ξ j.castSucc) (ξ j.succ)
      else 0

/-- Helper: number of state vectors `ξ : Fin (B + 1) → Bool` with fixed endpoints `ξ 0 = a` and
`ξ B = b` is at most `2 ^ (B - 1)`. -/
private lemma card_stateVectors_fixed_endpoints (B : ℕ) (a b : Bool) :
    (Finset.univ.filter (fun ξ : Fin (B + 1) → Bool => ξ 0 = a ∧ ξ (Fin.last B) = b)).card ≤
      2 ^ (B - 1) := by
  cases B with
  | zero =>
    have hle : (Finset.univ.filter (fun ξ : Fin 1 → Bool => ξ 0 = a ∧ ξ (Fin.last 0) = b)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro f hf g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
      funext i; fin_cases i; exact hf.1.trans hg.1.symm
    simpa using hle
  | succ m =>
    -- Map `ξ` injectively to its interior coordinates `i : Fin m ↦ ξ i.succ.castSucc`.
    let proj : (Fin (m + 2) → Bool) → (Fin m → Bool) := fun ξ i => ξ i.succ.castSucc
    have hinj : Set.InjOn proj
        ↑(Finset.univ.filter (fun ξ : Fin (m + 2) → Bool => ξ 0 = a ∧ ξ (Fin.last (m + 1)) = b)) := by
      intro f hf g hg hfg
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
      funext i
      by_cases h0 : i = 0
      · subst h0; exact hf.1.trans hg.1.symm
      · by_cases hL : i = Fin.last (m + 1)
        · subst hL; exact hf.2.trans hg.2.symm
        · have h0v : i.val ≠ 0 := Fin.val_ne_of_ne h0
          have hLv : i.val ≠ m + 1 := Fin.val_ne_of_ne hL
          have hi_lt : i.val - 1 < m := by omega
          have hpt := congrFun hfg ⟨i.val - 1, hi_lt⟩
          have heq : (⟨i.val - 1, hi_lt⟩ : Fin m).succ.castSucc = i := Fin.ext (by simp; omega)
          dsimp only [proj] at hpt
          rwa [heq] at hpt
    have hcard := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard

/-- Exact unreduced contraction upper bound:
`Z_unred^{(q, β)} ≤ |D| · 2^{B - 1} · q^B`. -/
theorem unredContractionNat_le (D : CircuitDesc) {q : ℕ} (hq : 0 < q)
    (blocks : List (List MatrixChainStepSpec)) (β : Bool) :
    unredContractionNat D q blocks β ≤
      (baseSupport D).card * 2 ^ (blocks.length - 1) * q ^ blocks.length := by
  unfold unredContractionNat
  calc ∑ w ∈ baseSupport D,
        ∑ ξ : Fin (blocks.length + 1) → Bool,
          (if ξ 0 = false ∧ ξ (Fin.last blocks.length) = β then
            ∏ j : Fin blocks.length,
              matrixBlockEntryMod q (blocks.get j)
                ((blocks.get j).map (fun st => extendWire D w st.wire))
                (ξ j.castSucc) (ξ j.succ)
          else 0)
      ≤ ∑ _w ∈ baseSupport D, (2 ^ (blocks.length - 1) * q ^ blocks.length) := by
        apply Finset.sum_le_sum; intro w _
        rw [← Finset.sum_filter]
        calc ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin (blocks.length + 1) → Bool =>
                ξ 0 = false ∧ ξ (Fin.last blocks.length) = β),
              ∏ j : Fin blocks.length,
                matrixBlockEntryMod q (blocks.get j)
                  ((blocks.get j).map (fun st => extendWire D w st.wire))
                  (ξ j.castSucc) (ξ j.succ)
            ≤ ∑ _ξ ∈ Finset.univ.filter (fun ξ : Fin (blocks.length + 1) → Bool =>
                ξ 0 = false ∧ ξ (Fin.last blocks.length) = β), q ^ blocks.length := by
              apply Finset.sum_le_sum; intro ξ _
              calc ∏ j : Fin blocks.length,
                    matrixBlockEntryMod q (blocks.get j)
                      ((blocks.get j).map (fun st => extendWire D w st.wire))
                      (ξ j.castSucc) (ξ j.succ)
                  ≤ ∏ _j : Fin blocks.length, q :=
                    Finset.prod_le_prod (fun j _ => le_of_lt (matrixBlockEntryMod_lt hq _ _ _ _))
                _ = q ^ blocks.length := by simp
          _ = (Finset.univ.filter (fun ξ : Fin (blocks.length + 1) → Bool =>
                ξ 0 = false ∧ ξ (Fin.last blocks.length) = β)).card * q ^ blocks.length := by
              simp
          _ ≤ 2 ^ (blocks.length - 1) * q ^ blocks.length :=
              Nat.mul_le_mul_right _ (card_stateVectors_fixed_endpoints blocks.length false β)
    _ = (baseSupport D).card * 2 ^ (blocks.length - 1) * q ^ blocks.length := by
        simp [Nat.mul_assoc]

/-- Linear precision no-wrap bound matching Paper Lemma 6:
`P_lin := C_1 * r * M + B * (1 + Nat.clog 2 q) + 2` guarantees `|D| · 2^{B - 1} · q^B < 2^{P_lin}`. -/
theorem linear_precision_no_wrap {cardD C_1 r M B q P_lin : ℕ}
    (hcard : cardD ≤ 2 ^ (C_1 * r * M))
    (hPlin : C_1 * r * M + B * (1 + Nat.clog 2 q) + 2 ≤ P_lin) :
    cardD * 2 ^ (B - 1) * q ^ B < 2 ^ P_lin := by
  have hq_le : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by decide) q
  have h2B : 2 ^ (B - 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (Nat.sub_le B 1)
  have hpow : cardD * 2 ^ (B - 1) * q ^ B ≤ 2 ^ (C_1 * r * M + B * (1 + Nat.clog 2 q)) := by
    calc cardD * 2 ^ (B - 1) * q ^ B
        ≤ 2 ^ (C_1 * r * M) * 2 ^ B * (2 ^ Nat.clog 2 q) ^ B :=
          Nat.mul_le_mul (Nat.mul_le_mul hcard h2B) (Nat.pow_le_pow_left hq_le B)
      _ = 2 ^ (C_1 * r * M) * (2 ^ B * 2 ^ (Nat.clog 2 q * B)) := by
          rw [← pow_mul, Nat.mul_assoc]
      _ = 2 ^ (C_1 * r * M + (B + Nat.clog 2 q * B)) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (C_1 * r * M + B * (1 + Nat.clog 2 q)) := by congr 1; ring
  exact lt_of_le_of_lt hpow (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Algebraic matrix-block state summation identity modulo `q`:
summing the product of block entries over intermediate states `ξ_0, …, ξ_B` with `ξ_0 = α` and
`ξ_B = β` recovers `(matChainProdRevMod q blocks.flatten w) (boolToFin2 β) (boolToFin2 α)`. -/
lemma matBlock_sum_states_mod_q (q : ℕ)
    (blocks : List (List MatrixChainStepSpec)) (w : ℕ → Bool) (α β : Bool) :
    ((∑ ξ : Fin (blocks.length + 1) → Bool,
        if ξ 0 = α ∧ ξ (Fin.last blocks.length) = β then
          ∏ j : Fin blocks.length,
            matrixBlockEntryMod q (blocks.get j)
              ((blocks.get j).map (fun st => w st.wire))
              (ξ j.castSucc) (ξ j.succ)
        else 0 : ℕ) : ZMod q) =
      matChainProdRevMod q blocks.flatten w (boolToFin2 β) (boolToFin2 α) := by
  induction blocks generalizing α with
  | nil =>
    simp only [List.length_nil, List.flatten_nil, matChainProdRevMod, Finset.univ_eq_empty,
      Finset.prod_empty, Nat.cast_sum]
    have hsum :
        (∑ ξ : Fin 1 → Bool, (((if ξ 0 = α ∧ ξ (Fin.last 0) = β then 1 else 0 : ℕ) : ZMod q))) =
        ∑ b : Bool, (if b = α ∧ b = β then (1 : ZMod q) else 0) := by
      refine Finset.sum_bij (fun ξ _ => ξ 0) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f _ g _ h; funext i; fin_cases i; exact h
      · intro b _; exact ⟨fun _ => b, Finset.mem_univ _, rfl⟩
      · intro ξ _
        have h0 : ξ (Fin.last 0) = ξ 0 := rfl
        rw [h0]; split_ifs <;> simp
    rw [hsum, Fintype.sum_bool]
    cases α <;> cases β <;> simp [boolToFin2]
  | cons blk rest ih =>
    let equiv : (Fin (rest.length + 2) → Bool) ≃ Bool × (Fin (rest.length + 1) → Bool) :=
      { toFun := fun ξ => (ξ 0, fun i => ξ i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ξ => by funext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, t⟩ => by ext <;> rfl }
    dsimp only [List.length_cons]
    rw [Nat.cast_sum, ← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (t : Fin (rest.length + 1) → Bool),
        ((if equiv.symm (b, t) 0 = α ∧ equiv.symm (b, t) (Fin.last (rest.length + 1)) = β then
            ∏ j : Fin (rest.length + 1),
              matrixBlockEntryMod q ((blk :: rest).get j)
                (((blk :: rest).get j).map (fun st => w st.wire))
                (equiv.symm (b, t) j.castSucc) (equiv.symm (b, t) j.succ)
          else 0 : ℕ) : ZMod q) =
        (if b = α then (1 : ZMod q) else 0) *
        (matChainProdRevMod q blk w (boolToFin2 (t 0)) (boolToFin2 b) *
          ((if t (Fin.last rest.length) = β then
              ∏ j : Fin rest.length,
                matrixBlockEntryMod q (rest.get j)
                  ((rest.get j).map (fun st => w st.wire))
                  (t j.castSucc) (t j.succ)
            else 0 : ℕ) : ZMod q)) := by
      intro b t
      have hlast : equiv.symm (b, t) (Fin.last (rest.length + 1)) = t (Fin.last rest.length) := by
        dsimp only [equiv, Equiv.coe_fn_symm_mk]
        rw [← Fin.succ_last, Fin.cons_succ]
      have h0 : equiv.symm (b, t) 0 = b := rfl
      by_cases hb : b = α <;> by_cases ht : t (Fin.last rest.length) = β
      · rw [h0, hlast, ite_eq_left ⟨hb, ht⟩, ite_eq_left hb, ite_eq_left ht, one_mul,
          Fin.prod_univ_succ, Nat.cast_mul]
        congr 1
        subst hb
        simpa [equiv, List.get_eq_getElem] using matrixBlockEntryMod_cast q blk w b (t 0)
      · rw [h0, hlast]; simp [hb, ht]
      · rw [h0, hlast]; simp [hb, ht]
      · rw [h0, hlast]; simp [hb, ht]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hcollapse :
        (∑ b : Bool, (if b = α then (1 : ZMod q) else 0) *
          ∑ t : Fin (rest.length + 1) → Bool,
            matChainProdRevMod q blk w (boolToFin2 (t 0)) (boolToFin2 b) *
              ((if t (Fin.last rest.length) = β then
                  ∏ j : Fin rest.length,
                    matrixBlockEntryMod q (rest.get j)
                      ((rest.get j).map (fun st => w st.wire))
                      (t j.castSucc) (t j.succ)
                else 0 : ℕ) : ZMod q)) =
        ∑ t : Fin (rest.length + 1) → Bool,
          matChainProdRevMod q blk w (boolToFin2 (t 0)) (boolToFin2 α) *
            ((if t (Fin.last rest.length) = β then
                ∏ j : Fin rest.length,
                  matrixBlockEntryMod q (rest.get j)
                    ((rest.get j).map (fun st => w st.wire))
                    (t j.castSucc) (t j.succ)
              else 0 : ℕ) : ZMod q) := by
      rw [Fintype.sum_bool]; cases α <;> simp
    rw [hcollapse]
    have hpart :
        (∑ t : Fin (rest.length + 1) → Bool,
          matChainProdRevMod q blk w (boolToFin2 (t 0)) (boolToFin2 α) *
            ((if t (Fin.last rest.length) = β then
                ∏ j : Fin rest.length,
                  matrixBlockEntryMod q (rest.get j)
                    ((rest.get j).map (fun st => w st.wire))
                    (t j.castSucc) (t j.succ)
              else 0 : ℕ) : ZMod q)) =
        ∑ γ : Bool,
          matChainProdRevMod q blk w (boolToFin2 γ) (boolToFin2 α) *
            ((∑ t : Fin (rest.length + 1) → Bool,
              if t 0 = γ ∧ t (Fin.last rest.length) = β then
                ∏ j : Fin rest.length,
                  matrixBlockEntryMod q (rest.get j)
                    ((rest.get j).map (fun st => w st.wire))
                    (t j.castSucc) (t j.succ)
              else 0 : ℕ) : ZMod q) := by
      simp_rw [Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Fintype.sum_bool]
      cases h0 : t 0 <;> simp
    rw [hpart]
    simp_rw [ih, List.flatten_cons, matChainProdRevMod_append, Matrix.mul_apply,
      Fin.sum_univ_two, Fintype.sum_bool, boolToFin2_false, boolToFin2_true]
    ring

/-- Reducing `unredContractionNat` modulo `q` recovers the exact matrix-chain sum modulo `q`. -/
theorem unredContractionNat_mod_q (D : CircuitDesc) (q : ℕ)
    (blocks : List (List MatrixChainStepSpec)) (β : Bool) :
    (unredContractionNat D q blocks β : ZMod q) =
      ∑ w ∈ baseSupport D,
        matChainProdRevMod q blocks.flatten (extendWire D w) (boolToFin2 β) 0 := by
  unfold unredContractionNat
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl; intro w _
  exact matBlock_sum_states_mod_q q blocks (extendWire D w) false β

/-- Exact contraction of `attachCRTMatrixChain` in `ZMod (2 ^ P_lin)` equals the cast of
`unredContractionNat`. -/
theorem attachCRTMatrixChain_contraction_eq_natCast (D : CircuitDesc) (q : ℕ)
    (blocks : List (List MatrixChainStepSpec))
    (hWires : ∀ blk ∈ blocks, ∀ st ∈ blk, st.wire < D.nWires)
    (β : Bool) (P_lin : ℕ) (hInd : D.IsIndicator) (hCov : D.AllWiresUsed) :
    ((attachCRTMatrixChain D q blocks hWires β P_lin).toConcreteBTN).contraction =
      (unredContractionNat D q blocks β : ZMod (2 ^ P_lin)) := by
  set D' := attachCRTMatrixChain D q blocks hWires β P_lin
  rw [D'.contraction_eq_wire_sum (attachCRTMatrixChain_allWiresUsed D q blocks hWires β P_lin hCov)]
  unfold CircuitDesc.evalWireSum unredContractionNat
  -- Split `w' : Fin (D.nWires + (B + 1)) → Bool` into `(w, ξ)`.
  let B := blocks.length
  let equiv : (Fin D'.nWires → Bool) ≃ (Fin D.nWires → Bool) × (Fin (B + 1) → Bool) :=
    { toFun := fun w' =>
        (fun i => w' ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩,
         fun j => w' ⟨D.nWires + j.val, by change D.nWires + j.val < D.nWires + (B + 1); omega⟩)
      invFun := fun p i =>
        if h : i.val < D.nWires then p.1 ⟨i.val, h⟩
        else p.2 ⟨i.val - D.nWires, by have := i.isLt; change i.val < D.nWires + (B + 1) at this; omega⟩
      left_inv := fun w' => by
        funext i; dsimp only
        split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨w, ξ⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (D.nWires + i.val < D.nWires) := by omega
          simp [hnot] }
  rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
  -- Evaluate the gate product on `equiv.symm (w, ξ)`.
  have hterm : ∀ (w : Fin D.nWires → Bool) (ξ : Fin (B + 1) → Bool),
      (∏ g : Fin D'.gates.length, evalGate D'.P (D'.gates.get g).kind (D'.readGate (equiv.symm (w, ξ)) g)) =
      (if w ∈ baseSupport D then (1 : ZMod (2 ^ P_lin)) else 0) *
      ((if ξ 0 = false ∧ ξ (Fin.last B) = β then
          ∏ j : Fin B,
            matrixBlockEntryMod q (blocks.get j)
              ((blocks.get j).map (fun st => extendWire D w st.wire))
              (ξ j.castSucc) (ξ j.succ)
        else 0 : ℕ) : ZMod (2 ^ P_lin)) := by
    intro w ξ
    set w' := equiv.symm (w, ξ)
    have hw'_base : ∀ (i : ℕ) (hi : i < D.nWires),
        w' ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩ = w ⟨i, hi⟩ := by
      intro i hi; simp [w', equiv, hi]
    have hw'_state : ∀ (j : ℕ) (hj : j < B + 1),
        w' ⟨D.nWires + j, by change D.nWires + j < D.nWires + (B + 1); omega⟩ = ξ ⟨j, hj⟩ := by
      intro j hj
      have hnot : ¬ (D.nWires + j < D.nWires) := by omega
      simp [w', equiv, hnot]
    have hlen_gates : D'.gates.length = D.gates.length + (1 + B + 1) := by
      simp [D', attachCRTMatrixChain, B]; omega
    -- Split product over `D.gates` and the `1 + B + 1` new gates.
    let gEquiv : Fin D'.gates.length ≃
        Fin D.gates.length ⊕ (Unit ⊕ Fin B ⊕ Unit) :=
      { toFun := fun g =>
          if h1 : g.val < D.gates.length then Sum.inl ⟨g.val, h1⟩
          else if h2 : g.val = D.gates.length then Sum.inr (Sum.inl ())
          else if h3 : g.val < D.gates.length + 1 + B then
            Sum.inr (Sum.inr (Sum.inl ⟨g.val - (D.gates.length + 1), by omega⟩))
          else Sum.inr (Sum.inr (Sum.inr ()))
        invFun := fun x =>
          match x with
          | Sum.inl g => ⟨g.val, by omega⟩
          | Sum.inr (Sum.inl ()) => ⟨D.gates.length, by omega⟩
          | Sum.inr (Sum.inr (Sum.inl j)) => ⟨D.gates.length + 1 + j.val, by omega⟩
          | Sum.inr (Sum.inr (Sum.inr ())) => ⟨D.gates.length + 1 + B, by omega⟩
        left_inv := fun g => by
          apply Fin.ext; dsimp only
          split_ifs <;> dsimp only <;> omega
        right_inv := fun x => by
          rcases x with g | ⟨⟨⟩ | j | ⟨⟩⟩
          · simp [g.isLt]
          · simp
          · have h1 : ¬ (D.gates.length + 1 + j.val < D.gates.length) := by omega
            have h2 : ¬ (D.gates.length + 1 + j.val = D.gates.length) := by omega
            have h3 : D.gates.length + 1 + j.val < D.gates.length + 1 + B := by omega
            simp [h1, h2, h3]
          · have h1 : ¬ (D.gates.length + 1 + B < D.gates.length) := by omega
            have h2 : ¬ (D.gates.length + 1 + B = D.gates.length) := by omega
            have h3 : ¬ (D.gates.length + 1 + B < D.gates.length + 1 + B) := by omega
            simp [h1, h2] }
    rw [← Equiv.prod_comp gEquiv.symm]
    simp only [Fintype.prod_sum_type, Fintype.prod_unique]
    -- Part 1: Base indicator gates.
    have hbase :
        (∏ g : Fin D.gates.length,
          evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inl g))).kind
            (D'.readGate w' (gEquiv.symm (Sum.inl g)))) =
        if w ∈ baseSupport D then (1 : ZMod (2 ^ P_lin)) else 0 := by
      have hgate : ∀ g : Fin D.gates.length,
          evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inl g))).kind
            (D'.readGate w' (gEquiv.symm (Sum.inl g))) =
          if gatePred (D.gates.get g).kind (D.readGate w g) then (1 : ZMod (2 ^ P_lin)) else 0 := by
        intro g
        have hget : D'.gates.get (gEquiv.symm (Sum.inl g)) = D.gates.get g := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          dsimp only [D', attachCRTMatrixChain, gEquiv]
          exact List.getElem_append_left g.isLt
        have hread : D'.readGate w' (gEquiv.symm (Sum.inl g)) = D.readGate w g := by
          rw [CircuitDesc.readGate_eq_map, CircuitDesc.readGate_eq_map, hget]
          apply List.map_congr_left; intro idx hidx
          have hi : idx < D.nWires := D.hBounds (D.gates.get g) (List.get_mem _ _) idx hidx
          have hi' : idx < D'.nWires := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
          simp only [dite_eq_left hi, dite_eq_left hi']
          exact hw'_base idx hi
        rw [hget, hread]
        exact evalGate_eq_ite_of_isIndicator (hInd (D.gates.get g) (List.get_mem _ _)) _
      simp_rw [hgate]
      by_cases hmem : w ∈ baseSupport D
      · rw [ite_eq_left hmem]
        simp only [baseSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact Finset.prod_eq_one (fun g _ => ite_eq_left (hmem g))
      · rw [ite_eq_right hmem]
        simp only [baseSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hmem
        rcases hmem with ⟨g, hg⟩
        exact Finset.prod_eq_zero (Finset.mem_univ g) (ite_eq_right hg)
    -- Part 2: Start boundary gate `ξ 0 = false`.
    have hstart :
        evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inr (Sum.inl ())))).kind
          (D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inl ())))) =
        if ξ 0 = false then (1 : ZMod (2 ^ P_lin)) else 0 := by
      have hget : D'.gates.get (gEquiv.symm (Sum.inr (Sum.inl ()))) =
          ⟨.chainBoundary 1 0, [D.nWires]⟩ := by
        change (D.gates ++ (⟨.chainBoundary 1 0, [D.nWires]⟩ :: _))[D.gates.length]'(by simp) = _
        rw [List.getElem_append_right (le_refl _)]
        simp
      have hread : D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inl ()))) = [ξ 0] := by
        rw [CircuitDesc.readGate_eq_map, hget]
        have hlt : D.nWires < D'.nWires := by change D.nWires < D.nWires + (B + 1); omega
        simp only [List.map_cons, List.map_nil, dite_eq_left hlt]
        have := hw'_state 0 (by omega)
        simpa using this
      rw [hget, hread]
      cases h0 : ξ 0 <;> simp [evalGate, D', attachCRTMatrixChain] <;>
        first | exact Nat.cast_zero | exact Nat.cast_one
    -- Part 3: End boundary gate `ξ B = β`.
    have hend :
        evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inr (Sum.inr (Sum.inr ()))))).kind
          (D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inr (Sum.inr ()))))) =
        if ξ (Fin.last B) = β then (1 : ZMod (2 ^ P_lin)) else 0 := by
      have hget : D'.gates.get (gEquiv.symm (Sum.inr (Sum.inr (Sum.inr ())))) =
          ⟨.chainBoundary (if β then 0 else 1) (if β then 1 else 0), [D.nWires + B]⟩ := by
        change (D.gates ++ (⟨.chainBoundary 1 0, [D.nWires]⟩ ::
          (((List.range B).attach.map (fun ⟨j, hj⟩ =>
            (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj)),
              (blocks[j]'(List.mem_range.mp hj)).map (fun st : MatrixChainStepSpec => st.wire) ++
                [D.nWires + j, D.nWires + j + 1]⟩ : GateSpec))) ++
            [⟨.chainBoundary (if β then 0 else 1) (if β then 1 else 0), [D.nWires + B]⟩])))[D.gates.length + 1 + B]'(by simp [B]; omega) = _
        rw [List.getElem_append_right (by omega)]
        have hsub : D.gates.length + 1 + B - D.gates.length = B + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]
        simp
      have hread : D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inr (Sum.inr ())))) = [ξ (Fin.last B)] := by
        rw [CircuitDesc.readGate_eq_map, hget]
        have hlt : D.nWires + B < D'.nWires := by change D.nWires + B < D.nWires + (B + 1); omega
        simp only [List.map_cons, List.map_nil, dite_eq_left hlt]
        congr 1; exact hw'_state B (by omega)
      rw [hget, hread]
      cases hL : ξ (Fin.last B) <;> cases β <;> simp [evalGate, D', attachCRTMatrixChain] <;>
        first | exact Nat.cast_zero | exact Nat.cast_one
    -- Part 4: Block gates `j : Fin B`.
    have hblocks :
        (∏ j : Fin B,
          evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inr (Sum.inr (Sum.inl j))))).kind
            (D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inr (Sum.inl j)))))) =
        ((∏ j : Fin B,
          matrixBlockEntryMod q (blocks.get j)
            ((blocks.get j).map (fun st => extendWire D w st.wire))
            (ξ j.castSucc) (ξ j.succ) : ℕ) : ZMod (2 ^ P_lin)) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl; intro j _
      have hget : D'.gates.get (gEquiv.symm (Sum.inr (Sum.inr (Sum.inl j)))) =
          ⟨.matrixBlockStep q (blocks.get j),
            (blocks.get j).map (·.wire) ++ [D.nWires + j.val, D.nWires + j.val + 1]⟩ := by
        change (D.gates ++ (⟨.chainBoundary 1 0, [D.nWires]⟩ ::
          (((List.range B).attach.map (fun ⟨j, hj⟩ =>
            (⟨.matrixBlockStep q (blocks[j]'(List.mem_range.mp hj)),
              (blocks[j]'(List.mem_range.mp hj)).map (fun st : MatrixChainStepSpec => st.wire) ++
                [D.nWires + j, D.nWires + j + 1]⟩ : GateSpec))) ++
            [⟨.chainBoundary (if β then 0 else 1) (if β then 1 else 0), [D.nWires + B]⟩])))[D.gates.length + 1 + j.val]'(by simp [B]; omega) = _
        rw [List.getElem_append_right (by omega)]
        have hsub : D.gates.length + 1 + j.val - D.gates.length = j.val + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [j.isLt])]
        simp
      have hread : D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inr (Sum.inl j)))) =
          (blocks.get j).map (fun st => extendWire D w st.wire) ++ [ξ j.castSucc, ξ j.succ] := by
        rw [CircuitDesc.readGate_eq_map, hget]
        simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
        have hlt1 : D.nWires + j.val < D'.nWires := by change D.nWires + j.val < D.nWires + (B + 1); omega
        have hlt2 : D.nWires + j.val + 1 < D'.nWires := by change D.nWires + j.val + 1 < D.nWires + (B + 1); omega
        congr 1
        · apply List.map_congr_left; intro st hst
          have hi : st.wire < D.nWires := hWires _ (List.get_mem _ _) st hst
          have hi' : st.wire < D'.nWires := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
          simp only [Function.comp_apply, dite_eq_left hi', extendWire, dite_eq_left hi]
          exact hw'_base st.wire hi
        · simp only [dite_eq_left hlt1, dite_eq_left hlt2]
          have hs1 : w' ⟨D.nWires + j.val, hlt1⟩ = ξ j.castSucc := hw'_state j.val (by omega)
          have hidx_eq : (⟨D.nWires + j.val + 1, hlt2⟩ : Fin D'.nWires) =
              ⟨D.nWires + (j.val + 1), by change D.nWires + (j.val + 1) < D.nWires + (B + 1); omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hs2 : w' ⟨D.nWires + j.val + 1, hlt2⟩ = ξ j.succ := by
            rw [hidx_eq]; exact hw'_state (j.val + 1) (by omega)
          rw [hs1, hs2]
      rw [hget, hread]
      exact evalGate_matrixBlockStep_eq P_lin q (blocks.get j) _ (by simp) (ξ j.castSucc) (ξ j.succ)
    change (∏ g : Fin D.gates.length,
        evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inl g))).kind
          (D'.readGate w' (gEquiv.symm (Sum.inl g)))) *
      (evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inr (Sum.inl ())))).kind
        (D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inl ())))) *
      ((∏ j : Fin B,
        evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inr (Sum.inr (Sum.inl j))))).kind
          (D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inr (Sum.inl j)))))) *
      evalGate D'.P (D'.gates.get (gEquiv.symm (Sum.inr (Sum.inr (Sum.inr ()))))).kind
        (D'.readGate w' (gEquiv.symm (Sum.inr (Sum.inr (Sum.inr ()))))))) = _
    rw [hbase, hstart, hend, hblocks]
    change (if w ∈ baseSupport D then (1 : ZMod (2 ^ P_lin)) else 0) *
      ((if ξ 0 = false then (1 : ZMod (2 ^ P_lin)) else 0) *
        ((((∏ j : Fin B,
            matrixBlockEntryMod q (blocks.get j)
              ((blocks.get j).map (fun st => extendWire D w st.wire))
              (ξ j.castSucc) (ξ j.succ) : ℕ) : ZMod (2 ^ P_lin))) *
          (if ξ (Fin.last B) = β then (1 : ZMod (2 ^ P_lin)) else 0))) = _
    by_cases h0 : ξ 0 = false
    · by_cases hL : ξ (Fin.last B) = β
      · simp only [eq_true h0, eq_true hL, and_self, ↓reduceIte]; ring
      · simp only [eq_true h0, eq_false hL, and_false, ↓reduceIte, Nat.cast_zero]; ring
    · simp only [eq_false h0, false_and, ↓reduceIte, Nat.cast_zero]; ring
  have hsum_eq :
      (∑ w : Fin D.nWires → Bool, ∑ ξ : Fin (B + 1) → Bool,
        ∏ g : Fin D'.gates.length,
          evalGate D'.P (D'.gates.get g).kind (D'.readGate (equiv.symm (w, ξ)) g)) =
      ∑ w : Fin D.nWires → Bool,
        (if w ∈ baseSupport D then (1 : ZMod (2 ^ P_lin)) else 0) *
          ∑ ξ : Fin (B + 1) → Bool,
            ((if ξ 0 = false ∧ ξ (Fin.last B) = β then
                ∏ j : Fin B,
                  matrixBlockEntryMod q (blocks.get j)
                    ((blocks.get j).map (fun st => extendWire D w st.wire))
                    (ξ j.castSucc) (ξ j.succ)
              else 0 : ℕ) : ZMod (2 ^ P_lin)) := by
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ξ _
    exact hterm w ξ
  have hfilt :
      (∑ w : Fin D.nWires → Bool,
        (if w ∈ baseSupport D then (1 : ZMod (2 ^ P_lin)) else 0) *
          ∑ ξ : Fin (B + 1) → Bool,
            ((if ξ 0 = false ∧ ξ (Fin.last B) = β then
                ∏ j : Fin B,
                  matrixBlockEntryMod q (blocks.get j)
                    ((blocks.get j).map (fun st => extendWire D w st.wire))
                    (ξ j.castSucc) (ξ j.succ)
              else 0 : ℕ) : ZMod (2 ^ P_lin))) =
      ∑ w ∈ baseSupport D,
        ∑ ξ : Fin (B + 1) → Bool,
          ((if ξ 0 = false ∧ ξ (Fin.last B) = β then
              ∏ j : Fin B,
                matrixBlockEntryMod q (blocks.get j)
                  ((blocks.get j).map (fun st => extendWire D w st.wire))
                  (ξ j.castSucc) (ξ j.succ)
            else 0 : ℕ) : ZMod (2 ^ P_lin)) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext w; simp) (fun _ _ => rfl)
  have hfinal :
      (∑ w : Fin D.nWires → Bool, ∑ ξ : Fin (B + 1) → Bool,
        ∏ g : Fin D'.gates.length,
          evalGate D'.P (D'.gates.get g).kind (D'.readGate (equiv.symm (w, ξ)) g)) =
      ((∑ w ∈ baseSupport D,
          ∑ ξ : Fin (B + 1) → Bool,
            if ξ 0 = false ∧ ξ (Fin.last B) = β then
              ∏ j : Fin B,
                matrixBlockEntryMod q (blocks.get j)
                  ((blocks.get j).map (fun st => extendWire D w st.wire))
                  (ξ j.castSucc) (ξ j.succ)
            else 0 : ℕ) : ZMod (2 ^ P_lin)) := by
    rw [hsum_eq, hfilt, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Nat.cast_sum]
  exact hfinal

/-- **Main CRT Contraction Recovery Theorem (Lemma 6, part (b))**:
with `P_lin := C_1 * r * M + B * (1 + Nat.clog 2 q) + 2`, the `ZMod (2 ^ P_lin)` contraction of
`attachCRTMatrixChain` has zero wrap-around (`contraction.val = unredContractionNat`), and reducing
`contraction.val` modulo `q` recovers the exact `2 × 2` matrix-chain sum modulo `q`. -/
theorem attachCRTMatrixChain_mod_q_recovery (D : CircuitDesc) {q : ℕ} (hq : 0 < q)
    (blocks : List (List MatrixChainStepSpec))
    (hWires : ∀ blk ∈ blocks, ∀ st ∈ blk, st.wire < D.nWires)
    (β : Bool) {C_1 r M P_lin : ℕ}
    (hInd : D.IsIndicator) (hCov : D.AllWiresUsed)
    (hcard : (baseSupport D).card ≤ 2 ^ (C_1 * r * M))
    (hPlin : C_1 * r * M + blocks.length * (1 + Nat.clog 2 q) + 2 ≤ P_lin) :
    let D' := attachCRTMatrixChain D q blocks hWires β P_lin
    (D'.toConcreteBTN).contraction.val = unredContractionNat D q blocks β ∧
    (((D'.toConcreteBTN).contraction.val : ℕ) : ZMod q) =
      ∑ w ∈ baseSupport D,
        matChainProdRevMod q blocks.flatten (extendWire D w) (boolToFin2 β) 0 := by
  intro D'
  let : NeZero (2 ^ P_lin) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos P_lin)⟩
  have hcast : (D'.toConcreteBTN).contraction = (unredContractionNat D q blocks β : ZMod (2 ^ P_lin)) :=
    attachCRTMatrixChain_contraction_eq_natCast D q blocks hWires β P_lin hInd hCov
  have hlt : unredContractionNat D q blocks β < 2 ^ P_lin :=
    lt_of_le_of_lt (unredContractionNat_le D hq blocks β)
      (linear_precision_no_wrap hcard hPlin)
  have hval : (D'.toConcreteBTN).contraction.val = unredContractionNat D q blocks β := by
    have h1 : (D'.toConcreteBTN).contraction.val =
        ((unredContractionNat D q blocks β : ZMod (2 ^ P_lin))).val := congrArg ZMod.val hcast
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact ⟨hval, by rw [hval]; exact unredContractionNat_mod_q D q blocks β⟩

end PrimeDirichletTM2.BTNMath
