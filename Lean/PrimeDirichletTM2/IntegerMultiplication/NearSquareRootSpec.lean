import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Near-Square-Root Linear-Space Integer Multiplication Specification

Verbatim pure-Mathlib port of the upstream `OAI.Computability.NearSquareRoot` specification:
- Deterministic finite-alphabet bi-infinite multi-tape Turing machine model (`Trace`, `TM.Move`,
  `TM.Tape`, `TM.Config`, `TM.Rule`, `TM.advance`, `TM.whole`, `bitValue`).
- Uniform linear-space near-square-root logarithmic overhead specification (`initialConfig`,
  `VisitsAtMost`, `UniformMultiplicationSpec`).
- Asymptotic exponent equivalences (`logScale`, `AllEpsilonBounds`, `VanishingExponentBound`,
  `allEpsilonBounds_iff_vanishingExponentBound`, `allEpsilonBounds_iff_forall_pos`).
- Visited-cell accounting (`halting_trace_unique`, `visitedCells`, `visitsAtMost_iff_ncard`).
- Literal attained worst-case formulation (`haltingTimes`, `UniformWorstCaseSpec`,
  `uniformMultiplicationSpec_iff_worstCase`).
-/

namespace PrimeDirichletTM2.NearSquareRoot

open Filter
open scoped Topology

/-! ## Deterministic Multi-Tape Turing Machine Model -/

/-- Exact `n` steps of a partial deterministic machine before consulting the next step. -/
inductive Trace {X : Type*} (step : X → Option X) : X → ℕ → X → Prop
  | nil (x) : Trace step x 0 x
  | cons {x y z n} : step x = some y → Trace step y n z → Trace step x (1 + n) z

namespace Trace
variable {X : Type*} {step : X → Option X}

theorem single {x y} (h : step x = some y) : Trace step x 1 y :=
  .cons h (.nil _)

theorem trans {x y z n k} (h : Trace step x n y) (g : Trace step y k z) :
    Trace step x (n + k) z := by
  induction h with
  | nil => simpa using g
  | @cons x b c n s _ ih =>
    rw [add_assoc]
    exact .cons s (ih g)

end Trace

namespace TM

inductive Move
  | left
  | stay
  | right

namespace Move
def shift : Move → ℤ
  | left => -1
  | stay => 0
  | right => 1
end Move

/-- Tape seen relative to its head: position `i` is `pos + i` in absolute coordinates. -/
structure Tape (A : Type*) where
  pos : ℤ
  view : ℤ → A

namespace Tape
variable {A : Type*}

/-- Compute write followed by a move. -/
def apply (op : A × Move) (T : Tape A) : Tape A :=
  ⟨T.pos + op.2.shift,
    fun i => if i + op.2.shift = 0 then op.1 else T.view (i + op.2.shift)⟩

def absolute (T : Tape A) (i : ℤ) : A := T.view (i - T.pos)

theorem absolute_apply (op : A × Move) (T : Tape A) (i : ℤ) :
    absolute (apply op T) i = if i = T.pos then op.1 else T.absolute i := by
  simp only [absolute, apply]
  have h : i - (T.pos + op.2.shift) + op.2.shift = i - T.pos := by omega
  simp only [h, sub_eq_zero]

def loaded (blank : A) (s : List A) : Tape A :=
  ⟨0, fun i => match i with
    | .ofNat n => s[n]?.getD blank
    | .negSucc _ => blank⟩

end Tape

variable {A Q I : Type}

structure Config (A Q I : Type) where
  pc : Q
  tape : I → Tape A

abbrev Rule (A Q I : Type) := Q → (I → A) → Option (Q × (I → A × Move))

def advance (m : Rule A Q I) (x : Config A Q I) : Option (Config A Q I) :=
  (m x.pc (fun i => (x.tape i).view 0)).map fun (q, o) =>
    ⟨q, fun i => (x.tape i).apply (o i)⟩

/-- Absolute tape contents after writing exactly `s` and otherwise blank (independent of
current head position). -/
def whole (blank : A) (s : List A) (T : Tape A) : Prop :=
  T.absolute = (Tape.loaded blank s).absolute

end TM

/-- Big endian value. -/
def bitValue (s : List Bool) : ℕ := s.foldl (fun v b => 2 * v + b.toNat) 0

/-! ## Uniform Multiplication Specification -/

/-- All heads start at zero. Only the input tape contains symbols before execution. -/
noncomputable def initialConfig {A Q I : Type} (start : Q) (inp : I) (bit : Bool → A)
    (sep blank : A) (x y : List Bool) : TM.Config A Q I := by
  classical
  exact ⟨start, fun i => TM.Tape.loaded blank
    (if i = inp then x.map bit ++ [sep] ++ y.map bit else [])⟩

/-- A single finite set covers the tape/address pairs visited over the entire run,
including the initial and terminal head positions. Each physical cell is counted once. -/
def VisitsAtMost {A Q I : Type} (m : TM.Rule A Q I) (init : TM.Config A Q I)
    (steps cells : ℕ) : Prop :=
  ∃ visited : Finset (I × ℤ), visited.card ≤ cells ∧
    ∀ (u : ℕ), u ≤ steps → ∀ c : TM.Config A Q I,
      Trace (TM.advance m) init u c → ∀ i : I, (i, (c.tape i).pos) ∈ visited

/-- One machine, uniform over input lengths and exponents. On two arbitrary positive-length
`n`-bit strings, its real tape execution halts with the full `2*n`-bit product. A single
time majorant covers all inputs and a single linear space bound covers every tape. -/
def UniformMultiplicationSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (T : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (T n : ℝ) ≤ C * (n : ℝ) * (1 + Real.log n) ^ ((1 : ℝ) / 2 + ε)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧
        z.length = 2 * n ∧ bitValue z = bitValue x * bitValue y ∧
        t ≤ T n ∧ VisitsAtMost m init t (S * n)

/-! ## Asymptotic Exponent Characterization -/

noncomputable def logScale (n : ℕ) : ℝ := 1 + Real.log n

theorem tendsto_logScale : Tendsto logScale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- An eventual upper bound for each fixed positive excess exponent. -/
def AllEpsilonBounds (T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε)

/-- The upper bound with one excess exponent tending to zero. -/
def VanishingExponentBound (T : ℕ → ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (T n : ℝ) ≤ n * logScale n ^ ((1 : ℝ) / 2 + δ n)

/-- Half the available excess exponent absorbs the multiplicative constant. -/
theorem AllEpsilonBounds.eventually_le {T : ℕ → ℕ} (h : AllEpsilonBounds T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (T n : ℝ) ≤ n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨C, _, hC⟩ := h (ε / 2) hp
  have hpow : Tendsto (fun n => logScale n ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_logScale
  filter_upwards [hC, hpow.eventually_ge_atTop C,
    tendsto_logScale.eventually_gt_atTop 0] with n hn hCn hpos
  calc
    (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε / 2) := hn
    _ ≤ logScale n ^ (ε / 2) * n * logScale n ^ ((1 : ℝ) / 2 + ε / 2) := by
      gcongr
    _ = n * (logScale n ^ (ε / 2) * logScale n ^ ((1 : ℝ) / 2 + ε / 2)) := by ring
    _ = n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hpos]
      congr 2
      ring

theorem allEpsilonBounds_iff_vanishingExponentBound (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ VanishingExponentBound T := by
  constructor
  · intro h
    let ratio (n : ℕ) : ℝ := max 1 ((T n : ℝ) / n)
    let δ (n : ℕ) : ℝ := max 0 (Real.logb (logScale n) (ratio n) - 1 / 2)
    have hratio (n : ℕ) : 0 < ratio n := zero_lt_one.trans_le (le_max_left ..)
    refine ⟨δ, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      exact .of_forall fun n => ha.trans_le (le_max_left ..)
    · intro ε hε
      have hp := half_pos hε
      filter_upwards [h.eventually_le hp, tendsto_logScale.eventually_gt_atTop 1,
        eventually_gt_atTop (0 : ℕ)] with n hT hb hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : Real.logb (logScale n) (ratio n) ≤ 1 / 2 + ε / 2 := by
        apply (Real.logb_le_iff_le_rpow hb (hratio n)).mpr
        refine max_le (Real.one_le_rpow hb.le (by linarith)) ?_
        exact (div_le_iff₀ hn').mpr (by simpa [mul_comm] using hT)
      change max 0 (Real.logb (logScale n) (ratio n) - 1 / 2) < ε
      exact max_lt hε (by linarith)
    · filter_upwards [tendsto_logScale.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℕ)]
        with n hb hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : Real.logb (logScale n) (ratio n) ≤ 1 / 2 + δ n := by
        have := le_max_right 0 (Real.logb (logScale n) (ratio n) - 1 / 2)
        dsimp only [δ]
        linarith
      have hquot := (le_max_right 1 ((T n : ℝ) / n)).trans
        ((Real.logb_le_iff_le_rpow hb (hratio n)).mp hlog)
      simpa [mul_comm] using (div_le_iff₀ hn').mp hquot
  · rintro ⟨δ, hδ, hT⟩ ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hT, hδ.eventually_le_const hε, tendsto_logScale.eventually_ge_atTop 1]
      with n hn hδn hb
    rw [one_mul]
    exact hn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (Nat.cast_nonneg _))

/-- At a fixed nonnegative exponent, one larger constant covers every positive
width. The original natural clock is kept for the finitely many short inputs. -/
theorem fixedExponentBound_forall_pos {T : ℕ → ℕ} {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ K * n * logScale n ^ γ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hT
  let M : ℕ := ∑ i ∈ Finset.range N, T i
  refine ⟨max C M, hC.trans_le (le_max_left ..), ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ logScale n := by
    unfold logScale
    linarith [Real.log_nonneg hn']
  have hpow : 1 ≤ logScale n ^ γ :=
    Real.one_le_rpow hb hγ
  by_cases hl : N ≤ n
  · exact (hN n hl).trans (by gcongr; exact le_max_left ..)
  · have hm : T n ≤ M := Finset.single_le_sum (f := T)
        (fun i _ => Nat.zero_le (T i)) (Finset.mem_range.mpr (by omega : n < N))
    have hbound : (T n : ℝ) ≤ max C (M : ℝ) :=
      (show (T n : ℝ) ≤ M by exact_mod_cast hm).trans (le_max_right ..)
    calc
      (T n : ℝ) ≤ max C (M : ℝ) := hbound
      _ = max C (M : ℝ) * 1 * 1 := by ring
      _ ≤ max C (M : ℝ) * n * logScale n ^ γ := by gcongr

/-- For natural step counts, the constant can cover every positive input length. -/
theorem allEpsilonBounds_iff_forall_pos (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact fixedExponentBound_forall_pos (by linarith) hC hT
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact ⟨C, hC, (eventually_gt_atTop 0).mono hT⟩

/-! ## Distinct Physical Cells Visited -/

/-- A partial deterministic transition has a unique state after any specified number of steps. -/
theorem trace_endpoint_unique {X : Type*} {step : X → Option X}
    {x y z : X} {n : ℕ} (hy : Trace step x n y) (hz : Trace step x n z) : y = z := by
  suffices h : ∀ m w, Trace step x m w → n = m → y = w from h n z hz rfl
  clear hz z
  induction hy with
  | nil x =>
    intro m w hw he
    cases hw with
    | nil => rfl
    | cons => omega
  | @cons x a y n hxa _ ih =>
    intro m w hw he
    cases hw with
    | nil => omega
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      exact ih k w hb (by omega)

/-- Two halting traces from the same start must take the same time and have the same endpoint. -/
theorem halting_trace_unique {X : Type*} {step : X → Option X} {x y z : X}
    {n m : ℕ} (hy : Trace step x n y) (halt_y : step y = none)
    (hz : Trace step x m z) (halt_z : step z = none) : n = m ∧ y = z := by
  induction hy generalizing m z with
  | nil x =>
    cases hz with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ => rw [halt_y] at h; contradiction
  | @cons x a y n hxa _ ih =>
    cases hz with
    | nil => rw [halt_z] at hxa; contradiction
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      obtain ⟨rfl, rfl⟩ := ih halt_y hb halt_z
      exact ⟨rfl, rfl⟩

/-- The set of physical cells reached by any head in the first `steps` transitions,
including the positions before the first transition and after the last. -/
def visitedCells {A Q I : Type} (m : TM.Rule A Q I) (init : TM.Config A Q I) (steps : ℕ) :
    Set (I × ℤ) :=
  {p | ∃ u ≤ steps, ∃ c, Trace (TM.advance m) init u c ∧ (c.tape p.1).pos = p.2}

theorem visitedCells_finite {A Q I : Type} [Finite I] (m : TM.Rule A Q I)
    (init : TM.Config A Q I) (steps : ℕ) : (visitedCells m init steps).Finite := by
  classical
  let endpoint (u : Fin (steps + 1)) : TM.Config A Q I :=
    if h : ∃ c, Trace (TM.advance m) init u.val c then h.choose else init
  let position (p : Fin (steps + 1) × I) : I × ℤ := (p.2, ((endpoint p.1).tape p.2).pos)
  apply (Set.finite_range position).subset
  rintro ⟨i, address⟩ ⟨u, hu, c, hc, hp⟩
  let v : Fin (steps + 1) := ⟨u, by omega⟩
  have h : ∃ d, Trace (TM.advance m) init v.val d := ⟨c, hc⟩
  have he : endpoint v = c := by
    dsimp only [endpoint]
    rw [dite_eq_left h]
    exact trace_endpoint_unique h.choose_spec hc
  exact ⟨(v, i), by simpa [position, he] using hp⟩

/-- The finite-cover specification is exactly a bound on the cardinality of the
set of visited tape/address pairs. -/
theorem visitsAtMost_iff_ncard {A Q I : Type} [Finite I] (m : TM.Rule A Q I)
    (init : TM.Config A Q I) (steps cells : ℕ) : VisitsAtMost m init steps cells ↔
      (visitedCells m init steps).ncard ≤ cells := by
  classical
  constructor
  · rintro ⟨cover, hcard, h⟩
    have hsub : visitedCells m init steps ⊆ ↑cover := by
      rintro ⟨i, address⟩ ⟨u, hu, c, hc, hp⟩
      change (c.tape i).pos = address at hp
      subst address
      exact h u hu c hc i
    exact (Set.ncard_le_ncard hsub cover.finite_toSet).trans
      (by simpa only [Set.ncard_coe_finset] using hcard)
  · intro h
    have hf := visitedCells_finite m init steps
    refine ⟨hf.toFinset, ?_, ?_⟩
    · rwa [← Set.ncard_eq_toFinset_card _ hf]
    · intro u hu c hc i
      exact hf.mem_toFinset.mpr ⟨u, hu, c, hc, rfl⟩

/-! ## Literal Worst-Case Formulation -/

/-- The set of actual halting times on pairs of width `n`. The initializer
fixes the input tape and its finite alphabet before any length is chosen. -/
def haltingTimes {A Q I : Type} (m : TM.Rule A Q I)
    (load : List Bool → List Bool → TM.Config A Q I) (n : ℕ) : Set ℕ :=
  {t | ∃ x y, x.length = n ∧ y.length = n ∧ ∃ c,
    Trace (TM.advance m) (load x y) t c ∧ TM.advance m c = none}

/-- An actual maximum over the deterministic halting lengths; `T` need
only be an upper bound. The maximum is computed before choosing an exponent. -/
private theorem attained {E : ℕ → Set ℕ} {T : ℕ → ℕ}
    (someTime : ∀ n, 0 < n → (E n).Nonempty)
    (bound : ∀ n, 0 < n → ∀ t ∈ E n, t ≤ T n) :
    ∃ W : ℕ → ℕ, (∀ n, W n ≤ T n) ∧ ∀ n, 0 < n → IsGreatest (E n) (W n) := by
  classical
  let L n := (Finset.range (T n + 1)).filter (fun t => t ∈ E n)
  let W n := if h : (L n).Nonempty then (L n).max' h else 0
  have mem {t n : ℕ} (hn : 0 < n) : t ∈ L n ↔ t ∈ E n := by
    simp only [L, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun ht => ⟨Nat.lt_succ_of_le (bound n hn t ht), ht⟩⟩
  have top {n : ℕ} (hn : 0 < n) : IsGreatest (E n) (W n) := by
    obtain ⟨t, ht⟩ := someTime n hn
    have pos : (L n).Nonempty := ⟨t, (mem hn).2 ht⟩
    simp only [W, pos, ↓reduceDIte]
    exact ⟨(mem hn).1 (Finset.max'_mem _ _), fun t ht => Finset.le_max' _ _ ((mem hn).2 ht)⟩
  refine ⟨W, ?_, fun _ hn => top hn⟩
  intro n
  by_cases h : (L n).Nonempty
  · have m := Finset.max'_mem (L n) h
    simp only [L, Finset.mem_filter, Finset.mem_range] at m
    simp only [W, h, ↓reduceDIte]
    exact Nat.le_of_lt_succ m.1
  · simp [W, h]

/-- Manuscript form of `thm:uniform-main`. The same finite machine realizes
both the complete product specification and the attained worst-case bound. -/
def UniformWorstCaseSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (W n : ℝ) ≤ n * (1 + Real.log n) ^ ((1 : ℝ) / (2 : ℕ) + δ n)) ∧
    (∀ n : ℕ, 0 < n → IsGreatest
      (haltingTimes m (initialConfig start inp bit sep blank) n) (W n)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2 * n ∧
        bitValue z = bitValue x * bitValue y ∧ VisitsAtMost m init t (S * n)

/-- Equivalence of the all-excess-exponents specification and the literal
worst-case theorem, including actual attainment for each positive width. -/
theorem uniformMultiplicationSpec_iff_worstCase :
    UniformMultiplicationSpec ↔ UniformWorstCaseSpec := by
  constructor
  · rintro ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, T, S, hinj, hs, hsep, ht, run⟩
    let E := haltingTimes m (initialConfig start inp bit sep blank)
    have inhabited (n : ℕ) (hn : 0 < n) : (E n).Nonempty := by
      let x := List.replicate n false
      have hx : x.length = n := List.length_replicate
      obtain ⟨t, c, _, r, h, _⟩ := run n hn x x hx hx
      exact ⟨t, x, x, hx, hx, c, r, h⟩
    have bound n (hn : 0 < n) : ∀ t ∈ E n, t ≤ T n := by
      rintro t ⟨x, y, hx, hy, c, r, hc⟩
      obtain ⟨t', c', _, r', hc', _, _, _, le, _⟩ := run n hn x y hx hy
      exact (halting_trace_unique r hc r' hc').1 ▸ le
    obtain ⟨W, le, top⟩ := attained inhabited bound
    obtain ⟨δ, lim, eq⟩ := (allEpsilonBounds_iff_vanishingExponentBound T).mp
      ((allEpsilonBounds_iff_forall_pos T).mpr ht)
    refine ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, hinj, hs, hsep,
      ⟨δ, lim, ?_⟩, top, ?_⟩
    · filter_upwards [eq] with n h
      exact (Nat.cast_le.mpr (le n)).trans h
    · intro n hn x y hx hy
      obtain ⟨t, c, z, r, h, word, len, value, _, space⟩ := run n hn x y hx hy
      exact ⟨t, c, z, r, h, word, len, value, space⟩
  · rintro ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, hinj, hs, hsep,
      hδ, top, run⟩
    refine ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, hinj, hs, hsep,
      (allEpsilonBounds_iff_forall_pos W).mp
        ((allEpsilonBounds_iff_vanishingExponentBound W).mpr hδ), ?_⟩
    intro n hn x y hx hy
    obtain ⟨t, c, z, r, h, word, len, value, space⟩ := run n hn x y hx hy
    exact ⟨t, c, z, r, h, word, len, value, (top n hn).2 ⟨x, y, hx, hy, c, r, h⟩, space⟩

end PrimeDirichletTM2.NearSquareRoot
