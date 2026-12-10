import PrimeDirichletTM2.Model.MainStatements
import PrimeDirichletTM2.GRHSearch.ScanLoopCore
import PrimeDirichletTM2.StackMachine.StrictInputOutput
import PrimeDirichletTM2.SubexpLeastPrime.Alg3OuterStepTM2

/-!
# Paper Algorithm 3 Outer Search Machine and Theorem 2 (`Alg3SearchMachine`)

Implements the exact outer search machine of Paper Algorithm 3 (`Section 6`) on Mathlib's
`Turing.FinTM2` model with `Model.TM2IODiscipline`:

1. **`tmAlg3Outer`**: for `N ≥ 16`, iterates `tmOuterStep` (exponential doubling, exact binary
   search, unconditional AKS primality testing, and `F_{30}` updates), skipping surviving high
   prime powers `p^ν` (`ν ≥ 7, gcd(ν, 30) = 1`) in at most `1 + |(highPrimePowers p* N k)|`
   outer iterations (Lemma 10, `ap_skip_count_bound`).
2. **`tmAlg3Main`**: decodes `encodeAPInput x` via `GRHSearch.tmDecodeAPInput`, branches on
   `N < 16` (`tmDirectScanAll`) vs. `N ≥ 16` (`tmAlg3Outer`), and computes `leastPrimeOfInput x`.
3. **`theorem2_of_piJEval`**: wraps `tmAlg3Main` with `Main.tm2SpecToStrictIOComputable` to
   produce a genuine `FinTM2` with `TM2IODiscipline` computing `leastPrimeOfInput` in bit time
   `2^(O(M / √(log M)))` and working space `poly(M)`, matching the exact shape of
   `Model.Theorem2_BTNLeastPrime`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Outer Loop Initialization and `tmAlg3Outer` -/

private noncomputable def ptmInitOuterRaw :
    PTM2 nat2Enc outerRawEnc (fun p => (max 2 p.1, ((p.2, p.1), ((0 : ℤ), (1 : ℕ))))) :=
  let mK := PTM2.fst natEnc natEnc
  let mTwo := PTM2.const nat2Enc natEnc 2
  let mT0 : PTM2 nat2Enc natEnc (fun p => max 2 p.1) :=
    (((mK.pair mTwo).comp PTM2.natLt).cond mTwo mK).weaken (fun p => by
      show (if decide (p.1 < 2) then 2 else p.1) = max 2 p.1
      by_cases h : p.1 < 2 <;> simp [h, max_def])
  let mNK := (PTM2.snd natEnc natEnc).pair mK
  let mF0 := PTM2.const nat2Enc rawRatEnc ((0 : ℤ), (1 : ℕ))
  mT0.pair (mNK.pair mF0)
attribute [irreducible] ptmInitOuterRaw

private lemma F30_rat_max_two_sub_one (x : APInput) :
    F30_rat (max 2 x.k - 1) x.N x.k = 0 := by
  unfold F30_rat
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  suffices hPi : Pi_j_rat d (max 2 x.k - 1) x.N x.k = 0 by rw [hPi, mul_zero]
  unfold Pi_j_rat
  refine Finset.sum_eq_zero fun n hn => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hn2, _⟩, hpow_le, hmod⟩
  have h2le : 2 ≤ n ^ d := le_trans hn2 (Nat.le_self_pow (by omega) n)
  have hlt_k : n ^ d < x.k := by omega
  have hlt_N : n ^ d < x.N := lt_trans hlt_k x.hkN
  have heq : n ^ d = x.k := by
    have h1 : n ^ d % x.N = x.k % x.N := hmod
    rw [Nat.mod_eq_of_lt hlt_N, Nat.mod_eq_of_lt x.hkN] at h1
    exact h1
  omega

private def initOuterSt {C₀ : ℕ} (x : APInput) : OuterSt C₀ where
  x := x; T₀ := max 2 x.k; F₀ := ((0 : ℤ), (1 : ℕ))
  hT0 := le_max_left 2 x.k
  hT0_le := by
    have hp := Nat.find_spec (exists_prime_modEq x.N x.k x.hN x.hcop)
    refine max_le hp.1.two_le ?_
    have hmod : leastPrimeOfInput x % x.N = x.k := by
      have h1 : leastPrimeOfInput x % x.N = x.k % x.N := hp.2
      rwa [Nat.mod_eq_of_lt x.hkN] at h1
    calc x.k = leastPrimeOfInput x % x.N := hmod.symm
      _ ≤ leastPrimeOfInput x := Nat.mod_le _ _
  hno := fun q hq hqpr hmod => by
    have h2 : 2 ≤ q := hqpr.two_le
    have hlt_k : q < x.k := by omega
    have hlt_N : q < x.N := lt_trans hlt_k x.hkN
    have heq : q = x.k := by
      have h1 : q % x.N = x.k % x.N := hmod
      rw [Nat.mod_eq_of_lt hlt_N, Nat.mod_eq_of_lt x.hkN] at h1
      exact h1
    omega
  hF0_pos := by decide
  hF0_val := by unfold rawRatVal; simp [F30_rat_max_two_sub_one]
  hF0_len := by
    have hM10 := (apMMax_ge C₀ x).1
    have hL : (rawRatEnc ((0 : ℤ), (1 : ℕ))).length ≤ 10 := by decide
    omega

/-- Full Paper Algorithm 3 outer loop on `FinTM2` (for `N ≥ 16`, valid on all `APInput`). -/
noncomputable def tmAlg3Outer (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    TM2Spec apNK natEnc leastPrimeOfInput :=
  let C₀ := Classical.choose hL
  let U := evalF30Uniform hL O
  let hS := tmOuterStep_cost hL O
  let Cs := Classical.choose hS
  let ds := Classical.choose (Classical.choose_spec hS)
  let tStep := fun s : OuterSt C₀ =>
    4 * (Cs * (apMMax C₀ s.x) ^ ds * evalTimeNat U.C_eval s.x) + 10000 * apMMax C₀ s.x + 100
  let sStep := fun s : OuterSt C₀ =>
    Cs * (apMMax C₀ s.x) ^ ds + 2000 * apMMax C₀ s.x + 100
  let mLoop : TM2Spec outerStEnc natEnc (fun s => leastPrimeOfInput s.x) :=
    tmLoopBounded (fun s => leastPrimeOfInput s.x) (tmOuterStep hL O)
      (fun s => ((highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k).card + 1) * tStep s)
      (fun s => sStep s)
      (fun s0 => by
        have hC₀ := Classical.choose_spec hL
        have hS_spec := (Classical.choose_spec (Classical.choose_spec hS)).2
        refine loopTrace_of_measure_le
          (fun s : OuterSt C₀ => s.x = s0.x)
          outerMeas (fun s => leastPrimeOfInput s.x)
          ((highPrimePowers (leastPrimeOfInput s0.x) s0.x.N s0.x.k).card + 1) (tStep s0) (sStep s0)
          (fun s hsx => by
            have hstep := hS_spec s
            have hSL := outerStEnc_len hC₀.2 s
            have hOutL : (natEnc (outerMStar s)).length ≤ apMMax C₀ s.x := by
              have := natEnc_len_le_apMMax (x := s.x) (T := outerMStar s) hC₀.2 (by have := (outerMStar_props s).2.1; omega)
              unfold apMMax; dsimp only [C₀]; omega
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [outerStepFn, tStep, U, C₀, Cs, ds] at hstep hSL hOutL ⊢
              split_ifs with hpr <;> dsimp only
              · rw [hsx] at hstep hSL hOutL; omega
              · have hNL : (outerStEnc (outerNext hC₀.2 s hpr)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                  outerStEnc_len hC₀.2 (outerNext hC₀.2 s hpr)
                rw [hsx] at hstep hSL hNL; omega
            · dsimp only [outerStepFn, sStep, U, C₀, Cs, ds] at hstep hSL hOutL ⊢
              split_ifs with hpr <;> dsimp only
              · rw [hsx] at hstep hSL hOutL; omega
              · have hNL : (outerStEnc (outerNext hC₀.2 s hpr)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                  outerStEnc_len hC₀.2 (outerNext hC₀.2 s hpr)
                rw [hsx] at hstep hSL hNL; omega
            · dsimp only [outerStepFn]
              split_ifs with hpr
              · exact outerMStar_eq_leastPrime_of_prime s hpr
              · exact ⟨hsx, rfl, outerMeas_lt hC₀.2 s hpr⟩)
          s0 rfl
          (by
            classical
            unfold outerMeas
            have := Finset.card_filter_le (highPrimePowers (leastPrimeOfInput s0.x) s0.x.N s0.x.k) (fun m => s0.T₀ ≤ m)
            omega))
  let mInit : TM2Spec apNK outerStEnc (initOuterSt (C₀ := C₀)) :=
    tmReencOut (tmComap ptmInitOuterRaw.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
      (initOuterSt (C₀ := C₀)) (fun _ => rfl)
  tmReencOut (TM2Spec.comp mInit mLoop) leastPrimeOfInput (fun _ => rfl)
attribute [irreducible] tmAlg3Outer

theorem tmAlg3Outer_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ x : APInput,
      (tmAlg3Outer hL O).timeOf x ≤
        C * ((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1) *
          (apMMax (Classical.choose hL) x) ^ d * evalTimeNat (evalF30Uniform hL O).C_eval x ∧
      (tmAlg3Outer hL O).spaceOf x ≤
        C * (apMMax (Classical.choose hL) x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let hS := tmOuterStep_cost hL O
  let Cs := Classical.choose hS
  let ds := Classical.choose (Classical.choose_spec hS)
  obtain ⟨Ci, di, hInit⟩ := ptmInitOuterRaw.poly
  let D := max ds di + 3
  let C := 1000 * (Cs + Ci * 20 ^ D + 20000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun x => ?_⟩
  set M := apMMax (Classical.choose hL) x
  set E := evalTimeNat (evalF30Uniform hL O).C_eval x
  set H := (highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1
  have hM10 : 10 ≤ M := (apMMax_ge _ x).1
  have hM1 : 1 ≤ M := by omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hInL : (apNK x).length ≤ 10 * M := by
    have hNL : (natEnc x.N).length ≤ x.M := natEnc_length_le_log2_add_one x.N
    have hkL : (natEnc x.k).length ≤ x.M := le_trans (natEnc_length_mono (le_of_lt x.hkN)) hNL
    unfold apNK; rw [BTNEngine.nat2Enc_len]; dsimp only; unfold M apMMax; omega
  have hInitL : (outerStEnc (initOuterSt (C₀ := Classical.choose hL) x)).length ≤ 400 * M :=
    outerStEnc_len hC₀.2 (initOuterSt x)
  have hOutL : (natEnc (leastPrimeOfInput x)).length ≤ M := by
    have := natEnc_len_le_apMMax (T := leastPrimeOfInput x) hC₀.2 (show leastPrimeOfInput x ≤ 2 * leastPrimeOfInput x by omega)
    unfold M apMMax; omega
  have hInitB := hInit (x.k, x.N)
  have hInitPow : ((nat2Enc (x.k, x.N)).length + 1) ^ di ≤ 20 ^ D * M ^ D := by
    calc ((nat2Enc (x.k, x.N)).length + 1) ^ di ≤ (20 * M) ^ di := Nat.pow_le_pow_left (by change (apNK x).length + 1 ≤ 20 * M; omega) di
      _ ≤ (20 * M) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      _ = 20 ^ D * M ^ D := mul_pow 20 M D
  let mInit : TM2Spec apNK outerStEnc (initOuterSt (C₀ := Classical.choose hL)) :=
    tmReencOut (tmComap ptmInitOuterRaw.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
      (initOuterSt (C₀ := Classical.choose hL)) (fun _ => rfl)
  have hInitTS : mInit.timeOf x ≤ Ci * (20 ^ D * M ^ D) ∧
      mInit.spaceOf x ≤ Ci * (20 ^ D * M ^ D) := by
    dsimp only [mInit, tmReencOut, tmComap]
    exact ⟨le_trans hInitB.1 (Nat.mul_le_mul_left Ci hInitPow), le_trans hInitB.2 (Nat.mul_le_mul_left Ci hInitPow)⟩
  have hMds : M ^ ds ≤ M ^ D := Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega)
  have hMD : M ≤ M ^ D := by
    have h1 : 1 ≤ D := by dsimp only [D]; omega
    simpa [pow_one] using Nat.pow_le_pow_right hM1 h1
  have hLoopT : H * (4 * (Cs * M ^ ds * E) + 10000 * M + 100) ≤ (4 * Cs + 10100) * H * M ^ D * E := by
    have h1 : 4 * (Cs * M ^ ds * E) + 10000 * M + 100 ≤ (4 * Cs + 10100) * M ^ D * E := by
      have hME : M ≤ M ^ D * E := le_trans hMD (Nat.le_mul_of_pos_right _ hE1)
      have h1E : 1 ≤ M ^ D * E := Nat.mul_pos (Nat.one_le_pow _ _ hM1) hE1
      have hCsE : Cs * M ^ ds * E ≤ Cs * M ^ D * E := Nat.mul_le_mul_right E (Nat.mul_le_mul_left Cs hMds)
      nlinarith
    calc H * (4 * (Cs * M ^ ds * E) + 10000 * M + 100)
        ≤ H * ((4 * Cs + 10100) * M ^ D * E) := Nat.mul_le_mul_left H h1
      _ = (4 * Cs + 10100) * H * M ^ D * E := by ring
  have hLoopTS : ∀ hpr, (tmLoopBounded (fun s : OuterSt (Classical.choose hL) => leastPrimeOfInput s.x) (tmOuterStep hL O)
      (fun s => ((highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k).card + 1) *
        (4 * (Cs * (apMMax (Classical.choose hL) s.x) ^ ds * evalTimeNat (evalF30Uniform hL O).C_eval s.x) +
          10000 * apMMax (Classical.choose hL) s.x + 100))
      (fun s => Cs * (apMMax (Classical.choose hL) s.x) ^ ds + 2000 * apMMax (Classical.choose hL) s.x + 100) hpr).timeOf
        (initOuterSt x) ≤
        (4 * Cs + 10100) * H * M ^ D * E + 2000 * M ∧
      (tmLoopBounded (fun s : OuterSt (Classical.choose hL) => leastPrimeOfInput s.x) (tmOuterStep hL O)
      (fun s => ((highPrimePowers (leastPrimeOfInput s.x) s.x.N s.x.k).card + 1) *
        (4 * (Cs * (apMMax (Classical.choose hL) s.x) ^ ds * evalTimeNat (evalF30Uniform hL O).C_eval s.x) +
          10000 * apMMax (Classical.choose hL) s.x + 100))
      (fun s => Cs * (apMMax (Classical.choose hL) s.x) ^ ds + 2000 * apMMax (Classical.choose hL) s.x + 100) hpr).spaceOf
        (initOuterSt x) ≤
        Cs * M ^ D + 4000 * M := by
    intro hpr
    dsimp only [tmLoopBounded, TM2Spec.weaken]
    change 4 * (outerStEnc (initOuterSt x)).length +
        H * (4 * (Cs * M ^ ds * E) + 10000 * M + 100) +
        4 * (natEnc (leastPrimeOfInput x)).length + 14 ≤ _ ∧
      max (Cs * M ^ ds + 2000 * M + 100) (max (outerStEnc (initOuterSt x)).length (natEnc (leastPrimeOfInput x)).length) + 1 +
        (outerStEnc (initOuterSt x)).length + (natEnc (leastPrimeOfInput x)).length ≤ _
    have hCsM : Cs * M ^ ds ≤ Cs * M ^ D := Nat.mul_le_mul_left Cs hMds
    exact ⟨by omega, by omega⟩
  have hCM : C * M ^ D = 1000 * (Cs * M ^ D) + 1000 * (Ci * (20 ^ D * M ^ D)) + 2 * 10 ^ 7 * M ^ D := by
    dsimp only [C]; ring
  have hCMHE : C * H * M ^ D * E = 1000 * (Cs * H * M ^ D * E) + 1000 * (Ci * (20 ^ D * M ^ D) * H * E) +
      2 * 10 ^ 7 * (H * M ^ D * E) := by dsimp only [C]; ring
  have hCiHE : Ci * (20 ^ D * M ^ D) ≤ Ci * (20 ^ D * M ^ D) * H * E :=
    le_trans (Nat.le_mul_of_pos_right _ hH1) (Nat.le_mul_of_pos_right _ hE1)
  have hMHE : M ≤ H * M ^ D * E := by
    calc M ≤ M ^ D := hMD
      _ ≤ M ^ D * H := Nat.le_mul_of_pos_right _ hH1
      _ = H * M ^ D := Nat.mul_comm _ _
      _ ≤ H * M ^ D * E := Nat.le_mul_of_pos_right _ hE1
  have h1HE : 1 ≤ H * M ^ D * E := le_trans hM1 hMHE
  have h4Cs : (4 * Cs + 10100) * H * M ^ D * E = 4 * (Cs * H * M ^ D * E) + 10100 * (H * M ^ D * E) := by ring
  unfold tmAlg3Outer; dsimp only
  refine And.imp (fun h => h.trans (by dsimp only [mInit, initOuterSt] at *; omega))
    (fun h => h.trans (by dsimp only [mInit, initOuterSt] at *; omega))
    (ArithSubroutines.comp_ts mInit _ x hInitTS (hLoopTS _))

/-! ## Section 2: Main Algorithm 3 Dispatch (`tmAlg3Main` & `tmAlg3Main_cost`) -/

private noncomputable def ptmIsSmallN : PTM2 nat2Enc boolBitEnc (fun p => decide (p.2 < 16)) :=
  ((PTM2.snd natEnc natEnc).pair (PTM2.const nat2Enc natEnc 16)).comp PTM2.natLt
attribute [irreducible] ptmIsSmallN

private def tmReencOutAny {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} (M : TM2Spec ea eb f) (g : α → γ)
    (h : ∀ a, eb (f a) = ec (g a)) : TM2Spec ea ec g where
  tm := M.tm; inputAlphabet := M.inputAlphabet; outputAlphabet := M.outputAlphabet
  timeOf := M.timeOf; spaceOf := M.spaceOf
  runs a := by rw [← h a]; exact M.runs a

/-- Complete **Paper Algorithm 3** machine on `FinTM2`:
decodes `encodeAPInput x`, runs `tmDirectScanAll` for `N < 16` and `tmAlg3Outer` for `N ≥ 16`. -/
noncomputable def tmAlg3Main (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    TM2Spec encodeAPInput natBitEnc leastPrimeOfInput :=
  let mDec : TM2Spec encodeAPInput apNK _root_.id :=
    tmReencOutAny GRHSearch.tmDecodeAPInput _root_.id (fun _ => rfl)
  let mTest : TM2Spec apNK boolBitEnc (fun x : APInput => decide (x.N < 16)) :=
    tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl)
  let mBody : TM2Spec apNK natBitEnc leastPrimeOfInput :=
    (TM2Spec.cond mTest (tmDirectScanAll hL) (tmAlg3Outer hL O)).weaken
      (fun _ => by split_ifs <;> rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  TM2Spec.comp mDec mBody
attribute [irreducible] tmAlg3Main

lemma encodeAPInput_length (x : APInput) : (encodeAPInput x).length = x.M := by
  simp [encodeAPInput]

private lemma tmAlg3Main_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (K_poly D_all : ℕ), 1 ≤ K_poly ∧ 1 ≤ D_all ∧ ∀ x : APInput,
      (tmAlg3Main hL O).timeOf x ≤
        (if x.N < 16 then K_poly * x.M ^ D_all
         else K_poly * ((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1) *
           x.M ^ D_all * evalTimeNat (evalF30Uniform hL O).C_eval x) ∧
      (tmAlg3Main hL O).spaceOf x ≤ K_poly * x.M ^ D_all ∧
      (natBitEnc (leastPrimeOfInput x)).length ≤ K_poly * x.M ^ D_all := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  obtain ⟨K_small, hSmall⟩ := tmDirectScanAll_small_cost hL
  obtain ⟨C_out, d_out, _, hOut⟩ := tmAlg3Outer_cost hL O
  obtain ⟨C_tst, d_tst, hTst⟩ := ptmIsSmallN.poly
  let B0 := (natEnc (2 * C₀ + 2)).length + 10
  let D_all := max d_out d_tst + 3
  let K_poly := 10 ^ 5 * (C_out * (6 + B0) ^ D_all + C_tst * 10 ^ D_all + K_small + 1000 + B0)
  refine ⟨K_poly, D_all, by dsimp only [K_poly]; omega, by dsimp only [D_all]; omega, fun x => ?_⟩
  have hM2 : 2 ≤ x.M := two_le_apM x
  have hM1 : 1 ≤ x.M := by omega
  have hMMax_le : apMMax (Classical.choose hL) x ≤ (6 + B0) * x.M := by
    unfold apMMax; dsimp only [B0, C₀]; nlinarith
  have hInL : (nat2Enc (x.k, x.N)).length ≤ 4 * x.M + 4 := by
    have hNL : (natEnc x.N).length ≤ x.M := natEnc_length_le_log2_add_one x.N
    have hkL : (natEnc x.k).length ≤ x.M := le_trans (natEnc_length_mono (le_of_lt x.hkN)) hNL
    rw [BTNEngine.nat2Enc_len]; dsimp only; omega
  have hOutLen : (natBitEnc (leastPrimeOfInput x)).length ≤ (6 + B0) * x.M := by
    have h1 := natEnc_len_le_apMMax (T := leastPrimeOfInput x) hC₀.2 (show leastPrimeOfInput x ≤ 2 * leastPrimeOfInput x by omega)
    change (natEnc (leastPrimeOfInput x)).length ≤ (6 + B0) * x.M
    dsimp only [B0, C₀]; nlinarith
  have hOutLen' : (natEnc (leastPrimeOfInput x)).length ≤ (6 + B0) * x.M := hOutLen
  have hTstB := hTst (x.k, x.N)
  have hTstPow : ((nat2Enc (x.k, x.N)).length + 1) ^ d_tst ≤ 10 ^ D_all * x.M ^ D_all := by
    calc ((nat2Enc (x.k, x.N)).length + 1) ^ d_tst ≤ (10 * x.M) ^ d_tst :=
          Nat.pow_le_pow_left (by omega) d_tst
      _ ≤ (10 * x.M) ^ D_all := Nat.pow_le_pow_right (by omega) (by dsimp only [D_all]; omega)
      _ = 10 ^ D_all * x.M ^ D_all := mul_pow 10 x.M D_all
  have hMMaxPow : (apMMax (Classical.choose hL) x) ^ d_out ≤ (6 + B0) ^ D_all * x.M ^ D_all := by
    calc (apMMax (Classical.choose hL) x) ^ d_out ≤ ((6 + B0) * x.M) ^ d_out := Nat.pow_le_pow_left hMMax_le d_out
      _ ≤ ((6 + B0) * x.M) ^ D_all := Nat.pow_le_pow_right (by dsimp only [B0]; nlinarith) (by dsimp only [D_all]; omega)
      _ = (6 + B0) ^ D_all * x.M ^ D_all := mul_pow (6 + B0) x.M D_all
  have hMD : x.M ≤ x.M ^ D_all := by
    have h1 : 1 ≤ D_all := by dsimp only [D_all]; omega
    simpa [pow_one] using Nat.pow_le_pow_right hM1 h1
  have h1MD : 1 ≤ x.M ^ D_all := Nat.one_le_pow _ _ hM1
  have hDecC := GRHSearch.tmDecodeAPInput_cost x
  set H := (highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1
  set E := evalTimeNat (evalF30Uniform hL O).C_eval x
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hTstTS : (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl)).timeOf x ≤
      C_tst * (10 ^ D_all * x.M ^ D_all) ∧
      (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl)).spaceOf x ≤
      C_tst * (10 ^ D_all * x.M ^ D_all) := by
    dsimp only [tmComap]
    exact ⟨le_trans hTstB.1 (Nat.mul_le_mul_left C_tst hTstPow), le_trans hTstB.2 (Nat.mul_le_mul_left C_tst hTstPow)⟩
  have hMd : x.M ≤ (6 + B0) * x.M := by dsimp only [B0]; nlinarith
  have hBranch : (TM2Spec.cond (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
      (tmDirectScanAll hL) (tmAlg3Outer hL O)).timeOf x ≤
        (if x.N < 16 then 2 * K_small else 2 * (C_out * H * ((6 + B0) ^ D_all * x.M ^ D_all) * E)) +
        2 * (C_tst * (10 ^ D_all * x.M ^ D_all)) + 6 * (4 * x.M + 4) + 4 * ((6 + B0) * x.M) + 20 ∧
      (TM2Spec.cond (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
      (tmDirectScanAll hL) (tmAlg3Outer hL O)).spaceOf x ≤
        K_small + C_out * ((6 + B0) ^ D_all * x.M ^ D_all) + C_tst * (10 ^ D_all * x.M ^ D_all) +
          20 * ((6 + B0) * x.M) + 20 := by
    by_cases h16 : x.N < 16
    · have hs := hSmall x h16
      have hct := ArithSubroutines.cond_ts
        (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
        (tmDirectScanAll hL) (tmAlg3Outer hL O) x hTstTS
        (tB := K_small) (sB := K_small)
        ⟨by simp [h16]; exact hs.1, by simp [h16]; exact hs.2⟩
      simp only [h16, decide_true, ↓reduceIte] at hct ⊢
      exact ⟨by omega, by omega⟩
    · have ho := hOut x
      have hOT : (tmAlg3Outer hL O).timeOf x ≤ C_out * H * ((6 + B0) ^ D_all * x.M ^ D_all) * E :=
        le_trans ho.1 (Nat.mul_le_mul_right E (Nat.mul_le_mul_left (C_out * H) hMMaxPow))
      have hOS : (tmAlg3Outer hL O).spaceOf x ≤ C_out * ((6 + B0) ^ D_all * x.M ^ D_all) :=
        le_trans ho.2 (Nat.mul_le_mul_left C_out hMMaxPow)
      have hct := ArithSubroutines.cond_ts
        (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
        (tmDirectScanAll hL) (tmAlg3Outer hL O) x hTstTS
        (tB := C_out * H * ((6 + B0) ^ D_all * x.M ^ D_all) * E)
        (sB := C_out * ((6 + B0) ^ D_all * x.M ^ D_all))
        ⟨by simp [h16]; exact hOT, by simp [h16]; exact hOS⟩
      simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte] at hct ⊢
      exact ⟨by omega, by omega⟩
  unfold tmAlg3Main; dsimp only
  have hComp := comp_ts_any
    (tmReencOutAny GRHSearch.tmDecodeAPInput _root_.id (fun _ => rfl))
    ((TM2Spec.cond (tmComap ptmIsSmallN.spec (fun x : APInput => (x.k, x.N)) (fun _ => rfl))
      (tmDirectScanAll hL) (tmAlg3Outer hL O)).weaken (fun _ => by split_ifs <;> rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl))
    x (by dsimp only [tmReencOutAny]; exact hDecC) (by dsimp only [TM2Spec.weaken]; exact hBranch)
  rw [encodeAPInput_length] at hComp
  dsimp only [_root_.id, apNK] at hComp
  have hKP : K_poly * x.M ^ D_all =
      10 ^ 5 * (C_out * ((6 + B0) ^ D_all * x.M ^ D_all)) +
      10 ^ 5 * (C_tst * (10 ^ D_all * x.M ^ D_all)) +
      10 ^ 5 * (K_small * x.M ^ D_all) + 10 ^ 8 * x.M ^ D_all + 10 ^ 5 * (B0 * x.M ^ D_all) := by
    dsimp only [K_poly]; ring
  have hB0M : (6 + B0) * x.M ≤ 6 * x.M ^ D_all + B0 * x.M ^ D_all := by
    have : (6 + B0) * x.M ≤ (6 + B0) * x.M ^ D_all := Nat.mul_le_mul_left _ hMD
    linarith
  have hKsM : K_small ≤ K_small * x.M ^ D_all := Nat.le_mul_of_pos_right K_small h1MD
  have hOutLeK : (natBitEnc (leastPrimeOfInput x)).length ≤ K_poly * x.M ^ D_all := by omega
  refine ⟨?_, hComp.2.trans (by omega), hOutLeK⟩
  split_ifs at hComp ⊢ with h16
  · exact hComp.1.trans (by omega)
  · have hKPHE : K_poly * H * x.M ^ D_all * E =
        10 ^ 5 * (C_out * H * ((6 + B0) ^ D_all * x.M ^ D_all) * E) +
        10 ^ 5 * (C_tst * (10 ^ D_all * x.M ^ D_all) * H * E) +
        10 ^ 5 * (K_small * x.M ^ D_all * H * E) +
        10 ^ 8 * (x.M ^ D_all * H * E) + 10 ^ 5 * (B0 * x.M ^ D_all * H * E) := by
      dsimp only [K_poly]; ring
    have hS1 : C_tst * (10 ^ D_all * x.M ^ D_all) ≤ C_tst * (10 ^ D_all * x.M ^ D_all) * H * E :=
      le_trans (Nat.le_mul_of_pos_right _ hH1) (Nat.le_mul_of_pos_right _ hE1)
    have hS2 : x.M ^ D_all ≤ x.M ^ D_all * H * E :=
      le_trans (Nat.le_mul_of_pos_right _ hH1) (Nat.le_mul_of_pos_right _ hE1)
    have hS3 : B0 * x.M ^ D_all ≤ B0 * x.M ^ D_all * H * E :=
      le_trans (Nat.le_mul_of_pos_right _ hH1) (Nat.le_mul_of_pos_right _ hE1)
    exact hComp.1.trans (by omega)

/-! ## Section 3: Subexponential Absorption & `theorem2_of_piJEval` -/

/-- Elementary bound `log(log M) / log M ≤ 2 / √(log M)` for all `M ≥ 5`. -/
private lemma log_log_div_log_le_two_div_sqrt {M : ℕ} (hM : 5 ≤ M) :
    Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) ≤ 2 / Real.sqrt (Real.log (M : ℝ)) := by
  have hM2 : (2 : ℝ) < (M : ℝ) := by exact_mod_cast (show 2 < M by omega)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have h1 : Real.log (Real.sqrt (Real.log (M : ℝ))) ≤ Real.sqrt (Real.log (M : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  rw [Real.log_sqrt hlog_pos.le] at h1
  have h2 : Real.log (Real.log (M : ℝ)) ≤ 2 * Real.sqrt (Real.log (M : ℝ)) := by linarith
  have hsq : Real.sqrt (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ)) = Real.log (M : ℝ) :=
    Real.mul_self_sqrt hlog_pos.le
  rw [div_le_div_iff₀ hlog_pos hsq_pos]
  nlinarith

/-- **Theorem 2 (`thm:btn-ap`) parameterized by `PiJEvalOracleTM2`**:
given Xylouris's unconditional Linnik bound `UnconditionalLinnik5` and a `FinTM2` evaluator
`O : PiJEvalOracleTM2` for `Π_j(T; N, k)` (`j ∣ 30`), Paper Algorithm 3 (`tmAlg3Main`) wrapped
via `tm2SpecToStrictIOComputable` yields a genuine `FinTM2` with `TM2IODiscipline` computing
`leastPrimeOfInput x = p(N, k)` in bit time `2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem theorem2_of_piJEval :
    Model.UnconditionalLinnik5 → PiJEvalOracleTM2 →
    ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
      TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : APInput,
          (M.time (encodeAPInput x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M.space (encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  intro hL O
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let U := evalF30Uniform hL O
  obtain ⟨K_poly, D_all, hKpoly_pos, hDall_pos, hMain⟩ := tmAlg3Main_cost hL O
  obtain ⟨C_skip, hCskip_pos, hSkip⟩ :=
    ap_skip_count_bound (A := max 1 (C₀ : ℝ)) (le_max_left 1 _)
  let c_comb : ℝ := 2 * C_skip + U.C_eval
  have hc_comb : 0 < c_comb := by have := U.hC_eval; linarith
  obtain ⟨C_t0, hCt0_pos, hAbs⟩ := subexp_time_absorb (100 * K_poly) D_all c_comb hc_comb 1 0
  let C_t : ℝ := C_t0 + 2
  have hCt_pos : 0 < C_t := by linarith
  let C_s_nat : ℕ := 100 * K_poly
  let timeFn : ℕ → ℕ := fun m => ⌈(2 : ℝ) ^ (C_t0 * (m : ℝ) / Real.sqrt (Real.log (m : ℝ)))⌉₊ + 1
  let spaceFn : ℕ → ℕ := fun m => C_s_nat * m ^ D_all
  have hBounds : ∀ x : APInput,
      2 * (tmAlg3Main hL O).timeOf x + 4 * (encodeAPInput x).length +
        4 * (natBitEnc (leastPrimeOfInput x)).length + 12 ≤ timeFn (encodeAPInput x).length ∧
      max ((tmAlg3Main hL O).spaceOf x)
        (max (encodeAPInput x).length (natBitEnc (leastPrimeOfInput x)).length) + 1 +
        (encodeAPInput x).length + (natBitEnc (leastPrimeOfInput x)).length ≤
        spaceFn (encodeAPInput x).length := by
    intro x
    rw [encodeAPInput_length]
    have hM2 : 2 ≤ x.M := two_le_apM x
    have hM1 : 1 ≤ x.M := by omega
    have hMD : x.M ≤ x.M ^ D_all := by simpa [pow_one] using Nat.pow_le_pow_right hM1 hDall_pos
    have h1MD : 1 ≤ x.M ^ D_all := Nat.one_le_pow _ _ hM1
    obtain ⟨hMT, hMS, hMOut⟩ := hMain x
    have hKMD_ge1 : 1 ≤ K_poly * x.M ^ D_all := Nat.mul_pos hKpoly_pos h1MD
    have hM_le_K : x.M ≤ K_poly * x.M ^ D_all := le_trans hMD (Nat.le_mul_of_pos_left _ hKpoly_pos)
    constructor
    · have hlog_pos : 0 < Real.log (x.M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x.M by omega))
      have hsq_pos : 0 < Real.sqrt (Real.log (x.M : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hEv_r : (evalTimeNat U.C_eval x : ℝ) ≤
          3 * (2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
        unfold evalTimeNat
        have hEge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
          rw [← Real.rpow_zero (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := U.hC_eval; positivity)
        have hceil := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))))
        push_cast; linarith
      have hRem : 4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 ≤ 20 * K_poly * x.M ^ D_all := by
        have : 20 * K_poly * x.M ^ D_all = 20 * (K_poly * x.M ^ D_all) := by ring
        omega
      have hPowComb1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
      have hTotal_r : ((2 * (tmAlg3Main hL O).timeOf x + 4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) ≤
          ((100 * K_poly : ℕ) : ℝ) * (x.M : ℝ) ^ D_all *
            (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
        by_cases h16 : x.N < 16
        · simp only [h16, ↓reduceIte] at hMT
          have hnat : 2 * (tmAlg3Main hL O).timeOf x + 4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 ≤
              100 * K_poly * x.M ^ D_all := by
            have : 100 * K_poly * x.M ^ D_all = 100 * (K_poly * x.M ^ D_all) := by ring
            have : 20 * K_poly * x.M ^ D_all = 20 * (K_poly * x.M ^ D_all) := by ring
            omega
          have hcast : ((2 * (tmAlg3Main hL O).timeOf x + 4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) ≤
              ((100 * K_poly : ℕ) : ℝ) * (x.M : ℝ) ^ D_all := by exact_mod_cast hnat
          exact le_trans hcast (le_mul_of_one_le_right (by positivity) hPowComb1)
        · simp only [h16, ↓reduceIte] at hMT
          push Not at h16
          have hM5 : 5 ≤ x.M := by
            unfold APInput.M bitLen
            have : 4 ≤ Nat.log 2 x.N := Nat.le_log_of_pow_le (by decide) (by simpa using h16)
            omega
          have hp_r : (leastPrimeOfInput x : ℝ) ≤ max 1 (C₀ : ℝ) * (x.N : ℝ) ^ 5 := by
            have h1 : (leastPrimeOfInput x : ℝ) ≤ (C₀ : ℝ) * (x.N : ℝ) ^ 5 := by
              exact_mod_cast hC₀.2 x.N x.k x.hN x.hk1 x.hkN x.hcop
            exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
          have hSkip_x := hSkip x.N x.k (leastPrimeOfInput x) h16 x.hk1 x.hkN x.hcop hp_r
          have hExpLe : C_skip * (x.M : ℝ) * Real.log (Real.log (x.M : ℝ)) / Real.log (x.M : ℝ) ≤
              2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left (log_log_div_log_le_two_div_sqrt hM5)
              (by positivity : (0 : ℝ) ≤ C_skip * (x.M : ℝ))
            have hr1 : C_skip * (x.M : ℝ) * (Real.log (Real.log (x.M : ℝ)) / Real.log (x.M : ℝ)) =
                C_skip * (x.M : ℝ) * Real.log (Real.log (x.M : ℝ)) / Real.log (x.M : ℝ) := by ring
            have hr2 : C_skip * (x.M : ℝ) * (2 / Real.sqrt (Real.log (x.M : ℝ))) =
                2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)) := by ring
            linarith
          have hSkip2 : ((highPrimePowers (leastPrimeOfInput x) x.N x.k).card : ℝ) ≤
              (2 : ℝ) ^ (2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) :=
            le_trans hSkip_x (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExpLe)
          have hSkip1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
            rw [← Real.rpow_zero (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
          have hH_r : (((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1 : ℕ) : ℝ) ≤
              2 * (2 : ℝ) ^ (2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by push_cast; linarith
          have hHE_r : (((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1 : ℕ) : ℝ) *
              (evalTimeNat U.C_eval x : ℝ) ≤
              6 * (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
            have hmul := mul_le_mul hH_r hEv_r (Nat.cast_nonneg _) (by positivity)
            have hadd : (2 : ℝ) ^ (2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) *
                (2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) =
                (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [c_comb]; ring
            linarith [show 2 * (2 : ℝ) ^ (2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) *
                (3 * (2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))) =
                6 * ((2 : ℝ) ^ (2 * C_skip * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) *
                (2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))) by ring]
          have hKM_nn : (0 : ℝ) ≤ (K_poly : ℝ) * (x.M : ℝ) ^ D_all := by positivity
          have ht_r : ((tmAlg3Main hL O).timeOf x : ℝ) ≤
              6 * (K_poly : ℝ) * (x.M : ℝ) ^ D_all *
                (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
            have hcast : ((tmAlg3Main hL O).timeOf x : ℝ) ≤
                ((K_poly * ((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1) *
                  x.M ^ D_all * evalTimeNat U.C_eval x : ℕ) : ℝ) := by exact_mod_cast hMT
            have hrearr : ((K_poly * ((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1) *
                  x.M ^ D_all * evalTimeNat U.C_eval x : ℕ) : ℝ) =
                ((K_poly : ℝ) * (x.M : ℝ) ^ D_all) *
                  ((((highPrimePowers (leastPrimeOfInput x) x.N x.k).card + 1 : ℕ) : ℝ) *
                    (evalTimeNat U.C_eval x : ℝ)) := by push_cast; ring
            have h2 := mul_le_mul_of_nonneg_left hHE_r hKM_nn
            linarith [show ((K_poly : ℝ) * (x.M : ℝ) ^ D_all) *
                (6 * (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))) =
                6 * (K_poly : ℝ) * (x.M : ℝ) ^ D_all *
                (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) by ring]
          have hRem_r : ((4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) ≤
              20 * (K_poly : ℝ) * (x.M : ℝ) ^ D_all *
                (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
            have h1 : ((4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) ≤
                20 * ((K_poly : ℝ) * (x.M : ℝ) ^ D_all) := by
              have hcast : ((4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) ≤
                  ((20 * K_poly * x.M ^ D_all : ℕ) : ℝ) := by exact_mod_cast hRem
              push_cast; push_cast at hcast; rw [mul_assoc] at hcast; exact hcast
            have h2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 20 * ((K_poly : ℝ) * (x.M : ℝ) ^ D_all)) hPowComb1
            linarith
          have hSum_eq : ((2 * (tmAlg3Main hL O).timeOf x + 4 * x.M +
                4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) =
              2 * ((tmAlg3Main hL O).timeOf x : ℝ) +
                ((4 * x.M + 4 * (natBitEnc (leastPrimeOfInput x)).length + 12 : ℕ) : ℝ) := by
            push_cast; ring
          have h100_eq : ((100 * K_poly : ℕ) : ℝ) * (x.M : ℝ) ^ D_all *
                (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) =
              100 * ((K_poly : ℝ) * (x.M : ℝ) ^ D_all *
                (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))) := by
            push_cast; ring
          have hE_nn : (0 : ℝ) ≤ (K_poly : ℝ) * (x.M : ℝ) ^ D_all *
              (2 : ℝ) ^ (c_comb * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by positivity
          linarith only [hSum_eq, h100_eq, ht_r, hRem_r, hE_nn]
      have hAbs_x := hAbs x.M x.M hM2 hM2 (by omega)
      have hFin_nat : 2 * (tmAlg3Main hL O).timeOf x + 4 * x.M +
            4 * (natBitEnc (leastPrimeOfInput x)).length + 12 ≤
          ⌈(2 : ℝ) ^ (C_t0 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))⌉₊ :=
        Nat.cast_le.mp (le_trans (le_trans hTotal_r hAbs_x) (Nat.le_ceil _))
      dsimp only [timeFn]; omega
    · dsimp only [spaceFn, C_s_nat]
      rw [Nat.mul_assoc]
      omega
  let wrapped := PrimeDirichletTM2.TM2.Main.tm2SpecToStrictIOComputable
    (tmAlg3Main hL O) timeFn spaceFn
    (fun x => (hBounds x).1) (fun x => (hBounds x).2)
  refine ⟨wrapped.1, wrapped.2.down.1, C_t, (C_s_nat : ℝ), D_all, hCt_pos,
    by exact_mod_cast (show 0 < C_s_nat by dsimp only [C_s_nat]; omega), fun x => ?_⟩
  rw [encodeAPInput_length]
  change (timeFn x.M : ℝ) ≤ _ ∧ (spaceFn x.M : ℝ) ≤ _
  constructor
  · have hM2 : 2 ≤ x.M := two_le_apM x
    have hlog_pos : 0 < Real.log (x.M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x.M by omega))
    have hsq_pos : 0 < Real.sqrt (Real.log (x.M : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hRatio : (1 : ℝ) ≤ (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)) := by
      have hlog_le : Real.log (x.M : ℝ) ≤ (x.M : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < x.M by omega) : (0 : ℝ) < (x.M : ℝ))
        linarith
      have hsq_le : Real.sqrt (Real.log (x.M : ℝ)) ≤ (x.M : ℝ) := by
        have h1 : Real.sqrt (Real.log (x.M : ℝ)) ≤ Real.sqrt ((x.M : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hM1r : (1 : ℝ) ≤ (x.M : ℝ) := by exact_mod_cast (show 1 ≤ x.M by omega)
          nlinarith
        rwa [Real.sqrt_sq (by exact_mod_cast (Nat.zero_le x.M))] at h1
      exact (one_le_div hsq_pos).mpr hsq_le
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : 2 * ((x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) =
                  2 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)) := by ring
              linarith)
    have hE0_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C_t0 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
    have hceil := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (C_t0 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))))
    dsimp only [timeFn]; push_cast
    calc (⌈(2 : ℝ) ^ (C_t0 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))⌉₊ : ℝ) + 1
        ≤ 4 * (2 : ℝ) ^ (C_t0 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by linarith
      _ ≤ (2 : ℝ) ^ (2 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) *
          (2 : ℝ) ^ (C_t0 * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) :=
          mul_le_mul_of_nonneg_right h2pow (by linarith)
      _ = (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [C_t]; ring
  · dsimp only [spaceFn]; push_cast; exact le_rfl

end PrimeDirichletTM2.TM2.SubexpLeastPrime
