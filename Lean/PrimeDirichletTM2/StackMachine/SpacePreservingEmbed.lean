import PrimeDirichletTM2.StackMachine.StrictInputOutput

/-!
# Space-Preserving Embedding of `TM2IODiscipline` Machines into `TM2Spec`

Provides exact space-preserving lifts into `TM2Spec`:
- `TM2Spec.of_perInstanceOutputs`: lifts any `M : TM2ComputableAux αΓ βΓ` obeying
  `TM2IODiscipline M.tm` with per-instance `Nonempty (TM2OutputsInTimeSpace M.tm ... (T a) (S a))`
  (the exact output signature of `Model.BTNOracleTM2`!) into a `TM2Spec ea eb f` with
  `timeOf a = T a` and `spaceOf a = S a + (ea a).length + (eb (f a)).length`.
- `TM2Spec.of_tm2ComputableInTimeSpace`: specializes this to any
  `M : TM2ComputableInTimeSpace ea eb f` obeying `TM2IODiscipline M.tm`
  (such as `Model.LinearSpaceMulTM2 κ`!), preserving linear `O(L)` total stack space.
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2

/-- Exact space-preserving lift of any `TM2ComputableAux` with `TM2IODiscipline` and
per-instance `Nonempty (TM2OutputsInTimeSpace ...)` into `TM2Spec`. -/
noncomputable def TM2Spec.of_perInstanceOutputs
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableAux αΓ βΓ) (hIO : Model.TM2IODiscipline M.tm)
    (T S : α → ℕ)
    (hRuns : ∀ a : α,
      Nonempty (TM2OutputsInTimeSpace M.tm
        ((ea a).map M.inputAlphabet.invFun)
        (some ((eb (f a)).map M.outputAlphabet.invFun))
        (T a) (S a))) :
    TM2Spec ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf := T
  spaceOf a := S a + (ea a).length + (eb (f a)).length
  runs a := by
    have hout := Classical.choice (hRuns a)
    refine ⟨hout.toEvalsToInTime, fun i hi c hc => ?_⟩
    have htot := totalSubSpace_le_of_io_monotone M.tm
      (fun l => Main.specStmtNoPush_to_tm2 (hIO.2.1 l))
      (fun l => Main.specStmtWriteOnly_to_noPop (hIO.2.2 l))
      hout i hi c hc
    simpa only [List.length_map] using htot

/-- Exact space-preserving lift of any `TM2ComputableInTimeSpace` with `TM2IODiscipline`
into `TM2Spec` (preserving linear `O(L)` space for `LinearSpaceMulTM2`). -/
noncomputable def TM2Spec.of_tm2ComputableInTimeSpace
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInTimeSpace ea eb f) (hIO : Model.TM2IODiscipline M.tm) :
    TM2Spec ea eb f :=
  TM2Spec.of_perInstanceOutputs M.toTM2ComputableAux hIO
    (fun a => M.time (ea a).length)
    (fun a => M.space (ea a).length)
    (fun a => ⟨M.outputsFun a⟩)

end PrimeDirichletTM2.TM2
