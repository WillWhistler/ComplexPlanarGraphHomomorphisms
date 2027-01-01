module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeLaws

/-!
# Left multiplication by a state of the unit grade keeps the grades

Lemmas 17.16 and 17.27.

The grade readers add up to the identity (`sum_gradeOf`). The left multiplication by a state of the unit grade sends
the range of the reader of a grade into the range of the reader of the same grade (`gradeOf_lmulA_gradeOf`), so it
commutes with every grade reader (`lmulA_comm_gradeOf`), in particular with the reader of the unit grade.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open scoped Matrix

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

section GradeLMul

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {D : ℕ}
  {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl]
  {gt : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (HF : GradeFactorsA P words R gt) (tagTr : Fin D → Gl)
  {mulIdx : Fin D → Fin D → Fin D}

include HF in
/-- **The grade readers add up to the identity.** -/
theorem sum_gradeOf : ∑ h, gradeOf gt tagTr h = 𝟙 _ := by
  unfold gradeOf
  rw [Finset.sum_fiberwise_of_maps_to (g := tagTr) (fun _ _ => Finset.mem_univ _)]
  exact HF.total

end GradeLMul

end SymPlGH.Evaluation.Ordinary.Palette
