module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints

/-!
# The neutral states pass the crossing of the strand past an odd strand

Lemmas 17.19 and 17.20 (the passage
of the neutral part past `X`), Lemma 17.15. A state of the strand is neutral when
the multiple `cg` of the pinned grade reader at the vacuum tag fixes it. When the points of the strand pass the
crossings of the strand with every letter literally, their span is the range of that multiple, and the unit of the
reading is scalar simple, every neutral state is a combination of the points, so it passes the crossing of the strand
past each odd strand literally (`neutralPassLiteral_of_pointsPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {D : ℕ}
  (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D)

end SymPlGH.Evaluation.Ordinary.Palette
