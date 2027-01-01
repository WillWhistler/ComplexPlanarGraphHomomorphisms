module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Family
public import SymPlGH.Evaluation.Odd.Detectors.BridgeCable

/-!
# The double passage of a two-letter word of a detector family (Section 15)

See Section 15.

For two detectors `a`, `b` of a family, the word `a b` passes the letters by passing `b`, then `a`
(`DetectorFamily.pairLetters`). When the double passages of the letters of the family are trivial, so is the double
passage of the word `a b` through itself (`DetectorFamily.pairWord_symm`): the cabled passage is the interchange of
the four passages of the letters, and the double passages cancel factor by factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace DetectorFamily

variable {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

/-- **The passages of the word `a b` of two detectors through the letters**: pass `b`, then `a`. -/
def pairLetters (a b : F.Ξ) :
    ALetters d A.obj (aread A.obj (FreeMonoidalCategory.of (F.letter a) ⊗ FreeMonoidalCategory.of (F.letter b))) :=
  fun l => (F.letters a l).tensorLeft (F.letters b l)

end DetectorFamily

end SymPlGH.Evaluation.Odd.Detectors.Alpha
