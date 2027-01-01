module

public import SymPlGH.Complexity.Structured.BooleanFullPhasePivotStep
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPolar
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
/-!
# Interpret the full-phase packet on an alternating polar matrix

If every diagonal of the full polar form is zero, phase parity is
even at every basis vector. The physical full-phase packet
then has zero pivot-to-remainder crosses and its pair output is the
usual alternating matrix update. Thus that packet can serve as the
two-variable branch of a phase-preserving recursion.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

/-- The parity of a `ZMod 4` phase given by a tag in `Fin 4` is that tag read in `ZMod 2`. -/
theorem phaseParity_fin4 (tag : Fin 4) :
    phaseParity ((tag.val : ZMod 4)) =
      (tag.val : ZMod 2) := by
  fin_cases tag <;> decide

/-- With even pivot tags, the full pair update is the ordinary
alternating matrix update. -/
theorem booleanFullPivotPair_even
    (pivot : BooleanMatrixPosition)
    (matrix : BooleanMatrix)
    (phases : List (Fin 4))
    (hp : oddPhaseBit (booleanPhaseGet phases pivot.1) = false)
    (hq : oddPhaseBit (booleanPhaseGet phases pivot.2) = false)
    (position : BooleanMatrixPosition) :
    booleanFullPivotPair ((pivot, matrix), phases) position =
      booleanPivotCell (pivot, matrix) position := by
  simp [booleanFullPivotPair, booleanPivotCell,
    pivotFullPair, hp, hq]

end SymPlGH.Complexity.Structured
