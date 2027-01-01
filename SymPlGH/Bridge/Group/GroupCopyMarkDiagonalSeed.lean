module

public import SymPlGH.Core.Finite.FiniteGroupCopyMarkGraphMatrices
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPottsPrintedConnectivity
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalReduction
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Core.Finite.FiniteGroupCopyFeedback
public import SymPlGH.Bridge.FixedPairingVocabulary
public import SymPlGH.Bridge.GraphMatrixActualCSPGeneral
/-!
# Actual copied-mark diagonal seeds

A copied mark may be used by the costed CSP compiler only when the
complete physical operator is an actual palette gadget. The resource
below records that gadget and the exact copying-contraction equation.
The finite-table theorem proves its diagonal value for every arity
and arbitrary zeros. It does not manufacture the gadget from an
abstract span, nor assume an adjoint or conjugate mark.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

/-- One complete actual physical diagonalization of a mark through
the copying contraction. The equation describes the precise gadget
semantics; all palette, planarity and boundary certificates are in
`actual`. -/
structure ActualCopiedMarkDiagonal
    (palette : Palette F d) {arity : ℕ}
    (mark : (Fin arity → Domain d) → F) where
  actual : ActualPaletteFixedWidthOperator palette arity
  matrix_contraction :
    actual.val.operatorMatrix =
      fun output input =>
        groupCopyMarkDiagonalContraction mark output input

end SymPlGH.Bridge
