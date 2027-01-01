module

public import SymPlGH.Problem.Planar.PlanarPottsClosedShapeVertexColours
public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeClause
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeCode
public import SymPlGH.Problem.Planar.PlanarPottsPendantColouring
public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeOpenShape
public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import SymPlGH.Source.CanonicalRotation
public import SymPlGH.Diagram.CodeBoundaryRelabel
public import SymPlGH.Source.Permutation.PermutationSigmaOrbit
public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeBoundary
public import Mathlib.Data.Fintype.BigOperators
public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeClauseDiscConnected
public import SymPlGH.Diagram.CodeOrientedSubstitutionArity

/-!
# Physical vertex-colour blocks of one clause-disc substitution

The inserted closed shape has an initial block of surviving host
vertices and a final block of eleven cell vertices. Every one of
these vertices has a port. Thus all proper output colourings can be
viewed as two vertex-colour tables, with physical pairing inequalities
that split into host, cell, and three cross-edge cases.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Diagram

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

private theorem discInterface
    (hdegree : presentation.arity clause = 3) :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

/-- The output has exactly the survivor and eleven-cell vertex blocks. -/
theorem oneInThreeDisc_vertexCount :
    (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount =
      (presentation.vertexCount - 1) + 11 := by
  exact presentation.toShapeCode.substituteReversedBoundary_vertexCount
    (presentation.toShapeCode_wellFormed hplane.1) clause
    oneInThreeClauseOpenShape oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)

/-- Unrestricted vertex-colour tables split exactly into surviving
host and inserted cell tables, before any edge predicate is imposed. -/
noncomputable def oneInThreeDiscVertexBlockEquiv :
    (Fin (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount → Fin 3) ≃
    ((Fin (presentation.vertexCount - 1) → Fin 3) ×
      (Fin 11 → Fin 3)) := by
  let index :
      (Fin (presentation.vertexCount - 1) ⊕ Fin 11) ≃
        Fin (insertOneInThreeClauseDisc
          presentation hplane clause hdegree).vertexCount :=
    finSumFinEquiv.trans
      (finCongr (oneInThreeDisc_vertexCount
        presentation hplane clause hdegree).symm)
  exact (Equiv.piCongrLeft (fun _ => Fin 3) index).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- The block equivalence reads the host part of a colouring from the first vertices. -/
@[simp] theorem oneInThreeDiscVertexBlockEquiv_host
    (colour : Fin (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount → Fin 3)
    (vertex : Fin (presentation.vertexCount - 1)) :
    (oneInThreeDiscVertexBlockEquiv
      presentation hplane clause hdegree colour).1 vertex =
      colour (Fin.cast
        (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm
        (Fin.castAdd 11 vertex)) := by
  simp [oneInThreeDiscVertexBlockEquiv,
    Equiv.sumArrowEquivProdArrow_apply_fst]

/-- The block equivalence reads the cell part of a colouring from the last eleven vertices. -/
@[simp] theorem oneInThreeDiscVertexBlockEquiv_cell
    (colour : Fin (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount → Fin 3)
    (vertex : Fin 11) :
    (oneInThreeDiscVertexBlockEquiv
      presentation hplane clause hdegree colour).2 vertex =
      colour (Fin.cast
        (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm
        (Fin.natAdd (presentation.vertexCount - 1) vertex)) := by
  simp [oneInThreeDiscVertexBlockEquiv,
    Equiv.sumArrowEquivProdArrow_apply_snd]

end SymPlGH.Problem
