module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyInitialSourceHost

/-!
# Foreign labels in the induced temporary copy host

Each source variable supplies one physical left copy row whose label
lies beyond the original fixed palette. If there are no variables,
the temporary extension has no new signatures and every certified
host over it is already supported by the fixed palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)

/-- The temporary palette has no new signatures when the CSP has no
variables. Every certified temporary host then has zero foreign
vertices, regardless of its particular planar shape. -/
theorem temporaryHost_foreignCount_zero_of_noVariables
    (hzero : Fintype.card problem.Variable = 0)
    (host : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures problem numbering) [])) :
    foreignVertexCount P.palette host.code = 0 := by
  have hnew : booleanDirectCopySignatures problem numbering = [] := by
    apply List.length_eq_zero_iff.mp
    simpa using hzero
  have hsupport : PaletteSupported P.palette host.code := by
    intro vertex
    have h := host.plane.colorConsistent.1 vertex
    simpa [hnew, Palette.extend, paletteSide] using h
  exact foreignVertexCount_eq_zero_of_supported P.palette
    host.code hsupport

/-- One numbered source variable already witnesses a foreign label
in the induced official temporary host. -/
theorem BooleanCSPPlanarIncidenceInput.temporaryHost_foreignCount_pos
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette)
    (v : problem.Variable) :
    0 < foreignVertexCount P.palette
      (temporaryCopyClosedHost P problem embedding right
        (embedding.numbering.markerSchedule problem)
        (embedding.temporaryCopyTargetMapMatches_induced P
          problem right)).code := by
  let n := embedding.numbering
  let raw := n.physicalTargetCode problem
    (n.copyPortOrder problem)
    (P.palette.extend (booleanDirectCopySignatures problem n) [])
    (right.direct problem n P.palette)
  let row : Fin raw.left.length :=
    ⟨(n.variableIndex v).val, by
      simp [raw, BooleanCSPIncidenceCodeOrder.physicalTargetCode]⟩
  let vertex : Fin
      (temporaryCopyClosedHost P problem embedding right
        (n.markerSchedule problem)
        (embedding.temporaryCopyTargetMapMatches_induced P
          problem right)).code.shape.vertexCount :=
    Fin.cast (by rfl) (Fin.castAdd raw.right.length row)
  apply foreignVertexCount_pos_of_foreign P.palette _ vertex
  change IsForeignLabel P.palette
    (closedVertexLabel raw (Fin.castAdd raw.right.length row))
  simp only [closedVertexLabel_left, IsForeignLabel,
    paletteSide, Bool.false_eq_true, ite_false]
  simp [raw, row,
    BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    BooleanCSPFixedRightResource.direct,
    booleanTemporaryCopyLabel]

end SymPlGH.Bridge
