module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionCumulative

/-!
# Literal recovered rows of cumulative physical substitutions

The cumulative vertex trace can be read at an exact row index in the
final recovered RawCode. The index uses the canonical side-vertex
equivalence, so repeated labels never affect the lookup.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  {family : FixedPaletteSubstitution P newLeft newRight}
  {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}

namespace PhysicalInsertedOrigin

/-- Exact row index of an inserted true-side vertex in the final
recovered code, after every later physical insertion. -/
noncomputable def finalRecoveredRightIndex
    (origin : PhysicalInsertedOrigin P newLeft newRight family host)
    (hside : origin.sourceLabel.1 = true) :
    Fin ((recoverClosedRawCode
      (eliminateForeignLabels P newLeft newRight family host).final.code
      (eliminateForeignLabels P newLeft newRight family host).final.plane.wellFormed
      (eliminateForeignLabels P newLeft newRight family host).final.closed
      (eliminateForeignLabels P newLeft newRight family host).final.plane.colorConsistent.2
      ).right.length) := by
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  have hvertex : labelledVertexSide final.code origin.finalVertex = true :=
    (congrArg Prod.fst
      (origin.finalVertex_label P newLeft newRight)).trans hside
  exact Fin.cast
    (recoverClosedRawCode_rowCounts final.code
      final.plane.wellFormed final.closed
      final.plane.colorConsistent.2).2.symm
    ((labelledSideVertexEquiv final.code true)
      ⟨origin.finalVertex, hvertex⟩)

/-- This exact final right-row index reads the physical row of the
same inserted vertex. -/
theorem finalRecoveredRightRow
    (origin : PhysicalInsertedOrigin P newLeft newRight family host)
    (hside : origin.sourceLabel.1 = true) :
    let final := (eliminateForeignLabels P newLeft newRight family host).final
    let hvertex : labelledVertexSide final.code origin.finalVertex = true :=
      (congrArg Prod.fst
        (origin.finalVertex_label P newLeft newRight)).trans hside
    (recoverClosedRawCode final.code final.plane.wellFormed
      final.closed final.plane.colorConsistent.2).right.get
        (origin.finalRecoveredRightIndex P newLeft newRight hside) =
      recoverTrueRow final.code final.plane.wellFormed
        final.closed final.plane.colorConsistent.2
        ⟨origin.finalVertex, hvertex⟩ := by
  dsimp only
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  let vertex : {vertex : Fin final.code.shape.vertexCount //
      labelledVertexSide final.code vertex = true} :=
    ⟨origin.finalVertex,
      (congrArg Prod.fst
        (origin.finalVertex_label P newLeft newRight)).trans hside⟩
  have hrow := recoverClosedRawCode_right_get final.code
    final.plane.wellFormed final.closed
    final.plane.colorConsistent.2
    ((labelledSideVertexEquiv final.code true) vertex)
  simpa [finalRecoveredRightIndex, final, vertex] using hrow

end PhysicalInsertedOrigin
end SymPlGH.Bridge
