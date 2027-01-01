module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalStageRowOrder

/-!
# Final recovered right rows of original base vertices

The cumulative physical ledger already follows original base vertices
through every foreign-label replacement. Here their exact final right
row is exposed with its unchanged label, ordered port count, and
relative row order. These are the ordinary-prefix rows in the mixed
CSP printer comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)
  (host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight))

/-- Exact final recovered right-row index of an original base-palette
vertex with a true-side label. -/
noncomputable def PhysicalBaseVertex.finalRecoveredRightIndex
    (old : PhysicalBaseVertex P newLeft newRight host)
    (hside : (host.code.signatureCode old.1).1 = true) :
    Fin (((eliminateForeignLabels P newLeft newRight family host).final
      ).recoveredInput P).val.right.length := by
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  have hvertex : labelledVertexSide final.code
      (eliminateForeignLabelsBaseVertex P newLeft newRight family host old) =
        true := by
    exact (congrArg Prod.fst
      (eliminateForeignLabelsBaseVertex_label P newLeft newRight
        family host old)).trans hside
  exact Fin.cast
    (recoverClosedRawCode_rowCounts final.code final.plane.wellFormed
      final.closed final.plane.colorConsistent.2).2.symm
    ((labelledSideVertexEquiv final.code true)
      ⟨eliminateForeignLabelsBaseVertex P newLeft newRight family host old,
        hvertex⟩)

/-- The indexed recovered row is precisely the original base
vertex's final physical row. -/
theorem PhysicalBaseVertex.finalRecoveredRightRow
    (old : PhysicalBaseVertex P newLeft newRight host)
    (hside : (host.code.signatureCode old.1).1 = true) :
    let final := (eliminateForeignLabels P newLeft newRight family host).final
    let vertex := eliminateForeignLabelsBaseVertex
      P newLeft newRight family host old
    let hvertex : labelledVertexSide final.code vertex = true :=
      (congrArg Prod.fst
        (eliminateForeignLabelsBaseVertex_label P newLeft newRight
          family host old)).trans hside
    (final.recoveredInput P).val.right.get
        (old.finalRecoveredRightIndex P newLeft newRight family host hside) =
      recoverTrueRow final.code final.plane.wellFormed final.closed
        final.plane.colorConsistent.2 ⟨vertex, hvertex⟩ := by
  dsimp only
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  let vertex : {vertex : Fin final.code.shape.vertexCount //
      labelledVertexSide final.code vertex = true} :=
    ⟨eliminateForeignLabelsBaseVertex P newLeft newRight family host old,
      (congrArg Prod.fst
        (eliminateForeignLabelsBaseVertex_label P newLeft newRight
          family host old)).trans hside⟩
  have hrow := recoverClosedRawCode_right_get final.code
    final.plane.wellFormed final.closed final.plane.colorConsistent.2
    ((labelledSideVertexEquiv final.code true) vertex)
  simpa [PhysicalBaseVertex.finalRecoveredRightIndex, final, vertex,
    ClosedPalettePlaneCode.recoveredInput,
    PalettePlaneCode.recoveredPlaneInput] using hrow

/-- An ordinary source right row keeps its literal palette label. -/
theorem PhysicalBaseVertex.finalRecoveredRightRow_label
    (old : PhysicalBaseVertex P newLeft newRight host)
    (hside : (host.code.signatureCode old.1).1 = true) :
    ((((eliminateForeignLabels P newLeft newRight family host).final
      ).recoveredInput P).val.right.get
        (old.finalRecoveredRightIndex P newLeft newRight family host hside)).label =
          (host.code.signatureCode old.1).2 := by
  rw [old.finalRecoveredRightRow P newLeft newRight family host hside]
  exact congrArg Prod.snd
    (eliminateForeignLabelsBaseVertex_label P newLeft newRight
      family host old)

/-- The same row preserves the original number of ordered ports,
including zero-arity ordinary constraints. -/
theorem PhysicalBaseVertex.finalRecoveredRightRow_ports_length
    (old : PhysicalBaseVertex P newLeft newRight host)
    (hside : (host.code.signatureCode old.1).1 = true) :
    ((((eliminateForeignLabels P newLeft newRight family host).final
      ).recoveredInput P).val.right.get
        (old.finalRecoveredRightIndex P newLeft newRight family host hside)).ports.length =
          host.code.shape.arity old.1 := by
  rw [old.finalRecoveredRightRow P newLeft newRight family host hside]
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  have hvertex : labelledVertexSide final.code
      (eliminateForeignLabelsBaseVertex P newLeft newRight family host old) =
        true :=
    (congrArg Prod.fst
      (eliminateForeignLabelsBaseVertex_label P newLeft newRight
        family host old)).trans hside
  have hlen := recoverTrueRow_ports_length final.code
    final.plane.wellFormed final.closed final.plane.colorConsistent.2
    ⟨eliminateForeignLabelsBaseVertex P newLeft newRight family host old,
      hvertex⟩
  exact hlen.trans (eliminateForeignLabelsBaseVertex_arity
    P newLeft newRight family host old)

end SymPlGH.Bridge
