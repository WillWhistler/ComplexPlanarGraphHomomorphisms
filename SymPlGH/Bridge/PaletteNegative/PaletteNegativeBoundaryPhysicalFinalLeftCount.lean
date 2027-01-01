module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSideCount

/-!
# Left-shore count from complete physical vertex provenance

Every final left vertex is either an original surviving base-palette
host vertex or a vertex inserted by a replacement gadget. This is the
left-shore counterpart of the checked right count, before adding the
isolated circle variables of the generic CSP writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

/-- After eliminating foreign labels, the left vertices are the left base vertices plus the left
    inserted origins. -/
theorem eliminateForeignLabels_finalLeftVertexCount
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let final := (eliminateForeignLabels P newLeft newRight family host).final
    Fintype.card {vertex : Fin final.code.shape.vertexCount //
        labelledVertexSide final.code vertex = false} =
      Fintype.card {old : PhysicalBaseVertex P newLeft newRight host //
        (host.code.signatureCode old.1).1 = false} +
      Fintype.card {origin : PhysicalInsertedOrigin P newLeft newRight family host //
        origin.sourceLabel.1 = false} := by
  classical
  dsimp only
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  let e := eliminateForeignLabelsFinalVertexEquiv
    P newLeft newRight family host
  let sourceSide :
      (PhysicalBaseVertex P newLeft newRight host ⊕
        PhysicalInsertedOrigin P newLeft newRight family host) → Bool :=
    Sum.elim (fun old => (host.code.signatureCode old.1).1)
      (fun origin => origin.sourceLabel.1)
  have hside (src : PhysicalBaseVertex P newLeft newRight host ⊕
      PhysicalInsertedOrigin P newLeft newRight family host) :
      sourceSide src = labelledVertexSide final.code (e src) := by
    cases src with
    | inl old =>
        exact (congrArg Prod.fst
          (eliminateForeignLabelsBaseVertex_label
            P newLeft newRight family host old)).symm
    | inr origin =>
        exact (congrArg Prod.fst
          (origin.finalVertex_label P newLeft newRight)).symm
  have hsubtype :
      {src : PhysicalBaseVertex P newLeft newRight host ⊕
          PhysicalInsertedOrigin P newLeft newRight family host //
        sourceSide src = false} ≃
      {vertex : Fin final.code.shape.vertexCount //
        labelledVertexSide final.code vertex = false} :=
    e.subtypeEquiv (fun src => by rw [hside src])
  calc
    Fintype.card {vertex : Fin final.code.shape.vertexCount //
        labelledVertexSide final.code vertex = false} =
      Fintype.card {src : PhysicalBaseVertex P newLeft newRight host ⊕
          PhysicalInsertedOrigin P newLeft newRight family host //
        sourceSide src = false} :=
      Fintype.card_congr hsubtype.symm
    _ = Fintype.card {old : PhysicalBaseVertex P newLeft newRight host //
          (host.code.signatureCode old.1).1 = false} +
        Fintype.card {origin : PhysicalInsertedOrigin P newLeft newRight family host //
          origin.sourceLabel.1 = false} := by
      rw [Fintype.card_congr (Equiv.subtypeSum
        (p := fun src => sourceSide src = false)), Fintype.card_sum]
      rfl

end SymPlGH.Bridge
