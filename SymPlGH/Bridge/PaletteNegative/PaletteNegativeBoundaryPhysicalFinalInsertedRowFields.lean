module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionFinalRows

/-!
# Recovered fields of an inserted physical right row

The cumulative origin names an exact final recovered row, including
when later substitutions shift its numeric index. Its label and port
count are the original selected gadget vertex's label and arity.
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

/-- The recovered final row of an inserted right vertex carries the label of its source vertex. -/
theorem finalRecoveredRightRow_label
    (origin : PhysicalInsertedOrigin P newLeft newRight family host)
    (hside : origin.sourceLabel.1 = true) :
    let final := (eliminateForeignLabels P newLeft newRight family host).final
    let raw := recoverClosedRawCode final.code final.plane.wellFormed
      final.closed final.plane.colorConsistent.2
    (raw.right.get (origin.finalRecoveredRightIndex P
      newLeft newRight hside)).label = origin.sourceLabel.2 := by
  dsimp only
  rw [origin.finalRecoveredRightRow P newLeft newRight hside]
  exact congrArg Prod.snd
    (origin.finalVertex_label P newLeft newRight)

/-- The recovered final row of an inserted right vertex has as many ports as its source vertex. -/
theorem finalRecoveredRightRow_ports_length
    (origin : PhysicalInsertedOrigin P newLeft newRight family host)
    (hside : origin.sourceLabel.1 = true) :
    let final := (eliminateForeignLabels P newLeft newRight family host).final
    let raw := recoverClosedRawCode final.code final.plane.wellFormed
      final.closed final.plane.colorConsistent.2
    (raw.right.get (origin.finalRecoveredRightIndex P
      newLeft newRight hside)).ports.length = origin.sourceArity := by
  dsimp only
  rw [origin.finalRecoveredRightRow P newLeft newRight hside]
  let final := (eliminateForeignLabels P newLeft newRight family host).final
  let vertex : {vertex : Fin final.code.shape.vertexCount //
      labelledVertexSide final.code vertex = true} :=
    ⟨origin.finalVertex,
      (congrArg Prod.fst
        (origin.finalVertex_label P newLeft newRight)).trans hside⟩
  change (recoverTrueRow final.code final.plane.wellFormed
    final.closed final.plane.colorConsistent.2 vertex).ports.length = _
  exact (recoverTrueRow_ports_length final.code final.plane.wellFormed
    final.closed final.plane.colorConsistent.2 vertex).trans
      (origin.finalVertex_arity P newLeft newRight)

end PhysicalInsertedOrigin

end SymPlGH.Bridge
