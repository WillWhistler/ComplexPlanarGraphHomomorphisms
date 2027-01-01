module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseLeftEquiv
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSelectedForeignConnection
public import SymPlGH.Bridge.CanonicalRecoveredRightEdge

/-!
# Canonical original right-port mate as a source left row

The direct closed shape reverses each row's local physical port
number. A right physical port whose number is the reversal of one
stored source port is paired to the left row carrying that same edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))

/-- The selected original right port's opposite endpoint is the
source variable left row selected by that raw edge. -/
theorem canonicalForeignRightPort_pairedSourceLeft
    (source : PlaneInput (P.extend [] newRight))
    (index : Fin source.val.right.length)
    (storedPort : Fin (source.val.right.get index).ports.length)
    (physical_port : Fin
      ((canonicalExtendedHost P [] newRight source).code.shape.arity
        (Fin.natAdd source.val.left.length index)))
    (hphysical : physical_port.val = (Fin.rev storedPort).val) :
    let code := source.val
    let hleft := source.property.1.2.2.1
    let right : RowPort code.right := ⟨index, storedPort⟩
    let left := (sidePortEquiv code.left hleft).symm
      (edgeAt code.right right)
    let host := canonicalExtendedHost P [] newRight source
    let old := (canonicalBaseLeftVertexEquiv P newRight source left.1).1
    ∃ oldPort : Fin (host.code.shape.arity old.1),
      host.code.shape.pairing
          (host.code.shape.portFlag
            (Fin.natAdd source.val.left.length index) physical_port) =
        host.code.shape.portFlag old.1 oldPort := by
  dsimp only
  let code := source.val
  let hleft := source.property.1.2.2.1
  let hright := source.property.1.2.2.2
  let right : RowPort code.right := ⟨index, storedPort⟩
  let left := (sidePortEquiv code.left hleft).symm
    (edgeAt code.right right)
  let host := canonicalExtendedHost P [] newRight source
  let old := (canonicalBaseLeftVertexEquiv P newRight source left.1).1
  have hold : old.1 = Fin.castAdd code.right.length left.1 := rfl
  let oldPort : Fin (host.code.shape.arity old.1) :=
    Fin.cast (by
      change (code.left.get left.1).ports.length =
        closedVertexArity code old.1
      rw [hold]
      simp [closedVertexArity]) (Fin.rev left.2)
  refine ⟨oldPort, ?_⟩
  have hpair := canonicalTruePort_pairedFalse code hleft hright right
  have hport : physical_port =
      (canonicalTruePort code hleft hright right).2 := Fin.ext hphysical
  rw [hport]
  exact hpair

/-- After all foreign substitutions, the boundary port selected from
an original right-row port is paired to that port's original source
left row. This identifies the physical endpoint independently of the
labels on other foreign rows. -/
theorem canonicalForeignRightPort_finalBaseLeft
    (source : PlaneInput (P.extend [] newRight))
    (family : FixedPaletteSubstitution P [] newRight)
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P [] newRight family
      (canonicalExtendedHost P [] newRight source) ordinal)
    (new : PhysicalInsertionStage.GadgetVertex P [] newRight family stage)
    (newPort : Fin (PhysicalInsertionStage.toOrigin P [] newRight
      family stage new).sourceArity)
    (index : Fin source.val.right.length)
    (storedPort : Fin (source.val.right.get index).ports.length)
    (physical_port : Fin
      ((canonicalExtendedHost P [] newRight source).code.shape.arity
        (Fin.natAdd source.val.left.length index)))
    (hphysical : physical_port.val = (Fin.rev storedPort).val)
    (hconnection : PhysicalInsertionStage.SelectedGadgetConnection
      P [] newRight family stage
        (Fin.natAdd source.val.left.length index)
        physical_port new newPort) :
    let code := source.val
    let hleft := source.property.1.2.2.1
    let right : RowPort code.right := ⟨index, storedPort⟩
    let left := (sidePortEquiv code.left hleft).symm
      (edgeAt code.right right)
    let host := canonicalExtendedHost P [] newRight source
    let old := (canonicalBaseLeftVertexEquiv P newRight source left.1).1
    ∃ oldPort : Fin (host.code.shape.arity old.1),
      let final := eliminateForeignLabels P [] newRight family host
      final.final.code.shape.pairing
        (final.final.code.shape.portFlag
          (eliminateForeignLabelsBaseVertex P [] newRight family host old)
          (Fin.cast (eliminateForeignLabelsBaseVertex_arity
            P [] newRight family host old).symm oldPort)) =
        (PhysicalInsertionStage.toOrigin P [] newRight family stage
          new).finalFlag P [] newRight newPort := by
  dsimp only
  obtain ⟨oldPort, hpair⟩ :=
    canonicalForeignRightPort_pairedSourceLeft P newRight source
      index storedPort physical_port hphysical
  exact ⟨oldPort,
    PhysicalInsertionStage.selectedGadgetConnection_finalPairing
      P [] newRight family stage
      (Fin.natAdd source.val.left.length index) physical_port
      ((canonicalBaseLeftVertexEquiv P newRight source
        ((sidePortEquiv source.val.left source.property.1.2.2.1).symm
          (edgeAt source.val.right ⟨index, storedPort⟩)).1).1)
      oldPort new newPort hpair hconnection⟩

end SymPlGH.Bridge
