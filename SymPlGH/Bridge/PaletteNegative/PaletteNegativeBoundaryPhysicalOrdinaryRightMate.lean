module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalCanonicalRightMate
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingCumulative
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalCanonicalBaseRight
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialRightLeftScope

/-!
# Final mate of an ordinary source right port

An ordinary right row is a persistent base-palette vertex. Its old
incidence edge has a unique left endpoint in the canonical physical
host. Both endpoints survive every foreign-label replacement, so the
same ordered ports remain paired in the final physical shape.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))

/-- An ordinary right port remains paired to its original left-row
endpoint after the complete physical substitution. The source port
number is reversed only when entering the closed-shape flag. -/
theorem canonicalOrdinaryRightPort_finalBaseLeft
    (source : PlaneInput (P.extend [] newRight))
    (family : FixedPaletteSubstitution P [] newRight)
    (index : Fin source.val.right.length)
    (hbase : (source.val.right.get index).label <
      P.palette.right.length)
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
    let oldRight := canonicalBaseRightVertex P newRight source index hbase
    let oldLeft := (canonicalBaseLeftVertexEquiv P newRight source left.1).1
    ∃ oldLeftPort : Fin (host.code.shape.arity oldLeft.1),
      let final := eliminateForeignLabels P [] newRight family host
      final.final.code.shape.pairing
        (final.final.code.shape.portFlag
          (eliminateForeignLabelsBaseVertex P [] newRight
            family host oldRight)
          (Fin.cast (eliminateForeignLabelsBaseVertex_arity
            P [] newRight family host oldRight).symm physical_port)) =
        final.final.code.shape.portFlag
          (eliminateForeignLabelsBaseVertex P [] newRight
            family host oldLeft)
          (Fin.cast (eliminateForeignLabelsBaseVertex_arity
            P [] newRight family host oldLeft).symm oldLeftPort) := by
  dsimp only
  obtain ⟨oldLeftPort, hpair⟩ :=
    canonicalForeignRightPort_pairedSourceLeft P newRight source
      index storedPort physical_port hphysical
  refine ⟨oldLeftPort, ?_⟩
  exact eliminateForeignLabelsBaseVertex_pairing
    P [] newRight family (canonicalExtendedHost P [] newRight source)
    (canonicalBaseRightVertex P newRight source index hbase)
    ((canonicalBaseLeftVertexEquiv P newRight source
      ((sidePortEquiv source.val.left source.property.1.2.2.1).symm
        (edgeAt source.val.right ⟨index, storedPort⟩)).1).1)
    physical_port oldLeftPort hpair

end SymPlGH.Bridge
