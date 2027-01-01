module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingCumulative

/-!
# Pairing of arbitrary surviving host ports

The eventual selected foreign right vertex is not a base-palette
vertex before its own replacement. This one-step theorem therefore
tracks any two host vertices that survive a different replacement,
retaining their ordered physical ports and edge pairing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))

namespace ClosedPalettePlaneCode

/-- The output vertex occupied by an arbitrary surviving host vertex,
including a foreign row selected only at a later stage. -/
noncomputable def replaceForeignSurvivorVertex
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed}) :
    Fin (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.vertexCount :=
  host.replaceForeignVertexEquiv P newLeft newRight family
    removed hforeign
    (Sum.inl (host.code.shape.survivingVertexEquiv removed old))

/-- A surviving vertex keeps its label after replacing a foreign vertex. -/
theorem replaceForeignSurvivorVertex_label
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed}) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.signatureCode
        (host.replaceForeignSurvivorVertex P newLeft newRight
          family removed hforeign old) =
      host.code.signatureCode old.1 := by
  have h := (host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign).survivorLabel
      (host.code.shape.survivingVertexEquiv removed old)
  simpa [replaceForeignSurvivorVertex,
    ClosedPalettePlaneCode.replaceForeignLabelLedger,
    ClosedPalettePlaneCode.replaceForeignVertexLedger,
    OrientedReplacementVertexLedger.survivor] using h

/-- A surviving host vertex keeps its arity after the foreign vertex is replaced. -/
theorem replaceForeignSurvivorVertex_arity
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed}) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.arity
        (host.replaceForeignSurvivorVertex P newLeft newRight
          family removed hforeign old) =
      host.code.shape.arity old.1 := by
  have h := host.replaceForeign_arity_survivor
    P newLeft newRight family removed hforeign
    (host.code.shape.survivingVertexEquiv removed old)
  simpa [replaceForeignSurvivorVertex] using h

/-- Any old edge whose two endpoint vertices survive the selected
replacement remains paired at their exact output ports. The
endpoints may themselves carry foreign labels for later steps. -/
theorem replaceForeignSurvivor_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (first second : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed})
    (firstPort : Fin (host.code.shape.arity first.1))
    (secondPort : Fin (host.code.shape.arity second.1))
    (hpair : host.code.shape.pairing
      (host.code.shape.portFlag first.1 firstPort) =
      host.code.shape.portFlag second.1 secondPort) :
    let output := host.replaceForeign P newLeft newRight
      family removed hforeign
    output.code.shape.pairing
      (output.code.shape.portFlag
        (host.replaceForeignSurvivorVertex P newLeft newRight
          family removed hforeign first)
        (Fin.cast (host.replaceForeignSurvivorVertex_arity
          P newLeft newRight family removed hforeign first).symm
          firstPort)) =
      output.code.shape.portFlag
        (host.replaceForeignSurvivorVertex P newLeft newRight
          family removed hforeign second)
        (Fin.cast (host.replaceForeignSurvivorVertex_arity
          P newLeft newRight family removed hforeign second).symm
          secondPort) := by
  have hstep := host.replaceForeign_hostEdge_cast
    P newLeft newRight family removed hforeign
    first.1 second.1 first.2 second.2 firstPort secondPort hpair
  let output := host.replaceForeign P newLeft newRight
    family removed hforeign
  let gadget := host.replacement P newLeft newRight
    family removed hforeign
  let S := host.code.shape.substituteReversedBoundary
    host.plane.wellFormed removed gadget.gadget.shape
    gadget.plane.wellFormed gadget.interfaceEq
  let hshape := host.replaceForeign_shape P newLeft newRight
    family removed hforeign
  let sourceVertex (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed}) : Fin S.vertexCount :=
    Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq).symm
      (Fin.castAdd gadget.gadget.shape.vertexCount
        (host.code.shape.survivingVertexEquiv removed old))
  let sourcePort (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed})
      (port : Fin (host.code.shape.arity old.1)) :
      Fin (S.arity (sourceVertex old)) :=
    Fin.cast (host.code.shape.substituteReversedBoundary_arity_original
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq old.1 old.2).symm port
  let targetVertex (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed}) :=
    host.replaceForeignSurvivorVertex P newLeft newRight
      family removed hforeign old
  let targetPort (old : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed})
      (port : Fin (host.code.shape.arity old.1)) :
      Fin (output.code.shape.arity (targetVertex old)) :=
    Fin.cast (host.replaceForeignSurvivorVertex_arity
      P newLeft newRight family removed hforeign old).symm port
  have hflagFirst := shape_portFlag_cast hshape
    (sourceVertex first) (sourcePort first firstPort)
    (targetVertex first) (by rfl)
    (targetPort first firstPort) (by rfl)
  have hflagSecond := shape_portFlag_cast hshape
    (sourceVertex second) (sourcePort second secondPort)
    (targetVertex second) (by rfl)
    (targetPort second secondPort) (by rfl)
  change output.code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (S.portFlag (sourceVertex first)
          (sourcePort first firstPort))) =
      Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (S.portFlag (sourceVertex second)
          (sourcePort second secondPort)) at hstep
  change output.code.shape.pairing
      (output.code.shape.portFlag (targetVertex first)
        (targetPort first firstPort)) =
      output.code.shape.portFlag (targetVertex second)
        (targetPort second secondPort)
  rw [hflagFirst, hflagSecond]
  exact hstep

end ClosedPalettePlaneCode

end SymPlGH.Bridge
