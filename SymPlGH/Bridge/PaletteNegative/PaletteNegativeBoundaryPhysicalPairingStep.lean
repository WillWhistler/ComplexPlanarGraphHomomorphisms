module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionTrace
public import SymPlGH.Diagram.CodeOrientedSubstitutionPhysicalEdges

/-!
# Pairing transport through one physical foreign-label insertion

The semantic replacement code has the exact orientation-explicit shape
used by the geometric substitution lemmas. The cast below transports its
flag involution into the actual labelled output without discarding any
edge endpoint information.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

private theorem shape_pairing_cast
    {first second : ShapeCode} (hshape : first = second)
    (flag : Fin second.flag_count) :
    first.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm flag) =
    Fin.cast (congrArg ShapeCode.flag_count hshape).symm
      (second.pairing flag) := by
  cases hshape
  rfl

/-- The actual one-step labelled code has precisely the physical
pairing of `substituteReversedBoundary` under its checked shape cast. -/
theorem ClosedPalettePlaneCode.replaceForeign_pairing_cast
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (flag : Fin (host.code.shape.substituteReversedBoundary
      host.plane.wellFormed removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape
      (host.replacement P newLeft newRight family
        removed hforeign).plane.wellFormed
      (host.replacement P newLeft newRight family
        removed hforeign).interfaceEq).flag_count) :
    let output := host.replaceForeign P newLeft newRight
      family removed hforeign
    let hshape := host.replaceForeign_shape P newLeft newRight
      family removed hforeign
    output.code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm flag) =
    Fin.cast (congrArg ShapeCode.flag_count hshape).symm
      ((host.code.shape.substituteReversedBoundary
        host.plane.wellFormed removed
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape
        (host.replacement P newLeft newRight family
          removed hforeign).plane.wellFormed
        (host.replacement P newLeft newRight family
          removed hforeign).interfaceEq).pairing flag) := by
  exact shape_pairing_cast
    (host.replaceForeign_shape P newLeft newRight family
      removed hforeign) flag

/-- An internal gadget edge survives the source-level replacement as
an actual paired edge in the labelled output, with its two physical
flag names transported by the checked shape equality. -/
theorem ClosedPalettePlaneCode.replaceForeign_gadgetEdge_cast
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (first second : Fin
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.vertexCount)
    (firstPort : Fin ((host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.arity first))
    (secondPort : Fin ((host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.arity second))
    (hpair :
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.pairing
        ((host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.portFlag first firstPort) =
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.portFlag second secondPort) :
    let gadget := host.replacement P newLeft newRight
      family removed hforeign
    let S := host.code.shape.substituteReversedBoundary
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq
    let hshape := host.replaceForeign_shape P newLeft newRight
      family removed hforeign
    let portA := S.portFlag
      (Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq).symm
        (Fin.natAdd (host.code.shape.vertexCount - 1) first))
      (Fin.cast (host.code.shape.substituteReversedBoundary_arity_gadget
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq first).symm firstPort)
    let portB := S.portFlag
      (Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq).symm
        (Fin.natAdd (host.code.shape.vertexCount - 1) second))
      (Fin.cast (host.code.shape.substituteReversedBoundary_arity_gadget
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq second).symm secondPort)
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm portA) =
    Fin.cast (congrArg ShapeCode.flag_count hshape).symm portB := by
  dsimp only
  rw [host.replaceForeign_pairing_cast P newLeft newRight
    family removed hforeign]
  exact congrArg
    (Fin.cast (congrArg ShapeCode.flag_count
      (host.replaceForeign_shape P newLeft newRight
        family removed hforeign)).symm)
    (host.code.shape.substituteReversedBoundary_gadgetEdge
      host.plane.wellFormed removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape
      (host.replacement P newLeft newRight family
        removed hforeign).plane.wellFormed
      (host.replacement P newLeft newRight family
        removed hforeign).interfaceEq
      first second firstPort secondPort hpair)

/-- An edge between two surviving host vertices remains paired in the
actual labelled replacement, with both flags transported through the
shape equality. -/
theorem ClosedPalettePlaneCode.replaceForeign_hostEdge_cast
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (first second : Fin host.code.shape.vertexCount)
    (hfirst : first ≠ removed) (hsecond : second ≠ removed)
    (firstPort : Fin (host.code.shape.arity first))
    (secondPort : Fin (host.code.shape.arity second))
    (hpair : host.code.shape.pairing
      (host.code.shape.portFlag first firstPort) =
      host.code.shape.portFlag second secondPort) :
    let gadget := host.replacement P newLeft newRight
      family removed hforeign
    let S := host.code.shape.substituteReversedBoundary
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq
    let hshape := host.replaceForeign_shape P newLeft newRight
      family removed hforeign
    let portA := S.portFlag
      (Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq).symm
        (Fin.castAdd gadget.gadget.shape.vertexCount
          (host.code.shape.survivingVertexEquiv removed
            ⟨first, hfirst⟩)))
      (Fin.cast (host.code.shape.substituteReversedBoundary_arity_original
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq first hfirst).symm
        firstPort)
    let portB := S.portFlag
      (Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq).symm
        (Fin.castAdd gadget.gadget.shape.vertexCount
          (host.code.shape.survivingVertexEquiv removed
            ⟨second, hsecond⟩)))
      (Fin.cast (host.code.shape.substituteReversedBoundary_arity_original
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq second hsecond).symm
        secondPort)
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm portA) =
    Fin.cast (congrArg ShapeCode.flag_count hshape).symm portB := by
  dsimp only
  rw [host.replaceForeign_pairing_cast P newLeft newRight
    family removed hforeign]
  exact congrArg
    (Fin.cast (congrArg ShapeCode.flag_count
      (host.replaceForeign_shape P newLeft newRight
        family removed hforeign)).symm)
    (host.code.shape.substituteReversedBoundary_hostEdge
      host.plane.wellFormed removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape
      (host.replacement P newLeft newRight family
        removed hforeign).plane.wellFormed
      (host.replacement P newLeft newRight family
        removed hforeign).interfaceEq
      first second hfirst hsecond firstPort secondPort hpair)

/-- A boundary flag of the inserted gadget glues to the selected
host port's far endpoint in the actual replacement code. -/
theorem ClosedPalettePlaneCode.replaceForeign_crossEdge_cast
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (interfacePort : Fin (host.code.shape.arity removed))
    (hostVertex : Fin host.code.shape.vertexCount)
    (hhostVertex : hostVertex ≠ removed)
    (hostPort : Fin (host.code.shape.arity hostVertex))
    (gadgetVertex : Fin (host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.vertexCount)
    (gadgetPort : Fin ((host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.arity gadgetVertex))
    (hhostFar : host.code.shape.pairing
      (host.code.shape.portFlag removed interfacePort) =
      host.code.shape.portFlag hostVertex hostPort)
    (hgadgetFar : (host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.pairing
        ((host.replacement P newLeft newRight
          family removed hforeign).gadget.shape.boundaryFlag
          (Fin.rev (Fin.cast
            (host.replacement P newLeft newRight
              family removed hforeign).interfaceEq.symm
            interfacePort))) =
      (host.replacement P newLeft newRight
        family removed hforeign).gadget.shape.portFlag
        gadgetVertex gadgetPort) :
    let gadget := host.replacement P newLeft newRight
      family removed hforeign
    let S := host.code.shape.substituteReversedBoundary
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq
    let hshape := host.replaceForeign_shape P newLeft newRight
      family removed hforeign
    let hostFlag := S.portFlag
      (Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq).symm
        (Fin.castAdd gadget.gadget.shape.vertexCount
          (host.code.shape.survivingVertexEquiv removed
            ⟨hostVertex, hhostVertex⟩)))
      (Fin.cast (host.code.shape.substituteReversedBoundary_arity_original
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq
        hostVertex hhostVertex).symm hostPort)
    let gadgetFlag := S.portFlag
      (Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq).symm
        (Fin.natAdd (host.code.shape.vertexCount - 1) gadgetVertex))
      (Fin.cast (host.code.shape.substituteReversedBoundary_arity_gadget
        host.plane.wellFormed removed gadget.gadget.shape
        gadget.plane.wellFormed gadget.interfaceEq gadgetVertex).symm
        gadgetPort)
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm hostFlag) =
    Fin.cast (congrArg ShapeCode.flag_count hshape).symm gadgetFlag := by
  dsimp only
  rw [host.replaceForeign_pairing_cast P newLeft newRight
    family removed hforeign]
  exact congrArg
    (Fin.cast (congrArg ShapeCode.flag_count
      (host.replaceForeign_shape P newLeft newRight
        family removed hforeign)).symm)
    (host.code.shape.substituteReversedBoundary_crossEdge
      host.plane.wellFormed removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape
      (host.replacement P newLeft newRight family
        removed hforeign).plane.wellFormed
      (host.replacement P newLeft newRight family
        removed hforeign).interfaceEq
      interfacePort hostVertex hhostVertex hostPort gadgetVertex
      gadgetPort hhostFar hgadgetFar)

end SymPlGH.Bridge
