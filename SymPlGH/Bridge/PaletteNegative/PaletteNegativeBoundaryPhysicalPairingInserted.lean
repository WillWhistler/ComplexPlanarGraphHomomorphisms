module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingCumulative

/-!
# Final physical pairing of an inserted gadget edge

The one-step substitution preserves an internal gadget edge. Both
gadget endpoints then become base-palette vertices, so cumulative
base-port pairing carries that edge through every later replacement.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))

namespace ClosedPalettePlaneCode

/-- An internal gadget edge is paired between the actual inserted
vertex ports immediately after a source-level replacement. -/
theorem replaceForeignInsertedBaseVertex_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (first second : Fin (host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.vertexCount)
    (firstPort : Fin ((host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.arity first))
    (secondPort : Fin ((host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.arity second))
    (hpair : (host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.pairing
        ((host.replacement P newLeft newRight
          family removed hforeign).gadget.shape.portFlag first firstPort) =
      (host.replacement P newLeft newRight
        family removed hforeign).gadget.shape.portFlag second secondPort) :
    let output := host.replaceForeign P newLeft newRight
      family removed hforeign
    output.code.shape.pairing
      (output.code.shape.portFlag
        (host.replaceForeignInsertedBaseVertex P newLeft newRight
          family removed hforeign first).1
        (Fin.cast (host.replaceForeignInsertedBaseVertex_arity
          P newLeft newRight family removed hforeign first).symm
          firstPort)) =
      output.code.shape.portFlag
        (host.replaceForeignInsertedBaseVertex P newLeft newRight
          family removed hforeign second).1
        (Fin.cast (host.replaceForeignInsertedBaseVertex_arity
          P newLeft newRight family removed hforeign second).symm
          secondPort) := by
  have hstep := host.replaceForeign_gadgetEdge_cast
    P newLeft newRight family removed hforeign
      first second firstPort secondPort hpair
  let output := host.replaceForeign P newLeft newRight
    family removed hforeign
  let gadget := host.replacement P newLeft newRight
    family removed hforeign
  let S := host.code.shape.substituteReversedBoundary
    host.plane.wellFormed removed gadget.gadget.shape
    gadget.plane.wellFormed gadget.interfaceEq
  let hshape := host.replaceForeign_shape P newLeft newRight
    family removed hforeign
  let sourceVertex (vertex : Fin gadget.gadget.shape.vertexCount) :
      Fin S.vertexCount :=
    Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq).symm
      (Fin.natAdd (host.code.shape.vertexCount - 1) vertex)
  let sourcePort (vertex : Fin gadget.gadget.shape.vertexCount)
      (port : Fin (gadget.gadget.shape.arity vertex)) :
      Fin (S.arity (sourceVertex vertex)) :=
    Fin.cast (host.code.shape.substituteReversedBoundary_arity_gadget
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq vertex).symm port
  let targetVertex (vertex : Fin gadget.gadget.shape.vertexCount) :=
    (host.replaceForeignInsertedBaseVertex P newLeft newRight
      family removed hforeign vertex).1
  let targetPort (vertex : Fin gadget.gadget.shape.vertexCount)
      (port : Fin (gadget.gadget.shape.arity vertex)) :
      Fin (output.code.shape.arity (targetVertex vertex)) :=
    Fin.cast (host.replaceForeignInsertedBaseVertex_arity
      P newLeft newRight family removed hforeign vertex).symm port
  have hfirstVertex :
      (targetVertex first).val = (sourceVertex first).val := by
    rfl
  have hsecondVertex :
      (targetVertex second).val = (sourceVertex second).val := by
    rfl
  have hfirstPort :
      (targetPort first firstPort).val =
        (sourcePort first firstPort).val := rfl
  have hsecondPort :
      (targetPort second secondPort).val =
        (sourcePort second secondPort).val := rfl
  have hflagFirst := shape_portFlag_cast hshape
    (sourceVertex first) (sourcePort first firstPort)
    (targetVertex first) hfirstVertex
    (targetPort first firstPort) hfirstPort
  have hflagSecond := shape_portFlag_cast hshape
    (sourceVertex second) (sourcePort second secondPort)
    (targetVertex second) hsecondVertex
    (targetPort second secondPort) hsecondPort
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

/-- A selected boundary port joins one surviving base host vertex
to one actual inserted gadget vertex in the next labelled code. -/
theorem replaceForeignBaseInserted_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (interfacePort : Fin (host.code.shape.arity removed))
    (old : PhysicalBaseVertex P newLeft newRight host)
    (oldPort : Fin (host.code.shape.arity old.1))
    (new : Fin (host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.vertexCount)
    (newPort : Fin ((host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.arity new))
    (hhostFar : host.code.shape.pairing
      (host.code.shape.portFlag removed interfacePort) =
      host.code.shape.portFlag old.1 oldPort)
    (hgadgetFar : (host.replacement P newLeft newRight
      family removed hforeign).gadget.shape.pairing
        ((host.replacement P newLeft newRight
          family removed hforeign).gadget.shape.boundaryFlag
          (Fin.rev (Fin.cast
            (host.replacement P newLeft newRight
              family removed hforeign).interfaceEq.symm
            interfacePort))) =
      (host.replacement P newLeft newRight
        family removed hforeign).gadget.shape.portFlag new newPort) :
    let output := host.replaceForeign P newLeft newRight
      family removed hforeign
    output.code.shape.pairing
      (output.code.shape.portFlag
        (host.replaceForeignBaseVertex P newLeft newRight
          family removed hforeign old).1
        (Fin.cast (host.replaceForeignBaseVertex_arity
          P newLeft newRight family removed hforeign old).symm
          oldPort)) =
      output.code.shape.portFlag
        (host.replaceForeignInsertedBaseVertex P newLeft newRight
          family removed hforeign new).1
        (Fin.cast (host.replaceForeignInsertedBaseVertex_arity
          P newLeft newRight family removed hforeign new).symm
          newPort) := by
  have hne : old.1 ≠ removed := by
    intro heq
    exact old.2 (heq ▸ hforeign)
  have hstep := host.replaceForeign_crossEdge_cast
    P newLeft newRight family removed hforeign
      interfacePort old.1 hne oldPort new newPort
      hhostFar hgadgetFar
  let output := host.replaceForeign P newLeft newRight
    family removed hforeign
  let gadget := host.replacement P newLeft newRight
    family removed hforeign
  let S := host.code.shape.substituteReversedBoundary
    host.plane.wellFormed removed gadget.gadget.shape
    gadget.plane.wellFormed gadget.interfaceEq
  let hshape := host.replaceForeign_shape P newLeft newRight
    family removed hforeign
  let sourceOld : Fin S.vertexCount :=
    Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq).symm
      (Fin.castAdd gadget.gadget.shape.vertexCount
        (host.code.shape.survivingVertexEquiv removed
          ⟨old.1, hne⟩))
  let sourceOldPort : Fin (S.arity sourceOld) :=
    Fin.cast (host.code.shape.substituteReversedBoundary_arity_original
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq old.1 hne).symm
      oldPort
  let sourceNew : Fin S.vertexCount :=
    Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq).symm
      (Fin.natAdd (host.code.shape.vertexCount - 1) new)
  let sourceNewPort : Fin (S.arity sourceNew) :=
    Fin.cast (host.code.shape.substituteReversedBoundary_arity_gadget
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq new).symm newPort
  let targetOld := (host.replaceForeignBaseVertex P newLeft
    newRight family removed hforeign old).1
  let targetNew := (host.replaceForeignInsertedBaseVertex P newLeft
    newRight family removed hforeign new).1
  let targetOldPort : Fin (output.code.shape.arity targetOld) :=
    Fin.cast (host.replaceForeignBaseVertex_arity
      P newLeft newRight family removed hforeign old).symm oldPort
  let targetNewPort : Fin (output.code.shape.arity targetNew) :=
    Fin.cast (host.replaceForeignInsertedBaseVertex_arity
      P newLeft newRight family removed hforeign new).symm newPort
  have hflagOld := shape_portFlag_cast hshape
    sourceOld sourceOldPort targetOld (by rfl)
    targetOldPort (by rfl)
  have hflagNew := shape_portFlag_cast hshape
    sourceNew sourceNewPort targetNew (by rfl)
    targetNewPort (by rfl)
  change output.code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (S.portFlag sourceOld sourceOldPort)) =
      Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (S.portFlag sourceNew sourceNewPort) at hstep
  change output.code.shape.pairing
      (output.code.shape.portFlag targetOld targetOldPort) =
      output.code.shape.portFlag targetNew targetNewPort
  rw [hflagOld, hflagNew]
  exact hstep

end ClosedPalettePlaneCode

/-- An internal edge of the selected gadget remains paired between
its exact final physical vertices and original ordered ports after
all later foreign occurrences have been eliminated. -/
theorem eliminateForeignLabelsInsertedVertex_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (first second : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount)
    (firstPort : Fin ((host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.arity first))
    (secondPort : Fin ((host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.arity second))
    (hpair : (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.pairing
        ((host.replacement P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive)
          ).gadget.shape.portFlag first firstPort) =
      (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.portFlag second secondPort) :
    let final := eliminateForeignLabels P newLeft newRight family host
    final.final.code.shape.pairing
      (final.final.code.shape.portFlag
        (eliminateForeignLabelsInsertedVertex P newLeft newRight
          family host hpositive first)
        (Fin.cast (eliminateForeignLabelsInsertedVertex_arity
          P newLeft newRight family host hpositive first).symm
          firstPort)) =
      final.final.code.shape.portFlag
        (eliminateForeignLabelsInsertedVertex P newLeft newRight
          family host hpositive second)
        (Fin.cast (eliminateForeignLabelsInsertedVertex_arity
          P newLeft newRight family host hpositive second).symm
          secondPort) := by
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  let firstNext := host.replaceForeignInsertedBaseVertex
    P newLeft newRight family removed hforeign first
  let secondNext := host.replaceForeignInsertedBaseVertex
    P newLeft newRight family removed hforeign second
  let firstPortNext : Fin (next.code.shape.arity firstNext.1) :=
    Fin.cast (host.replaceForeignInsertedBaseVertex_arity
      P newLeft newRight family removed hforeign first).symm firstPort
  let secondPortNext : Fin (next.code.shape.arity secondNext.1) :=
    Fin.cast (host.replaceForeignInsertedBaseVertex_arity
      P newLeft newRight family removed hforeign second).symm secondPort
  have hstep : next.code.shape.pairing
      (next.code.shape.portFlag firstNext.1 firstPortNext) =
      next.code.shape.portFlag secondNext.1 secondPortNext :=
    host.replaceForeignInsertedBaseVertex_pairing
      P newLeft newRight family removed hforeign
      first second firstPort secondPort hpair
  have hfinal := eliminateForeignLabelsBaseVertex_pairing
    P newLeft newRight family next firstNext secondNext
    firstPortNext secondPortNext hstep
  have hcode := eliminateForeignLabels_finalCode_step
    P newLeft newRight family host hpositive
  have hshape :
      (eliminateForeignLabels P newLeft newRight family
        host).final.code.shape =
      (eliminateForeignLabels P newLeft newRight family
        next).final.code.shape :=
    congrArg LabelledCode.shape hcode
  have hfirstVertex :
      (eliminateForeignLabelsInsertedVertex P newLeft newRight
        family host hpositive first).val =
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next firstNext).val := by
    rfl
  have hsecondVertex :
      (eliminateForeignLabelsInsertedVertex P newLeft newRight
        family host hpositive second).val =
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next secondNext).val := by
    rfl
  exact shape_pairing_port_cast hshape
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next firstNext)
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next secondNext)
    (Fin.cast (eliminateForeignLabelsBaseVertex_arity
      P newLeft newRight family next firstNext).symm firstPortNext)
    (Fin.cast (eliminateForeignLabelsBaseVertex_arity
      P newLeft newRight family next secondNext).symm secondPortNext)
    (eliminateForeignLabelsInsertedVertex P newLeft newRight
      family host hpositive first)
    (eliminateForeignLabelsInsertedVertex P newLeft newRight
      family host hpositive second)
    hfirstVertex hsecondVertex
    (Fin.cast (eliminateForeignLabelsInsertedVertex_arity
      P newLeft newRight family host hpositive first).symm firstPort)
    (Fin.cast (eliminateForeignLabelsInsertedVertex_arity
      P newLeft newRight family host hpositive second).symm secondPort)
    rfl rfl hfinal

/-- A boundary edge of the selected gadget is paired in the final
physical code with the surviving host base port to which it was
glued. All later substitutions preserve both endpoints. -/
theorem eliminateForeignLabelsBaseInserted_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (interfacePort : Fin (host.code.shape.arity
      (firstForeignVertex P.palette host.code hpositive)))
    (old : PhysicalBaseVertex P newLeft newRight host)
    (oldPort : Fin (host.code.shape.arity old.1))
    (new : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount)
    (newPort : Fin ((host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.arity new))
    (hhostFar : host.code.shape.pairing
      (host.code.shape.portFlag
        (firstForeignVertex P.palette host.code hpositive)
        interfacePort) =
      host.code.shape.portFlag old.1 oldPort)
    (hgadgetFar : (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.pairing
        ((host.replacement P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive)
          ).gadget.shape.boundaryFlag
          (Fin.rev (Fin.cast
            (host.replacement P newLeft newRight family
              (firstForeignVertex P.palette host.code hpositive)
              (firstForeignVertex_foreign P.palette host.code hpositive)
              ).interfaceEq.symm interfacePort))) =
      (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.portFlag new newPort) :
    let final := eliminateForeignLabels P newLeft newRight family host
    final.final.code.shape.pairing
      (final.final.code.shape.portFlag
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host old)
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family host old).symm oldPort)) =
      final.final.code.shape.portFlag
        (eliminateForeignLabelsInsertedVertex P newLeft newRight
          family host hpositive new)
        (Fin.cast (eliminateForeignLabelsInsertedVertex_arity
          P newLeft newRight family host hpositive new).symm
          newPort) := by
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  let oldNext := host.replaceForeignBaseVertex
    P newLeft newRight family removed hforeign old
  let newNext := host.replaceForeignInsertedBaseVertex
    P newLeft newRight family removed hforeign new
  let oldPortNext : Fin (next.code.shape.arity oldNext.1) :=
    Fin.cast (host.replaceForeignBaseVertex_arity
      P newLeft newRight family removed hforeign old).symm oldPort
  let newPortNext : Fin (next.code.shape.arity newNext.1) :=
    Fin.cast (host.replaceForeignInsertedBaseVertex_arity
      P newLeft newRight family removed hforeign new).symm newPort
  have hstep : next.code.shape.pairing
      (next.code.shape.portFlag oldNext.1 oldPortNext) =
      next.code.shape.portFlag newNext.1 newPortNext :=
    host.replaceForeignBaseInserted_pairing
      P newLeft newRight family removed hforeign
      interfacePort old oldPort new newPort hhostFar hgadgetFar
  have hfinal := eliminateForeignLabelsBaseVertex_pairing
    P newLeft newRight family next oldNext newNext
    oldPortNext newPortNext hstep
  have hcode := eliminateForeignLabels_finalCode_step
    P newLeft newRight family host hpositive
  have hshape :
      (eliminateForeignLabels P newLeft newRight family
        host).final.code.shape =
      (eliminateForeignLabels P newLeft newRight family
        next).final.code.shape :=
    congrArg LabelledCode.shape hcode
  have holdVertex :
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family host old).val =
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next oldNext).val := by
    rw [eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_right (Nat.ne_of_gt hpositive), Fin.val_cast]
    rfl
  have hnewVertex :
      (eliminateForeignLabelsInsertedVertex P newLeft newRight
        family host hpositive new).val =
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next newNext).val := by
    rfl
  exact shape_pairing_port_cast hshape
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next oldNext)
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next newNext)
    (Fin.cast (eliminateForeignLabelsBaseVertex_arity
      P newLeft newRight family next oldNext).symm oldPortNext)
    (Fin.cast (eliminateForeignLabelsBaseVertex_arity
      P newLeft newRight family next newNext).symm newPortNext)
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family host old)
    (eliminateForeignLabelsInsertedVertex P newLeft newRight
      family host hpositive new)
    holdVertex hnewVertex
    (Fin.cast (eliminateForeignLabelsBaseVertex_arity
      P newLeft newRight family host old).symm oldPort)
    (Fin.cast (eliminateForeignLabelsInsertedVertex_arity
      P newLeft newRight family host hpositive new).symm newPort)
    rfl rfl hfinal

end SymPlGH.Bridge
