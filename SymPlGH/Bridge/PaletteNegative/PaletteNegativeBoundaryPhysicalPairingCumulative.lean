module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingStep
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionCumulative

/-!
# Pairing of original base ports through physical substitution

Both endpoints are actual ports of base-palette vertices. Their
surviving vertex names and ordered port indices are transported by
the checked physical ledger at every foreign-label elimination step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))

/-- Port flags commute with a shape equality when their vertex and
port indices have identical numeric positions. -/
theorem shape_portFlag_cast
    {first second : ShapeCode} (hshape : first = second)
    (vertex : Fin second.vertexCount)
    (port : Fin (second.arity vertex))
    (first_vertex : Fin first.vertexCount)
    (hvertex : first_vertex.val = vertex.val)
    (firstPort : Fin (first.arity first_vertex))
    (hport : firstPort.val = port.val) :
    first.portFlag first_vertex firstPort =
      Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (second.portFlag vertex port) := by
  cases hshape
  have hv : first_vertex = vertex := Fin.ext hvertex
  subst first_vertex
  have hp : firstPort = port := Fin.ext hport
  subst firstPort
  rfl

/-- Physical edge pairing commutes with a shape equality under exact
numeric vertex and port transport. -/
theorem shape_pairing_port_cast
    {first second : ShapeCode} (hshape : first = second)
    (vertexA vertexB : Fin second.vertexCount)
    (portA : Fin (second.arity vertexA))
    (portB : Fin (second.arity vertexB))
    (newA newB : Fin first.vertexCount)
    (hvertexA : newA.val = vertexA.val)
    (hvertexB : newB.val = vertexB.val)
    (newPortA : Fin (first.arity newA))
    (newPortB : Fin (first.arity newB))
    (hportA : newPortA.val = portA.val)
    (hportB : newPortB.val = portB.val)
    (hpair : second.pairing
      (second.portFlag vertexA portA) =
        second.portFlag vertexB portB) :
    first.pairing (first.portFlag newA newPortA) =
      first.portFlag newB newPortB := by
  cases hshape
  have hva : newA = vertexA := Fin.ext hvertexA
  have hvb : newB = vertexB := Fin.ext hvertexB
  subst newA
  subst newB
  have hpa : newPortA = portA := Fin.ext hportA
  have hpb : newPortB = portB := Fin.ext hportB
  subst newPortA
  subst newPortB
  exact hpair

namespace ClosedPalettePlaneCode

/-- A paired edge between two base-palette vertices survives one
actual foreign-label replacement with both ordered port indices. -/
theorem replaceForeignBaseVertex_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (first second : PhysicalBaseVertex P newLeft newRight host)
    (firstPort : Fin (host.code.shape.arity first.1))
    (secondPort : Fin (host.code.shape.arity second.1))
    (hpair : host.code.shape.pairing
      (host.code.shape.portFlag first.1 firstPort) =
      host.code.shape.portFlag second.1 secondPort) :
    let output := host.replaceForeign P newLeft newRight
      family removed hforeign
    output.code.shape.pairing
      (output.code.shape.portFlag
        (host.replaceForeignBaseVertex P newLeft newRight
          family removed hforeign first).1
        (Fin.cast (host.replaceForeignBaseVertex_arity
          P newLeft newRight family removed hforeign first).symm
          firstPort)) =
      output.code.shape.portFlag
        (host.replaceForeignBaseVertex P newLeft newRight
          family removed hforeign second).1
        (Fin.cast (host.replaceForeignBaseVertex_arity
          P newLeft newRight family removed hforeign second).symm
          secondPort) := by
  have hfirst : first.1 ≠ removed := by
    intro heq
    exact first.2 (heq ▸ hforeign)
  have hsecond : second.1 ≠ removed := by
    intro heq
    exact second.2 (heq ▸ hforeign)
  have hstep := host.replaceForeign_hostEdge_cast
    P newLeft newRight family removed hforeign
      first.1 second.1 hfirst hsecond firstPort secondPort hpair
  let output := host.replaceForeign P newLeft newRight
    family removed hforeign
  let gadget := host.replacement P newLeft newRight
    family removed hforeign
  let S := host.code.shape.substituteReversedBoundary
    host.plane.wellFormed removed gadget.gadget.shape
    gadget.plane.wellFormed gadget.interfaceEq
  let hshape := host.replaceForeign_shape P newLeft newRight
    family removed hforeign
  let sourceVertex (old : PhysicalBaseVertex
      P newLeft newRight host)
      (hne : old.1 ≠ removed) : Fin S.vertexCount :=
    Fin.cast (host.code.shape.substituteReversedBoundary_vertexCount
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq).symm
      (Fin.castAdd gadget.gadget.shape.vertexCount
        (host.code.shape.survivingVertexEquiv removed
          ⟨old.1, hne⟩))
  let sourcePort (old : PhysicalBaseVertex
      P newLeft newRight host)
      (hne : old.1 ≠ removed)
      (port : Fin (host.code.shape.arity old.1)) :
      Fin (S.arity (sourceVertex old hne)) :=
    Fin.cast (host.code.shape.substituteReversedBoundary_arity_original
      host.plane.wellFormed removed gadget.gadget.shape
      gadget.plane.wellFormed gadget.interfaceEq old.1 hne).symm port
  let targetVertex (old : PhysicalBaseVertex
      P newLeft newRight host) :=
    (host.replaceForeignBaseVertex P newLeft newRight
      family removed hforeign old).1
  let targetPort (old : PhysicalBaseVertex
      P newLeft newRight host)
      (port : Fin (host.code.shape.arity old.1)) :
      Fin (output.code.shape.arity (targetVertex old)) :=
    Fin.cast (host.replaceForeignBaseVertex_arity
      P newLeft newRight family removed hforeign old).symm port
  have hfirstVertex :
      (targetVertex first).val = (sourceVertex first hfirst).val := by
    rfl
  have hsecondVertex :
      (targetVertex second).val = (sourceVertex second hsecond).val := by
    rfl
  have hfirstPort :
      (targetPort first firstPort).val =
        (sourcePort first hfirst firstPort).val := rfl
  have hsecondPort :
      (targetPort second secondPort).val =
        (sourcePort second hsecond secondPort).val := rfl
  have hflagFirst := shape_portFlag_cast hshape
    (sourceVertex first hfirst)
    (sourcePort first hfirst firstPort)
    (targetVertex first) hfirstVertex
    (targetPort first firstPort) hfirstPort
  have hflagSecond := shape_portFlag_cast hshape
    (sourceVertex second hsecond)
    (sourcePort second hsecond secondPort)
    (targetVertex second) hsecondVertex
    (targetPort second secondPort) hsecondPort
  change output.code.shape.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (S.portFlag (sourceVertex first hfirst)
          (sourcePort first hfirst firstPort))) =
      Fin.cast (congrArg ShapeCode.flag_count hshape).symm
        (S.portFlag (sourceVertex second hsecond)
          (sourcePort second hsecond secondPort)) at hstep
  change output.code.shape.pairing
      (output.code.shape.portFlag (targetVertex first)
        (targetPort first firstPort)) =
      output.code.shape.portFlag (targetVertex second)
        (targetPort second secondPort)
  rw [hflagFirst, hflagSecond]
  exact hstep

end ClosedPalettePlaneCode

/-- Two base-palette ports paired in the physical host remain paired
in the final labelled code after every foreign occurrence is
eliminated. Ordered port indices survive, including repeated labels
and intervening inserted gadget blocks. -/
theorem eliminateForeignLabelsBaseVertex_pairing
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (first second : PhysicalBaseVertex P newLeft newRight host)
    (firstPort : Fin (host.code.shape.arity first.1))
    (secondPort : Fin (host.code.shape.arity second.1))
    (hpair : host.code.shape.pairing
      (host.code.shape.portFlag first.1 firstPort) =
      host.code.shape.portFlag second.1 secondPort) :
    let final := eliminateForeignLabels P newLeft newRight family host
    let firstFinal := eliminateForeignLabelsBaseVertex
      P newLeft newRight family host first
    let secondFinal := eliminateForeignLabelsBaseVertex
      P newLeft newRight family host second
    final.final.code.shape.pairing
      (final.final.code.shape.portFlag firstFinal
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family host first).symm firstPort)) =
      final.final.code.shape.portFlag secondFinal
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity
          P newLeft newRight family host second).symm secondPort) := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · have hcode := eliminateForeignLabels_finalCode_zero
      P newLeft newRight family host hzero
    have hshape :
        (eliminateForeignLabels P newLeft newRight family
          host).final.code.shape = host.code.shape :=
      congrArg LabelledCode.shape hcode
    have hfirstVertex :
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host first).val = first.1.val := by
      rw [eliminateForeignLabelsBaseVertex.eq_1]
      simp only [dite_eq_left hzero, Fin.val_cast]
    have hsecondVertex :
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host second).val = second.1.val := by
      rw [eliminateForeignLabelsBaseVertex.eq_1]
      simp only [dite_eq_left hzero, Fin.val_cast]
    exact shape_pairing_port_cast hshape
      first.1 second.1 firstPort secondPort
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family host first)
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family host second)
      hfirstVertex hsecondVertex
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity
        P newLeft newRight family host first).symm firstPort)
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity
        P newLeft newRight family host second).symm secondPort)
      rfl rfl hpair
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      removed hforeign
    let firstNext := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign first
    let secondNext := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign second
    let firstPortNext : Fin (next.code.shape.arity firstNext.1) :=
      Fin.cast (host.replaceForeignBaseVertex_arity
        P newLeft newRight family removed hforeign first).symm
          firstPort
    let secondPortNext : Fin (next.code.shape.arity secondNext.1) :=
      Fin.cast (host.replaceForeignBaseVertex_arity
        P newLeft newRight family removed hforeign second).symm
          secondPort
    have hstep : next.code.shape.pairing
        (next.code.shape.portFlag firstNext.1 firstPortNext) =
        next.code.shape.portFlag secondNext.1 secondPortNext :=
      host.replaceForeignBaseVertex_pairing P newLeft newRight
        family removed hforeign first second firstPort secondPort hpair
    have ih := eliminateForeignLabelsBaseVertex_pairing
      family next firstNext secondNext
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
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host first).val =
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family next firstNext).val := by
      rw [eliminateForeignLabelsBaseVertex.eq_1]
      simp only [dite_eq_right hzero, Fin.val_cast]
      rfl
    have hsecondVertex :
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host second).val =
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family next secondNext).val := by
      rw [eliminateForeignLabelsBaseVertex.eq_1]
      simp only [dite_eq_right hzero, Fin.val_cast]
      rfl
    exact shape_pairing_port_cast hshape
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next firstNext)
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next secondNext)
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity
        P newLeft newRight family next firstNext).symm
        firstPortNext)
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity
        P newLeft newRight family next secondNext).symm
        secondPortNext)
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family host first)
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family host second)
      hfirstVertex hsecondVertex
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity
        P newLeft newRight family host first).symm firstPort)
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity
        P newLeft newRight family host second).symm secondPort)
      rfl rfl ih
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family removed hforeign

end SymPlGH.Bridge
