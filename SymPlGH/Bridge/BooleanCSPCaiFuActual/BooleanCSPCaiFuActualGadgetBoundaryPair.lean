module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBoundaryPair
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetPortMateCases
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginPortArity

/-!
# Actual selected gadget boundary pairing

The actual ternary boundary has one fixed physical shape at every
foreign occurrence. Its paired boundary flags therefore satisfy the
generic selected-gadget interface predicate, including at later
scanner stages.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

private theorem shape_pairing_boundary_port_cast
    {first second : ShapeCode} (hshape : first = second)
    (boundary : Fin second.boundaryCount)
    (vertex : Fin second.vertexCount)
    (port : Fin (second.arity vertex))
    (newVertex : Fin first.vertexCount)
    (newPort : Fin (first.arity newVertex))
    (hvertex : newVertex.val = vertex.val)
    (hport : newPort.val = port.val)
    (hpair : second.pairing
      (second.boundaryFlag boundary) =
        second.portFlag vertex port) :
    first.pairing
      (first.boundaryFlag
        (Fin.cast (congrArg ShapeCode.boundaryCount hshape).symm
          boundary)) =
      first.portFlag newVertex newPort := by
  cases hshape
  have hv : newVertex = vertex := Fin.ext hvertex
  subst newVertex
  have hp : newPort = port := Fin.ext hport
  subst newPort
  exact hpair

/-- The selected interface port has the reversed numeric position of
the actual gadget boundary port. This index survives all earlier
foreign replacements and is the bridge to the stored CSP scope order. -/
theorem actualStage_boundary_selectedMateAtIndex
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal)
    (new : PhysicalInsertionStage.GadgetVertex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage)
    (newPort : Fin (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage new).sourceArity)
    (boundary : Fin actual.gadget.shape.boundaryCount)
    (hpair : actual.gadget.shape.pairing
      (actual.gadget.shape.boundaryFlag boundary) =
        actual.gadget.shape.portFlag
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            stage new)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable stage new) newPort)) :
    PhysicalInsertionStage.SelectedBoundaryMateAtIndex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage new newPort (Fin.rev boundary).val := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      let replacement := currentHost.replacement Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable)
        (firstForeignVertex Q.palette currentHost.code hpositive)
        (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
      have hshape : replacement.gadget.shape = actual.gadget.shape :=
        congrArg LabelledCode.shape
          (actualReplacement_gadget_eq Q table actual scalar hscalar
            htable currentHost _ _)
      let localBoundary : Fin replacement.gadget.shape.boundaryCount :=
        Fin.cast (congrArg ShapeCode.boundaryCount hshape).symm boundary
      let interfacePort : Fin (currentHost.code.shape.arity
          (firstForeignVertex Q.palette currentHost.code hpositive)) :=
        Fin.cast replacement.interfaceEq (Fin.rev localBoundary)
      refine ⟨interfacePort, ?_, ?_⟩
      · have hindex : Fin.rev
            (Fin.cast replacement.interfaceEq.symm interfacePort) =
            localBoundary := Fin.ext (by simp [interfacePort])
        rw [hindex]
        exact shape_pairing_boundary_port_cast hshape boundary
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            (.now hpositive) new)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable (.now hpositive) new) newPort)
          new newPort
          (by simpa [PhysicalInsertionStage.toOrigin,
              PhysicalInsertedOrigin.localVertexIndex] using
            (actualStage_localVertexIndex Q table actual scalar
              hscalar htable (.now hpositive) new))
          rfl hpair
      · simp only [interfacePort, Fin.val_cast, Fin.val_rev]
        have hcount := congrArg ShapeCode.boundaryCount hshape
        have hlocalVal : localBoundary.val = boundary.val := rfl
        omega
  | later hpositive rest ih =>
      exact ih new newPort hpair

/-- An external variable of a generated gadget constraint comes from
the corresponding original foreign right port. Physical right ports
are reversed relative to the stored CSP scope, so the two ordinal
positions sum to the ternary arity minus one. -/
theorem actualStage_boundaryScope_foreignPortIndex
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal)
    (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage vertex).sourceLabel.1 = true})
    (port : Fin ((languageOfList Q.palette.right).arity
      ((actual.toOpenCSPWitness).label
        (actualStageConstraintEquiv Q table actual scalar hscalar htable
          stage right))))
    (boundaryVariable : Fin 3)
    (hboundary : (actual.toOpenCSPWitness).variableAt
      (actualStageConstraintEquiv Q table actual scalar hscalar htable
        stage right) port = Sum.inl boundaryVariable) :
    ∃ foreign : Fin host.code.shape.vertexCount,
      ∃ foreignPort : Fin (host.code.shape.arity foreign),
        IsForeignLabel Q.palette (host.code.signatureCode foreign) ∧
        PhysicalInsertionStage.SelectedGadgetConnection Q []
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
          stage foreign foreignPort right.1
          (Fin.rev (Fin.cast
            (actualStage_constraint_sourceArity Q table actual scalar
              hscalar htable stage right).symm port)) ∧
        foreignPort.val + boundaryVariable.val + 1 = 3 := by
  obtain ⟨boundary, hpair, hscope⟩ | ⟨left, leftPort, hpair, hscope⟩ :=
    actualStage_constraint_physicalMateCases Q table actual scalar
      hscalar htable stage right port
  · have hport :
        Fin.cast (actualStage_sourceArity Q table actual scalar
          hscalar htable stage right.1)
          (Fin.rev (Fin.cast
            (actualStage_constraint_sourceArity Q table actual scalar
              hscalar htable stage right).symm port)) =
        Fin.rev (Fin.cast
          (actual.rightCSPLabel_arity
            (actualStageConstraintEquiv Q table actual scalar
              hscalar htable stage right)) port) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_rev]
      rw [actualStage_sourceArity Q table actual scalar hscalar htable]
      rfl
    have hmate := actualStage_boundary_selectedMateAtIndex Q table actual
      scalar hscalar htable stage right.1
      (Fin.rev (Fin.cast
        (actualStage_constraint_sourceArity Q table actual scalar
          hscalar htable stage right).symm port)) boundary (hport ▸ hpair)
    obtain ⟨foreign, foreignPort, hforeign, hconnection, hindex⟩ :=
      PhysicalInsertionStage.selectedBoundaryMateAtIndex_foreignAncestor
        Q [] [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage right.1 _ (Fin.rev boundary).val hmate
    refine ⟨foreign, foreignPort, hforeign, hconnection, ?_⟩
    rw [hboundary] at hscope
    have hboundaryVal : boundaryVariable.val = boundary.val := by
      cases hscope
      exact actual.gadget.boundaryEquiv_val boundary
    have hcount := actual.gadget.boundaryCount_eq
    rw [hindex]
    simp only [Fin.val_rev]
    omega
  · rw [hboundary] at hscope
    cases hscope

end SymPlGH.Bridge
