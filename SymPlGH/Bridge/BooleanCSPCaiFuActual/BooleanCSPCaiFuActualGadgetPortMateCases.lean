module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStagePorts

/-!
# Exhaustive physical mates of selected actual-gadget right ports

The generated open-CSP scope records precisely the two possible
physical endpoints: an exposed boundary variable or an internal left
vertex. A free circle cannot own a constraint port.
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

/-- The selected right port's CSP variable is accompanied by its
literal local physical edge. The two cases are exhaustive, including
for a gadget with free circles or nullary vertices. -/
theorem actualStage_constraint_physicalMateCases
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
          stage right)))) :
    let constraint := actualStageConstraintEquiv Q table actual scalar
      hscalar htable stage right
    let physical_port := Fin.rev (Fin.cast
      (actual.rightCSPLabel_arity constraint) port)
    (∃ boundary : Fin actual.gadget.shape.boundaryCount,
      actual.gadget.shape.pairing
          (actual.gadget.shape.boundaryFlag boundary) =
        actual.gadget.shape.portFlag constraint.1 physical_port ∧
      (actual.toOpenCSPWitness).variableAt constraint port =
        Sum.inl (actual.gadget.boundaryEquiv boundary)) ∨
    (∃ left : {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false},
      ∃ leftPort : Fin (actual.gadget.shape.arity left.1),
        actual.gadget.shape.pairing
            (actual.gadget.shape.portFlag constraint.1 physical_port) =
          actual.gadget.shape.portFlag left.1 leftPort ∧
        (actual.toOpenCSPWitness).variableAt constraint port =
          Sum.inr (Sum.inl left)) := by
  dsimp only
  let constraint := actualStageConstraintEquiv Q table actual scalar
    hscalar htable stage right
  let physical_port := Fin.rev (Fin.cast
    (actual.rightCSPLabel_arity constraint) port)
  have hvalid := actualStage_constraint_scopeOwnerValid
    Q table actual scalar hscalar htable stage right port
  cases hscope : (actual.toOpenCSPWitness).variableAt constraint port with
  | inl boundaryVariable =>
      rw [hscope] at hvalid
      change actual.gadget.shape.pairing
        (actual.gadget.shape.portFlag constraint.1 physical_port) =
        actual.gadget.shape.boundaryFlag
          (actual.gadget.boundaryEquiv.symm boundaryVariable) at hvalid
      left
      refine ⟨actual.gadget.boundaryEquiv.symm boundaryVariable, ?_, ?_⟩
      · have hback := congrArg actual.gadget.shape.pairing hvalid
        rw [actual.gadget.wellFormed.pairing_involutive] at hback
        exact hback.symm
      · simp
  | inr internal =>
      cases internal with
      | inl left =>
          rw [hscope] at hvalid
          obtain ⟨leftPort, hpair⟩ := hvalid
          right
          exact ⟨left, leftPort, hpair, rfl⟩
      | inr circle =>
          rw [hscope] at hvalid
          exact False.elim hvalid

end SymPlGH.Bridge
