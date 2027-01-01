module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetFinalPairing
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetPortMateCases

/-!
# Internal generated scope entries retain final physical mates

A generated open-CSP constraint port naming an internal gadget-left
vertex remains paired to that exact inserted vertex after every later
foreign-label substitution. This complements the external boundary
case, which is paired to an original source variable.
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

/-- If a port of an inserted right gadget vertex has an internal left vertex in its scope, the
    final pairing sends the final flag of the reversed right port to the final flag of some port of
    that left vertex. -/
theorem actualStage_internalScope_finalPairing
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
    (left : {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false})
    (hscope : (actual.toOpenCSPWitness).variableAt
      (actualStageConstraintEquiv Q table actual scalar hscalar htable
        stage right) port = Sum.inr (Sum.inl left)) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let leftStage := (actualStageVertexEquiv Q table actual
      scalar hscalar htable stage).symm left.1
    let rightPort := Fin.rev (Fin.cast
      (actualStage_constraint_sourceArity Q table actual scalar
        hscalar htable stage right).symm port)
    ∃ leftPort : Fin (actual.gadget.shape.arity left.1),
      let leftStagePort := Fin.cast
        (by simpa [leftStage] using
          (actualStage_sourceArity Q table actual scalar
            hscalar htable stage leftStage).symm) leftPort
      let rightOrigin := PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1
      let leftOrigin := PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage leftStage
      (eliminateForeignLabels Q []
        [caiFuActualTernarySignature table] family host
        ).final.code.shape.pairing
        (rightOrigin.finalFlag Q []
          [caiFuActualTernarySignature table] rightPort) =
        leftOrigin.finalFlag Q []
          [caiFuActualTernarySignature table] leftStagePort := by
  dsimp only
  let constraint := actualStageConstraintEquiv Q table actual scalar
    hscalar htable stage right
  have hvalid := actualStage_constraint_scopeOwnerValid
    Q table actual scalar hscalar htable stage right port
  rw [hscope] at hvalid
  obtain ⟨leftPort, hpair⟩ := hvalid
  let leftStage := (actualStageVertexEquiv Q table actual
    scalar hscalar htable stage).symm left.1
  let rightPort := Fin.rev (Fin.cast
    (actualStage_constraint_sourceArity Q table actual scalar
      hscalar htable stage right).symm port)
  let leftStagePort := Fin.cast
    (by simpa [leftStage] using
      (actualStage_sourceArity Q table actual scalar
        hscalar htable stage leftStage).symm) leftPort
  have hrightPort :
      Fin.cast (actualStage_sourceArity Q table actual scalar
        hscalar htable stage right.1) rightPort =
      Fin.rev (Fin.cast (actual.rightCSPLabel_arity constraint) port) := by
    apply Fin.ext
    simp only [rightPort, Fin.val_cast, Fin.val_rev]
    have hsource := actualStage_sourceArity Q table actual scalar
      hscalar htable stage right.1
    have hlabel := actual.rightCSPLabel_arity constraint
    have hvertex :
        (actualStageVertexEquiv Q table actual scalar hscalar
          htable stage) right.1 = constraint.1 := rfl
    rw [hvertex] at hsource
    have hlang := actualStage_constraint_sourceArity Q table actual
      scalar hscalar htable stage right
    have hcast :
        (Fin.cast (actual.rightCSPLabel_arity constraint) port).val =
          port.val := rfl
    rw [hcast]
    omega
  have hleftStage :
      (actualStageVertexEquiv Q table actual scalar hscalar
        htable stage) leftStage = left.1 :=
    (actualStageVertexEquiv Q table actual scalar hscalar
      htable stage).apply_symm_apply left.1
  have hrightFlag :
      actual.gadget.shape.portFlag
        ((actualStageVertexEquiv Q table actual scalar hscalar
          htable stage) right.1)
        (Fin.cast (actualStage_sourceArity Q table actual scalar
          hscalar htable stage right.1) rightPort) =
      actual.gadget.shape.portFlag constraint.1
        (Fin.rev (Fin.cast
          (actual.rightCSPLabel_arity constraint) port)) := by
    rw [hrightPort]
    rfl
  have hleftFlag :
      actual.gadget.shape.portFlag
        ((actualStageVertexEquiv Q table actual scalar hscalar
          htable stage) leftStage)
        (Fin.cast (actualStage_sourceArity Q table actual scalar
          hscalar htable stage leftStage) leftStagePort) =
      actual.gadget.shape.portFlag left.1 leftPort := by
    exact shape_portFlag_cast (hshape := rfl)
      left.1 leftPort
      ((actualStageVertexEquiv Q table actual scalar hscalar
        htable stage) leftStage)
      (congrArg Fin.val hleftStage)
      (Fin.cast (actualStage_sourceArity Q table actual scalar
        hscalar htable stage leftStage) leftStagePort) rfl
  have hlocal :
      actual.gadget.shape.pairing
        (actual.gadget.shape.portFlag
          ((actualStageVertexEquiv Q table actual scalar hscalar
            htable stage) right.1)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable stage right.1) rightPort)) =
        actual.gadget.shape.portFlag
          ((actualStageVertexEquiv Q table actual scalar hscalar
            htable stage) leftStage)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable stage leftStage) leftStagePort) := by
    exact (congrArg actual.gadget.shape.pairing hrightFlag).trans
      (hpair.trans hleftFlag.symm)
  refine ⟨leftPort, ?_⟩
  exact actualStage_internalEdge_finalPairing Q table actual
    scalar hscalar htable stage right.1 leftStage
    rightPort leftStagePort hlocal

end SymPlGH.Bridge
