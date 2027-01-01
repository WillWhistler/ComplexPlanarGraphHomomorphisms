module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginLocalIndex

/-!
# Ordered-port arity at cumulative actual gadget origins

The occurrence/constraint roster transports the source physical
gadget's ordered port count to the corresponding open-CSP constraint.
This supplies the dependent cast needed to read each cumulative final
physical flag at a target scope position.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- A selected physical right vertex and its open-CSP constraint have
literally the same ordered arity. -/
theorem actualStage_constraint_sourceArity
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable) host ordinal)
    (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) stage //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable)
        stage vertex).sourceLabel.1 = true}) :
    (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)
      stage right.1).sourceArity =
      (languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label
          (actualStageConstraintEquiv Q table actual scalar
            hscalar htable stage right)) := by
  rw [actualStage_sourceArity Q table actual scalar hscalar htable]
  change actual.gadget.shape.arity
      (actualStageVertexEquiv Q table actual scalar hscalar htable
        stage right.1) =
    (Q.palette.right.get
      (actual.rightCSPLabel
        (actualStageConstraintEquiv Q table actual scalar
          hscalar htable stage right))).arity
  have hvertex :
      (actualStageConstraintEquiv Q table actual scalar
        hscalar htable stage right).1 =
      actualStageVertexEquiv Q table actual scalar hscalar htable
        stage right.1 := rfl
  rw [← hvertex]
  exact (actual.rightCSPLabel_arity _).symm

/-- The global occurrence/constraint equivalence preserves ordered
arity, even when distinct source occurrences carry equal signatures. -/
theorem actualOriginConstraintProdEquiv_languageArity
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    origin.1.sourceArity =
      (languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label
          (actualOriginConstraintProdEquiv Q table actual scalar
            hscalar htable host origin).2) := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  have hpair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).apply_symm_apply origin.1
  change PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2 = origin.1 at hpair
  have hside : (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      pair.2).sourceLabel.1 = true := by
    rw [hpair]
    exact origin.2
  have hlocal := actualStage_constraint_sourceArity
    Q table actual scalar hscalar htable
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    ⟨pair.2, hside⟩
  exact (congrArg (fun x => x.sourceArity) hpair).symm.trans hlocal

/-- The original physical gadget port corresponding to a target
open-CSP scope position. The reversal is required by the right-shore
numeric row convention; the cast is paid for by the global arity law. -/
noncomputable def actualOriginPhysicalPort
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true})
    (port : Fin ((languageOfList Q.palette.right).arity
      ((actual.toOpenCSPWitness).label
        (actualOriginConstraintProdEquiv Q table actual scalar
          hscalar htable host origin).2))) :
    Fin origin.1.sourceArity :=
  Fin.rev (Fin.cast
    (actualOriginConstraintProdEquiv_languageArity
      Q table actual scalar hscalar htable host origin).symm port)

/-- The physical port of an inserted origin at port `p` has index `sourceArity - (p + 1)`. -/
@[simp] theorem actualOriginPhysicalPort_val
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true})
    (port : Fin ((languageOfList Q.palette.right).arity
      ((actual.toOpenCSPWitness).label
        (actualOriginConstraintProdEquiv Q table actual scalar
          hscalar htable host origin).2))) :
    (actualOriginPhysicalPort Q table actual scalar hscalar htable
      host origin port).val = origin.1.sourceArity - (port.val + 1) := by
  simp [actualOriginPhysicalPort, Fin.val_rev]

end SymPlGH.Bridge
