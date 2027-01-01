module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginConstraints

/-!
# Local numeric index of actual gadget constraints

The global occurrence/constraint roster retains the physical local
vertex ordinal. This is the exact readout needed to compare the
physical insertion order with the fixed open-CSP witness's
constraint enumeration.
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

/-- The selected witness constraint's underlying physical vertex
has the same local numeric index as its cumulative origin. -/
theorem actualStage_constraintEquiv_localVertexIndex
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
    ((actualStageConstraintEquiv Q table actual scalar hscalar htable
      stage right).1).val =
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable)
        stage right.1).localVertexIndex := by
  exact (actualStage_localVertexIndex
    Q table actual scalar hscalar htable stage right.1).symm

/-- The global product roster's constraint coordinate carries the
local numeric vertex index of the original physical insertion. -/
theorem actualOriginConstraintProdEquiv_localVertexIndex
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    ((actualOriginConstraintProdEquiv
      Q table actual scalar hscalar htable host origin).2.1).val =
      origin.1.localVertexIndex := by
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
  have hlocal := actualStage_constraintEquiv_localVertexIndex
    Q table actual scalar hscalar htable
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    ⟨pair.2, hside⟩
  exact hlocal.trans (congrArg (fun x => x.localVertexIndex) hpair)

end SymPlGH.Bridge
