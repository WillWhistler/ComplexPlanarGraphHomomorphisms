module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStageConstraint
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOrdinalGadgetEquiv

/-!
# Occurrence-major physical origins and open-CSP constraints

The cumulative substitution trace lists the vertices inserted at each
foreign occurrence. For one fixed actual ternary boundary, its right
vertices are the same open-CSP constraint type at every occurrence.
This module identifies the entire right-origin roster with the sigma
type of occurrence ordinals and those constraints. It does not assume
that a later `Fintype.equivFin` orders constraints physically.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

def subtypeSigmaFiber
    {α : Type} {β : α → Type}
    (predicate : (a : α) → β a → Prop) :
    {pair : (Σ a, β a) // predicate pair.1 pair.2} ≃
      Σ a, {b : β a // predicate a b} where
  toFun pair := ⟨pair.1.1, ⟨pair.1.2, pair.2⟩⟩
  invFun pair := ⟨⟨pair.1, pair.2.1⟩, pair.2.2⟩
  left_inv := by intro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by intro ⟨_, ⟨_, _⟩⟩; rfl

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- Every final inserted right-shore origin is uniquely an original
foreign occurrence ordinal and a constraint of the fixed actual
open-CSP witness. The equivalence retains the physical stage vertex
and its exact label, arity and local ordinal through the previous
stage-level lemmas. -/
noncomputable def actualOriginConstraintEquiv
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])) :
    {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true} ≃
    (Σ _ : Fin (foreignVertexCount Q.palette host.code),
      (actual.toOpenCSPWitness).Constraint) := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let stage (ordinal : Fin (foreignVertexCount Q.palette host.code)) :=
    PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host ordinal
  let e := PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host
  let first :
      {pair : (Σ ordinal : Fin (foreignVertexCount Q.palette host.code),
          PhysicalInsertionStage.GadgetVertex Q []
            [caiFuActualTernarySignature table] family
            (stage ordinal)) //
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family
          (stage pair.1) pair.2).sourceLabel.1 = true} ≃
      {origin : PhysicalInsertedOrigin Q []
          [caiFuActualTernarySignature table] family host //
        origin.sourceLabel.1 = true} :=
    Equiv.subtypeEquiv e (by intro pair; rfl)
  exact first.symm.trans
    ((subtypeSigmaFiber fun ordinal vertex =>
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family
        (stage ordinal) vertex).sourceLabel.1 = true).trans
      (Equiv.sigmaCongrRight fun ordinal =>
        actualStageConstraintEquiv Q table actual scalar hscalar htable
          (stage ordinal)))

/-- The occurrence coordinate of the global constraint roster is
exactly the physical insertion depth recorded by the origin. -/
theorem actualOriginConstraintEquiv_ordinal
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    (actualOriginConstraintEquiv Q table actual scalar hscalar htable
      host origin).1.val = origin.1.depth := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  change pair.1.val = origin.1.depth
  have hdepth := PhysicalInsertionStage.toOrigin_depth Q []
    [caiFuActualTernarySignature table] family
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1) pair.2
  have hpair := congrArg (fun o => o.depth)
    ((PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).apply_symm_apply origin.1)
  exact hdepth.symm.trans hpair

/-- Product form of the occurrence roster, for cardinal and rank
calculations over a fixed set of gadget constraints. -/
noncomputable def actualOriginConstraintProdEquiv
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])) :
    {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true} ≃
    Fin (foreignVertexCount Q.palette host.code) ×
      (actual.toOpenCSPWitness).Constraint :=
  (actualOriginConstraintEquiv Q table actual scalar hscalar htable
    host).trans (Equiv.sigmaEquivProd _ _)

/-- The product roster's first coordinate is still the physical
elimination depth. -/
theorem actualOriginConstraintProdEquiv_fst
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    (actualOriginConstraintProdEquiv Q table actual scalar hscalar htable
      host origin).1.val = origin.1.depth :=
  actualOriginConstraintEquiv_ordinal
    Q table actual scalar hscalar htable host origin

end SymPlGH.Bridge
