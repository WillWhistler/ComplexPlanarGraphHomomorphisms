module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginConstraints

/-!
# Inverting the actual-gadget physical origin roster

A true-side cumulative inserted origin has one stage ordinal and one
gadget vertex. The global occurrence-by-constraint roster is built
from exactly that pair. These readouts identify the stage-local
constraint with the global OpenCSP constraint without guessing a
physical local vertex order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ bits, actual.sourceValue bits = scalar * table bits)
  (host : ClosedPalettePlaneCode
    (Q.palette.extend [] [caiFuActualTernarySignature table]))

/-- The inverse global roster's stage vertex is literally the
cumulative inserted origin it decodes. -/
theorem actualOriginInverseStage_toOrigin
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      pair.2 = origin.1 := by
  dsimp
  exact (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable) host).apply_symm_apply
        origin.1

/-- The inverse roster's ordinal is exactly the source occurrence
ordinal carried by the final physical origin. -/
theorem actualOriginInverseStage_ordinal
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    pair.1 = origin.1.ordinal := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  have hto := actualOriginInverseStage_toOrigin
    Q table actual scalar hscalar htable host origin
  change pair.1 = origin.1.ordinal
  apply Fin.ext
  calc
    pair.1.val =
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family
          (PhysicalInsertionStage.atOrdinal Q []
            [caiFuActualTernarySignature table] family host pair.1)
          pair.2).depth :=
      (PhysicalInsertionStage.toOrigin_depth Q []
        [caiFuActualTernarySignature table] family
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table] family host pair.1)
        pair.2).symm
    _ = origin.1.depth := congrArg
      (fun o => o.depth) hto
    _ = origin.1.ordinal.val := rfl

/-- Decoding the inverse roster at the stage-local true-side vertex
returns exactly the global product roster's OpenCSP constraint. The
local side proof is explicit; proof irrelevance handles its choice. -/
theorem actualOriginConstraintProdEquiv_inverseStage_constraint
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true})
    (hside :
      let family := caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable
      let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
        [caiFuActualTernarySignature table] family host).symm origin.1
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table] family host pair.1)
        pair.2).sourceLabel.1 = true) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    (actualStageConstraintEquiv Q table actual scalar hscalar htable
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1))
      ⟨pair.2, hside⟩ =
        (actualOriginConstraintProdEquiv
          Q table actual scalar hscalar htable host origin).2 := by
  rfl

/-- The true-side proof for the inverse stage vertex follows from
the global origin's recorded shore. -/
theorem actualOriginInverseStage_side
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      pair.2).sourceLabel.1 = true := by
  dsimp
  rw [actualOriginInverseStage_toOrigin Q table actual scalar
    hscalar htable host origin]
  exact origin.2


/-- The true-side selected gadget vertex as a typed stage-local
object, without a caller-supplied side proof. -/
noncomputable def actualOriginInverseStageRightVertex
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table] family
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table] family host pair.1) //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table] family host pair.1)
        vertex).sourceLabel.1 = true} :=
  ⟨(PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable) host).symm origin.1 |>.2,
    actualOriginInverseStage_side
      Q table actual scalar hscalar htable host origin⟩

/-- The stage-local constraint at the decoded right vertex is the
global occurrence-major OpenCSP constraint. -/
theorem actualOriginInverseStageRightVertex_constraint
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    (actualStageConstraintEquiv Q table actual scalar hscalar htable
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1))
      (actualOriginInverseStageRightVertex
        Q table actual scalar hscalar htable host origin) =
        (actualOriginConstraintProdEquiv
          Q table actual scalar hscalar htable host origin).2 := by
  exact actualOriginConstraintProdEquiv_inverseStage_constraint
    Q table actual scalar hscalar htable host origin
      (actualOriginInverseStage_side
        Q table actual scalar hscalar htable host origin)

end SymPlGH.Bridge
