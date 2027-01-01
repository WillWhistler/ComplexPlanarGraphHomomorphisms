module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStageConstraint

/-!
# Ordered selected-gadget port semantics

At every selected foreign occurrence, the actual physical gadget is the
same fixed all-negative boundary. Its right-port pairing therefore gives
the exact scope owner in the extracted open-CSP witness, including both
external boundary variables and internal left-vertex variables.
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

/-- The physical labelled gadget at an arbitrary selected stage. -/
noncomputable def actualStageGadgetCode
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal) : LabelledCode (fun _ => Bool × ℕ) :=
  match stage with
  | .now hpositive =>
      (host.replacement Q [] [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        (firstForeignVertex Q.palette host.code hpositive)
        (firstForeignVertex_foreign Q.palette host.code hpositive)).gadget
  | .later _ rest =>
      actualStageGadgetCode rest

private theorem shape_pairing_cast {first second : ShapeCode}
    (hshape : first = second) (flag : Fin second.flag_count) :
    first.pairing
      (Fin.cast (congrArg ShapeCode.flag_count hshape).symm flag) =
    Fin.cast (congrArg ShapeCode.flag_count hshape).symm
      (second.pairing flag) := by
  cases hshape
  rfl

/-- A port of the physical selected right row has exactly the owner
recorded in the generated open-CSP constraint scope. The validity
predicate reads the literal pairing of the selected gadget, which is
the fixed actual gadget by `actualStage_gadgetCode_eq`. -/
theorem actualStage_constraint_scopeOwnerValid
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
    actual.RightPortOwnerValid
      (actualStageConstraintEquiv Q table actual scalar hscalar htable
        stage right)
      (Fin.rev (Fin.cast
        (actual.rightCSPLabel_arity
          (actualStageConstraintEquiv Q table actual scalar hscalar htable
            stage right)) port))
      ((actual.toOpenCSPWitness).variableAt
        (actualStageConstraintEquiv Q table actual scalar hscalar htable
          stage right) port) := by
  exact actual.rightPortOwner_valid _ _

end SymPlGH.Bridge
