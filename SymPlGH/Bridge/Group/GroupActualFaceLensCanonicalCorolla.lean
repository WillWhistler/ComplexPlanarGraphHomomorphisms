module

public import SymPlGH.Bridge.Group.GroupActualFaceLensConjugationReadout
public import SymPlGH.Core.Finite.FiniteGroupFaceRecordFunction
public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeRecordFunction
public import SymPlGH.Bridge.Group.GroupActualFaceLensFullCircleSlackCorrect
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugePaletteFamily
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary
public import SymPlGH.Bridge.Group.GroupActualInversionTurnCycle

/-!
# Canonical opposite-group states and physical palette corollas

The face-gauge language uses `Gᵐᵒᵖ`, while the physical gadget code
uses a basis indexed by `G`. The state equivalence below fixes that
identification. A left-shore palette corolla already gives an
all-positive actual source tensor with the official left table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- The physical basis identifies official state IDs with the
opposite-group face variables. -/
def oppositeGaugeStates (basis : G ≃ Domain d) :
    Fin d ≃ Gᵐᵒᵖ where
  toFun state := MulOpposite.op (basis.symm state)
  invFun state := basis state.unop
  left_inv state := basis.apply_symm_apply state
  right_inv state := by
    cases state
    simp

omit [Group G] in
/-- The opposite gauge states send a basis vector to the opposite of its value. -/
@[simp] theorem oppositeGaugeStates_basis
    (basis : G ≃ Domain d) (value : G) :
    oppositeGaugeStates basis (basis value) =
      MulOpposite.op value := by
  simp [oppositeGaugeStates]

omit [Group G] in
/-- The inverse opposite gauge states send an opposite value to its basis vector. -/
@[simp] theorem oppositeGaugeStates_symm_op
    (basis : G ≃ Domain d) (value : G) :
    (oppositeGaugeStates basis).symm (MulOpposite.op value) =
      basis value := rfl

end SymPlGH.Bridge
