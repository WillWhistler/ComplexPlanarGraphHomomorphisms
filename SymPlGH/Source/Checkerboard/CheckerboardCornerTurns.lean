module

public import SymPlGH.Source.Checkerboard.CheckerboardCornerIncidence

/-!
# Consecutive physical slots of a root or black host

Root corners advance past one white dart in the original vertex
rotation. Host corners advance in the ordinary black face walk.
The corresponding orbit sets are exactly the physical roots and hosts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {code : MapCode} {well : code.WellFormed}
variable (C : (code.componentPermutationSystem well).CheckerboardColouring)

abbrev CheckerboardCornerTurns.p := code.rotationPermutation well
open CheckerboardCornerTurns
abbrev CheckerboardCornerTurns.q := @p code well * code.pairingPermutation well
abbrev CheckerboardCornerTurns.Corner := CheckerboardBlackCorner C

theorem cornerVertex_flip (d : Fin code.dartCount) : C.faceColour ((@p code well) d) = !C.faceColour d :=
  C.colour_at_next_vertex d

/-- Keep successive black slots at the same root, in the original
rotation direction. -/
def checkerboardCornerRootTurn : Perm (Corner C) :=
  colouredFaceTurn C.faceColour ((@p code well)^2) (fun d => by
    rw [pow_two,Equiv.Perm.mul_apply,cornerVertex_flip C,cornerVertex_flip C,Bool.not_not]) true

/-- Keep successive slots in the positive walk of the black host. -/
def checkerboardCornerHostTurn : Perm (Corner C) :=
  colouredFaceTurn C.faceColour (@q code well) C.colourAtFace true

/-- The corner root turn rotates the dart twice. -/
@[simp] theorem checkerboardCornerRootTurn_val (d : Corner C) :
    (checkerboardCornerRootTurn C d).val = code.rotation (code.rotation d.val) := by
  change ((@p code well)^2) d.val = _
  rw [pow_two,Equiv.Perm.mul_apply]
  rfl

/-- The corner host turn is the face rotation. -/
@[simp] theorem checkerboardCornerHostTurn_val (d : Corner C) :
    (checkerboardCornerHostTurn C d).val = code.faceRotation d.val := rfl

end SymPlGH.Source.MapCode
