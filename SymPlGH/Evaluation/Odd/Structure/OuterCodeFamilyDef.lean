module

public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids
public import SymPlGH.Evaluation.Frames.CodeFamily

/-!
# The code family of the two outer codes (Section 15)

Theorem 15.11 (the outer codes `O_L`, `O_R`, their self-passages
with both point flips and the braid relations of Theorem 15.11, and the literal mixed exchange) and
Section 13 (the code family of the frame algebra).

* `SelfPassageLaws V`: the laws of a self-passage in a code family (unitary, magic, unit flips,
  self-adjoint, the self-braid, `V Δ = Δ`).
* `outerCodeFamily VL VR hL hR`: the code family on `Bool` (`false` = `O_L`, `true` = `O_R`) with the
  self-passages `VL`, `VR` and the literal mixed exchange; all mixed laws hold for any self-passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Classical

/-- The laws of a self-passage of one code of a code family (Section 13). -/
structure SelfPassageLaws {C : Type} [Fintype C] [DecidableEq C] (V : Matrix (C × C) (C × C) ℂ) : Prop where
  unitary : Vᴴ * V = 1 ∧ V * Vᴴ = 1
  magic : CheckerboardBlockProjections V
  unitFlip : ∀ a b : C, passageBlock V a b *ᵥ (fun _ : C => (1 : ℂ)) =
    if a = b then (fun _ : C => (1 : ℂ)) else 0
  selfAdjoint : Vᴴ = V
  braid : ProbeHalfBraid V V V
  fixesCopy : V * copyMatrix C = copyMatrix C

variable {CL CR : Type} [Fintype CL] [DecidableEq CL] [Fintype CR] [DecidableEq CR]

/-- The classes of the two outer codes, `false` the left code and `true` the right code. -/
abbrev outerClasses (CL CR : Type) : Bool → Type
  | false => CL
  | true => CR

instance : ∀ b, Fintype (outerClasses CL CR b)
  | false => inferInstanceAs (Fintype CL)
  | true => inferInstanceAs (Fintype CR)

instance : ∀ b, DecidableEq (outerClasses CL CR b)
  | false => inferInstanceAs (DecidableEq CL)
  | true => inferInstanceAs (DecidableEq CR)

/-- The crossings of the two outer codes: the self-passages on the diagonal, the literal exchange
across. -/
def outerCross (VL : Matrix (CL × CL) (CL × CL) ℂ) (VR : Matrix (CR × CR) (CR × CR) ℂ) :
    ∀ s t, Matrix (outerClasses CL CR t × outerClasses CL CR s) (outerClasses CL CR s × outerClasses CL CR t) ℂ
  | false, false => VL
  | true, true => VR
  | false, true => coordinateCodeExchange (D := CL) (X := CR)
  | true, false => coordinateCodeExchange (D := CR) (X := CL)

/-- **The code family of the two outer codes** (Section 15). -/
def outerCodeFamily (VL : Matrix (CL × CL) (CL × CL) ℂ) (VR : Matrix (CR × CR) (CR × CR) ℂ)
    (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) : CodeFamily Bool where
  X := outerClasses CL CR
  cross := outerCross VL VR
  unitary s t := by
    cases s <;> cases t
    · exact hL.unitary
    · exact literal_unitary
    · exact literal_unitary
    · exact hR.unitary
  magic s t := by
    cases s <;> cases t
    · exact hL.magic
    · exact literal_magic
    · exact literal_magic
    · exact hR.magic
  unitFlip s t := by
    cases s <;> cases t
    · exact hL.unitFlip
    · exact literal_unitFlip
    · exact literal_unitFlip
    · exact hR.unitFlip
  opposite s t := by
    cases s <;> cases t
    · exact hL.selfAdjoint.symm
    · exact literal_adjoint.symm
    · exact literal_adjoint.symm
    · exact hR.selfAdjoint.symm
  braid s t u := by
    cases s <;> cases t <;> cases u
    · exact hL.braid
    · exact probeHalfBraid_self_literal_literal VL
    · exact probeHalfBraid_literal_self_literal VL
    · exact probeHalfBraid_literal_literal_self VR
    · exact probeHalfBraid_literal_literal_self VL
    · exact probeHalfBraid_literal_self_literal VR
    · exact probeHalfBraid_self_literal_literal VR
    · exact hR.braid
  fixesCopy s := by
    cases s
    · exact hL.fixesCopy
    · exact hR.fixesCopy

end SymPlGH.Evaluation.Frames
