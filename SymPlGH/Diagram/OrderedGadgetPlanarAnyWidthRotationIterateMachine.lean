module

public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthRotationIterateMachine

/-!
# Uniform repeated rotation of a planar gadget

The input carries the complete gadget word and a unary count of rotations.
The componentwise-planarity proof is erased from the word, so the
uniform rotation machine and its intermediate-state bound apply unchanged.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A repeated cyclic boundary rotation remains planar. -/
def PlanarAnyWidthGadget.rotateN
    (steps : ℕ) (gadget : PlanarAnyWidthGadget R d) :
    PlanarAnyWidthGadget R d :=
  ⟨gadget.val.rotateN steps,
    gadget.val.rotateN_isComponentwiseOuterPlane
      steps gadget.property⟩

/-- Rotating a planar gadget rotates the underlying gadget. -/
@[simp] theorem PlanarAnyWidthGadget.rotateN_val
    (steps : ℕ) (gadget : PlanarAnyWidthGadget R d) :
    (gadget.rotateN steps).val = gadget.val.rotateN steps :=
  rfl

/-- The standard repeated-rotation TM2 also acts on planar gadgets of every
encoded width, with the same bytes and complete-output bound. -/
noncomputable def planarAnyWidthRotateNProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarAnyWidthGadget R d × ℕ)
      (PlanarAnyWidthGadget R d)
      (prodBitEncoding
        (planarAnyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (planarAnyWidthGadgetBitEncoding signatureEncoding) where
  run input := input.1.rotateN input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : PlanarAnyWidthGadget R d × ℕ =>
        (input.1.val, input.2))
      (function := fun input : PlanarAnyWidthGadget R d × ℕ =>
        input.1.rotateN input.2)
      (raw := (anyWidthRotateNProgramRawBacked
        signatureEncoding).outputSize)
    · intro input; rfl
    · intro input; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : PlanarAnyWidthGadget R d × ℕ =>
        (input.1.val, input.2))
      (function := fun input : PlanarAnyWidthGadget R d × ℕ =>
        input.1.rotateN input.2)
      (raw := (anyWidthRotateNProgramRawBacked
        signatureEncoding).polytime)
    · intro input; rfl
    · intro input; rfl

/-- The rotation program rotates the gadget `steps` times. -/
@[simp] theorem planarAnyWidthRotateNProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : PlanarAnyWidthGadget R d) (steps : ℕ) :
    (planarAnyWidthRotateNProgramRawBacked
      signatureEncoding).run (gadget, steps) =
        gadget.rotateN steps :=
  rfl

end SymPlGH.Diagram.OrderedGadget
