module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthEncoding
public import SymPlGH.Diagram.OrderedGadgetRotationMachine
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.OrderedGadgetJuxtapositionPlanarity

/-!
# Uniform typed gadget machines across boundary widths

An `AnyWidthGadget` carries its width in the type, but its bitstring already
contains that width in the raw numeric shape. The decoder recovers the width
without adding a separate numeral. Exact labelled-code transports therefore
give one standard TM2 for cyclic rotation and one for juxtaposition across
all input widths. The coefficient domain size remains a fixed parameter.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Rotate the ordered external boundary of a gadget whose width is data. -/
def AnyWidthGadget.rotate
    (gadget : AnyWidthGadget R d) : AnyWidthGadget R d :=
  ⟨gadget.1, gadget.2.rotateExternal⟩

/-- Juxtapose two gadgets of input-selected widths. -/
def AnyWidthGadget.juxtapose
    (first second : AnyWidthGadget R d) :
    AnyWidthGadget R d :=
  ⟨first.1 + second.1, first.2.juxtapose second.2⟩

/-- Componentwise outer-planarity of a width-carrying gadget. -/
def AnyWidthGadget.IsComponentwiseOuterPlane
    (gadget : AnyWidthGadget R d) : Prop :=
  gadget.2.IsComponentwiseOuterPlane

/-- The uniform rotation operation preserves planarity at every width. -/
theorem AnyWidthGadget.rotate_isComponentwiseOuterPlane
    (gadget : AnyWidthGadget R d)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    gadget.rotate.IsComponentwiseOuterPlane :=
  gadget.2.rotateExternal_isComponentwiseOuterPlane hplanar

/-- The uniform juxtaposition operation preserves planarity for both
input-selected widths, including an empty boundary on either side. -/
theorem AnyWidthGadget.juxtapose_isComponentwiseOuterPlane
    (first second : AnyWidthGadget R d)
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.juxtapose second).IsComponentwiseOuterPlane :=
  OrderedGadget.juxtapose_isComponentwiseOuterPlane
    first.2 second.2 hfirst hsecond

/-- One standard polynomial-time TM2 rotates the boundary at every
input-selected width, with a polynomial bound on its full encoded output. -/
noncomputable def anyWidthRotateProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d) (AnyWidthGadget R d)
      (anyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) where
  run := AnyWidthGadget.rotate
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun gadget : AnyWidthGadget R d =>
        gadget.2.toLabelledCode)
      (function := AnyWidthGadget.rotate)
      (raw :=
        (LabelledCode.rotateBoundaryDependentProgramRawBacked
          signatureEncoding).outputSize)
    · intro gadget
      rfl
    · intro gadget
      change (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            (LabelledCode.rotateBoundaryDependent
              gadget.2.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            gadget.2.rotateExternal.toLabelledCode
      rw [toLabelledCode_rotateExternal]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun gadget : AnyWidthGadget R d =>
        gadget.2.toLabelledCode)
      (function := AnyWidthGadget.rotate)
      (raw :=
        (LabelledCode.rotateBoundaryDependentProgramRawBacked
          signatureEncoding).polytime)
    · intro gadget
      rfl
    · intro gadget
      change (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            (LabelledCode.rotateBoundaryDependent
              gadget.2.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            gadget.2.rotateExternal.toLabelledCode
      rw [toLabelledCode_rotateExternal]

/-- The raw-backed rotation program rotates a gadget of any width. -/
@[simp] theorem anyWidthRotateProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) :
    (anyWidthRotateProgramRawBacked
      signatureEncoding).run gadget = gadget.rotate := rfl

/-- A standard polynomial-time TM2 juxtaposes two typed gadgets for
arbitrary input-selected boundary widths, with complete output-size bound. -/
noncomputable def anyWidthJuxtaposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      (AnyWidthGadget R d × AnyWidthGadget R d)
      (AnyWidthGadget R d)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        (anyWidthGadgetBitEncoding signatureEncoding))
      (anyWidthGadgetBitEncoding signatureEncoding) where
  run input := input.1.juxtapose input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        AnyWidthGadget R d × AnyWidthGadget R d =>
          (input.1.2.toLabelledCode, input.2.2.toLabelledCode))
      (function := fun input :
        AnyWidthGadget R d × AnyWidthGadget R d =>
          input.1.juxtapose input.2)
      (raw :=
        (LabelledCode.disjointUnionDependentProgramRawBacked
          signatureEncoding).outputSize)
    · intro input
      rfl
    · intro input
      change (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            (LabelledCode.disjointUnionDependent
              input.1.2.toLabelledCode
              input.2.2.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            (input.1.2.juxtapose
              input.2.2).toLabelledCode
      rw [toLabelledCode_juxtapose]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        AnyWidthGadget R d × AnyWidthGadget R d =>
          (input.1.2.toLabelledCode, input.2.2.toLabelledCode))
      (function := fun input :
        AnyWidthGadget R d × AnyWidthGadget R d =>
          input.1.juxtapose input.2)
      (raw :=
        (LabelledCode.disjointUnionDependentProgramRawBacked
          signatureEncoding).polytime)
    · intro input
      rfl
    · intro input
      change (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            (LabelledCode.disjointUnionDependent
              input.1.2.toLabelledCode
              input.2.2.toLabelledCode) =
        (LabelledCode.rawBackedBitEncoding
          signatureEncoding).encode
            (input.1.2.juxtapose
              input.2.2).toLabelledCode
      rw [toLabelledCode_juxtapose]

/-- The juxtaposition program prints the juxtaposition of two gadgets of any widths. -/
@[simp] theorem anyWidthJuxtaposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : AnyWidthGadget R d) :
    (anyWidthJuxtaposeProgramRawBacked
      signatureEncoding).run (first, second) =
        first.juxtapose second := rfl

end SymPlGH.Diagram.OrderedGadget
