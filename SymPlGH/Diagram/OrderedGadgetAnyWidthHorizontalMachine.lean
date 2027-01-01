module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthRotationIterateMachine
public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Uniform horizontal product of operator gadgets

The operator width is supplied in unary alongside each complete gadget.
This pays for the two width-dependent boundary rotations in the horizontal
product. The final machine is assembled from uniform rotation, disjoint
union, unary addition and product routing, and has one standard TM2 for all
pairs of widths.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- An operator gadget with an input-paid number of column and row ports. -/
abbrev AnyWidthOperator (R : Type) (d : ℕ) :=
  Σ width : ℕ, OrderedGadget R d (width + width)

/-- Forget the proof-level even-port restriction while retaining the same
complete gadget word and unary operator width. -/
def rawOperator
    (operator : AnyWidthOperator R d) :
    AnyWidthGadget R d × ℕ :=
  (⟨operator.1 + operator.1, operator.2⟩, operator.1)

/-- The complete gadget word followed by a unary copy of its operator
width. The decoder checks the claimed width against the shape. -/
noncomputable def anyWidthOperatorBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthOperator R d) := by
  classical
  let rawEncoding :=
    prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding
  exact {
    encode := fun operator =>
      rawEncoding.encode (rawOperator operator)
    decode := fun bits => do
      let (gadget, width) ← rawEncoding.decode bits
      if hwidth : gadget.1 = width + width then
        some ⟨width, gadget.2.castPortCount hwidth⟩
      else none
    decode_encode := by
      intro ⟨width, gadget⟩
      simp [rawOperator, rawEncoding, castPortCount]
  }

/-- An operator of any width is encoded as the encoding of its raw gadget and width. -/
@[simp] theorem anyWidthOperatorBitEncoding_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) :
    (anyWidthOperatorBitEncoding signatureEncoding).encode operator =
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding).encode (rawOperator operator) :=
  rfl

private theorem anyWidthGadget_encode_cast
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    {m n : ℕ} (h : m = n) (gadget : OrderedGadget R d m) :
    (anyWidthGadgetBitEncoding signatureEncoding).encode
        (⟨m, gadget⟩ : AnyWidthGadget R d) =
      (anyWidthGadgetBitEncoding signatureEncoding).encode
        (⟨n, gadget.castPortCount h⟩ : AnyWidthGadget R d) := by
  cases h
  rfl

/-- Horizontal placement at arbitrary input-selected operator widths. -/
def AnyWidthOperator.horizontalJuxtapose
    (first second : AnyWidthOperator R d) :
    AnyWidthOperator R d :=
  ⟨first.1 + second.1,
    first.2.horizontalJuxtapose second.2⟩

/-- The horizontal juxtaposition of planar operators is planar. -/
theorem AnyWidthOperator.horizontalJuxtapose_planar
    (first second : AnyWidthOperator R d)
    (hfirst : first.2.IsComponentwiseOuterPlane)
    (hsecond : second.2.IsComponentwiseOuterPlane) :
    (first.horizontalJuxtapose second).2.IsComponentwiseOuterPlane :=
  horizontalJuxtapose_isComponentwiseOuterPlane
    first.2 second.2 hfirst hsecond

noncomputable abbrev OrderedGadgetAnyWidthHorizontalMachine.gadgetEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  anyWidthGadgetBitEncoding signatureEncoding
open OrderedGadgetAnyWidthHorizontalMachine

noncomputable abbrev OrderedGadgetAnyWidthHorizontalMachine.requestEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  prodBitEncoding (gadgetEncoding signatureEncoding)
    unaryNatBitEncoding

noncomputable abbrev OrderedGadgetAnyWidthHorizontalMachine.rawInputEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  prodBitEncoding (requestEncoding signatureEncoding)
    (requestEncoding signatureEncoding)

noncomputable def rawHorizontalProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      ((AnyWidthGadget R d × ℕ) × (AnyWidthGadget R d × ℕ))
      (AnyWidthGadget R d × ℕ)
      (rawInputEncoding signatureEncoding)
      (requestEncoding signatureEncoding) := by
  let gadgetEnc := gadgetEncoding signatureEncoding
  let requestEnc := requestEncoding signatureEncoding
  let getFirst := projectFirst requestEnc requestEnc
  let getSecond := projectSecond requestEnc requestEnc
  let getFirstGadget :=
    (projectFirst gadgetEnc unaryNatBitEncoding).comp getFirst
  let getSecondGadget :=
    (projectFirst gadgetEnc unaryNatBitEncoding).comp getSecond
  let getFirstWidth :=
    (projectSecond gadgetEnc unaryNatBitEncoding).comp getFirst
  let getSecondWidth :=
    (projectSecond gadgetEnc unaryNatBitEncoding).comp getSecond
  let firstTurn :=
    (anyWidthRotateNProgramRawBacked signatureEncoding).comp
      (getFirstGadget.fanout getFirstWidth)
  let joined :=
    (anyWidthJuxtaposeProgramRawBacked signatureEncoding).comp
      (firstTurn.fanout getSecondGadget)
  let sumWidths := addUnary.comp
    (getFirstWidth.fanout getSecondWidth)
  let finalSteps := addUnary.comp
    (sumWidths.fanout getSecondWidth)
  let finalTurn :=
    (anyWidthRotateNProgramRawBacked signatureEncoding).comp
      (joined.fanout finalSteps)
  exact finalTurn.fanout sumWidths

private theorem rawHorizontalProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : AnyWidthGadget R d × ℕ) :
    (rawHorizontalProgram signatureEncoding).run (first, second) =
      (((first.1.rotateN first.2).juxtapose second.1).rotateN
          (first.2 + second.2 + second.2),
        first.2 + second.2) := by
  rcases first with ⟨firstGadget, firstWidth⟩
  rcases second with ⟨secondGadget, secondWidth⟩
  simp [rawHorizontalProgram,
    anyWidthRotateNProgramRawBacked_run]

theorem rawInput_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthOperator R d × AnyWidthOperator R d) :
    (rawInputEncoding signatureEncoding).encode
        (rawOperator input.1, rawOperator input.2) =
      (prodBitEncoding
        (anyWidthOperatorBitEncoding signatureEncoding)
        (anyWidthOperatorBitEncoding signatureEncoding)).encode input := by
  rfl

theorem rawOutput_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : AnyWidthOperator R d) :
    (requestEncoding signatureEncoding).encode
        ((rawHorizontalProgram signatureEncoding).run
          (rawOperator first, rawOperator second)) =
      (anyWidthOperatorBitEncoding signatureEncoding).encode
        (first.horizontalJuxtapose second) := by
  rcases first with ⟨firstWidth, firstGadget⟩
  rcases second with ⟨secondWidth, secondGadget⟩
  rw [rawHorizontalProgram_run]
  rw [anyWidthOperatorBitEncoding_encode]
  let base : OrderedGadget R d
      ((firstWidth + firstWidth) +
        (secondWidth + secondWidth)) :=
    ((firstGadget.rotateExternalN firstWidth).juxtapose
      secondGadget).rotateExternalN
        (firstWidth + secondWidth + secondWidth)
  have hgadget := anyWidthGadget_encode_cast signatureEncoding
    (show
      (firstWidth + firstWidth) +
        (secondWidth + secondWidth) =
      (firstWidth + secondWidth) +
        (firstWidth + secondWidth) by omega) base
  rw [prodBitEncoding_encode, prodBitEncoding_encode]
  change productFirstFrame
      ((anyWidthGadgetBitEncoding signatureEncoding).encode
        (⟨(firstWidth + firstWidth) +
          (secondWidth + secondWidth), base⟩ : AnyWidthGadget R d)) ++
        unaryNatBitEncoding.encode (firstWidth + secondWidth) =
    productFirstFrame
      ((anyWidthGadgetBitEncoding signatureEncoding).encode
        (⟨(firstWidth + secondWidth) +
          (firstWidth + secondWidth),
          base.castPortCount (by omega)⟩ : AnyWidthGadget R d)) ++
        unaryNatBitEncoding.encode (firstWidth + secondWidth)
  rw [hgadget]

/-- One standard two-tape machine computes horizontal juxtaposition for
every pair of unary-specified operator widths. Its output certificate
includes the complete shape, all vertex labels and the output width. -/
noncomputable def anyWidthHorizontalJuxtaposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      (AnyWidthOperator R d × AnyWidthOperator R d)
      (AnyWidthOperator R d)
      (prodBitEncoding
        (anyWidthOperatorBitEncoding signatureEncoding)
        (anyWidthOperatorBitEncoding signatureEncoding))
      (anyWidthOperatorBitEncoding signatureEncoding) where
  run input := input.1.horizontalJuxtapose input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        AnyWidthOperator R d × AnyWidthOperator R d =>
          (rawOperator input.1, rawOperator input.2))
      (function := fun input :
        AnyWidthOperator R d × AnyWidthOperator R d =>
          input.1.horizontalJuxtapose input.2)
      (raw := (rawHorizontalProgram signatureEncoding).outputSize)
    · exact rawInput_encode signatureEncoding
    · intro input
      exact rawOutput_encode signatureEncoding input.1 input.2
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        AnyWidthOperator R d × AnyWidthOperator R d =>
          (rawOperator input.1, rawOperator input.2))
      (function := fun input :
        AnyWidthOperator R d × AnyWidthOperator R d =>
          input.1.horizontalJuxtapose input.2)
      (raw := (rawHorizontalProgram signatureEncoding).polytime)
    · exact rawInput_encode signatureEncoding
    · intro input
      exact rawOutput_encode signatureEncoding input.1 input.2

/-- The horizontal program juxtaposes two gadgets. -/
@[simp] theorem anyWidthHorizontalJuxtaposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : AnyWidthOperator R d) :
    (anyWidthHorizontalJuxtaposeProgramRawBacked
      signatureEncoding).run (first, second) =
        first.horizontalJuxtapose second :=
  rfl

end SymPlGH.Diagram.OrderedGadget
