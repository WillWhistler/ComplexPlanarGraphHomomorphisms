module

public import SymPlGH.Diagram.OrderedGadgetPartialTraceAnyWidthMachine

/-!
# Partial trace on the standard positive-width operator encoding

The standard operator word stores its actual width. A positive-width
operator can be reinterpreted as a `TraceLastInput` after removing one
unary width marker. This adapter has a standard TM2 and preserves every
gadget byte. Composing it with the uniform pair-glue program gives a
one-step partial trace on the ordinary operator encoding.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}


noncomputable def rawPositiveWidthPredecessorProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d × ℕ)
      (AnyWidthGadget R d × ℕ)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding) :=
  (Program.identity
    (anyWidthGadgetBitEncoding signatureEncoding)).parallel
      predecessorUnary

private theorem rawPositiveWidthPredecessorProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthGadget R d × ℕ) :
    (rawPositiveWidthPredecessorProgram
      signatureEncoding).run input =
        (input.1, input.2 - 1) := by
  rcases input with ⟨gadget, width⟩
  rfl

private theorem anyWidthGadget_encode_cast
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    {m n : ℕ} (hcount : m = n)
    (gadget : OrderedGadget R d m) :
    (anyWidthGadgetBitEncoding signatureEncoding).encode
        (⟨m, gadget⟩ : AnyWidthGadget R d) =
      (anyWidthGadgetBitEncoding signatureEncoding).encode
        (⟨n, gadget.castPortCount hcount⟩ : AnyWidthGadget R d) := by
  cases hcount
  rfl

theorem positiveWidth_predecessor_output_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : PositiveAnyWidthOperator R d) :
    (prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding).encode
        ((rawPositiveWidthPredecessorProgram signatureEncoding).run
          (rawOperator operator.val)) =
      (traceLastInputBitEncoding signatureEncoding).encode
        operator.toTraceLastInput := by
  rw [rawPositiveWidthPredecessorProgram_run,
    traceLastInputBitEncoding_encode]
  change
    (prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding).encode
        ((⟨operator.val.1 + operator.val.1,
          operator.val.2⟩ : AnyWidthGadget R d),
          operator.val.1 - 1) =
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding).encode
          operator.toTraceLastInput.rawInput
  dsimp [TraceLastInput.rawInput,
    PositiveAnyWidthOperator.toTraceLastInput]
  simp only [prodBitEncoding_encode]
  have hcount :
      operator.val.1 + operator.val.1 =
        (operator.val.1 - 1 + 1) +
          (operator.val.1 - 1 + 1) := by
    have hpositive := operator.property
    omega
  exact congrArg (fun bits =>
      productFirstFrame bits ++
        unaryNatBitEncoding.encode (operator.val.1 - 1))
    (anyWidthGadget_encode_cast signatureEncoding
      hcount operator.val.2)

/-- One standard TM2 changes the checked unary width from `n` to `n - 1`
and leaves the complete gadget word untouched. -/
noncomputable def positiveToTraceLastInputProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PositiveAnyWidthOperator R d)
      (TraceLastInput R d)
      (positiveAnyWidthOperatorBitEncoding signatureEncoding)
      (traceLastInputBitEncoding signatureEncoding) where
  run := PositiveAnyWidthOperator.toTraceLastInput
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun operator : PositiveAnyWidthOperator R d =>
        rawOperator operator.val)
      (function := PositiveAnyWidthOperator.toTraceLastInput)
      (raw := (rawPositiveWidthPredecessorProgram
        signatureEncoding).outputSize)
    · intro _; rfl
    · exact positiveWidth_predecessor_output_encode
        signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun operator : PositiveAnyWidthOperator R d =>
        rawOperator operator.val)
      (function := PositiveAnyWidthOperator.toTraceLastInput)
      (raw := (rawPositiveWidthPredecessorProgram
        signatureEncoding).polytime)
    · intro _; rfl
    · exact positiveWidth_predecessor_output_encode
        signatureEncoding

/-- The program converts a positive operator to a trace input. -/
@[simp]
theorem positiveToTraceLastInputProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : PositiveAnyWidthOperator R d) :
    (positiveToTraceLastInputProgramRawBacked
      signatureEncoding).run operator =
        operator.toTraceLastInput := rfl

/-- Uniform one-step partial trace on the ordinary positive-width
operator encoding. The complete encoded output is polynomially bounded. -/
noncomputable def positiveAnyWidthPartialTraceLastProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PositiveAnyWidthOperator R d)
      (AnyWidthOperator R d)
      (positiveAnyWidthOperatorBitEncoding signatureEncoding)
      (anyWidthOperatorBitEncoding signatureEncoding) :=
  (anyWidthPartialTraceLastProgramRawBacked signatureEncoding).comp
    (positiveToTraceLastInputProgramRawBacked signatureEncoding)

/-- The positive partial trace program traces out the last port. -/
@[simp]
theorem positiveAnyWidthPartialTraceLastProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : PositiveAnyWidthOperator R d) :
    (positiveAnyWidthPartialTraceLastProgramRawBacked
      signatureEncoding).run operator =
        operator.partialTraceLast := by
  rfl

/-- A planar operator with positive checked width. -/
def PositivePlanarAnyWidthOperator (R : Type) (d : ℕ) :=
  {operator : PlanarAnyWidthOperator R d //
    0 < operator.val.1}

/-- Positivity adds no bytes to the planar operator encoding. -/
noncomputable def positivePlanarAnyWidthOperatorBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PositivePlanarAnyWidthOperator R d) :=
  BitEncoding.restrict
    (planarAnyWidthOperatorBitEncoding signatureEncoding)
    (fun operator => 0 < operator.val.1)

/-- Reinterpret a positive planar operator using the erased target-width
and planarity certificates required by the uniform trace machine. -/
def PositivePlanarAnyWidthOperator.toPlanarTraceLastInput
    (operator : PositivePlanarAnyWidthOperator R d) :
    PlanarTraceLastInput R d :=
  ⟨PositiveAnyWidthOperator.toTraceLastInput
      (⟨operator.val.val, operator.property⟩ :
        PositiveAnyWidthOperator R d),
    by
      exact castPortCount_isComponentwiseOuterPlane
        _ operator.val.val.2 operator.val.property⟩

/-- One standard TM2 changes the unary width of a certified planar
operator, preserving its underlying gadget bytes. -/
noncomputable def positivePlanarToTraceLastInputProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PositivePlanarAnyWidthOperator R d)
      (PlanarTraceLastInput R d)
      (positivePlanarAnyWidthOperatorBitEncoding signatureEncoding)
      (planarTraceLastInputBitEncoding signatureEncoding) where
  run := PositivePlanarAnyWidthOperator.toPlanarTraceLastInput
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun operator :
        PositivePlanarAnyWidthOperator R d =>
          (⟨operator.val.val, operator.property⟩ :
            PositiveAnyWidthOperator R d))
      (function :=
        PositivePlanarAnyWidthOperator.toPlanarTraceLastInput)
      (raw := (positiveToTraceLastInputProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun operator :
        PositivePlanarAnyWidthOperator R d =>
          (⟨operator.val.val, operator.property⟩ :
            PositiveAnyWidthOperator R d))
      (function :=
        PositivePlanarAnyWidthOperator.toPlanarTraceLastInput)
      (raw := (positiveToTraceLastInputProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- One uniform standard TM2 traces the last wire of a positive planar
operator and returns a planar operator with the ordinary checked encoding. -/
noncomputable def positivePlanarAnyWidthPartialTraceLastProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PositivePlanarAnyWidthOperator R d)
      (PlanarAnyWidthOperator R d)
      (positivePlanarAnyWidthOperatorBitEncoding signatureEncoding)
      (planarAnyWidthOperatorBitEncoding signatureEncoding) :=
  (planarAnyWidthPartialTraceLastProgramRawBacked
    signatureEncoding).comp
      (positivePlanarToTraceLastInputProgramRawBacked
        signatureEncoding)

/-- The positive planar partial trace program traces out the last port. -/
@[simp]
theorem positivePlanarAnyWidthPartialTraceLastProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : PositivePlanarAnyWidthOperator R d) :
    (positivePlanarAnyWidthPartialTraceLastProgramRawBacked
      signatureEncoding).run operator =
        operator.toPlanarTraceLastInput.partialTraceLast := by
  rfl

end SymPlGH.Diagram.OrderedGadget
