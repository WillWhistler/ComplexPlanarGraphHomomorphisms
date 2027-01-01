module

public import SymPlGH.Diagram.OrderedGadgetBoundaryWidthMachine
public import SymPlGH.Complexity.Structured.FramedUnaryIndices
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Unary selected-prefix stage indices from the complete tensor code

The original positive tensor code contains its boundary count. The
machine reads that count, removes its final physical slot, and prints
the unary indices of the remaining framed markers. The output is
`0, ..., n-2` for an arity-`n` tensor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

variable {F : Type} {d : ℕ}

/-- A standard-TM2 prints all proper-prefix selected-slot indices
in unary from only the complete input gadget code. -/
noncomputable def prefixStageIndicesFromTensorProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d) (List ℕ)
      (anyWidthGadgetBitEncoding signatureEncoding)
      (listBitEncoding unaryNatBitEncoding) :=
  (framedUnaryIndices unitBitEncoding).comp
    (unaryMarkers.comp
      (predecessorUnary.comp
        (anyWidthGadgetWidthProgram signatureEncoding)))

/-- The prefix stage indices program computes the stage indices from the tensor. -/
@[simp] theorem prefixStageIndicesFromTensorProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (tensor : AnyWidthGadget F d) :
    (prefixStageIndicesFromTensorProgram
      signatureEncoding).run tensor =
      List.range (tensor.1-1) := by
  simp [prefixStageIndicesFromTensorProgram, unaryMarkers]

end SymPlGH.Bridge
