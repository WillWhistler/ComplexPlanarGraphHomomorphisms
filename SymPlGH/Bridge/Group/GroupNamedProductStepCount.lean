module

public import SymPlGH.Bridge.Group.GroupNamedProductCappedFold
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageSourceCap
public import SymPlGH.Diagram.OrderedGadgetBoundaryWidthMachine
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Unary product-merge count from the original tensor code

The complete raw-backed tensor code stores its boundary width. The
physical product fold makes one merge for every port after the first.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

variable {F : Type} {d : ℕ}

/-- A standard-TM2 prints the unary number of physical product
merges from the complete two-port tensor code. -/
noncomputable def productStepsFromTensorProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d) ℕ
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding :=
  predecessorUnary.comp
    ((anyWidthGadgetWidthProgram signatureEncoding).comp
      (Program.eraseSubtype
        (anyWidthGadgetBitEncoding signatureEncoding)
        (fun gadget : AnyWidthGadget F d => 1 < gadget.1)))

/-- The step count program reads the number of product merges from the tensor code. -/
@[simp] theorem productStepsFromTensorProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d) :
    (productStepsFromTensorProgram signatureEncoding).run source =
      source.val.1 - 1 := by
  rfl

end SymPlGH.Bridge
