module

public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.EncodingTransport

/-!
# Subtract a binary count from a source-paid unary width

The program drops at most the physically present unary width markers.
Thus even a huge binary count cannot trigger an exponential output or
running time. Its result is the unary truncated difference.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

def boundedSubtractMarkerInput (input : ℕ × ℕ) :
    ℕ × List Unit :=
  (input.1, List.replicate input.2 ())

/-- One standard TM2 computes `width - count` in unary when `count` is
binary and `width` is supplied in unary. -/
noncomputable def boundedUnarySubtract :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding where
  run input := input.2 - input.1
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := boundedSubtractMarkerInput)
      (function := fun input : ℕ × ℕ => input.2 - input.1)
      (raw := (dropVariableFramedList unitBitEncoding).outputSize)
    · intro input; rfl
    · intro input
      rw [dropVariableFramedList_run]
      change (listBitEncoding unitBitEncoding).encode
          ((List.replicate input.2 ()).drop input.1) =
        (listBitEncoding unitBitEncoding).encode
          (List.replicate (input.2 - input.1) ())
      rw [List.drop_replicate]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := boundedSubtractMarkerInput)
      (function := fun input : ℕ × ℕ => input.2 - input.1)
      (raw := (dropVariableFramedList unitBitEncoding).polytime)
    · intro input; rfl
    · intro input
      rw [dropVariableFramedList_run]
      change (listBitEncoding unitBitEncoding).encode
          ((List.replicate input.2 ()).drop input.1) =
        (listBitEncoding unitBitEncoding).encode
          (List.replicate (input.2 - input.1) ())
      rw [List.drop_replicate]

/-- The program subtracts a binary count from a unary width, truncating at zero. -/
@[simp] theorem boundedUnarySubtract_run (count width : ℕ) :
    boundedUnarySubtract.run (count, width) = width - count := rfl

end SymPlGH.Complexity.Structured
