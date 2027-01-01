module

public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid exponent blocks from binary coordinates

The input contains a framed binary-natural coordinate row and a
separately unary-encoded degree bound. For each coordinate, the
standard bounded-repetition machine emits `min count bound` physical
unit markers. The bound pays for every produced marker even when an
arbitrary input count is too large.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A standard TM2 program converting a binary exponent row to unary
marker blocks with one source-paid common cap. -/
noncomputable def boundedExponentMarkerBlocksProgram :
    Program (List ℕ × ℕ) (List (List Unit))
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (listBitEncoding (listBitEncoding unitBitEncoding)) := by
  let N := natBitEncoding
  let U := unaryNatBitEncoding
  let I := prodBitEncoding U N
  let bound : Program (ℕ × ℕ) ℕ I U := projectFirst U N
  let count : Program (ℕ × ℕ) ℕ I N := projectSecond U N
  let value : Program (ℕ × ℕ) Unit I unitBitEncoding :=
    constant I unitBitEncoding ()
  let client := (boundedReplicateValue unitBitEncoding).comp
    (value.fanout (count.fanout bound))
  exact (retainedWordRow client).comp
    (swapProduct (listBitEncoding N) U)

/-- The program replaces each count by a unary block of length the minimum of the count and the
    bound. -/
@[simp] theorem boundedExponentMarkerBlocksProgram_run
    (counts : List ℕ) (bound : ℕ) :
    boundedExponentMarkerBlocksProgram.run (counts, bound) =
      counts.map fun count =>
        List.replicate (min count bound) () := by
  simp [boundedExponentMarkerBlocksProgram]

end SymPlGH.Complexity.Structured
