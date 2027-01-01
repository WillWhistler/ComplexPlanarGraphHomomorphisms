module

public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid unary indices of a framed list

A binary index generated from a physical list frame is converted to
unary using the full row length as a unary cap. This yields all
indices `0,...,length-1` in unary, with one standard-TM2 program and
a joint polynomial cost in the source list word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Turn a binary index into unary using a retained physical row
length as its cap. -/
noncomputable def boundedUnaryIndexClient :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding natBitEncoding)
      unaryNatBitEncoding :=
  boundedBinaryToUnary.comp
    (swapProduct unaryNatBitEncoding natBitEncoding)

/-- The client converts the index to unary, capped by the bound. -/
@[simp] theorem boundedUnaryIndexClient_run
    (bound index : ℕ) :
    boundedUnaryIndexClient.run (bound, index) =
      min index bound := by
  simp [boundedUnaryIndexClient]

/-- Print all zero-based positions of a framed source list as
unary-encoded numbers. -/
noncomputable def framedUnaryIndices
    {α : Type} (encoding : BitEncoding α) :
    Program (List α) (List ℕ)
      (listBitEncoding encoding)
      (listBitEncoding unaryNatBitEncoding) := by
  let bound := framedListLengthUnary encoding
  let indices := unaryRange.comp bound
  exact (retainedWordRow boundedUnaryIndexClient).comp
    (bound.fanout indices)

/-- The program returns the indices `0, …, n - 1` of a list of length `n`. -/
@[simp] theorem framedUnaryIndices_run
    {α : Type} (encoding : BitEncoding α)
    (entries : List α) :
    (framedUnaryIndices encoding).run entries =
      List.range entries.length := by
  simp only [framedUnaryIndices, Program.comp_run,
    Program.fanout_run, retainedWordRow_run,
    boundedUnaryIndexClient_run, unaryRange_run,
    framedListLengthUnary_run]
  change (List.range entries.length).map
      (fun index => min index entries.length) =
    List.range entries.length
  calc
    (List.range entries.length).map
        (fun index => min index entries.length) =
      (List.range entries.length).map id := by
        apply List.map_congr_left
        intro index hindex
        exact Nat.min_eq_left
          (Nat.le_of_lt (List.mem_range.mp hindex))
    _ = _ := by simp

end SymPlGH.Complexity.Structured
