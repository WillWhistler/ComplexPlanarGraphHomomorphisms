module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.FramedListFirstIndex

/-!
# Structured framed-list first occurrence

This module registers the audited generic first-occurrence scanner with the
proof-carrying structured-program interface. Equality is semantic equality
under a lawful Boolean equality instance; the machine compares the injective
encoded payload words literally.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Return the first index of a target value in a framed list, defaulting to
the list length when the target is absent. -/
noncomputable def firstIndexFramedList
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) :
    Program
      (α × List α) ℕ
      (TM2FramedListFirstIndex.semanticInputEncoding
        encoding)
      TM2FramedListFirstIndex.outputEncoding where
  run := TM2FramedListFirstIndex.firstIndexValues
  outputSize :=
    TM2FramedListFirstIndex.firstIndexValues_polynomialOutputSize
      encoding
  polytime :=
    TM2FramedListFirstIndex.firstIndexValues_polytime
      encoding

/-- The program returns the index of the first occurrence of the target, or the length of the list
    if it does not occur. -/
@[simp]
theorem firstIndexFramedList_run
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (target : α)
    (values : List α) :
    (firstIndexFramedList encoding).run
        (target, values) =
      values.idxOf target :=
  rfl

end SymPlGH.Complexity.Structured
