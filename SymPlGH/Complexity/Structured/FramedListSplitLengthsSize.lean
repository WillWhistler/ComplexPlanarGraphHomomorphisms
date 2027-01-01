module

public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Encoding.Product
public import Mathlib.Data.List.SplitLengths
public import Mathlib.Tactic

/-!
# Size of answer transcripts split into prescribed blocks

`List.splitLengths` is the semantic regrouping used in composed finite-query
recovery. Each block is a prefix of a suffix of the original answer list,
so its framed word fits within the original answer word. This yields a
quadratic bound for the entire nested block transcript, even when the
requested lengths exceed the number of available answers.

The standard TM2 that computes this split is a separate construction.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Every answer block produced by `splitLengths` fits inside the complete
original answer word. -/
theorem splitLengths_block_size_le
    {α : Type} (encoding : BitEncoding α)
    (lengths : List ℕ) (answers : List α) :
    ∀ block ∈ lengths.splitLengths answers,
      (listBitEncoding encoding).size block ≤
        (listBitEncoding encoding).size answers := by
  induction lengths generalizing answers with
  | nil =>
      simp
  | cons count lengths ih =>
      intro block hblock
      simp only [List.splitLengths_cons, List.mem_cons] at hblock
      rcases hblock with rfl | htail
      · exact listBitEncoding_size_take_le encoding answers count
      · exact (ih (answers.drop count) block htail).trans
          (listBitEncoding_size_drop_le encoding answers count)

/-- An explicit bound for the whole nested framed transcript. It depends
on the number of requested blocks and on the original answer word, not on
the numeric magnitudes of the requested lengths. -/
theorem splitLengths_nested_size_le
    {α : Type} (encoding : BitEncoding α)
    (lengths : List ℕ) (answers : List α) :
    (listBitEncoding (listBitEncoding encoding)).size
        (lengths.splitLengths answers) ≤
      2 * (lengths.length *
          ((listBitEncoding encoding).size answers + 1) + 1) := by
  have h := listBitEncoding_size_le
    (listBitEncoding encoding)
    (lengths.splitLengths answers)
    ((listBitEncoding encoding).size answers)
    (splitLengths_block_size_le encoding lengths answers)
  simpa only [List.length_splitLengths] using h

end SymPlGH.Complexity.Structured
