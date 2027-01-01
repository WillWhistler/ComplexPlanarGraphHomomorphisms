module

public import SymPlGH.Complexity.Structured.RationalMatrixOneEditSourceBound

/-!
# One rational row edit against the original matrix

The row-addition program reads only the source and target rows. If
both still have their original values, the edited target is exactly
the row computed from the original matrix. This lets a single
source-word bound pay for any target in a column pass.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixOneEditOriginalRow.QL := listBitEncoding ratBitEncoding
open RationalMatrixOneEditOriginalRow
abbrev RationalMatrixOneEditOriginalRow.QLL := listBitEncoding QL

/-- A target row not previously edited sees its original source row,
target row and column coefficient. -/
theorem rationalColumnEliminateRowProgram_target_original
    (column source target : ℕ)
    (original current : List (List ℚ))
    (hsourceOriginal : source < original.length)
    (htargetOriginal : target < original.length)
    (htarget : target < current.length)
    (hcolumn : column < original[target].length)
    (hsourceRow : current[source]?.getD [] =
      original[source]?.getD [])
    (htargetRow : current[target]?.getD [] =
      original[target]?.getD []) :
    (rationalColumnEliminateRowProgram.run
      (((column, source), target), current))[target]?.getD [] =
      rationalListAxpyProgram.run
        ((-original[target][column],
            original[source]?.getD []),
          original[target]?.getD []) := by
  rw [rationalColumnEliminateRowProgram_run,
    rationalMatrixAddRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem htarget]
  simp only [ite_true, Option.map_some, Option.getD_some]
  rw [hsourceRow]
  have htargetRow' : current[target] = original[target] := by
    rw [List.getElem?_eq_getElem htarget] at htargetRow
    simpa [List.getElem?_eq_getElem htargetOriginal] using
      htargetRow
  rw [htargetRow']
  simp only [rationalRowCoordinate]
  simp [List.getElem?_eq_getElem hsourceOriginal,
    List.getElem?_eq_getElem htargetOriginal,
    List.getElem?_eq_getElem hcolumn]

/-- The edited target's complete rational row has the one-edit
polynomial bound in the original matrix word. -/
theorem rationalColumnEliminateRowProgram_target_original_size :
    ∃ constant exponent : ℕ,
      ∀ (original current : List (List ℚ))
        (column source target : ℕ)
        (_hsource : source < original.length)
        (htarget : target < original.length)
        (_hcurrent : target < current.length)
        (_hcolumn : column < original[target].length)
        (_hsourceRow : current[source]?.getD [] =
          original[source]?.getD [])
        (_htargetRow : current[target]?.getD [] =
          original[target]?.getD []),
      QL.size
        ((rationalColumnEliminateRowProgram.run
          (((column, source), target), current))[target]?.getD []) ≤
        constant * (QLL.size original + 1) ^ exponent := by
  obtain ⟨constant, exponent, hbound⟩ :=
    rational_matrix_one_edit_source_bound
  refine ⟨constant, exponent, ?_⟩
  intro original current column source target hsource htarget
    hcurrent hcolumn hsourceRow htargetRow
  rw [rationalColumnEliminateRowProgram_target_original
    column source target original current hsource htarget
      hcurrent hcolumn
      hsourceRow htargetRow]
  simpa [List.getElem?_eq_getElem hsource,
    List.getElem?_eq_getElem htarget] using
      hbound original source target column hsource htarget hcolumn

end SymPlGH.Complexity.Structured
