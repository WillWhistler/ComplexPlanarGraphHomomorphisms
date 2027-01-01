module

public import SymPlGH.Complexity.Structured.RationalColumnEliminateRowProgram
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# Physical suffix row targets for rational elimination

The matrix row frames produce the indices strictly after `start`.
The input start index only discards a prefix; it never determines
the number of output targets independently of those frames.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixSuffixTargetsProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixSuffixTargetsProgram
abbrev RationalMatrixSuffixTargetsProgram.QLL := listBitEncoding QL
abbrev RationalMatrixSuffixTargetsProgram.N := natBitEncoding
abbrev RationalMatrixSuffixTargetsProgram.Input := prodBitEncoding N QLL
abbrev RationalMatrixSuffixTargetsProgram.Output := listBitEncoding N

/-- Print exactly the physical row indices after the supplied start
row, excluding the start itself and the row-count sentinel. -/
noncomputable def rationalMatrixSuffixTargetsProgram :
    Program (ℕ × List (List ℚ)) (List ℕ) Input Output := by
  let start := projectFirst N QLL
  let rows := projectSecond N QLL
  let rowCount := (lengthFramedList QL).comp rows
  let all := (framedPrefixRange QL).comp
    (rowCount.fanout rows)
  let one := constant Input N 1
  let startNext := add.comp (start.fanout one)
  exact (dropVariableFramedList N).comp
    (startNext.fanout all)

/-- The program lists the row indices strictly after the start. -/
@[simp] theorem rationalMatrixSuffixTargetsProgram_run
    (start : ℕ) (rows : List (List ℚ)) :
    rationalMatrixSuffixTargetsProgram.run (start, rows) =
      (List.range rows.length).drop (start + 1) := by
  simp [rationalMatrixSuffixTargetsProgram]

/-- The suffix targets are pairwise distinct. -/
theorem rationalMatrixSuffixTargetsProgram_nodup
    (start : ℕ) (rows : List (List ℚ)) :
    (rationalMatrixSuffixTargetsProgram.run
      (start, rows)).Nodup := by
  rw [rationalMatrixSuffixTargetsProgram_run]
  exact (List.drop_sublist _ _).nodup List.nodup_range

/-- Every suffix target lies strictly after the start and below the row count. -/
theorem rationalMatrixSuffixTargetsProgram_mem_bounds
    (start : ℕ) (rows : List (List ℚ))
    (target : ℕ)
    (htarget : target ∈ rationalMatrixSuffixTargetsProgram.run
      (start, rows)) :
    start < target ∧ target < rows.length := by
  rw [rationalMatrixSuffixTargetsProgram_run] at htarget
  obtain ⟨index, hindex, hget⟩ :=
    List.getElem_of_mem htarget
  have hposition : start + 1 + index < rows.length := by
    simp only [List.length_drop, List.length_range] at hindex
    omega
  rw [List.getElem_drop,
    List.getElem_range] at hget
  omega

end SymPlGH.Complexity.Structured
