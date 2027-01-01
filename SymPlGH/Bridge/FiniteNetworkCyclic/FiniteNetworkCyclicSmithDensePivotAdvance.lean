module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRelocateInvariant
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalProfile

/-!
# One diagonal-prefix advance in a rectangular dense system

The processed cut and diagonal prefix are separate invariants. When
the active pivot row and column have no other nonzero coefficients,
both advance by one physical position. At a rectangular terminal
position they imply the complete diagonal profile.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Every processed physical row is supported only on its own
numbered diagonal coordinate. -/
def DenseDiagonalPrefix (start : ℕ)
    (system : DenseSystemWord) : Prop :=
  ∀ (row : ℕ) (hrow : row < system.2.length),
    row < start →
      ∀ column : Fin system.1,
        column.val ≠ row →
          ((system.2[row]'hrow).1[column.val]?.getD 0) = 0

/-- The empty processed prefix is diagonal. -/
theorem denseDiagonalPrefix_zero
    (system : DenseSystemWord) :
    DenseDiagonalPrefix 0 system := by
  intro row _ hrow
  omega

/-- Zeroing the active pivot row and column grows the separated cut
by one, with no square-matrix assumption. -/
theorem denseProcessedBlockSeparated_succ
    (start : ℕ) (system : DenseSystemWord)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hrowZero : ∀ column : ℕ,
      start < column → column < system.1 →
      ((system.2[start]?.getD ([], 0)).1[column]?.getD 0) = 0)
    (hcolumnZero : ∀ row : ℕ,
      start < row → row < system.2.length →
      ((system.2[row]?.getD ([], 0)).1[start]?.getD 0) = 0) :
    DenseProcessedBlockSeparated (start + 1) system := by
  intro row hrow column hcolumn hcross
  rcases hcross with ⟨hrowPast, hcolumnActive⟩ |
      ⟨hrowActive, hcolumnPast⟩
  · by_cases hbefore : row < start
    · exact hseparated row hrow column hcolumn
        (Or.inl ⟨hbefore, by omega⟩)
    · have heq : row = start := by omega
      subst row
      exact hrowZero column (by omega) hcolumn
  · by_cases hbefore : column < start
    · exact hseparated row hrow column hcolumn
        (Or.inr ⟨by omega, hbefore⟩)
    · have heq : column = start := by omega
      subst column
      exact hcolumnZero row (by omega) hrow

/-- Once the active pivot row has no off-diagonal coefficients,
the diagonal prefix advances by one. -/
theorem denseDiagonalPrefix_succ
    (start : ℕ) (system : DenseSystemWord)
    (hprefix : DenseDiagonalPrefix start system)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hrowZero : ∀ column : ℕ,
      start < column → column < system.1 →
      ((system.2[start]?.getD ([], 0)).1[column]?.getD 0) = 0) :
    DenseDiagonalPrefix (start + 1) system := by
  intro row hrow hbefore column hne
  by_cases hpast : row < start
  · exact hprefix row hrow hpast column hne
  · have heq : row = start := by omega
    subst row
    by_cases hcolumnPast : column.val < start
    · have h := hseparated start hrow column.val column.isLt
        (Or.inr ⟨le_refl _, hcolumnPast⟩)
      simpa [List.getElem?_eq_getElem hrow] using h
    · have h := hrowZero column.val (by omega) column.isLt
      simpa [List.getElem?_eq_getElem hrow] using h

/-- A prefix reaching the shorter rectangular dimension, together
with its separated cut, is a complete diagonal profile. -/
theorem denseDiagonalProfile_of_terminalPrefix
    (system : DenseSystemWord)
    (start : ℕ)
    (hterminal : min system.1 system.2.length ≤ start)
    (hprefix : DenseDiagonalPrefix start system)
    (hseparated : DenseProcessedBlockSeparated start system) :
    DenseDiagonalProfile system := by
  intro row hrow column hne
  by_cases hpast : row < start
  · exact hprefix row hrow hpast column hne
  · have hstartWidth : system.1 ≤ start := by
      omega
    have hcolumnPast : column.val < start := by
      omega
    have h := hseparated row hrow column.val column.isLt
      (Or.inr ⟨by omega, hcolumnPast⟩)
    simpa [List.getElem?_eq_getElem hrow] using h

/-- Every physical row strictly below the pivot occurs in the
source-paid row target list. -/
theorem denseSuffixRowTargetsProgram_complete
    (start target : ℕ) (rows : List (List ℕ × ℕ))
    (hactive : start < target) (hphysical : target < rows.length) :
    target ∈ denseSuffixRowTargetsProgram.run (start, rows) := by
  rw [denseSuffixRowTargetsProgram_run]
  let index := target - (start + 1)
  have hindex : index <
      ((List.range rows.length).drop (start + 1)).length := by
    simp only [List.length_drop, List.length_range]
    dsimp [index]
    omega
  have hget :
      ((List.range rows.length).drop (start + 1))[index] =
        target := by
    rw [List.getElem_drop, List.getElem_range]
    dsimp [index]
    omega
  exact hget ▸ List.getElem_mem hindex

/-- Every physical column strictly after the pivot occurs in the
source-paid column target list. -/
theorem denseSuffixColumnTargetsProgram_complete
    (start target width : ℕ)
    (hactive : start < target) (hphysical : target < width) :
    target ∈ denseSuffixColumnTargetsProgram.run
      (start, width) := by
  rw [denseSuffixColumnTargetsProgram_run]
  let index := target - (start + 1)
  have hindex : index <
      ((List.range width).drop (start + 1)).length := by
    simp only [List.length_drop, List.length_range]
    dsimp [index]
    omega
  have hget :
      ((List.range width).drop (start + 1))[index] =
        target := by
    rw [List.getElem_drop, List.getElem_range]
    dsimp [index]
    omega
  exact hget ▸ List.getElem_mem hindex

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
