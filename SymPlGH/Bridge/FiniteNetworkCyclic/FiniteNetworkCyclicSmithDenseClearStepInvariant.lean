module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnStep

/-!
# Previously cleared coordinates under dense Smith steps

One row update preserves a prior zero column when the source and
target rows both have zero there. One column update preserves a prior
zero row when the source and target columns both have zero there.
These are the local equalities needed to retain an earlier diagonal
block during an active Smith step.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A row other than the selected target retains its entire literal
frame after the clearing step. -/
theorem denseClearRowAt_otherRow
    (p exponent source target row : ℕ)
    (system : DenseSystemWord)
    (hrow : row < system.2.length)
    (hother : row ≠ target) :
    (denseClearRowAt p exponent source target system).2.2[row]?.getD
      ([], 0) = system.2[row] := by
  simp [denseClearRowAt, denseSelectedAddSystem,
    List.getElem?_mapIdx, List.getElem?_eq_getElem hrow,
    hother]

/-- Both old rows zero at an earlier column imply that the changed
target row remains zero there. -/
theorem denseClearRowAt_priorZero
    (p exponent source target column : ℕ)
    (system : DenseSystemWord)
    (hsource : source < system.2.length)
    (htarget : target < system.2.length)
    (hsourceColumn : column < system.2[source].1.length)
    (htargetColumn : column < system.2[target].1.length)
    (hsourceZero : system.2[source].1[column] = 0)
    (htargetZero : system.2[target].1[column] = 0) :
    (((denseClearRowAt p exponent source target system).2.2[target]?.getD
      ([], 0)).1[column]?.getD 0) = 0 := by
  rw [denseClearRowAt_targetRow p exponent source target system
    hsource htarget]
  rw [denseAddRow_coefficient (p ^ exponent)
    (denseClearRowAt p exponent source target system).1 column
    system.2[source] system.2[target]
    hsourceColumn htargetColumn]
  simp [denseAddValue, hsourceZero, htargetZero]

/-- Every physical row is printed in the same order by the dense
column operation. -/
theorem denseClearColumnAt_row
    (p exponent source target row : ℕ)
    (system : DenseSystemWord)
    (hrow : row < system.2.length) :
    (denseClearColumnAt p exponent source target system).2.2[row]?.getD
      ([], 0) =
    denseColumnAddRow (p ^ exponent)
      (denseClearColumnAt p exponent source target system).1
      source target system.2[row] := by
  simp [denseClearColumnAt, denseColumnAddSystem,
    List.getElem?_eq_getElem hrow]

/-- A column other than the selected target keeps its literal
coefficient in each physical row. -/
theorem denseColumnAddRow_other
    (modulus scalar source target column : ℕ)
    (row : List ℕ × ℕ)
    (hcolumn : column < row.1.length)
    (hother : column ≠ target) :
    (denseColumnAddRow modulus scalar source target row).1[column]?.getD
      0 = row.1[column] := by
  simp only [denseColumnAddRow, columnBackwardFramedWord,
    List.getElem?_set]
  rw [ite_eq_right (Ne.symm hother)]
  simp [List.getElem?_eq_getElem hcolumn]

/-- Both old columns zero in an earlier row imply that the changed
target column remains zero in that row. -/
theorem denseClearColumnAt_priorZero
    (p exponent source target row : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrow : row < system.2.length)
    (hsourcePhysical : source < system.2[row].1.length)
    (htargetPhysical : target < system.2[row].1.length)
    (hsourceZero : system.2[row].1[source] = 0)
    (htargetZero : system.2[row].1[target] = 0) :
    (((denseClearColumnAt p exponent source target system).2.2[row]?.getD
      ([], 0)).1[target]?.getD 0) = 0 := by
  rw [denseClearColumnAt_row p exponent source target row system hrow]
  rw [denseColumnAddRow_target_value (p ^ exponent)
    (denseClearColumnAt p exponent source target system).1
    source target system.2[row] hvalid.1
    hsourcePhysical htargetPhysical]
  simp [hsourceZero, htargetZero]

/-- The processed block is separated from the active suffix: there
are no coefficients crossing the cut at `start`. The diagonal entries
inside the processed block are unrestricted. -/
def DenseProcessedBlockSeparated
    (start : ℕ) (system : DenseSystemWord) : Prop :=
  ∀ (row : ℕ) (_ : row < system.2.length)
    (column : ℕ) (_ : column < system.1),
    ((row < start ∧ start ≤ column) ∨
      (start ≤ row ∧ column < start)) →
      ((system.2[row]?.getD ([], 0)).1[column]?.getD 0) = 0

/-- Clearing one active row keeps every earlier diagonal block
separated from the active suffix. -/
theorem denseClearRowAt_separated
    (p exponent start target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstart : start < system.2.length)
    (htarget : target < system.2.length)
    (hactive : start < target)
    (hseparated : DenseProcessedBlockSeparated start system) :
    DenseProcessedBlockSeparated start
      (denseClearRowAt p exponent start target system).2 := by
  intro row hrow column hcolumn hcross
  have hrowInput : row < system.2.length := by
    simpa [denseClearRowAt, denseSelectedAddSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseClearRowAt, denseSelectedAddSystem] using hcolumn
  by_cases hchanged : row = target
  · subst row
    have hpast : column < start := by
      rcases hcross with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · exact h
    have hstartZero := hseparated start hstart column hcolumnInput
      (Or.inr ⟨le_refl _, hpast⟩)
    have htargetZero := hseparated target htarget column hcolumnInput
      (Or.inr ⟨Nat.le_of_lt hactive, hpast⟩)
    have hstartRow := hvalid.2 system.2[start]
      (List.getElem_mem hstart)
    have htargetRow := hvalid.2 system.2[target]
      (List.getElem_mem htarget)
    have hstartColumn : column < system.2[start].1.length := by
      rw [hstartRow.1]
      exact hcolumnInput
    have htargetColumn : column < system.2[target].1.length := by
      rw [htargetRow.1]
      exact hcolumnInput
    have hs : system.2[start].1[column] = 0 := by
      simpa [List.getElem?_eq_getElem hstart,
        List.getElem?_eq_getElem hstartColumn] using hstartZero
    have ht : system.2[target].1[column] = 0 := by
      simpa [List.getElem?_eq_getElem htarget,
        List.getElem?_eq_getElem htargetColumn] using htargetZero
    exact denseClearRowAt_priorZero p exponent start target column
      system hstart htarget hstartColumn htargetColumn hs ht
  · rw [denseClearRowAt_otherRow p exponent start target row
      system hrowInput hchanged]
    simpa [List.getElem?_eq_getElem hrowInput] using
      hseparated row hrowInput column hcolumnInput hcross

/-- Clearing one active column keeps every earlier diagonal block
separated from the active suffix. -/
theorem denseClearColumnAt_separated
    (p exponent start target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartColumn : start < system.1)
    (htargetColumn : target < system.1)
    (hactive : start < target)
    (hseparated : DenseProcessedBlockSeparated start system) :
    DenseProcessedBlockSeparated start
      (denseClearColumnAt p exponent start target system).2 := by
  intro row hrow column hcolumn hcross
  have hrowInput : row < system.2.length := by
    simpa [denseClearColumnAt, denseColumnAddSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseClearColumnAt, denseColumnAddSystem] using hcolumn
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrowInput)
  have hphysical : column < system.2[row].1.length := by
    rw [hrowValid.1]
    exact hcolumnInput
  by_cases hchanged : column = target
  · subst column
    have hbefore : row < start := by
      rcases hcross with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · omega
    have hsourceZero := hseparated row hrowInput start hstartColumn
      (Or.inl ⟨hbefore, le_refl _⟩)
    have htargetZero := hseparated row hrowInput target htargetColumn
      (Or.inl ⟨hbefore, Nat.le_of_lt hactive⟩)
    have hsourcePhysical : start < system.2[row].1.length := by
      rw [hrowValid.1]
      exact hstartColumn
    have hs : system.2[row].1[start] = 0 := by
      simpa [List.getElem?_eq_getElem hrowInput,
        List.getElem?_eq_getElem hsourcePhysical] using hsourceZero
    have ht : system.2[row].1[target] = 0 := by
      simpa [List.getElem?_eq_getElem hrowInput,
        List.getElem?_eq_getElem hphysical] using htargetZero
    exact denseClearColumnAt_priorZero p exponent start target row
      system hvalid hrowInput hsourcePhysical hphysical hs ht
  · rw [denseClearColumnAt_row p exponent start target row
      system hrowInput]
    rw [denseColumnAddRow_other (p ^ exponent)
      (denseClearColumnAt p exponent start target system).1
      start target column system.2[row] hphysical hchanged]
    simpa [List.getElem?_eq_getElem hrowInput,
      List.getElem?_eq_getElem hphysical] using
        hseparated row hrowInput column hcolumnInput hcross

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
