module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSweepPhysicalZero

/-!
# Principal-prefix entries under active dense operations

An already diagonal prefix survives active operations when the old
principal-square coefficients are literal copies and the processed
cut remains zero. The generic reconstruction theorem is independent
of the particular Smith operation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A transposition of positions in the active suffix fixes each
earlier finite coordinate literally. -/
theorem swapFin_fixedBefore
    {count start : ℕ} (first second index : Fin count)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (hbefore : index.val < start) :
    Equiv.swap first second index = index := by
  have hneFirst : index ≠ first := by
    intro heq
    subst index
    omega
  have hneSecond : index ≠ second := by
    intro heq
    subst index
    omega
  simp [Equiv.swap_apply_def, hneFirst, hneSecond]

/-- The row at an earlier physical index is literally unchanged
by an active row swap. -/
theorem denseSwapSystem_beforeRow
    (start : ℕ) (system : DenseSystemWord)
    (first second row : Fin system.2.length)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (hbefore : row.val < start) :
    (denseSwapSystem first.val second.val system).2[row.val]?.getD
      ([], 0) = system.2[row.val] := by
  simpa only [swapFin_fixedBefore first second row hfirst
    hsecond hbefore] using
      denseSwapSystem_rowAt system first second row

/-- An active column swap leaves every earlier column coefficient
unchanged in every canonical row. -/
theorem denseSwapColumnSystem_beforeColumn
    (modulus start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (first second : Fin system.1)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (row : Fin system.2.length)
    (column : Fin system.1)
    (hbefore : column.val < start) :
    (((denseSwapColumnSystem first.val second.val system).2[row.val]?.getD
      ([], 0)).1[column.val]?.getD 0) =
        system.2[row.val].1[column.val]?.getD 0 := by
  have hwidth := (hvalid.2 system.2[row.val]
    (List.getElem_mem row.isLt)).1
  have hphysical : column.val < system.2[row.val].1.length := by
    rw [hwidth]
    exact column.isLt
  simpa [swapFin_fixedBefore first second column hfirst
    hsecond hbefore, List.getElem?_eq_getElem hphysical] using
      denseSwapColumnSystem_entry system first second row
        column hwidth

/-- Literal agreement on the earlier principal square, together
with the processed cut, transports a diagonal prefix. -/
theorem denseDiagonalPrefix_of_principal
    (start : ℕ) (input output : DenseSystemWord)
    (hwidth : output.1 = input.1)
    (hrows : output.2.length = input.2.length)
    (hprefix : DenseDiagonalPrefix start input)
    (hseparated : DenseProcessedBlockSeparated start output)
    (hprincipal : ∀ (row : ℕ) (_hrow : row < input.2.length),
      row < start →
      ∀ (column : ℕ) (_hcolumn : column < input.1),
        column < start →
        ((output.2[row]?.getD ([], 0)).1[column]?.getD 0) =
          ((input.2[row]?.getD ([], 0)).1[column]?.getD 0)) :
    DenseDiagonalPrefix start output := by
  intro row hrow hbefore column hne
  have hrowInput : row < input.2.length := by
    rw [← hrows]
    exact hrow
  have hcolumnInput : column.val < input.1 := by
    rw [← hwidth]
    exact column.isLt
  by_cases hcolumnBefore : column.val < start
  · have hentry := hprincipal row hrowInput hbefore
      column.val hcolumnInput hcolumnBefore
    let hinputColumn : Fin input.1 :=
      ⟨column.val, hcolumnInput⟩
    calc
      output.2[row].1[column.val]?.getD 0 =
          input.2[row].1[column.val]?.getD 0 := by
        simpa [List.getElem?_eq_getElem hrow,
          List.getElem?_eq_getElem hrowInput] using hentry
      _ = 0 := hprefix row hrowInput hbefore hinputColumn
        (by simpa only [hinputColumn] using hne)
  · simpa [List.getElem?_eq_getElem hrow] using
      hseparated row hrow column.val column.isLt
        (Or.inl ⟨hbefore, by omega⟩)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
