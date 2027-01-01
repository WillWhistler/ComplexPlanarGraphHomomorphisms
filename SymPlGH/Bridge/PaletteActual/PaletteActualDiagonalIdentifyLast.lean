module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPartialTraceLastProgram
public import SymPlGH.Problem.Nonplanar.NonplanarFrame
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentDiagonalRoute

/-!
# Identification of the last two diagonal arguments

A weighted crossing followed by a last-wire trace identifies the last
two arguments of a diagonal table. The diagonal crossing weight remains
visible; an actual inverse curl can cancel it in a later physical step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The restriction of a table to equal final coordinates. -/
def diagonalIdentifyLastTable (left : ℕ)
    (table : (Fin (left + 2) → Domain d) → F) :
    (Fin (left + 1) → Domain d) → F :=
  fun assignment => table (Fin.snoc assignment (assignment (Fin.last left)))

/-- The local curl weight on the retained last wire. -/
def adjacentCurlTable (left : ℕ)
    (weight : Domain d → Domain d → F) :
    (Fin (left + 1) → Domain d) → F :=
  fun assignment => weight (assignment (Fin.last left))
    (assignment (Fin.last left))

private theorem pairColours_snoc_zero (left : ℕ)
    (assignment : Fin (left + 1) → Domain d) (colour : Domain d) :
    adjacentPairColours left 0
      (Fin.snoc assignment colour : Fin (left + 2) → Domain d) 0 =
        assignment (Fin.last left) := by
  simp [adjacentPairColours, Fin.snoc, Fin.last]
  congr 1

private theorem pairColours_snoc_one (left : ℕ)
    (assignment : Fin (left + 1) → Domain d) (colour : Domain d) :
    adjacentPairColours left 0
      (Fin.snoc assignment colour : Fin (left + 2) → Domain d) 1 =
        colour := by
  simp [adjacentPairColours, Fin.snoc]

private theorem leftColours_snoc (left : ℕ)
    (assignment : Fin (left + 1) → Domain d) (colour : Domain d) :
    adjacentLeftColours left 0
      (Fin.snoc assignment colour : Fin (left + 2) → Domain d) =
        assignment ∘ Fin.castAdd 1 := by
  funext i
  simp [adjacentLeftColours, Fin.snoc]
  congr 1

private theorem rightColours_zero (left : ℕ)
    (assignment : Fin (left + 2) → Domain d) :
    adjacentRightColours left 0 assignment = Fin.elim0 := by
  funext i
  exact i.elim0

private theorem pairColours_snoc_swap_iff (left : ℕ)
    (row column : Fin (left + 1) → Domain d)
    (colour : Domain d) :
    adjacentPairColours left 0
        (Fin.snoc row colour : Fin (left + 2) → Domain d) =
      adjacentPairColours left 0
          (Fin.snoc column colour : Fin (left + 2) → Domain d) ∘
        Fin.revPerm ↔
      row (Fin.last left) = colour ∧
        colour = column (Fin.last left) := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun h 0
      simpa [pairColours_snoc_zero, pairColours_snoc_one] using h0
    · have h1 := congrFun h 1
      simpa [pairColours_snoc_zero, pairColours_snoc_one] using h1
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa [pairColours_snoc_zero, pairColours_snoc_one] using h0
    · simpa [pairColours_snoc_zero, pairColours_snoc_one] using h1

private theorem eq_of_prefix_last (left : ℕ)
    {row column : Fin (left + 1) → Domain d}
    (hprefix : row ∘ Fin.castAdd 1 = column ∘ Fin.castAdd 1)
    (hlast : row (Fin.last left) = column (Fin.last left)) :
    row = column := by
  funext i
  refine Fin.lastCases hlast (fun j => ?_) i
  have hj := congrFun hprefix j
  convert hj using 1 <;> congr 1

private theorem adjacentSwap_snoc_iff (left : ℕ)
    (row column : Fin (left + 1) → Domain d)
    (colour : Domain d) :
    (adjacentLeftColours left 0
        (Fin.snoc row colour : Fin (left + 2) → Domain d) =
      adjacentLeftColours left 0
        (Fin.snoc column colour : Fin (left + 2) → Domain d) ∧
     adjacentPairColours left 0
        (Fin.snoc row colour : Fin (left + 2) → Domain d) =
      adjacentPairColours left 0
          (Fin.snoc column colour : Fin (left + 2) → Domain d) ∘
        Fin.revPerm) ↔
      row = column ∧ colour = row (Fin.last left) := by
  rw [leftColours_snoc, leftColours_snoc,
    pairColours_snoc_swap_iff]
  constructor
  · rintro ⟨hprefix, hrow, hcolumn⟩
    have hlast : row (Fin.last left) = column (Fin.last left) :=
      hrow.trans hcolumn
    exact ⟨eq_of_prefix_last left hprefix hlast, hrow.symm⟩
  · rintro ⟨rfl, hcolour⟩
    exact ⟨rfl, hcolour.symm, hcolour⟩

/-- One diagonal matrix entry of the crossed table before summing the
closed colour. The only surviving entry has equal external assignments
and a closed colour equal to their last colour. -/
theorem adjacentSwap_mul_diagonal_snoc (left : ℕ)
    (weight : Domain d → Domain d → F)
    (table : (Fin (left + 2) → Domain d) → F)
    (row column : Fin (left + 1) → Domain d)
    (colour : Domain d) :
    (adjacentWeightedSwapMatrix left 0 weight *
        Matrix.diagonal table)
        (Fin.snoc row colour) (Fin.snoc column colour) =
      if row = column ∧ colour = row (Fin.last left) then
        weight colour colour * table (Fin.snoc column colour)
      else 0 := by
  classical
  rw [Matrix.mul_diagonal, adjacentWeightedSwapMatrix_apply]
  rw [rightColours_zero, rightColours_zero]
  rw [pairColours_snoc_zero, pairColours_snoc_one]
  by_cases h : row = column ∧ colour = row (Fin.last left)
  · obtain ⟨hrow, hcolour⟩ := h
    obtain ⟨hleft, hpair⟩ :=
      (adjacentSwap_snoc_iff left row column colour).mpr
        ⟨hrow, hcolour⟩
    subst column
    subst colour
    rw [ite_eq_left hleft, ite_eq_left hpair]
    simp
  · have hnot : ¬ (adjacentLeftColours left 0
        (Fin.snoc row colour : Fin (left + 2) → Domain d) =
        adjacentLeftColours left 0
          (Fin.snoc column colour : Fin (left + 2) → Domain d) ∧
        adjacentPairColours left 0
          (Fin.snoc row colour : Fin (left + 2) → Domain d) =
        adjacentPairColours left 0
            (Fin.snoc column colour : Fin (left + 2) → Domain d) ∘
          Fin.revPerm) := by
      intro hc
      exact h ((adjacentSwap_snoc_iff left row column colour).mp hc)
    by_cases hl : adjacentLeftColours left 0
        (Fin.snoc row colour : Fin (left + 2) → Domain d) =
        adjacentLeftColours left 0
          (Fin.snoc column colour : Fin (left + 2) → Domain d)
    · have hp : adjacentPairColours left 0
          (Fin.snoc row colour : Fin (left + 2) → Domain d) ≠
        adjacentPairColours left 0
            (Fin.snoc column colour : Fin (left + 2) → Domain d) ∘
          Fin.revPerm := fun hp => hnot ⟨hl, hp⟩
      simp [h, hl, hp]
    · simp [h, hl]

/-- Exact weighted identification after tracing the final physical wire.
This is a matrix identity and does not assume the crossing is actual. -/
theorem adjacentSwap_diagonal_partialTraceLast (left : ℕ)
    (weight : Domain d → Domain d → F)
    (table : (Fin (left + 2) → Domain d) → F)
    (row column : Fin (left + 1) → Domain d) :
    (∑ colour : Domain d,
      (adjacentWeightedSwapMatrix left 0 weight *
        Matrix.diagonal table)
        (Fin.snoc row colour) (Fin.snoc column colour)) =
      Matrix.diagonal (fun assignment =>
        adjacentCurlTable left weight assignment *
          diagonalIdentifyLastTable left table assignment) row column := by
  classical
  simp only [adjacentSwap_mul_diagonal_snoc]
  by_cases h : row = column
  · subst column
    simp [adjacentCurlTable, diagonalIdentifyLastTable]
  · simp [h]

end SymPlGH.Bridge
