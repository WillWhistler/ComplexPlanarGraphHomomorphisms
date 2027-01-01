module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentSwap

/-!
# Routing an arbitrary-width diagonal past an actual adjacent crossing

An adjacent weighted crossing moves a diagonal table by exchanging
the two relevant cable coordinates. Its nonzero crossing weight
cancels when the actual projective inverse is placed on the other
side. The resulting routed diagonal is an actual planar fixed-palette
gadget value up to an explicit unit scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Exchange the two middle colours in a cable with `left` earlier
and `right` later straight wires. -/
def adjacentSwapAssignment (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    Fin ((left + 2) + right) → Domain d :=
  Fin.append
    (Fin.append
      (adjacentLeftColours left right assignment)
      (adjacentPairColours left right assignment ∘ Fin.revPerm))
    (adjacentRightColours left right assignment)

/-- The adjacent swap keeps the left colours. -/
@[simp] theorem adjacentLeftColours_adjacentSwapAssignment
    (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    adjacentLeftColours left right
      (adjacentSwapAssignment left right assignment) =
        adjacentLeftColours left right assignment := by
  funext index
  simp [adjacentSwapAssignment, adjacentLeftColours]

/-- The adjacent swap exchanges the pair colours. -/
@[simp] theorem adjacentPairColours_adjacentSwapAssignment
    (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    adjacentPairColours left right
      (adjacentSwapAssignment left right assignment) =
        adjacentPairColours left right assignment ∘ Fin.revPerm := by
  funext index
  simp [adjacentSwapAssignment, adjacentPairColours]

/-- The adjacent swap keeps the right colours. -/
@[simp] theorem adjacentRightColours_adjacentSwapAssignment
    (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    adjacentRightColours left right
      (adjacentSwapAssignment left right assignment) =
        adjacentRightColours left right assignment := by
  funext index
  simp [adjacentSwapAssignment, adjacentRightColours]

/-- The three consecutive blocks determine the whole cable row. -/
theorem adjacentAssignment_eq_of_blocks
    (left right : ℕ)
    {row column : Fin ((left + 2) + right) → Domain d}
    (hleft : adjacentLeftColours left right row =
      adjacentLeftColours left right column)
    (hpair : adjacentPairColours left right row =
      adjacentPairColours left right column)
    (hright : adjacentRightColours left right row =
      adjacentRightColours left right column) :
    row = column := by
  have hhead :
      row ∘ Fin.castAdd right =
        column ∘ Fin.castAdd right := by
    calc
      row ∘ Fin.castAdd right =
          Fin.append (adjacentLeftColours left right row)
            (adjacentPairColours left right row) :=
        Fin.append_castAdd_natAdd.symm
      _ = Fin.append (adjacentLeftColours left right column)
            (adjacentPairColours left right column) := by
        rw [hleft, hpair]
      _ = column ∘ Fin.castAdd right :=
        Fin.append_castAdd_natAdd
  calc
    row = Fin.append (row ∘ Fin.castAdd right)
        (adjacentRightColours left right row) :=
      Fin.append_castAdd_natAdd.symm
    _ = Fin.append (column ∘ Fin.castAdd right)
        (adjacentRightColours left right column) := by
      rw [hhead, hright]
    _ = column := Fin.append_castAdd_natAdd

/-- A routed row is precisely the row obtained by exchanging the
middle pair, with both surrounding blocks unchanged. -/
theorem adjacentAssignment_eq_swap_iff
    (left right : ℕ)
    (row column : Fin ((left + 2) + right) → Domain d) :
    row = adjacentSwapAssignment left right column ↔
      adjacentLeftColours left right row =
          adjacentLeftColours left right column ∧
      adjacentPairColours left right row =
          adjacentPairColours left right column ∘ Fin.revPerm ∧
      adjacentRightColours left right row =
          adjacentRightColours left right column := by
  constructor
  · intro h
    subst row
    simp
  · rintro ⟨hleft, hpair, hright⟩
    apply adjacentAssignment_eq_of_blocks left right
    · simpa using hleft
    · simpa using hpair
    · simpa using hright

/-- The wide crossing is a weighted permutation matrix on the full
cable assignment space. -/
theorem adjacentWeightedSwapMatrix_eq_weightedPermutation
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (row column : Fin ((left + 2) + right) → Domain d) :
    adjacentWeightedSwapMatrix left right weight row column =
      if row = adjacentSwapAssignment left right column then
        weight (adjacentPairColours left right column 0)
          (adjacentPairColours left right column 1)
      else 0 := by
  rw [adjacentWeightedSwapMatrix_apply]
  by_cases hleft : adjacentLeftColours left right row =
      adjacentLeftColours left right column <;>
    by_cases hpair : adjacentPairColours left right row =
      adjacentPairColours left right column ∘ Fin.revPerm <;>
    by_cases hright : adjacentRightColours left right row =
      adjacentRightColours left right column <;>
    simp [hleft, hpair, hright,
      adjacentAssignment_eq_swap_iff]

end SymPlGH.Bridge
