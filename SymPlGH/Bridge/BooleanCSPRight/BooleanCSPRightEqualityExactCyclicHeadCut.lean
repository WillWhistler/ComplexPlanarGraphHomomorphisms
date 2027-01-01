module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelectedContourDecomposition
public import SymPlGH.Core.Finite.FiniteCyclicRowOffset

/-!
# Exact cyclic head cut for the physical equality splice

The contour proof cuts a selected row to a chosen head. The numeric
printer rotates the same row one position past that head and deletes
the selected edge through a partial renaming. This identifies the two
tail words exactly, including singleton and two-port rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core

variable {A B : Type} [DecidableEq A]

/-- The first element of a rotated duplicate-free row uniquely
determines its entire cyclic word. Advancing once more moves that
element to the end of its tail. -/
theorem rightEquality_nodupHeadCut_rotateNext
    (row : List A) (hnodup : row.Nodup)
    (head : A) (hhead : head ∈ row)
    (tail : List A) (hcut : row ~r head :: tail) :
    row.rotate (row.idxOf head + 1) = tail ++ [head] := by
  obtain ⟨offset, hoffset⟩ := hcut
  have hnonempty : row ≠ [] := by
    intro h
    subst row
    simp at hhead
  have hfirst : (row.rotate offset).head? = some head := by
    rw [hoffset]
    rfl
  have hcanonical :=
    nodup_rotate_idxOf_head row hnodup hnonempty offset head hfirst
  rw [← List.rotate_rotate row (row.idxOf head) 1,
    hcanonical, hoffset]
  simp

/-- Any partial renaming that removes the chosen head makes the
contour tail equal to the literal post-head physical printer cut. -/
theorem rightEquality_nodupHeadCut_filterMap
    (row : List A) (hnodup : row.Nodup)
    (head : A) (hhead : head ∈ row)
    (tail : List A) (hcut : row ~r head :: tail)
    (rename : A → Option B) (hremove : rename head = none) :
    tail.filterMap rename =
      (row.rotateLeft (row.idxOf head + 1)).filterMap rename := by
  have hbound : row.idxOf head + 1 ≤ row.length := by
    have hlt := List.idxOf_lt_length_iff.mpr hhead
    omega
  have hrotateLeft :
      row.rotateLeft (row.idxOf head + 1) =
        row.rotate (row.idxOf head + 1) := by
    rw [rightEquality_rotateLeft_eq_drop_append_take row _ hbound,
      List.rotate_eq_drop_append_take hbound]
  rw [hrotateLeft,
    rightEquality_nodupHeadCut_rotateNext row hnodup head hhead tail hcut]
  simp [List.filterMap_append, hremove]

end SymPlGH.Bridge
