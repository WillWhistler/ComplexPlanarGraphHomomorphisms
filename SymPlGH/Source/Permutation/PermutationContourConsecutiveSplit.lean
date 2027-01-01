module

public import SymPlGH.Source.Permutation.PermutationContourRowsRotation
public import SymPlGH.Source.Permutation.PermutationCycleWordSplice

/-!
# Cyclic contour rotation under one consecutive row split

Splitting a row `a :: first ++ b :: second` into the two consecutive
rows `a :: first` and `b :: second` swaps precisely the successor
targets `a` and `b`. Earlier rows have disjoint ports and hence
commute with that swap. This identity is the local rotation equation
for a planar vertex split, including arbitrary later rows.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {A : Type*} [DecidableEq A]

/-- The rowwise contour rotation changes by exactly one transposition
when a nonempty row is split into two consecutive nonempty blocks.
The only disjointness needed here is avoidance of the two heads by
the preceding rows; a complete incidence code supplies it. -/
theorem contourRowsRotation_consecutiveSplit
    (before after : List (List A))
    (a b : A) (first second : List A)
    (hnodup : (a :: first ++ b :: second).Nodup)
    (ha : a ∉ before.flatten) (hb : b ∉ before.flatten) :
    contourRowsRotation
        (before ++ (a :: first) :: (b :: second) :: after) =
      swap a b * contourRowsRotation
        (before ++ (a :: first ++ b :: second) :: after) := by
  let R := contourRowsRotation before
  let S := contourRowsRotation after
  have hfixA : R a = a :=
    contourRowsRotation_apply_of_notMem_flatten ha
  have hfixB : R b = b :=
    contourRowsRotation_apply_of_notMem_flatten hb
  have hcommute : R * swap a b = swap a b * R := by
    simpa [hfixA, hfixB] using
      (Equiv.mul_swap_eq_swap_mul R a b)
  have hmerge := formPerm_merge_at_heads a b first second hnodup
  have hsplit :
      (a :: first).formPerm * (b :: second).formPerm =
        swap a b * (a :: first ++ b :: second).formPerm := by
    rw [hmerge]
    simp only [← mul_assoc, swap_mul_self, one_mul]
  simp only [contourRowsRotation_append,
    contourRowsRotation_cons]
  change R * ((a :: first).formPerm *
      ((b :: second).formPerm * S)) =
    swap a b * (R * ((a :: first ++ b :: second).formPerm * S))
  calc
    R * ((a :: first).formPerm * ((b :: second).formPerm * S)) =
        R * (((a :: first).formPerm * (b :: second).formPerm) * S) := by
          simp only [mul_assoc]
    _ = R * ((swap a b * (a :: first ++ b :: second).formPerm) * S) := by
          rw [hsplit]
    _ = (R * swap a b) * ((a :: first ++ b :: second).formPerm * S) := by
          simp only [mul_assoc]
    _ = swap a b * (R * ((a :: first ++ b :: second).formPerm * S)) := by
          rw [hcommute]
          simp only [mul_assoc]

end SymPlGH.Source.Permutation
