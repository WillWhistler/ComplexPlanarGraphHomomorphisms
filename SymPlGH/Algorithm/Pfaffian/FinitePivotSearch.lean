module

public import SymPlGH.Algorithm.Pfaffian.PivotClear
/-!
# Finite pivot search for skew elimination

The first row can be scanned in canonical vertex order for an entry
different from zero. This is a finite executable choice when equality in
the coefficient field is decidable. It replaces the classical pivot choice
in the algebraic correctness proof before TM2 compilation.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- The first nonzero off-diagonal entry of row zero, if any. -/
def firstNonzeroPivot {K : Type*} [Zero K] [DecidableEq K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) : Option (Fin (2 * (m + 1))) :=
  (List.finRange (2 * (m + 1))).find?
    (fun j => decide (j ≠ 0 ∧ M 0 j ≠ 0))

/-- A pivot returned by the pivot search gives a nonzero entry of the first row. -/
theorem firstNonzeroPivot_some
    {K : Type*} [Zero K] [DecidableEq K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (j : Fin (2 * (m + 1))) (h : firstNonzeroPivot M = some j) :
    j ≠ 0 ∧ M 0 j ≠ 0 := by
  have hp : decide (j ≠ 0 ∧ M 0 j ≠ 0) = true :=
    List.find?_some (p := fun k => decide (k ≠ 0 ∧ M 0 k ≠ 0)) (show
      (List.finRange (2 * (m + 1))).find?
        (fun k => decide (k ≠ 0 ∧ M 0 k ≠ 0)) = some j from h)
  simpa using hp

/-- When the pivot search finds nothing, the first row vanishes. -/
theorem firstNonzeroPivot_none
    {K : Type*} [Zero K] [DecidableEq K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (h : firstNonzeroPivot M = none)
    (j : Fin (2 * (m + 1))) (hj : j ≠ 0) :
    M 0 j = 0 := by
  have hp : ¬decide (j ≠ 0 ∧ M 0 j ≠ 0) = true :=
    (List.find?_eq_none.mp (show
      (List.finRange (2 * (m + 1))).find?
        (fun k => decide (k ≠ 0 ∧ M 0 k ≠ 0)) = none from h))
      j (List.mem_finRange j)
  by_contra hne
  exact hp (by simp [hj, hne])

end SymPlGH.Algorithm.Pfaffian
