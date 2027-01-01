module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedPolynomialDegree
public import SymPlGH.Encoding.Integer
public import Mathlib.Tactic

/-!
# Bit length of pinned polynomial-matrix coefficient rows

For a fixed integer-polynomial matrix, both entry degree and coefficient
magnitude have fixed bounds. Every assignment product and the finite
assignment sum therefore have polynomial-length signed coefficient rows
in the physical pinned-source word length.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- A polynomial bound on the complete signed coefficient response.
For a fixed matrix, `k`, `l`, `degree`, and `height` are constants. -/
def pinnedCoefficientResponseBound
    (k l degree height sourceSize : ℕ) : ℕ :=
  2 + 2 * (sourceSize * degree + 1) *
    (sourceSize *
      ((k * l + 1) * (sourceSize * degree + 2) *
        (height + 1)) + 3)

/-- Maximum degree among all entries of one fixed polynomial matrix. -/
noncomputable def pinnedPolynomialMatrixDegree
    {k l : ℕ} (M : Fin k → Fin l → Polynomial ℤ) : ℕ :=
  Finset.univ.sup fun pair : Fin k × Fin l =>
    (M pair.1 pair.2).natDegree

/-- Every entry of a polynomial matrix has degree at most the pinned matrix degree. -/
theorem pinnedPolynomialMatrixDegree_entry_le
    {k l : ℕ} (M : Fin k → Fin l → Polynomial ℤ)
    (i : Fin k) (j : Fin l) :
    (M i j).natDegree ≤ pinnedPolynomialMatrixDegree M := by
  change (M i j).natDegree ≤
    Finset.univ.sup (fun pair : Fin k × Fin l =>
      (M pair.1 pair.2).natDegree)
  exact Finset.le_sup
    (f := fun pair : Fin k × Fin l =>
      (M pair.1 pair.2).natDegree)
    (Finset.mem_univ (i, j))

/-- Maximum absolute coefficient among the finite supports of all
entries of one fixed polynomial matrix. -/
noncomputable def pinnedPolynomialMatrixHeight
    {k l : ℕ} (M : Fin k → Fin l → Polynomial ℤ) : ℕ :=
  Finset.univ.sup fun pair : Fin k × Fin l =>
    (M pair.1 pair.2).support.sup fun t =>
      ((M pair.1 pair.2).coeff t).natAbs

end SymPlGH.Problem.GraphMatrix
