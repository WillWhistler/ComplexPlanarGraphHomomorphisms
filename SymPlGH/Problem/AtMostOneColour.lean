module

public import SymPlGH.Problem.DiagonalAlgorithm

/-!
# Public graph homomorphisms on at most one colour

The presented interaction is diagonal. The checked diagonal algorithm
handles the empty graph and isolated vertices with the same encoding.
-/

@[expose] public section

namespace SymPlGH.GHStatement

/-- The literal planar GH value is in FP on the empty and singleton domains. -/
theorem hasPolynomialTimeAlgorithm_of_domain_le_one {q : ℕ}
    (P : Presentation q) (small : q ≤ 1) : HasPolynomialTimeAlgorithm P := by
  apply diagonal_hasPolynomialTimeAlgorithm P
  intro i j different
  have left := i.isLt
  have right := j.isLt
  exact (different (Fin.ext (by omega))).elim

end SymPlGH.GHStatement
