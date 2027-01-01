module

public import SymPlGH.Problem.TwoSorted.TwoSortedHadamardConnector
public import Mathlib.Tactic

/-!
# A grade-neutral paired Hadamard connector

The two orientations of the parallel-edge Hadamard connector are
placed side by side. Each same-shore endpoint then has `N` incident
edges, and each private opposite-shore midpoint has degree `N`. The
two midpoint sums force equality with scalar `c²`.

A private opposite-shore fan of `L * N` edges supplies the remaining
degree budget when a product table is split into `L` one-table vertices.
The lemmas below certify the local values and degrees; they make no
claim that a whole-graph printer has been built.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- Column orthogonality gives the inverse Gram identity needed to
construct the connector on right-shore colours. -/
theorem hadamard_inverse_column_orthogonality
    {C : Type*} [Fintype C] [DecidableEq C]
    (block : C → C → ℂ)
    (hHadamard : Matrix.IsHadamard
      (fun i j : C => block i j))
    (x y : C) :
    (∑ z : C, block z x * (block z y)⁻¹) =
      scaledEqualityConnector (Fintype.card C : ℂ) x y := by
  have hstar (z : C) :
      star (block z y) = (block z y)⁻¹ :=
    eq_inv_of_mul_eq_one_right
      (Unitary.mul_star_self_of_mem (hHadamard.apply_mem z y))
  have hcol := congrArg
    (fun M : Matrix C C ℂ => M y x) hHadamard.conjTranspose_mul
  change (∑ z : C, star (block z y) * block z x) =
    (Fintype.card C : ℂ) * (if y = x then 1 else 0) at hcol
  simp_rw [hstar] at hcol
  simpa [mul_comm, scaledEqualityConnector, eq_comm] using hcol

end SymPlGH.TwoSorted
