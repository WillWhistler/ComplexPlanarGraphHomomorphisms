module

public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Common scalar factors in GH degree moments

The result compares two moment presentations with the same
colour-dependent quotient law and different scalar sequences. The
identity here extracts the common scalar at every vertex, including
isolates and loops. Its cross-multiplied form does not divide by a
possibly vanishing residue factor.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

variable {q : ℕ} (P : Presentation q)

/-- Product of one degree scalar at every graph vertex. -/
noncomputable def degreeScalarProduct (s : ℕ → P.field.K)
    (input : PlaneGraphInput) : P.field.K :=
  ∏ v : Fin input.val.vertices,
    s ((input.val.toGraph
      (Classical.choose input.property)).degree v)

/-- A scalar sequence shared by all colours factors out of the
degree-weighted GH sum, even at degree zero. -/
theorem degreeWeightedValue_commonFactor
    (core : Fin q → ℕ → P.field.K)
    (s : ℕ → P.field.K) (input : PlaneGraphInput) :
    degreeWeightedValue P (fun c e => core c e * s e) input =
      degreeScalarProduct P s input *
        degreeWeightedValue P core input := by
  classical
  unfold degreeWeightedValue degreeWeightedGraphValue
    degreeScalarProduct
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib]
  ring

/-- If every zero of the target scalar is a zero of the source scalar,
the same implication holds for their complete vertex products. -/
theorem degreeScalarProduct_zero_of
    (s t : ℕ → P.field.K)
    (hzero : ∀ e, t e = 0 → s e = 0)
    (input : PlaneGraphInput) :
    degreeScalarProduct P t input = 0 →
      degreeScalarProduct P s input = 0 := by
  classical
  simp only [degreeScalarProduct, Finset.prod_eq_zero_iff]
  rintro ⟨v, hv, hz⟩
  exact ⟨v, hv, hzero _ hz⟩

end SymPlGH.GHStatement
