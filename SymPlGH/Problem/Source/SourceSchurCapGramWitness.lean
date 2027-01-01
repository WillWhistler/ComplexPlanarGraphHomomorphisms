module

public import SymPlGH.Problem.Source.SourceSchurSpecializationBatch
public import SymPlGH.Problem.Source.SourceTypedCapGramBatch
public import SymPlGH.Problem.Flat.FlatReturnBlockSize
public import SymPlGH.Problem.TypedPendantInterpolation
public import Mathlib.Basic.Complex.BigOperators

/-!
# Positive cap and Gram witnesses on the placed colour domains

The field tables tested by the planar query have row and column sums
over the actual domains. The positive tests therefore give witnesses
at allowed root colours and a Gram on the allowed root domain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TypedPendant
open PlanarHom.PrescribedDomains

open scoped Matrix

variable {K : Type} [Field K] {q dt : ℕ}
variable {A : Matrix (Fin q) (Fin q) K}

/-- Two allowed inputs whose embedded values are distinct positive
reals. -/
def HasTwoDistinctPositiveValues {X : Type}
    (embed : K →+* ℂ) (f : X → K) : Prop :=
  ∃ a b : X, ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
    embed (f a) = (r : ℂ) ∧ embed (f b) = (s : ℂ)

/-- A sum weighted by the indicator of `D` is the sum over `D`. -/
theorem sum_indicator_domain {X : Type} [Fintype X]
    (D : Set X) [DecidablePred (· ∈ D)] (f : X → K) :
    (∑ x, indicator D x * f x) = ∑ x : D, f x.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ D)]
  have inside : (∑ x : D, indicator D x.val * f x.val) = ∑ x : D, f x.val := by
    apply Finset.sum_congr rfl
    intro x _
    simp [indicator, x.2]
  have outside : (∑ x : {x // x ∉ D}, indicator D x.val * f x.val) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [indicator, x.2]
  rw [inside, outside, add_zero]

end SymPlGH.TwoSorted
