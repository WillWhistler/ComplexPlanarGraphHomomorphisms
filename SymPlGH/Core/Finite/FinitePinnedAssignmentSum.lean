module

public import Mathlib.Tactic

/-!
# Reindexing a finite sum under one pinned coordinate

A unary identity pin restricts an assignment sum to the subtype of
assignments with that coordinate fixed. This is the finite-sum form
used when the root face of a gauge chart is normalized.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- An indicator-weighted finite sum is the sum over the satisfying
subtype, with no multiplicity factor. -/
theorem finite_predicate_sum
    {A R : Type} [Fintype A] [AddCommMonoid R]
    (predicate : A → Prop) (weight : A → R) :
    (∑ assignment : A,
      if predicate assignment then weight assignment else 0) =
      ∑ assignment : {assignment : A // predicate assignment},
        weight assignment.1 := by
  classical
  rw [← Finset.sum_filter]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter
      (s := Finset.univ) (f := weight) (p := predicate)).symm

end SymPlGH.Core
