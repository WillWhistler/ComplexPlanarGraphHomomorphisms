module

public import SymPlGH.Hardness.Ordinary.CrossedTest
public import SymPlGH.Hardness.Ordinary.NestedInvariance

/-!
# The crossed tests on the outer code

Lemma 32.7: the rank-one equation on the disc values `N_b` (`Channel.nestedNorm`) and
on the profile Gram (`Channel.nestedProfile`), from a plane Holant palette on
an enumeration of the outer code (the classes of `E = D(X)`) that carries
routing resources for the binary read on class representatives and has access
to a nonhard host (`nestedNorm_localRankOne`, `nestedProfile_localRankOne`).
Both matrices depend on the colours only through their `E`-classes, so the
crossed test on the outer code (`crossedTest_rankOne`) gives the equation on
all colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Crossed

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.TwoSorted
open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Bridge
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h d : ℕ}

section Nested

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
variable {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X)
variable {T : Matrix ι ι ℝ} (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
include hH hsym incl hT off

omit [DecidableEq ι] hH hsym incl hT off in
/-- The nested profile is symmetric. -/
theorem nestedProfile_symm (z w : ι) : nestedProfile H X T z w = nestedProfile H X T w z := by
  simp only [nestedProfile]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  ring

omit hH hsym incl hT off in
/-- The nested profile is nonnegative. -/
theorem nestedProfile_nonneg (z w : ι) : 0 ≤ nestedProfile H X T z w :=
  Finset.sum_nonneg fun y₀ _ => mul_nonneg (nestedEntry_self_nonneg y₀ z) (nestedEntry_self_nonneg y₀ w)

end Nested

end SymPlGH.Hardness.Ordinary.Crossed
