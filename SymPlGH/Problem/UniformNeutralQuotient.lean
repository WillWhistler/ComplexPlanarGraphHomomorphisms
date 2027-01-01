module

public import SymPlGH.Problem.Flat.FlatReturnBlockSize

/-!
# Positive returns on a uniform class quotient

Summing at a physical vertex multiplies the class sum by the fibre
size. The square identity then transfers the positive spectral obstruction
from a physical return to its class quotient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical Matrix

variable {I J : Type} [Fintype I] [Fintype J]

/-- A sum of a function on classes over the physical colours counts
each class with its common multiplicity. -/
theorem sum_uniformTwinFibres {K : Type} [Semiring K] (classOf : I → J)
    (width : ℕ) (fibres : ∀ a, Nat.card {i : I // classOf i = a} = width) (f : J → K) :
    (∑ i, f (classOf i)) = (width : K) * ∑ a, f a := by
  rw [← Fintype.sum_fiberwise classOf (fun i => f (classOf i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have read (i : {i : I // classOf i = a}) : f (classOf i.val) = f a :=
    congrArg f i.property
  simp only [read, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, fibres]

/-- Squaring a class-constant table adds one summed physical vertex. -/
theorem mul_uniformTwinPullback_apply {K : Type} [Semiring K] (classOf : I → J)
    (width : ℕ) (fibres : ∀ a, Nat.card {i : I // classOf i = a} = width)
    (A B : Matrix J J K) (i j : I) :
    ((A.submatrix classOf classOf) * (B.submatrix classOf classOf)) i j =
      (width : K) * (A * B) (classOf i) (classOf j) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact sum_uniformTwinFibres classOf width fibres (fun x => A (classOf i) x * B x (classOf j))

end SymPlGH.TwoSorted
