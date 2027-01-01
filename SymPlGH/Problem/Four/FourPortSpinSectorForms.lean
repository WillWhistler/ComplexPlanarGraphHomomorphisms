module

public import SymPlGH.Problem.Four.FourPortParitySectors
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Form preservation on each four-port parity sector

The Fourier matrices have no coefficients between the sectors.
The determinant and congruence identities thus give special
orthogonal matrices on each sector, after the stated normalization.
-/

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K]

/-- A matrix has no entries between different total bit parities. -/
def PreservesWordParity (A : Matrix (Cube 4) (Cube 4) K) : Prop :=
  ∀ s u, fourPortOdd s ≠ fourPortOdd u → A s u = 0

/-- Products of word-parity-preserving matrices preserve word parity. -/
theorem PreservesWordParity.mul {A B : Matrix (Cube 4) (Cube 4) K}
    (hA : PreservesWordParity A) (hB : PreservesWordParity B) : PreservesWordParity (A * B) := by
  intro s u separates
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases same : fourPortOdd s = fourPortOdd v
  · rw [hB v u (same.symm.trans_ne separates), mul_zero]
  · rw [hA s v same, zero_mul]

end SymPlGH.SheetSelector
