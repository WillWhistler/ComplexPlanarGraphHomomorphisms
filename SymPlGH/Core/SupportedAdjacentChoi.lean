module

public import SymPlGH.Core.AdjacentGramChoi
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The adjacent Choi turn on a real included carrier

The turn rearranges the four equal chart factors. It reads the
same Choi operator in the included coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open Matrix
open scoped Matrix Kronecker

variable {I A : Type*} [Fintype A]

private theorem realPairChart_sandwich (J : Matrix I A ℂ)
    (real : ∀ i a, star (J i a) = J i a) (M : Matrix (A × A) (A × A) ℂ)
    (a b c d : I) :
    ((J ⊗ₖ J) * M * (J ⊗ₖ J)ᴴ) (a,b) (c,d) =
      ∑ z : (A × A) × (A × A), (J a z.1.1 * J b z.1.2) *
        (M z.1 z.2 * (J c z.2.1 * J d z.2.2)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  change (∑ u : A × A, ∑ v : A × A, (J a u.1 * J b u.2) *
    (M u v * star (J c v.1 * J d v.2))) = _
  simp only [star_mul, real]
  simp only [mul_comm (J d _) (J c _)]
  exact (Fintype.sum_prod_type (fun z : (A × A) × (A × A) =>
    (J a z.1.1 * J b z.1.2) * (M z.1 z.2 * (J c z.2.1 * J d z.2.2)))).symm

/-- The exact adjacent turn commutes with restriction to a real
chart at all four boundary positions. -/
theorem adjacentChoiOperator_realPairChart (J : Matrix I A ℂ)
    (real : ∀ i a, star (J i a) = J i a) (M : Matrix (A × A) (A × A) ℂ) :
    adjacentChoiOperator ((J ⊗ₖ J) * M * (J ⊗ₖ J)ᴴ) =
      (J ⊗ₖ J) * adjacentChoiOperator M * (J ⊗ₖ J)ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change ((J ⊗ₖ J) * M * (J ⊗ₖ J)ᴴ) (c,a) (d,b) = _
  rw [realPairChart_sandwich J real, realPairChart_sandwich J real]
  let turn : ((A × A) × (A × A)) ≃ ((A × A) × (A × A)) :=
    ⟨fun z => ((z.1.2,z.2.2),(z.1.1,z.2.1)),
      fun z => ((z.2.1,z.1.1),(z.2.2,z.1.2)), fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv turn
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
  change (J c i * J a j) * (M (i,j) (k,l) * (J d k * J b l)) =
    (J a j * J b l) * (M (i,j) (k,l) * (J c i * J d k))
  ring

end SymPlGH
