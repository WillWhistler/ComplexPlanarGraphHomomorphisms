module

public import SymPlGH.Algebra.SuperStar.SwapSeparability

/-!
# The product, the flip and the coproduct on even elements

See Lemmas 17.19 and 17.16. On an even element `z` of a finite `*`-superalgebra the separability
operator is `z ↦ ∑_b e_b z e_b^*` over all coordinate vectors, even and odd (`sep_mulVec_of_even`), so the product
after the flip after the adjoint product is the separability operator on even elements (`m_swap_mH_mulVec_of_even`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators Kronecker

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- **The separability operator on an even element** is `z ↦ ∑_b e_b z e_b^*`. -/
theorem sep_mulVec_of_even {z : Fin A.N → ℂ} (hz : A.γ *ᵥ z = z) :
    A.sep *ᵥ z = ∑ b, A.mul (Pi.single b 1) (A.mul z (A.sstar (Pi.single b 1))) := by
  rw [sep, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [regular_Φ_mulVec, hz, ← FinSuperStarAlgebra.mul_add, ← FinSuperStarAlgebra.mul_add, ev_add_od]

/-- **The product after the flip after the adjoint product is the separability operator on even elements**
(Lemma 17.19): `m c m^† z = ∑_b e_b z e_b^* = sep z` for `z` even. -/
theorem m_swap_mH_mulVec_of_even {z : Fin A.N → ℂ} (hz : A.γ *ᵥ z = z) :
    (A.m * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin A.N) (Fin A.N)) * A.mᴴ) *ᵥ z = A.sep *ᵥ z := by
  rw [sep_mulVec_of_even hz, ← mulVec_mulVec, ← mulVec_mulVec]
  funext k
  calc (A.m *ᵥ (OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin A.N) (Fin A.N)) *ᵥ (A.mᴴ *ᵥ z))) k
      = ∑ x, ∑ y, A.m k (x, y) * A.mul z (A.sstar (Pi.single x 1)) y := by
        rw [mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [prodComm_mulVec_apply, mH_mulVec_apply, inner_mul_single]
    _ = (∑ x, A.mul (Pi.single x 1) (A.mul z (A.sstar (Pi.single x 1)))) k := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun x _ => (mul_single_left_apply x _ k).symm

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
