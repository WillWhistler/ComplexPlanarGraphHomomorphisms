module

public import SymPlGH.Algebra.SuperStar.CentreColumn

/-!
# The product, the flip and the coproduct compose to the separability operator

Lemmas 15.21 and 17.19 (the separability tensor `x ↦ ∑ v x v^†` is the
projection onto the centre). For a finite `*`-superalgebra with trivial parity, the coordinates of the adjoint product
are the trace pairings `(m^† z)(a, b) = ⟨e_a e_b, z⟩ = (z e_b^*)(a)` (`mH_mulVec_apply`, `inner_mul_single`), so the
product after the flip of the two factors after the adjoint product is `z ↦ ∑_b e_b z e_b^*`, the separability
operator (`m_swap_mH_eq_sep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators Kronecker

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- The pairing with a coordinate vector is the coordinate. -/
theorem inner_single_left (a : Fin A.N) (w : Fin A.N → ℂ) : inner (Pi.single a (1 : ℂ)) w = w a := by
  rw [inner, dotProduct, Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- The product with a coordinate vector on the left, coordinate by coordinate. -/
theorem mul_single_left_apply (x : Fin A.N) (w : Fin A.N → ℂ) (k : Fin A.N) :
    A.mul (Pi.single x 1) w k = ∑ y, A.m k (x, y) * w y := by
  rw [mul, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [vecTensor]
  · intro i _ hi
    simp [vecTensor, hi]
  · simp

/-- **The coordinates of the adjoint product are pairings with the products of two coordinate vectors.** -/
theorem mH_mulVec_apply (z : Fin A.N → ℂ) (a b : Fin A.N) :
    (A.mᴴ *ᵥ z) (a, b) = inner (A.mul (Pi.single a 1) (Pi.single b 1)) z := by
  rw [mul_single_single]
  rfl

/-- **The trace pairing with a product of coordinate vectors**: `⟨e_a e_b, z⟩ = (z e_b^*)(a)`, by the star of a
product, associativity and the trace property. -/
theorem inner_mul_single (z : Fin A.N → ℂ) (a b : Fin A.N) :
    inner (A.mul (Pi.single a 1) (Pi.single b 1)) z = A.mul z (A.sstar (Pi.single b 1)) a := by
  rw [inner_eq_τ, sstar_mul, mul_assoc', τ_mul_comm, mul_assoc', ← inner_eq_τ, inner_single_left]

/-- **The flip of the two factors** on coordinates. -/
theorem prodComm_mulVec_apply (v : Fin A.N × Fin A.N → ℂ) (x y : Fin A.N) :
    (OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin A.N) (Fin A.N)) *ᵥ v) (x, y) = v (y, x) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (y, x)]
  · simp [OrderedCoordinateMatrix.ofEquiv]
  · rintro ⟨a, b⟩ _ hne
    have h : (x, y) ≠ (b, a) := fun h => hne (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1, h2])
    simp [OrderedCoordinateMatrix.ofEquiv, h]
  · simp

/-- **The product after the flip after the adjoint product is the separability operator** (Lemmas 17.19 and 15.21)
for trivial parity: `m c m^† z = ∑_b e_b z e_b^*`. -/
theorem m_swap_mH_eq_sep (hγ : A.γ = 1) :
    A.m * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin A.N) (Fin A.N)) * A.mᴴ = A.sep := by
  apply mat_ext_mulVec
  intro z
  have hev : ∀ x, A.ev x = x := fun x => by
    rw [ev, hγ, one_mulVec, ← two_smul ℂ x, smul_smul]
    norm_num
  have hod : ∀ x, A.od x = 0 := fun x => by
    rw [od, hγ, one_mulVec, sub_self, smul_zero]
  have hR : A.sep *ᵥ z = ∑ b, A.mul (Pi.single b 1) (A.mul z (A.sstar (Pi.single b 1))) := by
    rw [sep, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [regular_Φ_mulVec, hev, hod, FinSuperStarAlgebra.mul_zero, FinSuperStarAlgebra.mul_zero, add_zero]
  rw [hR, ← mulVec_mulVec, ← mulVec_mulVec]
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
