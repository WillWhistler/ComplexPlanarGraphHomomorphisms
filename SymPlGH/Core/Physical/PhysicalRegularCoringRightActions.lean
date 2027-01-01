module

public import SymPlGH.Core.OuterReferenceCoring
public import SymPlGH.Core.Physical.PhysicalRegularCarrierPointProjection

/-!
# The physical slot matrices are regular right actions

Associativity of the physical base product gives left
linearity of each right-multiplication matrix. This applies
to the basis readers used in regular record coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker BigOperators

variable {U : Type*} [Fintype U] [DecidableEq U]

local notation "I" => (1 : Matrix U U ℂ)

/-- The regular right action of a point is left linear. -/
theorem regularLeftLinear_rightMultiplication
    (m : Matrix U (U × U) ℂ) (p : Matrix U Unit ℂ)
    (assoc : m * multiplyFirstPair m = m * (I ⊗ₖ m)) :
    RegularLeftLinear m (m * insertRightUnit p) := by
  let e := (Equiv.prodAssoc U U U).symm
  let place (v : U × U) : (U × U) × Unit := (v,())
  have append : I ⊗ₖ insertRightUnit p = ((I ⊗ₖ I) ⊗ₖ p).submatrix e place := by
    ext ⟨a,b,c⟩ ⟨u,v⟩
    change I a u * (I b v * p c ()) = (I a u * I b v) * p c ()
    exact (mul_assoc _ _ _).symm
  have followed : multiplyFirstPair m * (I ⊗ₖ insertRightUnit p) = insertRightUnit p * m := by
    rw [append,multiplyFirstPair,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
      Matrix.one_kronecker_one,Matrix.mul_one,Matrix.one_mul]
    ext ⟨a,b⟩ ⟨u,v⟩
    change m a (u,v) * p b () = ∑ w : U, (I a w * p b ()) * m w (u,v)
    rw [Finset.sum_eq_single a]
    · rw [Matrix.one_apply_eq,one_mul,mul_comm]
    · intro w _ different
      rw [Matrix.one_apply_ne different.symm,zero_mul,zero_mul]
    · simp
  change m * (I ⊗ₖ (m * insertRightUnit p)) = (m * insertRightUnit p) * m
  rw [show I ⊗ₖ (m * insertRightUnit p) = (I ⊗ₖ m) * (I ⊗ₖ insertRightUnit p) by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]]
  rw [← Matrix.mul_assoc,← assoc,Matrix.mul_assoc,followed,← Matrix.mul_assoc]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (S : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : S*S=1)
  (braid : SatisfiesAdjacentBraid S) (self : Sᴴ=S)
  (fix : ∀ c x, S x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality S) (flip : SatisfiesCopyUnitFlip S)

end SymPlGH.CopyPartition
