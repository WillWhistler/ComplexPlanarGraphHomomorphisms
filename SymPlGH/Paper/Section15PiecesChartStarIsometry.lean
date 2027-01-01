module

public import SymPlGH.Paper.Section15PiecesChartAdjoint

/-!
# The adjoint on the numbered chart is antiunitary

In coordinates the adjoint is conjugation and interchange of the two indices,
followed by the tensor of the two adjoint matrices and the inverse passage.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker
set_option autoImplicit false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Λ H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype H] [DecidableEq H]

/-- The numbered adjoint reverses the Hermitian pairing if the two factor
adjoints do and the inverse passage is an isometry. -/
theorem chart_star_isometry (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ) (S : Matrix H H ℂ)
    (hA : ∀ a b, star (regAlgStar A a) ⬝ᵥ regAlgStar A b = star b ⬝ᵥ a)
    (hQ : Q.cinvᴴ * Q.cinv = 1) (hS : Sᴴ * S = 1) (a b : Λ × H → ℂ) :
    star (liftChartStar A Q S a) ⬝ᵥ liftChartStar A Q S b = star b ⬝ᵥ a := by
  let R : Matrix Λ Λ ℂ := Matrix.of fun n i => regAlgStar A (Pi.single i 1) n
  have hR : Rᴴ * R = 1 := by
    ext i j
    change star (regAlgStar A (Pi.single i 1)) ⬝ᵥ regAlgStar A (Pi.single j 1) =
      (1 : Matrix Λ Λ ℂ) i j
    rw [hA, dotProduct_single_one]
    simp [Pi.single_apply, Matrix.one_apply]
  let T := Q.cinv * (S ⊗ₖ R)
  have hT : Tᴴ * T = 1 := by
    unfold T
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.cinvᴴ,
      hQ, Matrix.one_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hS, hR, Matrix.one_kronecker_one]
  have hf (x : Λ × H → ℂ) : liftChartStar A Q S x =
      T *ᵥ fun p => star (x (p.2,p.1)) := by
    funext p
    simp only [liftChartStar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      R, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hf, hf, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hT,
    Matrix.one_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => mul_comm _ _

end SymPlGH.Paper.Section15Steps
