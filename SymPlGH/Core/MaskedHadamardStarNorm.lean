module

public import SymPlGH.Core.MaskedHadamardAnnulus
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# The alternating star norm

The tensor product of the four signed column factors gives
orthogonal columns. Summing the columns gives the star and
counts one copy of their common squared norm per colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

private def alternatingColumns (H : Matrix I I ℂ) : Matrix (Fin 4 → I) I ℂ :=
  Matrix.of fun a j => ∏ i, alternatingEntry i (H (a i) j)

private theorem signed_column_inner (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (i : Fin 4) (a b : I) :
    (∑ x, star (alternatingEntry i (H x a)) * alternatingEntry i (H x b)) =
      (Fintype.card I : ℂ) * (1 : Matrix I I ℂ) a b := by
  have gram (s t : I) : (∑ x, star (H x s) * H x t) =
      (Fintype.card I : ℂ) * (1 : Matrix I I ℂ) s t := by
    have h := congrArg (fun A : Matrix I I ℂ => A s t) hadamard.conjTranspose_mul
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul] using h
  by_cases positive : Even i.val
  · simpa only [alternatingEntry,positive,ite_true] using gram a b
  · simp only [alternatingEntry,positive,ite_false,star_star]
    exact (Finset.sum_congr rfl (fun x _ => mul_comm (H x a) (star (H x b)))).trans
      ((gram b a).trans (by
        by_cases equal : a = b
        · subst b
          rfl
        · simp [equal,Ne.symm equal]))

private theorem alternatingColumns_gram (H : Matrix I I ℂ) (hadamard : H.IsHadamard) :
    (alternatingColumns H)ᴴ * alternatingColumns H = (Fintype.card I : ℂ)^4 • (1 : Matrix I I ℂ) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,alternatingColumns,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,star_prod,← Finset.prod_mul_distrib]
  let term (i : Fin 4) (x : I) := star (alternatingEntry i (H x a)) * alternatingEntry i (H x b)
  refine (Fintype.prod_sum term).symm.trans ?_
  simp only [term,signed_column_inner H hadamard,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Matrix.one_apply]
  by_cases equal : a = b <;> simp [equal]

/-- The unscaled alternating star has squared norm `q^5`. -/
theorem alternatingFourStar_normSquared (H : Matrix I I ℂ) (hadamard : H.IsHadamard) :
    star (alternatingFourStar H) ⬝ᵥ alternatingFourStar H = (Fintype.card I : ℂ)^5 := by
  let A := alternatingColumns H
  let u : I → ℂ := fun _ => 1
  have build : A *ᵥ u = alternatingFourStar H := by
    funext a
    simp [A,u,alternatingColumns,alternatingFourStar,Matrix.mulVec,dotProduct]
  have adjoint : star (A *ᵥ u) = star u ᵥ* Aᴴ := by
    rw [star_mulVec]
  rw [← build,adjoint,← dotProduct_mulVec,mulVec_mulVec,alternatingColumns_gram H hadamard]
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  simp [u,dotProduct,pow_succ,mul_comm]

end SymPlGH
