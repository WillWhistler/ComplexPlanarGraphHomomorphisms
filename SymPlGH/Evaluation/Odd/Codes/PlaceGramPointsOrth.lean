module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentrePoints
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMuCounit
public import SymPlGH.Evaluation.Odd.Codes.FrobLeftStar
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeBlockMinimal

/-!
# The points of a commutative centre under its relative unit are orthonormal where nonzero (Lemma 15.17)

Lemma 15.17 (the standard form of a special code), Lemma 15.17 (every block of a commutative
special dagger Frobenius code has dimension one, and its points have counit one).

For a commutative code on its whole space with a symmetric counit, a central idempotent acts by an orthogonal
projection (`conjTranspose_lmulV_of_central_idem`), so the inner product of two orthogonal idempotents `u`, `v` is
`[u = v]` times the counit of `u` (`inner_of_central_idem`). The points `e z_a` under an idempotent `e` are `0` or the
block unit `z_a` (`relPoints_zero_or_blockUnit`), whose counit is one (`counit_muCol_of_comm`). Hence
`⟨w_a, w_b⟩ = [a = b ∧ w_a ≠ 0]` (`relPoints_inner`): the premise `hww` of `centreColumns_gram` with `ν = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {K : FrobCode}

/-- The left multiplication by a vector acts on vectors by the product. -/
theorem lmulV_mulVec_code (x w : K.H → ℂ) : K.lmulV x *ᵥ w = K.vmul x w := by
  funext g
  simp only [Matrix.mulVec, dotProduct, lmulV_apply, vmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The unit of a code on its whole space is a right unit of the product. -/
theorem vmul_unit_right_code (hP : K.P = 1) (e : K.H → ℂ) : K.vmul e (fun h => K.η h ()) = e := by
  funext g
  have h1 : ∀ a, ∑ b, K.m g (a, b) * (e a * K.η b ()) = e a * K.P g a := fun a => by
    rw [← K.unit_right_apply g a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [unitV]; ring
  simp only [vmul, h1, hP, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp

/-- The left multiplication by a vector applied to the unit is the vector (unit on the right). -/
theorem lmulV_unit_eq (hP : K.P = 1) (x : K.H → ℂ) : K.lmulV x *ᵥ (fun h => K.η h ()) = x := by
  rw [lmulV_mulVec_code]; exact vmul_unit_right_code hP x

/-- **The inner product of two central idempotents is the counit of their product.** -/
theorem inner_of_central_idem (hP : K.P = 1)
    (hsym : ∀ a b : Matrix K.H Unit ℂ,
      (K.ηᴴ * (K.m * columnTensor a b)) () () = (K.ηᴴ * (K.m * columnTensor b a)) () ())
    (u v : K.H → ℂ) (hu : K.vmul u u = u) (hcen : ∀ w, K.vmul u w = K.vmul w u) :
    ∑ z, star (u z) * v z = ∑ z, star (K.η z ()) * K.vmul u v z := by
  have hL := conjTranspose_lmulV_of_central_idem hP hsym u hu hcen
  have e1 : u = K.lmulV u *ᵥ (fun h => K.η h ()) := (lmulV_unit_eq hP u).symm
  have e2 : K.vmul u v = K.lmulV u *ᵥ v := (lmulV_mulVec_code u v).symm
  rw [e2]
  conv_lhs => rw [e1]
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun z _ => ?_
  have h := congrFun (congrFun hL g) z
  rw [Matrix.conjTranspose_apply] at h
  rw [h]
  ring

variable (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
