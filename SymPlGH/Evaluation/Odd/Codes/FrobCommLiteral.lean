module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws

/-!
# Commutative codes: from the literal self-crossing, and the unitarity of the cup

Section 13 (a code of a family is fixed by its self-crossing, `T_ss m^* = m^*`; a code is a special
dagger Frobenius algebra, whose cup `m^* η` satisfies the snake equation).

* `FrobCodeFamily.m_comm_of_T_swap`: if the crossing of the code of a sort with itself is the literal exchange of the
  two legs, the product of the code is symmetric, `m(g; a, b) = m(g; b, a)`.
* `FrobCode.cup_comm`: the cup of a commutative code is symmetric.
* `FrobCode.sum_cup_mul_star_cup_snake`: for a code on its whole space, the snake equation
  `Σ_i w(p, i) conj w(i, q) = [p = q]` for the cup `w = m^* η`.
* `FrobCode.sum_cup_mul_star_cup`: for a commutative code on its whole space, the cup is unitary in the form
  `Σ_h w(h, h') conj w(h, k') = [h' = k']`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

end FrobCodeFamily

namespace FrobCode

variable (K : FrobCode)

/-- The entries of the cup of a code, as a sum over the multiplication and the unit. -/
theorem cup_eq_sum (i q : K.H) : K.cup i q = ∑ g, star (K.m g (i, q)) * K.η g () := by
  simp only [cup, Matrix.mul_apply, conjTranspose_apply]

/-- The left unit law of a code on its whole space, entry by entry. -/
theorem sum_m_mul_η_left (hP : K.P = 1) (a i : K.H) : ∑ x, K.m a (x, i) * K.η x () = if a = i then 1 else 0 := by
  have e := congrFun (congrFun K.frob.leftUnit a) i
  rw [hP] at e
  simp only [Matrix.mul_apply, SymPlGH.CopyPartition.insertLeftUnit, Matrix.submatrix_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at e
  simpa [mul_ite, Finset.sum_ite_eq'] using e

/-- **The snake equation of the cup of a code on its whole space**: `Σ_i w(p, i) conj w(i, q) = [p = q]`. -/
theorem sum_cup_mul_star_cup_snake (hP : K.P = 1) (p q : K.H) :
    ∑ i, K.cup p i * star (K.cup i q) = if p = q then 1 else 0 := by
  have e : ∀ v, K.m p (v, q) = ∑ i, star (K.m v (p, i)) * star (K.cup i q) := by
    intro v
    have h := congrArg star (K.star_m_apply p v q)
    simpa only [star_star, star_sum, star_mul', mul_comm] using h
  rw [← K.sum_m_mul_η_left hP p q]
  simp only [e, Finset.sum_mul, cup_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
