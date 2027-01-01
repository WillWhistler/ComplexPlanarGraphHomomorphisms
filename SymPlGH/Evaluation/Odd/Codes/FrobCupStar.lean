module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws

/-!
# Self-adjoint vectors of a code from Hermitian right multiplications (Lemma 15.17)

Section 13 (a code is a special dagger Frobenius algebra; its adjoint product is its product beside its
cup), Lemma 15.17.

* `FrobCode.rmul_mul_η`: the right multiplication by `a` on the unit is `P a`.
* `FrobCode.starVec_eq_of_rmul_adjoint`, `FrobCode.cup_star_eq_of_rmul_adjoint`: a vector of a code with projection
  `1` whose right multiplication is Hermitian is its own star, `Σ_q cup(h, q) a_q^* = a_h` (the self-adjointness in
  the second index of the copairing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCode

variable (K : FrobCode)

/-- **The right multiplication by `a` on the unit is `P a`** (the left unit law). -/
theorem rmul_mul_η (a : Matrix K.H Unit ℂ) : K.rmul a * K.η = K.P * a := by
  rw [← K.supp.leftUnit]
  ext x u
  simp only [Matrix.mul_apply, rmul_apply, insertLeftUnit, submatrix_apply, id, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- **A vector of a code with projection `1` whose right multiplication is Hermitian is its own star**
(Lemma 15.17): `(a ·)ᴴ = (a ·)` gives `Σ_q cup(h, q) a_q^* = a_h`. -/
theorem starVec_eq_of_rmul_adjoint (hP : K.P = 1) {a : Matrix K.H Unit ℂ} (hH : (K.rmul a)ᴴ = K.rmul a) :
    K.starVec a = a := by
  have e := congrArg (fun M => M * K.η) ((K.conjTranspose_rmul a).symm.trans hH)
  rw [rmul_mul_η, rmul_mul_η, hP, Matrix.one_mul, Matrix.one_mul] at e
  exact e

/-- **The second-index self-adjointness of a vector of a code with projection `1` from a Hermitian right
multiplication**: `Σ_h' cup(h, h') v_h'^* = v_h`. -/
theorem cup_star_eq_of_rmul_adjoint (hP : K.P = 1) (v : K.H → ℂ)
    (hH : (K.rmul (Matrix.of fun h (_ : Unit) => v h))ᴴ = K.rmul (Matrix.of fun h (_ : Unit) => v h)) (h : K.H) :
    ∑ h', K.cup h h' * star (v h') = v h := by
  have e := congrArg (fun M => M h ()) (K.starVec_eq_of_rmul_adjoint hP hH)
  simpa [starVec] using e

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
