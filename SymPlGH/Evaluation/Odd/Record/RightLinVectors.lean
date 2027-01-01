module

public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.RightAction

/-!
# Right-linear vectors are their values at the unit

Lemma 13.19 (the right action `r_Y` of `R` on `F(Y) = R ⊗ Y` through the passage), Lemma 15.24.

For a passage `P` on `Y`, a right-linear map `X : R → F(Y)` (`RightLin` for the trivial passage on `R`) is determined
by its value `X(1)` (`rightLin_eq_extend`), and every vector `v ∈ F(Y)` is the value of the right-linear map
`extend v : z ↦ r_z v` (`rightLin_extend`, `value_extend`). The right action is an anti-homomorphism
(`passRightAct_mul`) with `r_1 = 1` (`passRightAct_unit`), linear in `z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

namespace RightLinVec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action is an anti-homomorphism.** -/
theorem passRightAct_mul (P : RefPassage R.Reg Y L.K) (z z' : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) P z * passRightAct (R.regAlgebra laws) P z' =
      passRightAct (R.regAlgebra laws) P (R.prod z' z) := by
  unfold passRightAct
  have hR : rightMulR (R.regAlgebra laws) z * rightMulR (R.regAlgebra laws) z' =
      rightMulR (R.regAlgebra laws) (R.prod z' z) := RecordDatum.rightMul_mul_rightMul laws z' z
  calc P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * P.c *
        (P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z') * P.c)
      = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * (P.c * P.cinv) *
          ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z') * P.c := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [P.c_cinv, Matrix.mul_one, Matrix.mul_assoc P.cinv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR]

/-- The right action of the unit through any passage is the identity. -/
theorem passRightAct_unit (P : RefPassage R.Reg Y L.K) : passRightAct (R.regAlgebra laws) P R.unit = 1 := by
  unfold passRightAct
  have hR : rightMulR (R.regAlgebra laws) R.unit = 1 := by
    ext i a
    simp only [rightMulR, Matrix.of_apply, Matrix.one_apply]
    rw [← laws.mul_unit i a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hR, Matrix.one_kronecker_one, Matrix.mul_one, P.cinv_c]

/-- The right action is linear in the acting element: `r_c = ∑ c_s r_{e_s}`. -/
theorem passRightAct_eq_sum (P : RefPassage R.Reg Y L.K) (c : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) P c = ∑ s, c s • passRightAct (R.regAlgebra laws) P (Pi.single s 1) := by
  have hR : rightMulR (R.regAlgebra laws) c = ∑ s, c s • rightMulR (R.regAlgebra laws) (Pi.single s 1) := by
    ext i a
    simp only [rightMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold passRightAct
  rw [hR, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The right action applied to a vector, linear in the acting element. -/
theorem passRightAct_mulVec (P : RefPassage R.Reg Y L.K) (c : R.Reg → L.K) (v : R.Reg × Y → L.K) (p : R.Reg × Y) :
    (passRightAct (R.regAlgebra laws) P c *ᵥ v) p =
      ∑ s, c s * (passRightAct (R.regAlgebra laws) P (Pi.single s 1) *ᵥ v) p := by
  rw [passRightAct_eq_sum laws P]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The right action on `R` itself (the trivial passage) is right multiplication. -/
theorem passRightAct_trivial (z : R.Reg → L.K) (s t : R.Reg) (u u' : Unit) :
    passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z (s, u) (t, u') = R.rightMul z s t := by
  cases u; cases u'
  simp [passRightAct, RefPassage.trivial, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    rightMulR, RecordDatum.rightMul]
  rfl

/-- The value of a map `R → F(Y)` at the unit. -/
def value (X : Matrix (R.Reg × Y) (R.Reg × Unit) L.K) : R.Reg × Y → L.K :=
  fun p => ∑ t, R.unit t * X p (t, ())

/-- **The right-linear map of a vector**: `z ↦ r_z v`. -/
def extend (P : RefPassage R.Reg Y L.K) (v : R.Reg × Y → L.K) : Matrix (R.Reg × Y) (R.Reg × Unit) L.K :=
  Matrix.of fun p q => (passRightAct (R.regAlgebra laws) P (Pi.single q.1 1) *ᵥ v) p

/-- **The extension is right-linear.** -/
theorem rightLin_extend (P : RefPassage R.Reg Y L.K) (v : R.Reg × Y → L.K) :
    RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P (extend laws P v) := by
  intro z
  ext p ⟨t, ⟨⟩⟩
  have hcol : (fun s => R.rightMul z s t) = R.prod (Pi.single t 1) z := by
    funext s
    simp [RecordDatum.rightMul, RecordDatum.prod, Pi.single_apply]
  have hl : (extend laws P v * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z) p (t, ()) =
      (passRightAct (R.regAlgebra laws) P (R.prod (Pi.single t 1) z) *ᵥ v) p := by
    rw [← hcol, passRightAct_mulVec laws P]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, extend,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [passRightAct_trivial laws, mul_comm]
  have hr : (passRightAct (R.regAlgebra laws) P z * extend laws P v) p (t, ()) =
      (passRightAct (R.regAlgebra laws) P (R.prod (Pi.single t 1) z) *ᵥ v) p := by
    rw [← passRightAct_mul laws P, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mul_apply, extend, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [hl, hr]

/-- **The value of the extension is the vector.** -/
theorem value_extend (P : RefPassage R.Reg Y L.K) (v : R.Reg × Y → L.K) : value (extend laws P v) = v := by
  funext p
  have := congrFun (congrArg (fun M => M *ᵥ v) (passRightAct_unit laws P)) p
  simp only [Matrix.one_mulVec] at this
  rw [← this, passRightAct_mulVec laws P]
  rfl

/-- **A right-linear map is the extension of its value.** -/
theorem rightLin_eq_extend (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × Y) (R.Reg × Unit) L.K)
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P X) : X = extend laws P (value X) := by
  ext p ⟨t, ⟨⟩⟩
  have hR : ∀ u, ∑ s, R.rightMul (Pi.single t 1) u s * R.unit s = if u = t then 1 else 0 := by
    intro u
    rw [← laws.unit_mul u t]
    simp only [RecordDatum.rightMul, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h := fun s => congrFun (congrFun (hX (Pi.single t 1)) p) (s, ())
  calc X p (t, ()) = ∑ u, X p (u, ()) * (if u = t then 1 else 0) := by simp
    _ = ∑ s, R.unit s * (X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (Pi.single t 1))
          p (s, ()) := by
        simp only [← hR, Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
          passRightAct_trivial, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, R.unit s * (passRightAct (R.regAlgebra laws) P (Pi.single t 1) * X) p (s, ()) := by simp only [h]
    _ = _ := by
        simp only [extend, value, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end RightLinVec

end SymPlGH.Evaluation.Odd.Record
