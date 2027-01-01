module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCount
public import SymPlGH.Core.SupportedRegularCoefficientMatrixUnits
public import SymPlGH.Evaluation.Frames.CopyBasis

@[expose] public section

attribute [local simp] Function.swap

/-!
# Independence modulo the support from the matrix units of a code (Lemma 15.17)

Lemma 15.17 and Section 13 (codes given as special dagger Frobenius algebras).

A code need not be commutative in its coordinates, but its range has matrix units `e(a, i, j)`
(`SymPlGH.CopyPartition.EmbeddedRegularMatrixUnits`). For a family `F` multiplicative for the product of the code
(`F_h F_h' = Σ_g m(g; h, h') F_g`), the images `G(a, i, j) = Σ_h e(a, i, j)_h F_h` multiply as matrix units. Hence the
family is independent modulo the support as soon as the image of the central unit `Σ_i e(a, i, i)` of every block is
nonzero (`indep_supp_of_matrixUnits`).

* `exists_matrixUnits`: every code has matrix units on its range;
* `muCols`: the matrix units as the columns of one matrix, indexed by `Σ a, Fin w_a × Fin w_a`;
* `exists_muCoeff`: a coefficient matrix `V` with `muCols V = P` (the matrix units span the range);
* `muImage_mul`: the images multiply as matrix units;
* `indep_supp_of_matrixUnits`: **the family is independent modulo the support when every block acts nonzero**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {Y : Type} [Fintype Y] [DecidableEq Y]

namespace FrobCode

variable {K : FrobCode} (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

variable {MU}
/-- The image of a product column under a multiplicative family. -/
theorem image_mul_of_mul {F : K.H → Matrix Y Y ℂ}
    (hmul : ∀ h h', F h * F h' = ∑ g, K.m g (h, h') • F g) (x y : Matrix K.H Unit ℂ) :
    (∑ h, x h () • F h) * (∑ h, y h () • F h) = ∑ g, (K.m * columnTensor x y) g () • F g := by
  calc (∑ h, x h () • F h) * (∑ h, y h () • F h)
      = ∑ h, ∑ h', (x h () * y h' ()) • (F h * F h') := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h' _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ h, ∑ h', ∑ g, (K.m g (h, h') * (x h () * y h' ())) • F g := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [hmul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, mul_comm]
    _ = ∑ h, ∑ g, ∑ h', (K.m g (h, h') * (x h () * y h' ())) • F g :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ g, ∑ h, ∑ h', (K.m g (h, h') * (x h () * y h' ())) • F g := Finset.sum_comm
    _ = ∑ g, (K.m * columnTensor x y) g () • F g := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_smul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun h' _ => by rw [columnTensor_apply]


end FrobCode

end SymPlGH.Evaluation.Odd.Codes
