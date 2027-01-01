module

public import SymPlGH.Paper.Section15DualLegCornerPieces
public import SymPlGH.Paper.Section15HostCarrierProduct

/-!
# Lemma 15.17(a), `J′`: the right action of the list algebra is natural for the codes

The right action of the list algebra `𝒩` on a wire `𝒩 ⊗ Y` with lists adjoined, as a map
`(𝒩 ⊗ Y) ⊗ 𝒩 → 𝒩 ⊗ Y` (`rightActMap`), is the inverse of the passage of the lists through `Y` followed by the product
of `𝒩`; both are natural for the codes (`framePassage_hom`, `frameMul_hom`), so the right action is a map of carriers
(`rightActMap_hom`).

Paper: Lemma 15.17(a); Lemma 13.19; Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "G" => F.Tup sort

/-- **The right action as the passage followed by the product**: `(m ⊗ 1) α (1 ⊗ c^*) α^{-1}`, `c` the passage of the
lists through `Y` and `m` the product of `𝒩`. -/
theorem rightActMap_eq_passMul (P : F.Carrier Y) :
    rightActMap sort P =
      ((F.frameMul sort ⊗ₖ (1 : Matrix Y Y ℂ)) * CodeFamily.Carrier.assocMat G G Y) *
        (((1 : Matrix G G ℂ) ⊗ₖ (F.framePassage P sort)ᴴ) * (CodeFamily.Carrier.assocMat G Y G)ᴴ) := by
  ext ⟨x, y⟩ ⟨⟨g', y'⟩, g₀⟩
  simp only [rightActMap, adjRight, SymPlGH.Evaluation.Odd.Structure.rightActM, Matrix.of_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_ite, star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The right action of the list algebra is a map of carriers** `(𝒩 ⊗ Y) ⊗ 𝒩 → 𝒩 ⊗ Y`, for every carrier `Y`: it
commutes with the passage of every code through `𝒩`, `Y` and `𝒩`, and through `𝒩` and `Y`. -/
theorem rightActMap_hom (P : F.Carrier Y) :
    CodeFamily.Carrier.Hom (((SymPlGH.Paper.Section15.tupCarrier F sort).tensor P).tensor
        (SymPlGH.Paper.Section15.tupCarrier F sort))
      ((SymPlGH.Paper.Section15.tupCarrier F sort).tensor P) (rightActMap sort P) := by
  rw [rightActMap_eq_passMul]
  have h1 := (CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier F sort) P
    (SymPlGH.Paper.Section15.tupCarrier F sort)).adjoint
  have h2 := (CodeFamily.Carrier.Hom.id (SymPlGH.Paper.Section15.tupCarrier F sort)).kron
    (SymPlGH.Paper.Section15.framePassage_hom F sort P).adjoint
  have h3 := CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier F sort)
    (SymPlGH.Paper.Section15.tupCarrier F sort) P
  have h4 := (SymPlGH.Paper.Section15.frameMul_hom F sort).kron (CodeFamily.Carrier.Hom.id P)
  exact (h1.comp h2).comp (h3.comp h4)

end SymPlGH.Paper.Section15Steps
