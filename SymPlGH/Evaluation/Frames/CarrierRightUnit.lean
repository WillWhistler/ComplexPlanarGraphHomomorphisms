module

public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# The right unitor of the tensor product of carriers (Lemma 13.19)

Lemma 13.19 (the unit object passes every code by the literal exchange).

* `Carrier.rightUnitorMat`: the right unitor `Y ⊗ ℂ → Y`;
* `Carrier.hom_rightUnitor`: it is natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The right unitor `Y ⊗ ℂ → Y`. -/
def rightUnitorMat (Y : Type) [DecidableEq Y] : Matrix Y (Y × Unit) ℂ :=
  Matrix.of fun y p => if p.1 = y then 1 else 0

/-- **The right unitor is natural.** -/
theorem hom_rightUnitor (P : F.Carrier Y) : Hom (P.tensor (unitC F)) P (rightUnitorMat Y) := by
  intro s a b
  rw [tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single a]
  · ext y ⟨y', u⟩
    rw [unitC_block, ite_eq_left rfl]
    simp only [Matrix.mul_apply, rightUnitorMat, of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply]
    simp
  · intro h _ hh
    rw [unitC_block, ite_eq_right (Ne.symm hh), kronecker_zero]
  · simp

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
