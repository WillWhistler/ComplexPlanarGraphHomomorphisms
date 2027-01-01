module

public import SymPlGH.Evaluation.Odd.Fine.SeedTensor
public import SymPlGH.Evaluation.Odd.Fine.OpenedPositions
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Evaluation.Frames.CarrierStates

/-!
# Literal maps of the copies (Section 15)

Lemma 15.16 (the copies are passed literally by every code).

The coordinate vectors of the copies are natural from the unit carrier (`hom_posVec`), and the
exchange of the copies with any carrier is natural (`hom_swapCopies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

/-- The exchange of two coordinates. -/
def swapMat (Y₁ Y₂ : Type) [DecidableEq Y₁] [DecidableEq Y₂] : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The swap moves `M ⊗ₖ 1` to `1 ⊗ₖ M`. -/
theorem kron_one_swap (M : Matrix Z Z ℂ) :
    (M ⊗ₖ (1 : Matrix Y Y ℂ)) * swapMat Y Z = swapMat Y Z * ((1 : Matrix Y Y ℂ) ⊗ₖ M) := by
  ext ⟨z, y⟩ ⟨y', z'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, swapMat, Matrix.of_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- **The coordinate vectors of the copies are natural from the unit carrier.** -/
theorem hom_posVec (a : Y) : Carrier.Hom (Carrier.unitC F) (F.copiesCarrier Y) (posVec Y a) := by
  refine (Carrier.hom_state_iff _ _).mpr fun s b c => ?_
  change passageBlock (coordinateCodeExchange (D := F.X s) (X := Y)) b c * posVec Y a = _
  rw [coordinateCodeExchange_block]
  split_ifs <;> simp

/-- **The exchange of the copies with a carrier is natural.** -/
theorem hom_swapCopies (P : F.Carrier Z) :
    Carrier.Hom ((F.copiesCarrier Y).tensor P) (P.tensor (F.copiesCarrier Y)) (swapMat Y Z) := by
  intro s a b
  rw [Carrier.tensor_pass, Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
    passageBlock_successiveCarrierPassage]
  change (∑ h, passageBlock (P.pass s) h b ⊗ₖ passageBlock (coordinateCodeExchange (D := F.X s) (X := Y)) a h) *
      swapMat Y Z =
    swapMat Y Z * ∑ h, passageBlock (coordinateCodeExchange (D := F.X s) (X := Y)) h b ⊗ₖ passageBlock (P.pass s) a h
  simp only [coordinateCodeExchange_block]
  have e1 : ∑ h, passageBlock (P.pass s) h b ⊗ₖ (if a = h then (1 : Matrix Y Y ℂ) else 0) =
      passageBlock (P.pass s) a b ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [Finset.sum_eq_single a (fun h _ hh => by simp [Ne.symm hh])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp
  have e2 : ∑ h, (if h = b then (1 : Matrix Y Y ℂ) else 0) ⊗ₖ passageBlock (P.pass s) a h =
      (1 : Matrix Y Y ℂ) ⊗ₖ passageBlock (P.pass s) a b := by
    rw [Finset.sum_eq_single b (fun h _ hh => by simp [hh])
      (fun h => absurd (Finset.mem_univ b) h)]
    simp
  rw [e1, e2]
  exact kron_one_swap _

end SymPlGH.Evaluation.Odd.Fine
