module

public import SymPlGH.Evaluation.Odd.Record.CompJPlaceAction

/-!
# The action of a column of a comparison code that passes the first letter literally (Lemmas 15.17 and 13.19)

Lemma 15.17 (the action of `J` on the pair: the point brought past the first letter to the
reference points and acted on there), Lemma 13.19.

The slice of the action of the code on the pair at `h` is the passed partition
`Θ_h = Σ_l Q_l (S_(l, h) ⊗ 1)`, `Q_l = Σ_w ε(w, l) A_w`. When a column `u` passes the first letter literally,
`Σ_h u_h S_(l, h) = u'_l 1`, its action is the action of the coordinates at the opened vector `ε u'`:
`Σ_h u_h Θ_h = Σ_w (ε u')_w A_w` (`refPassedPartition_comb`, `CodeOpening.pointAction_comb`). This identifies the
action of a position column with a position cut of the pair word from the action of its opened vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word SymPlGH.Even.Record
open scoped Kronecker

section Generic

variable {Y₁ Y₂ H Λ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H]
  [Fintype Λ]

/-- **A column passing the first letter literally acts through the reference points**: if
`Σ_x u_x S_(ι l, x) = u'_l 1` for every `l`, then `Σ_x u_x Θ_x = Σ_l u'_l Q_l`. -/
theorem refPassedPartition_comb (Sp : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H) (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (u : H → ℂ) (u' : Λ → ℂ) (hlit : ∀ l, ∑ x, u x • passageBlock Sp (ι l) x = u' l • (1 : Matrix Y₁ Y₁ ℂ)) :
    ∑ x, u x • refPassedPartition Sp ι Q x = ∑ l, u' l • Q l := by
  unfold refPassedPartition
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ∑ x, u x • (Q l * (passageBlock Sp (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      Q l * ((∑ x, u x • passageBlock Sp (ι l) x) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    rw [sum_kronecker_place, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_kronecker, Matrix.mul_smul]
  rw [e, hlit l, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.mul_one]

/-- The actions in the middle combine as the actions of the coordinates at the combined opened vector. -/
theorem middleAction_comb {X : Type} [Fintype X] (emb : Matrix X Λ ℂ) (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (u' : Λ → ℂ) : ∑ l, u' l • middleAction emb Act l = ∑ w, (∑ l, emb w l * u' l) • Act w := by
  unfold middleAction
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The action of a column of the comparison code that passes the first letter literally** (Lemma 15.17): if
`Σ_h u_h S_(l, h) = u'_l 1` for the passage `S` of the code through the first letter, then
`Σ_h u_h ρ_h = Σ_w (ε u')_w A_w`. -/
theorem CodeOpening.pointAction_comb (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (u u' : (N.family.code (Sum.inr J)).H → ℂ)
    (hlit : ∀ l, ∑ h, u h • passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) l h =
      u' l • (1 : Matrix (Fin q) (Fin q) ℂ)) :
    ∑ h, u h • placeSlice (O.pointAction j Act) h = ∑ w, (∑ l, O.emb w l * u' l) • Act w := by
  have e : ∀ h, placeSlice (O.pointAction j Act) h = O.pointTheta j Act h := fun h => O.placeSlice_pointAction j Act h
  simp only [e]
  rw [refPassedPartition_comb _ id _ u u' hlit, middleAction_comb]

end SymPlGH.Evaluation.Odd.Record
