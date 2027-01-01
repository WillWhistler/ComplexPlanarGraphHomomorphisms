module

public import SymPlGH.Evaluation.Odd.Fine.SHostCornerKeep
public import SymPlGH.Evaluation.Odd.Fine.OpenedRightSquare

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right square of the corner passage in the carrier form (the proof of Lemma 15.16)

Lemma 15.16.

* `familyAct`: the right action `act'(e_s ⊗ e_l) = j_L(l)ᵀ e_s` of the fine algebra on the corner, in the
  coordinates of the masked source;
* `SupportFinePalette.cornerRightSquare_assoc`: at the fine palette of a support pair, the right square of
  `c~` with the action `act'` and the twist `R_L`, with the associators of the carriers: the matrix
  hypothesis of `tensorOpened_rightSquare`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- The right action `act'(e_s ⊗ e_l) = J(l)ᵀ e_s` of a family of matrices on the corner. -/
def familyAct {Y D : Type} (J : Matrix (Y × Y) D ℂ) : Matrix Y (Y × D) ℂ :=
  Matrix.of fun x sl => familyTranspose J (x, sl.1) sl.2

/-- **The right square of the corner passage, carrier form** (the proof of Lemma 15.16): at the fine palette of a
support pair, `c~ (1 ⊗ act') = (act' ⊗ 1) a (1 ⊗ R_L) a^* (c~ ⊗ 1) a`. -/
theorem SupportFinePalette.cornerRightSquare_assoc {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    ct * ((1 : Matrix S S ℂ) ⊗ₖ familyAct V) =
      (familyAct V ⊗ₖ (1 : Matrix S S ℂ)) * CodeFamily.Carrier.assocMat S S S *
        ((1 : Matrix S S ℂ) ⊗ₖ RL) * (CodeFamily.Carrier.assocMat S S S)ᴴ *
        (ct ⊗ₖ (1 : Matrix S S ℂ)) * CodeFamily.Carrier.assocMat S S S := by
  intro w c ct V RL
  have hsq := (X.transposedSquares CR FR).1
  ext ⟨x, a⟩ ⟨d, t, l⟩
  have lhs : (ct * ((1 : Matrix S S ℂ) ⊗ₖ familyAct V)) (x, a) (d, (t, l)) =
      ∑ s, ct (x, a) (d, s) * familyTranspose V (s, t) l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, familyAct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_eq_single d (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp only [ite_true]
  have hM : ∀ x0 i a', (CodeFamily.Carrier.assocMat S S S * (((1 : Matrix S S ℂ) ⊗ₖ RL) *
      ((CodeFamily.Carrier.assocMat S S S)ᴴ * ((ct ⊗ₖ (1 : Matrix S S ℂ)) *
        CodeFamily.Carrier.assocMat S S S)))) ((x0, i), a') (d, (t, l)) =
      ∑ z, RL (i, a') (z, l) * ct (x0, z) (d, t) := by
    intro x0 i a'
    rw [CodeFamily.Carrier.assocMat_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fine.FineCodeData.assocMat_adj_mul_apply',
      CodeFamily.Carrier.mul_assocMat_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single x0 (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [lhs, hsq x a d l t]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hM, kroneckerMap_apply, Matrix.one_apply, familyAct, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ => (mul_assoc _ _ _).symm

end SymPlGH.TwoSorted
