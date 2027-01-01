module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts

/-!
# Place permutations acting separately on two consecutive parts

Lemma 15.24 (for consecutive intervals `I`, `J`,
`D_(I J) <= D_I (x) D_J`): a permutation of the positions of `A ++ B` that permutes the positions of `A`
among themselves and those of `B` among themselves acts on `S_{A B} = S_A ⊗ S_B` as the Kronecker
product of the two graded place permutations, with no sign across the parts (`permOp_blockPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (appendFun)

/-- The permutation of the positions of `A ++ B` acting by `σ₁` on those of `A` and by `σ₂` on those
of `B`. -/
def blockPerm (A B : List (Fin V.pieces)) (σ₁ : Equiv.Perm (Fin A.length))
    (σ₂ : Equiv.Perm (Fin B.length)) : Equiv.Perm (Fin (A ++ B).length) :=
  (finSumFinEquiv.trans (finCongr (show A.length + B.length = (A ++ B).length by simp))).permCongr
    (Equiv.sumCongr σ₁ σ₂)

/-- The block permutation acts by `σ₁` on the first part and by `σ₂` on the second. -/
theorem blockPerm_val (A B : List (Fin V.pieces)) (σ₁ : Equiv.Perm (Fin A.length))
    (σ₂ : Equiv.Perm (Fin B.length)) (p : ℕ) (hp : p < (A ++ B).length) :
    (blockPerm A B σ₁ σ₂ ⟨p, hp⟩).val =
      if h : p < A.length then (σ₁ ⟨p, h⟩).val
      else A.length + (σ₂ ⟨p - A.length, by simp at hp; omega⟩).val := by
  unfold blockPerm
  rw [Equiv.permCongr_apply]
  by_cases h : p < A.length
  · have hx : (finSumFinEquiv.trans
        (finCongr (show A.length + B.length = (A ++ B).length by simp))).symm ⟨p, hp⟩ =
        Sum.inl ⟨p, h⟩ := by
      rw [Equiv.symm_trans_apply]
      rw [show (finCongr (show A.length + B.length = (A ++ B).length by simp)).symm ⟨p, hp⟩ =
        Fin.castAdd B.length ⟨p, h⟩ from Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
    rw [hx]
    simp [h]
  · have hx : (finSumFinEquiv.trans
        (finCongr (show A.length + B.length = (A ++ B).length by simp))).symm ⟨p, hp⟩ =
        Sum.inr ⟨p - A.length, by simp at hp; omega⟩ := by
      rw [Equiv.symm_trans_apply]
      rw [show (finCongr (show A.length + B.length = (A ++ B).length by simp)).symm ⟨p, hp⟩ =
        Fin.natAdd A.length ⟨p - A.length, by simp at hp; omega⟩ from Fin.ext (by simp; omega),
        finSumFinEquiv_symm_apply_natAdd]
    rw [hx]
    simp [h]

/-- The inverse of a block permutation is the block permutation of the inverses. -/
theorem blockPerm_inv (A B : List (Fin V.pieces)) (σ₁ : Equiv.Perm (Fin A.length))
    (σ₂ : Equiv.Perm (Fin B.length)) :
    (blockPerm A B σ₁ σ₂)⁻¹ = blockPerm A B σ₁⁻¹ σ₂⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  refine Equiv.ext fun x => Fin.ext ?_
  obtain ⟨p, hp⟩ := x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  set q := blockPerm A B σ₁ σ₂ ⟨p, hp⟩ with hqdef
  have hqv := blockPerm_val A B σ₁ σ₂ p hp
  rw [← hqdef] at hqv
  have hinv := blockPerm_val A B σ₁⁻¹ σ₂⁻¹ q.val q.isLt
  rw [Fin.eta] at hinv
  rw [hinv]
  by_cases h : p < A.length
  · simp only [h, ↓reduceDIte] at hqv
    have hqA : q.val < A.length := hqv ▸ (σ₁ _).isLt
    simp only [hqA, ↓reduceDIte]
    rw [show (⟨q.val, hqA⟩ : Fin A.length) = σ₁ ⟨p, h⟩ from Fin.ext hqv]
    simp
  · simp only [h, ↓reduceDIte] at hqv
    have hqA : ¬ q.val < A.length := by omega
    simp only [hqA, ↓reduceDIte]
    rw [show (⟨q.val - A.length, by have := q.isLt; simp at this; omega⟩ : Fin B.length) =
      σ₂ ⟨p - A.length, by simp at hp; omega⟩ from Fin.ext (by dsimp only; omega)]
    simp
    omega

/-- **A place permutation acting separately on two consecutive parts is the Kronecker product of the
two place permutations.** -/
theorem permOp_blockPerm (A B : List (Fin V.pieces)) (σ₁ : Equiv.Perm (Fin A.length))
    (σ₂ : Equiv.Perm (Fin B.length)) (hσ₁ : ∀ i, A.get (σ₁⁻¹ i) = A.get i)
    (hσ₂ : ∀ i, B.get (σ₂⁻¹ i) = B.get i) :
    V.permOp (A ++ B) (blockPerm A B σ₁ σ₂) =
      (Matrix.kroneckerMap (· * ·) (V.permOp A σ₁) (V.permOp B σ₂)).submatrix
        (appendEquiv V.spin A B) (appendEquiv V.spin A B) := by
  have hσ : ∀ i, (A ++ B).get ((blockPerm A B σ₁ σ₂)⁻¹ i) = (A ++ B).get i := by
    rintro ⟨p, hp⟩
    rw [blockPerm_inv]
    simp only [List.get_eq_getElem, blockPerm_val]
    by_cases h : p < A.length
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (σ₁⁻¹ ⟨p, h⟩).isLt, List.getElem_append_left h]
      exact hσ₁ ⟨p, h⟩
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact hσ₂ _
  rw [permOp_eq_gradedRoute _ _ hσ, permOp_eq_gradedRoute _ _ hσ₁, permOp_eq_gradedRoute _ _ hσ₂]
  have hv₁ : RouteValid A A (permFun A σ₁⁻¹) := by
    refine routeValid_permFun A σ₁⁻¹ fun i => ?_
    exact hσ₁ i
  refine Eq.trans ?_ (gradedRoute_append A B hv₁ (g := permFun B σ₂⁻¹))
  apply gradedRoute_congr
  intro p hp
  rw [blockPerm_inv]
  simp only [hp, ↓reduceDIte, blockPerm_val, appendFun, permFun]
  by_cases h : p < A.length
  · simp [h]
  · simp only [h, ↓reduceDIte, ite_false]
    have : p - A.length < B.length := by simp at hp; omega
    simp [this]

end VerShared

end SymPlGH.Evaluation.Odd.Record
