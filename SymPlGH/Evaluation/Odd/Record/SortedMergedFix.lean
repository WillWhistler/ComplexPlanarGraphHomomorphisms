module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedIota
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges

/-!
# A presentation fixed by the merged copies of projections is fixed by the merged projection (Section 15)

Lemma 15.17 (the merged map is the direct sum over the position pairs of its copies),
Lemma 15.17 (the presentation of the regular frame over the old slots with the pairs).

* `merged_fix_of_copies`: **when each projection `P_d` fixes the copy `(m_d ⊗ 1)ᴴ Y` and the merges `m_d` sum to the
  identity, the merged projection `Σ_d (m_d ⊗ 1) P_d (m_d ⊗ 1)ᴴ` fixes `Y`**;
* `sorted_merged_fix`: the same over the merges `(m_b ⊗ 1) m_d` of two groups of pairs, with the merged projection
  of the second group presented as `1 ⊗ Dm`;
* `kron_adjoint_split`: the copy through a merge splitting as `(m_b ⊗ 1) m_d` is the copy through `m_d` of the copy
  through `m_b`;
* `sorted_present_fix`: **at the merges of the pairs `J` in the sorted numbering, a map fixed by the copies of the
  projections `P_(cD)` at all pairs `(cB, cD)` is fixed by `1 ⊗ Dm`**;
* `lift_fix_of_reg`, `rep_eq_of_supp`, `lift_conj_fix_left`, `lift_conj_fix_right`: the passage from the regular
  coordinates to the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a representative supported on the regular range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

section Generic

variable {Kk Bx Dx W Kr CB CD : Type} [Fintype Kk] [DecidableEq Kk] [Fintype Bx] [DecidableEq Bx] [Fintype Dx]
  [DecidableEq Dx] [Fintype W] [DecidableEq W] [Fintype CB] [Fintype CD]

/-- A matrix equation read through an equivalence of the rows is the equation. -/
theorem submatrix_equiv_left_cancel {A B C : Type} (e : A ≃ B) {M N : Matrix B C ℂ}
    (h : M.submatrix e id = N.submatrix e id) : M = N := by
  ext i j
  simpa using congrFun (congrFun h (e.symm i)) j

/-- **The merged projection fixes what all its copies fix**: `P_d (m_d ⊗ 1)ᴴ Y = (m_d ⊗ 1)ᴴ Y` for all `d` and
`Σ_d m_d m_dᴴ = 1` give `(1 ⊗ Dm) Y = Y` when `Σ_d (m_d ⊗ 1) P_d (m_d ⊗ 1)ᴴ = 1 ⊗ Dm`. -/
theorem merged_fix_of_copies (mD : CD → Matrix (Kk × Dx) Kk ℂ) (Pf : CD → Matrix (Kk × W) (Kk × W) ℂ)
    (Dm : Matrix (Dx × W) (Dx × W) ℂ) (hD : ∑ d, mD d * (mD d)ᴴ = 1)
    (hJ : ∑ d, (mD d ⊗ₖ (1 : Matrix W W ℂ)) * Pf d * (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (Yb : Matrix ((Kk × Dx) × W) Kr ℂ)
    (hfix : ∀ d, Pf d * ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Yb) = (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Yb) :
    ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) * Yb = Yb := by
  have h1 : ∑ d, (mD d ⊗ₖ (1 : Matrix W W ℂ)) * (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    rw [mergeSum_kron_one, hD, one_kronecker_one]
  have h2 : Yb = (∑ d, (mD d ⊗ₖ (1 : Matrix W W ℂ)) * (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ) * Yb := by
    rw [h1, Matrix.one_mul]
  rw [← hJ, Matrix.sum_mul]
  conv_rhs => rw [h2, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Matrix.mul_assoc]
  rw [hfix d]

/-- **The merged projection over two groups of pairs fixes what all the copies fix**: with the merges of the first
group `m_b` and of the second `m_d` summing to the identity, and the merged projection of the second group presented
as `1 ⊗ Dm`, a map `Z` whose copies `(m_d ⊗ 1)ᴴ (m_b ⊗ 1)ᴴ Z` are fixed by the projections `P_d` is fixed by
`1 ⊗ Dm`. -/
theorem sorted_merged_fix (mB : CB → Matrix (Kk × Bx) Kk ℂ) (mD : CD → Matrix (Kk × Dx) Kk ℂ)
    (Pf : CD → Matrix (Kk × W) (Kk × W) ℂ) (Dm : Matrix (Dx × W) (Dx × W) ℂ)
    (hB : ∑ b, mB b * (mB b)ᴴ = 1) (hD : ∑ d, mD d * (mD d)ᴴ = 1)
    (hJ : ∑ d, (mD d ⊗ₖ (1 : Matrix W W ℂ)) * Pf d * (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (Zs : Matrix ((Kk × Bx) × (Dx × W)) Kr ℂ)
    (hfix : ∀ b d, Pf d * ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        ((mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs).submatrix (Equiv.prodAssoc Kk Dx W) id) =
      (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        ((mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs).submatrix (Equiv.prodAssoc Kk Dx W) id) :
    ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Dm) * Zs = Zs := by
  have hb : ∀ b, ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm) * ((mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs) =
      (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs := by
    intro b
    have k := merged_fix_of_copies mD Pf Dm hD hJ _ (hfix b)
    rw [Matrix.submatrix_mul_equiv] at k
    exact submatrix_equiv_left_cancel _ k
  have hc : ∀ b, ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Dm) * (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ)) =
      (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ)) * ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm) := by
    intro b
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have h1 : ∑ b, (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ)) * (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    rw [mergeSum_kron_one, hB, one_kronecker_one]
  have h2 : Zs = (∑ b, (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ)) *
      (mB b ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ) * Zs := by
    rw [h1, Matrix.one_mul]
  conv_lhs => rw [h2]
  conv_rhs => rw [h2]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Dm), hc b, Matrix.mul_assoc, hb b]

/-- **The copy through a merge splitting as `(m_b ⊗ 1) m_d`** is the copy through `m_d` of the copy through `m_b`,
read through the associativity of the coordinates. -/
theorem kron_adjoint_split {R : Type} [Fintype R] [DecidableEq R] (σ : R ≃ (Kk × Bx) × Dx) (mJ : Matrix R Kk ℂ)
    (mB : Matrix (Kk × Bx) Kk ℂ) (mD : Matrix (Kk × Dx) Kk ℂ)
    (hm : mJ.submatrix σ.symm id = (mB ⊗ₖ (1 : Matrix Dx Dx ℂ)) * mD) (Z : Matrix (R × W) Kr ℂ) :
    (mJ ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Z =
      (mD ⊗ₖ (1 : Matrix W W ℂ))ᴴ * ((mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ *
        Z.submatrix ((Equiv.prodAssoc _ _ _).symm.trans (σ.symm.prodCongr (Equiv.refl W))) id).submatrix
          (Equiv.prodAssoc Kk Dx W) id := by
  set γ := (Equiv.prodAssoc (Kk × Bx) Dx W).symm.trans (σ.symm.prodCongr (Equiv.refl W)) with hγ
  have hm' : ∀ x k, mJ (σ.symm x) k = ∑ k' : Kk, mB x.1 k' * mD (k', x.2) k := by
    intro x k
    have e := congrFun (congrFun hm x) k
    simp only [Matrix.submatrix_apply, id] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hX : (mJ ⊗ₖ (1 : Matrix W W ℂ)).submatrix γ id =
      (mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ)).submatrix id (Equiv.prodAssoc Kk Dx W) *
        (mD ⊗ₖ (1 : Matrix W W ℂ)) := by
    ext ⟨kb, d, w⟩ ⟨k, w'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hγ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id, Equiv.prodAssoc_apply]
    rw [hm', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_eq_single d, Finset.sum_eq_single w]
      · simp
      · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
      · simp
      · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
      · simp
    · simp only [Matrix.one_apply, hw, ite_false, mul_zero]
      refine (Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun w'' _ => ?_).symm
      by_cases h1 : w'' = w'
      · subst h1; simp [Prod.mk.injEq, hw]
      · simp [h1]
  symm
  calc (mD ⊗ₖ (1 : Matrix W W ℂ))ᴴ * ((mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Z.submatrix γ id).submatrix
        (Equiv.prodAssoc Kk Dx W) id = ((mJ ⊗ₖ (1 : Matrix W W ℂ)).submatrix γ id)ᴴ * Z.submatrix γ id := by
        rw [hX, conjTranspose_mul, Matrix.mul_assoc, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
          Matrix.submatrix_id_id, conjTranspose_submatrix]
    _ = (mJ ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Z := by
        rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end Generic

section Lift

variable {T Tb R Kk Bx Dx W H K Y Kr : Type} [Fintype T] [DecidableEq T] [Fintype Tb] [DecidableEq Tb] [Fintype R]
  [DecidableEq R] [Fintype Kk] [DecidableEq Kk] [Fintype Bx] [DecidableEq Bx] [Fintype Dx] [DecidableEq Dx]
  [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y]

end Lift

section Sorted

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Kr : Type} [Fintype W] [DecidableEq W]

/-- **At the merges of the pairs `J` in the sorted numbering, a map whose copies at all the pairs `(cB, cD)` are fixed
by the projections `P_(cD)` is fixed by `1 ⊗ Dm`**, `Dm` presenting the merged projections of the pairs outside `P`
(Lemma 15.17). -/
theorem sorted_present_fix (Pf : ({a // ¬ P a} → PositionPair F O) → Matrix (Fin O.k × W) (Fin O.k × W) ℂ)
    (Dm : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)
    (hJ : ∑ cD, (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ)) * Pf cD *
        (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (Z : Matrix ((Fin O.k × (J → F.X false × F.X true)) × W) Kr ℂ)
    (hfix : ∀ cB cD, Pf cD * ((mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Z) =
      (mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Z) :
    ((1 : Matrix (Fin O.k × ({a // P a} → F.X false × F.X true)) (Fin O.k × ({a // P a} → F.X false × F.X true)) ℂ)
        ⊗ₖ Dm) * Z.submatrix ((Equiv.prodAssoc _ _ _).symm.trans
          ((sortedColEquiv P (F.X false × F.X true) O.k).symm.prodCongr (Equiv.refl W))) id =
      Z.submatrix ((Equiv.prodAssoc _ _ _).symm.trans
          ((sortedColEquiv P (F.X false × F.X true) O.k).symm.prodCongr (Equiv.refl W))) id := by
  refine sorted_merged_fix (fun cB => mergeCoord F O {a // P a} (Fintype.equivFin _) cB)
    (fun cD => mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD) Pf Dm (mergeCoord_sum F O _ _)
    (mergeCoord_sum F O _ _) hJ _ fun cB cD => ?_
  have hm := mergeCoord_sorted F O P (sortedJoin F O P cB cD)
  have e1 : (fun x : {a // P a} => sortedJoin F O P cB cD x.1) = cB := funext fun x => by simp [sortedJoin, x.2]
  have e2 : (fun x : {a // ¬ P a} => sortedJoin F O P cB cD x.1) = cD := funext fun x => by simp [sortedJoin, x.2]
  rw [e1, e2] at hm
  have k := kron_adjoint_split (W := W) (sortedColEquiv P (F.X false × F.X true) O.k) _ _ _ hm Z
  rw [← k]
  exact hfix cB cD

end Sorted

end SymPlGH.Evaluation.Odd.Codes
