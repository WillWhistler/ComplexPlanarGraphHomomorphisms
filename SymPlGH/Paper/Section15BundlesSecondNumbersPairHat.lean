module

public import SymPlGH.Paper.Section15BundlesLabelsActNaturalAlgebra
public import SymPlGH.Paper.Section15BundlesPairLegsNatural
public import SymPlGH.Paper.Section15BundlesPairHatActs
public import SymPlGH.Paper.Section15StepsBundlesBraidBlockIso
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleCarrier

/-!
# Lemma 15.68: a map read at the second numbers is its extension by the identity at the first numbers

For a map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` of the carriers `ℛ ⊗ T → ℛ ⊗ T'` of the coarse codes, the map read at the second
numbers, `β Γ'^* (f ⊗ 1) Γ β^*`, is `f̂ = 1 ⊗ f`:

* `longOut_mul_renumW_adj`: `Γ β^*` is the passage of the list wire of the first numbers through the tuples of the
  second numbers and then `T`, the frame passage through the carrier `ℛ ⊗ T`, read through the joins of tuples;
* `secondNumbersMap_eq_pairHat`: since `f` is natural for the codes, it passes that frame passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **The passage of the tuples on `σ` through those on `σ` is self-inverse up to exchanging the roles.** -/
theorem listBlockPass_star_swap (W a x yt : F.Tup σ) :
    star (listBlockPass F σ σ (x, yt) (W, a)) = listBlockPass F σ σ (W, a) (x, yt) :=
  (tailCross_eq_blockPass F σ σ W yt a x).symm.trans (tailCross_swap_eq_blockPass F σ σ W yt a x)

/-- **`Γ β^*` is the frame passage through `ℛ ⊗ T`**: the list wire of the first numbers passes the tuples of the
second numbers and then `T`. -/
theorem longOut_mul_renumW_adj (P : F.Carrier Y) :
    longOut F σ σ P * (renumW (blockBraid F σ σ) Y)ᴴ =
      (F.framePassage ((longTailCarrier F σ).tensor P) σ).submatrix id (longMidEquiv F σ σ Y) := by
  ext ⟨⟨a, y⟩, r⟩ ⟨Z, y''⟩
  obtain ⟨⟨b', a'⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective Z
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin σ σ]
  simp only [longOut_apply', renumW, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    blockBraid_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [ite_true]
  have hr : (F.framePassage ((longTailCarrier F σ).tensor P) σ).submatrix id (longMidEquiv F σ σ Y)
      ((a, y), r) (F.tupJoin σ σ b' a', y'') =
      ∑ h : F.Tup σ, listBlockPass F σ σ (a, h) (b', a') * F.framePassage P σ (y, r) (h, y'') := by
    simp only [submatrix_apply, id, longMidEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.refl_apply, Equiv.prodAssoc_apply, CodeFamily.tupJoinEquiv, Equiv.coe_fn_symm_mk, F.tupSplit_tupJoin]
    exact F.cableBlocks_tensor (longTailCarrier F σ) P σ r b' a a' y y''
  rw [hr]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single y'' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, mul_one]
  rw [listBlockPass_star_swap σ a h b' a', mul_comm]

/-- **Lemma 15.68: the map read at the second numbers is `f̂ = 1 ⊗ f`**, for a map `f` of the carriers `ℛ ⊗ T` of the
coarse codes. -/
theorem secondNumbersMap_eq_pairHat (P : F.Carrier Y) (P' : F.Carrier Y')
    (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ)
    (hc : CodeFamily.Carrier.Hom ((longTailCarrier F σ).tensor P) ((longTailCarrier F σ).tensor P') f) :
    secondNumbersMap σ P P' f = pairHat σ f := by
  have hG := longOut_mul_renumW_adj σ P
  have hG' := longOut_mul_renumW_adj σ P'
  have hG'a : renumW (blockBraid F σ σ) Y' * (longOut F σ σ P')ᴴ =
      ((F.framePassage ((longTailCarrier F σ).tensor P') σ).submatrix id (longMidEquiv F σ σ Y'))ᴴ := by
    rw [← hG', conjTranspose_mul, conjTranspose_conjTranspose]
  have hN := SymPlGH.Evaluation.Odd.Record.framePassage_hom_kron hc σ
  have hU := (framePassage_unitary F σ ((longTailCarrier F σ).tensor P')).2
  have key : (F.framePassage ((longTailCarrier F σ).tensor P') σ)ᴴ *
      (f ⊗ₖ (1 : Matrix (F.Tup σ) (F.Tup σ) ℂ)) * F.framePassage ((longTailCarrier F σ).tensor P) σ =
      (1 : Matrix (F.Tup σ) (F.Tup σ) ℂ) ⊗ₖ f := by
    rw [Matrix.mul_assoc, ← hN, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  unfold secondNumbersMap
  rw [hG'a, Matrix.mul_assoc _ (longOut F σ σ P), hG, pairHat_eq, ← key, conjTranspose_submatrix]
  ext p q
  simp only [Matrix.mul_apply, submatrix_apply, id]

end SymPlGH.Paper.Section15Steps
