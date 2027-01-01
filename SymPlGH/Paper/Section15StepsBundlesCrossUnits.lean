module

public import SymPlGH.Paper.Section15StepsBundlesLongerFree
public import SymPlGH.Paper.Section15StepsBundlesBraidBlock

/-!
# Section 15.11, Lemma 15.57: the realised vectors of a bundle at the second numbers, in the free module

For two copies `𝒩 ⊗ 𝒩` of a list algebra with the copying product, `Γ : (𝒩 ⊗ 𝒩) ⊗ T → (𝒩 ⊗ T) ⊗ 𝒩` the passage of the
further list through `T` and `β` the block braid, the map `w ⊗ t ↦ β Γ^* (w ⊗ t ⊗ 𝟙)` (`𝟙 ⊗ w ⊗ t`, the unit at the first
numbers and `w` at the second) is written in the free right module `(𝒩 ⊗ 𝒩) ⊗ T` through the tail points
`d_b = 𝟙 ⊗ e_b` and the passage `c : 𝒩 ⊗ T → T ⊗ 𝒩` of the list wire through `T`:
`β Γ^* (· ⊗ 𝟙) = ∑_b r(d_b) (𝟙 ⊗ ·) (e_b-component of c)`.

* `longOut_adj_mul_ones`: `Γ^* (w ⊗ t ⊗ 𝟙)` is `w` at the first numbers, the unit at the further ones;
* `blockBraid_longOut_adj_mul_ones`: after the braid, `w` sits at the second numbers;
* `adjRight_tailVec_mul_unitIns`: `r(d_b) (𝟙 ⊗ t) = Γ_b^* (𝟙 ⊗ t)`;
* `tail_free_decomposition`: the decomposition through the tail points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Units

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **`Γ^*` puts `w ⊗ t ⊗ 𝟙` at the first numbers, with the unit at the further ones.** -/
theorem longOut_adj_mul_ones (P : F.Carrier Y) :
    (longOut F σ σ P)ᴴ * pairOnesIns (F := F) σ (F.Tup σ × Y) =
      Matrix.of fun (p : F.Tup (CodeFamily.appendSort σ σ) × Y) (q : F.Tup σ × Y) =>
        if (F.tupSplit σ σ p.1).1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0 := by
  have hΓ := longOut_unitary F σ σ P
  have hU := framePassage_unitAcross F σ P
  have hA : longOut F σ σ P * (Matrix.of fun (p : F.Tup (CodeFamily.appendSort σ σ) × Y) (q : F.Tup σ × Y) =>
      if (F.tupSplit σ σ p.1).1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) =
      pairOnesIns (F := F) σ (F.Tup σ × Y) := by
    ext ⟨⟨z, y⟩, r⟩ ⟨a, y''⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin σ σ]
    simp only [longOut_apply', Matrix.of_apply, F.tupSplit_tupJoin, pairOnesIns, Prod.mk.injEq]
    simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single z (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp only [if_true]
    by_cases hz : z = a
    · subst hz
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have e := hU y r y''
      rw [← e]
    · simp [hz]
  rw [← hA, ← Matrix.mul_assoc, hΓ.2, Matrix.one_mul]

/-- **After the block braid, `w` sits at the second numbers and the unit at the first.** -/
theorem blockBraid_longOut_adj_mul_ones (P : F.Carrier Y) :
    renumW (blockBraid F σ σ) Y * (longOut F σ σ P)ᴴ * pairOnesIns (F := F) σ (F.Tup σ × Y) =
      Matrix.of fun (p : F.Tup (CodeFamily.appendSort σ σ) × Y) (q : F.Tup σ × Y) =>
        if (F.tupSplit σ σ p.1).2 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0 := by
  rw [Matrix.mul_assoc, longOut_adj_mul_ones]
  ext ⟨k, y⟩ ⟨a, y'⟩
  have e := congrFun (blockBraid_appendedConst F σ σ (Pi.single a 1)) k
  simp only [Matrix.mulVec, dotProduct, CodeFamily.appendedConst, Pi.single_apply] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [renumW, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hy : y = y'
  · subst hy
    have e2 : ∀ k' : F.Tup (CodeFamily.appendSort σ σ), ∑ y'' : Y, blockBraid F σ σ k k' * (if y = y'' then 1 else 0) *
        (if (F.tupSplit σ σ k').1 = a ∧ y'' = y then (1 : ℂ) else 0) =
        blockBraid F σ σ k k' * (if (F.tupSplit σ σ k').1 = a then 1 else 0) := by
      intro k'
      rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      by_cases ha : (F.tupSplit σ σ k').1 = a
      · simp [ha]
      · simp [ha]
    simp only [e2, e, and_true]
  · rw [if_neg (fun h => hy h.2)]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun y'' _ => ?_
    by_cases h1 : y = y''
    · subst h1; simp [hy]
    · simp [h1]

/-- **The tail point acts on the unit through the rows of `Γ`**: `r(𝟙 ⊗ e_b) (𝟙 ⊗ t) = Γ_b^* (𝟙 ⊗ t)`, for the
copying product. -/
theorem adjRight_tailVec_mul_unitIns (hm : ∀ z x y : F.Tup σ, F.frameMul σ z (x, y) = if x = z ∧ y = z then 1 else 0)
    (P : F.Carrier Y) (b : F.Tup σ) :
    adjRight F (CodeFamily.appendSort σ σ) P (tailVec F σ σ (Pi.single b 1)) *
        unitIns (F := F) (CodeFamily.appendSort σ σ) Y =
      (furtherSlice (longOut F σ σ P) b)ᴴ * unitIns (F := F) σ Y := by
  rw [adjRight_tailVec_eq_slice F σ σ P b (listRight_single_of_copying σ hm b), Matrix.mul_assoc]
  congr 1
  ext u y
  have e := congrFun (congrFun (longOut_mul_unitIns F σ σ P) (u, b)) y
  simpa only [Matrix.mul_apply, furtherSlice, Matrix.of_apply] using e

/-- **The realised vectors at the second numbers, in the free module through the tail points**:
`β Γ^* (· ⊗ 𝟙) = ∑_b r(𝟙 ⊗ e_b) (𝟙 ⊗ ·) (e_b-component) c`, `c` the passage of the list wire through `T`. -/
theorem tail_free_decomposition
    (hm : ∀ z x y : F.Tup σ, F.frameMul σ z (x, y) = if x = z ∧ y = z then 1 else 0) (P : F.Carrier Y) :
    renumW (blockBraid F σ σ) Y * (longOut F σ σ P)ᴴ * pairOnesIns (F := F) σ (F.Tup σ × Y) =
      ∑ b, adjRight F (CodeFamily.appendSort σ σ) P (tailVec F σ σ (Pi.single b 1)) *
        unitIns (F := F) (CodeFamily.appendSort σ σ) Y * (pointInsR (F := F) σ Y b)ᴴ * F.framePassage P σ := by
  have hΓ := longOut_unitary F σ σ P
  rw [blockBraid_longOut_adj_mul_ones]
  have hE : ∀ b, longOut F σ σ P * (furtherSlice (longOut F σ σ P) b)ᴴ =
      Matrix.of fun (p : (F.Tup σ × Y) × F.Tup σ) (u : F.Tup σ × Y) => if p.2 = b ∧ p.1 = u then (1 : ℂ) else 0 := by
    intro b
    ext ⟨u, r⟩ u'
    have e := congrFun (congrFun hΓ.1 (u, r)) (u', b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, furtherSlice, Matrix.of_apply, e]
    by_cases h1 : u = u' <;> by_cases h2 : r = b <;> simp [h1, h2]
  set TV := Matrix.of fun (p : F.Tup (CodeFamily.appendSort σ σ) × Y) (q : F.Tup σ × Y) =>
    if (F.tupSplit σ σ p.1).2 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0 with hTV
  set RHS := ∑ b, adjRight F (CodeFamily.appendSort σ σ) P (tailVec F σ σ (Pi.single b 1)) *
    unitIns (F := F) (CodeFamily.appendSort σ σ) Y * (pointInsR (F := F) σ Y b)ᴴ * F.framePassage P σ with hRHS
  have hL : longOut F σ σ P * TV = Matrix.of fun (p : (F.Tup σ × Y) × F.Tup σ) (q : F.Tup σ × Y) =>
      F.framePassage P σ (p.1.2, p.2) (q.1, q.2) := by
    ext ⟨⟨z, y⟩, r⟩ ⟨a, y''⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin σ σ]
    simp only [longOut_apply', hTV, Matrix.of_apply, F.tupSplit_tupJoin, ite_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single z (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    rw [Finset.sum_eq_single a (fun w _ hw => by simp [hw]) (by simp)]
    rw [Finset.sum_eq_single y'' (fun w _ hw => by simp [hw]) (by simp)]
    simp
  have hR : longOut F σ σ P * RHS = Matrix.of fun (p : (F.Tup σ × Y) × F.Tup σ) (q : F.Tup σ × Y) =>
      F.framePassage P σ (p.1.2, p.2) (q.1, q.2) := by
    rw [hRHS, Matrix.mul_sum]
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (adjRight F (CodeFamily.appendSort σ σ) P _), adjRight_tailVec_mul_unitIns σ hm P]
    simp only [← Matrix.mul_assoc, hE]
    have h1 : ∀ b, (Matrix.of fun (p : (F.Tup σ × Y) × F.Tup σ) (u : F.Tup σ × Y) =>
        if p.2 = b ∧ p.1 = u then (1 : ℂ) else 0) * unitIns (F := F) σ Y * (pointInsR (F := F) σ Y b)ᴴ =
        Matrix.of fun (p : (F.Tup σ × Y) × F.Tup σ) (q : Y × F.Tup σ) =>
          if p.2 = b ∧ q.1 = p.1.2 ∧ q.2 = b then (1 : ℂ) else 0 := by
      intro b
      ext ⟨⟨z, y⟩, r⟩ ⟨y₂, o⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, unitIns, pointInsR,
        Matrix.conjTranspose_apply]
      by_cases hr : r = b
      · subst hr
        rw [Finset.sum_eq_single y₂ (fun w _ hw => ?_) (by simp)]
        · rw [Finset.sum_eq_single z (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
          rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
          by_cases hy : y₂ = y
          · by_cases ho : o = r <;> simp [hy, ho]
          · have hy' : ¬ y = y₂ := fun h => hy h.symm
            by_cases ho : o = r <;> simp [hy, ho, hy']
        · simp [Ne.symm hw]
      · simp [hr]
    simp only [h1]
    ext ⟨⟨z, y⟩, r⟩ ⟨a, y''⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single r (fun b _ hb => ?_) (by simp)]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y (fun w _ hw => ?_) (by simp)]
      · rw [Finset.sum_eq_single r (fun w _ hw => by simp [hw]) (by simp)]
        simp
      · refine Finset.sum_eq_zero fun o _ => ?_
        simp [hw]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Ne.symm hb]
  calc TV = (longOut F σ σ P)ᴴ * (longOut F σ σ P * TV) := by rw [← Matrix.mul_assoc, hΓ.2, Matrix.one_mul]
    _ = (longOut F σ σ P)ᴴ * (longOut F σ σ P * RHS) := by rw [hL, hR]
    _ = RHS := by rw [← Matrix.mul_assoc, hΓ.2, Matrix.one_mul]

end Units

end SymPlGH.Paper.Section15Steps
