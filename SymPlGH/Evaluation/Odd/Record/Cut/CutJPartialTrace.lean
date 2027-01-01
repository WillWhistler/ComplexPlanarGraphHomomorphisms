module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutFrob

/-!
# The positive partial trace of the range `J` of the comparison code (Lemma 15.17)

Lemma 15.17 (`v v^* = n I`).

* `pairPartialTrace c m E`: **the partial trace of `E` through two cups side by side**, `(m ⊗ m)(X ◁ E ▷ X)(c ⊗ c)`;
  it is additive in `E` and takes `P ⊗ Q` to the tensor of the two one-letter partial traces
  (`pairPartialTrace_tensor`).
* At a cut with crossings and a vacuum, for block units with the laws of the end cuts, the one-letter partial traces of
  the cut loops are the cut supports (`hostCup_loopCut_right`, `hostCup_loopCut_left`), so the partial trace of `J`
  through two host cups is `Σ_k sᴰ_k ⊗ sᴰ_k` (`jCutRange_partialTrace_sum`).
* `unitPair_jCutGram`: the Gram of the product on `J`, applied to the pair of host units, is the same sum.
  Hence **the partial trace of `J` is the Gram of the product on the unit pair** (`jCutRange_partialTrace`), and **it
  is `ρ` times the unit pair when the Gram of the product on `J` is `ρ J`** (`jCutRange_partialTrace_of_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

section Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The partial trace through two cups side by side**: `(m ⊗ m)(X ◁ E ▷ X)(c ⊗ c)`, the two cups placed next to
each other, `E` acting on their two inner legs and `m` multiplying each outer leg with the adjacent output of `E`. -/
def pairPartialTrace {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) (E : X ⊗ X ⟶ X ⊗ X) : 𝟙_ C ⟶ X ⊗ X :=
  (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ (E ▷ X)) ≫
    (X ◁ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv ≫ (m ⊗ₘ m)

/-- **The partial trace of a tensor product is the tensor product of the one-letter partial traces.** -/
theorem pairPartialTrace_tensor {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) (P Q : X ⟶ X) :
    pairPartialTrace c m (P ⊗ₘ Q) = (λ_ (𝟙_ C)).inv ≫ ((c ≫ (X ◁ P) ≫ m) ⊗ₘ (c ≫ (Q ▷ X) ≫ m)) := by
  unfold pairPartialTrace
  monoidal

variable [Preadditive C] [MonoidalPreadditive C]

/-- The partial trace is additive. -/
theorem pairPartialTrace_sum {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) {κ : Type*} [Fintype κ]
    (E : κ → (X ⊗ X ⟶ X ⊗ X)) : pairPartialTrace c m (∑ k, E k) = ∑ k, pairPartialTrace c m (E k) := by
  unfold pairPartialTrace
  rw [CategoryTheory.sum_whiskerRight, CategoryTheory.whiskerLeft_sum]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]

end Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}
  {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ C ⟶ K.hostObj)}

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- **The host unit on the cut loops**: it lies in the cut loops of grade zero and is killed by the others. -/
theorem hostUnit_loopCut (k : K.KR.ι × K.KL.ι) :
    K.hostUnitPt ≫ W.loopCut p k = if k = 0 then K.hostUnitPt else 0 := by
  have hu : K.hostUnitPt ≫ W.endCut p = K.hostUnitPt := by
    refine hp.vac_endCut ?_
    rw [W.e_proj_zero]
    exact K.hostUnit_proj_zero
  have hl : K.hostUnitPt ≫ W.whole.loopProjH = K.hostUnitPt := W.hostUnit_loopProjH
  unfold loopCut
  rw [← Category.assoc, hu, W.piece_loopProjH_eq', ← Category.assoc, hl]
  exact K.hostUnit_proj k

/-- **The one-letter partial trace of a cut loop on the second leg of the host cup is the cut support**:
`m (1 ⊗ Λᴰ_k) η m^* = sᴰ_k`. -/
theorem hostCup_loopCut_right (k : K.KR.ι × K.KL.ι) :
    K.hostCup ≫ (K.hostObj ◁ W.loopCut p k) ≫ K.hostMul = W.cutSupport p k := by
  have hu0 : K.hostUnitPt ≫ W.loopCut p 0 = K.hostUnitPt := by rw [hp.hostUnit_loopCut, ite_eq_left rfl]
  have hr := congrArg D.adjoint (hp.loopCut_mul_grade_right k 0)
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, hp.loopCut_adjoint, zero_sub,
    Category.assoc] at hr
  have e : K.hostCup = K.hostUnitPt ≫ D.adjoint K.hostMul := rfl
  unfold cutSupport
  rw [MonoidalCategory.tensorHom_def' (W.loopCut p (-k)) (W.loopCut p k), e]
  calc (K.hostUnitPt ≫ D.adjoint K.hostMul) ≫ (K.hostObj ◁ W.loopCut p k) ≫ K.hostMul
      = K.hostUnitPt ≫ (W.loopCut p 0 ≫ D.adjoint K.hostMul ≫ (K.hostObj ◁ W.loopCut p k)) ≫ K.hostMul := by
        conv_lhs => rw [← hu0]
        simp only [Category.assoc]
    _ = _ := by rw [hr]; simp only [Category.assoc]

/-- **The one-letter partial trace of a cut loop on the first leg of the host cup is the cut support of the opposite
grade**: `m (Λᴰ_(-k) ⊗ 1) η m^* = sᴰ_k`. -/
theorem hostCup_loopCut_left (k : K.KR.ι × K.KL.ι) :
    K.hostCup ≫ (W.loopCut p (-k) ▷ K.hostObj) ≫ K.hostMul = W.cutSupport p k := by
  have hu0 : K.hostUnitPt ≫ W.loopCut p 0 = K.hostUnitPt := by rw [hp.hostUnit_loopCut, ite_eq_left rfl]
  have hl := congrArg D.adjoint (hp.loopCut_mul_grade_left (-k) 0)
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, hp.loopCut_adjoint, zero_sub, neg_neg,
    Category.assoc] at hl
  have e : K.hostCup = K.hostUnitPt ≫ D.adjoint K.hostMul := rfl
  unfold cutSupport
  rw [MonoidalCategory.tensorHom_def' (W.loopCut p (-k)) (W.loopCut p k), e]
  calc (K.hostUnitPt ≫ D.adjoint K.hostMul) ≫ (W.loopCut p (-k) ▷ K.hostObj) ≫ K.hostMul
      = K.hostUnitPt ≫ (W.loopCut p 0 ≫ D.adjoint K.hostMul ≫ (W.loopCut p (-k) ▷ K.hostObj)) ≫ K.hostMul := by
        conv_lhs => rw [← hu0]
        simp only [Category.assoc]
    _ = _ := by rw [hl]; simp only [Category.assoc]

/-- **The partial trace of `J` through two host cups is `Σ_k sᴰ_k ⊗ sᴰ_k`.** -/
theorem jCutRange_partialTrace_sum :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) =
      ∑ k, ptensor (W.cutSupport p k) (W.cutSupport p k) := by
  rw [hp.jCutRange_eq_sum, pairPartialTrace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairPartialTrace_tensor, hp.hostCup_loopCut_right, hp.hostCup_loopCut_left]
  rfl

/-- The pair of host units on a grade of `J`. -/
theorem unitPair_loopCutPair (k : K.KR.ι × K.KL.ι) :
    K.unitPair ≫ (W.loopCut p k ⊗ₘ W.loopCut p (-k)) = if k = 0 then K.unitPair else 0 := by
  rw [ptensor_comp, hp.hostUnit_loopCut, hp.hostUnit_loopCut]
  by_cases e : k = 0
  · subst e; simp
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right (neg_ne_zero.mpr e)]
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]

/-- **The Gram of the product on `J`, applied to the pair of host units, is `Σ_k sᴰ_k ⊗ sᴰ_k`.** -/
theorem unitPair_jCutGram (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    K.unitPair ≫ W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw =
      ∑ k, ptensor (W.cutSupport p k) (W.cutSupport p k) := by
  rw [hp.jCutGram_split hP hX, Preadditive.comp_sum]
  rw [← Equiv.sum_comp (Equiv.neg (K.KR.ι × K.KL.ι)) (fun k => ptensor (W.cutSupport p k) (W.cutSupport p k))]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hp.cutGramPart_eq, Preadditive.comp_sum, Finset.sum_eq_single 0]
  · have hu : ∀ s : 𝟙_ C ⟶ K.hostObj, K.hostUnitPt ≫ stateRMul K.hostMul s = s := fun s => W.unit_rmul s
    rw [← Category.assoc, hp.unitPair_loopCutPair, ite_eq_left rfl, ptensor_comp, hu, hu, zero_sub]
    rfl
  · intro k _ hk
    rw [← Category.assoc, hp.unitPair_loopCutPair, ite_eq_right hk, Limits.zero_comp]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The partial trace of `J` through two host cups is the Gram of the product on `J` applied to the pair of
host units** (Lemma 15.17). -/
theorem jCutRange_partialTrace (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) =
      K.unitPair ≫ W.jCutRange p ≫ D.adjoint Cr.pairMulRaw ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw := by
  rw [hp.jCutRange_partialTrace_sum, hp.unitPair_jCutGram hP hX]

/-- The cut supports lie in `J` in pairs. -/
theorem cutSupportPair_jCutRange (a : K.KR.ι × K.KL.ι) :
    ptensor (W.cutSupport p a) (W.cutSupport p a) ≫ W.jCutRange p = ptensor (W.cutSupport p a) (W.cutSupport p a) := by
  have h0 : W.cutSupport p a ≫ W.loopCut p 0 = W.cutSupport p a := by
    rw [hp.loopCut_zero]; exact hp.cutSupport_loop a
  have hk : ∀ k, W.cutSupport p a ≫ W.loopCut p k = if k = 0 then W.cutSupport p a else 0 := by
    intro k
    rw [← h0, Category.assoc, hp.loopCut_orth]
    by_cases e : k = 0
    · subst e; simp
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e, Limits.comp_zero]
  rw [hp.jCutRange_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [ptensor_comp, neg_zero, h0]
  · intro k _ e
    rw [ptensor_comp, hk k, ite_eq_right e]
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **The partial trace of `J` through two host cups is `ρ` times the pair of host units when the Gram of the product
(2) on `J` is `ρ J`** (Lemma 15.17: with `v v^* = n I` the partial trace is a scalar on the unit). -/
theorem jCutRange_partialTrace_of_gram (hP : Cr.PairsPass) (hX : W.EndCutPasses p) {ρ : ℂ}
    (hgram : D.adjoint ((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p) ≫
      (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p = ρ • W.jCutRange p) :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) = ρ • K.unitPair := by
  have hz : pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) ≫ W.jCutRange p =
      pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) := by
    rw [hp.jCutRange_partialTrace_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => hp.cutSupportPair_jCutRange a
  have hg := congrArg (K.unitPair ≫ ·) hgram
  simp only [D.adjoint_comp, adjoint_tensorHom', hp.jCutRange_adjoint, Category.assoc, Linear.comp_smul,
    hp.unitPair_jCutRange] at hg
  rw [tensorHom_comp_tensorHom_assoc, hp.jCutRange_idem] at hg
  rw [← hz, hp.jCutRange_partialTrace hP hX]
  simp only [Category.assoc]
  rw [← hg, ← Category.assoc K.unitPair, hp.unitPair_jCutRange]

end EndCutUnits

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
