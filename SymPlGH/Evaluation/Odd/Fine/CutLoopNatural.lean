module

public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops

/-!
# Natural states commuting with the vacuum are loops (Lemma 15.17)

See Lemma 15.17.

* `CutCrossingsCore.hostCable_natural_state`: the host cable passes a state natural for both strand detectors literally,
  `(H ◁ ψ) c = ρ λ⁻¹ (ψ ▷ H)`;
* `CutVacuumCentre.loopProjH_fix_of_natural`: **a state natural for both strand detectors that commutes with the
  vacuum is fixed by the loop projection of the whole host**: `e ψ = ψ e` in the host product gives crossed centrality
  (`bimodule_comp_loopProjH_eq_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

variable {K : CutStrands R} {Cr : CutCrossingsCore K}

/-- **The host cable passes a state natural for both strands literally**: `(H ◁ ψ) c = ρ λ⁻¹ (ψ ▷ H)`. -/
theorem CutCrossingsCore.hostCable_natural_state (Cr : CutCrossingsCore K) (ψ : 𝟙_ C ⟶ K.hostObj)
    (hψ : ∀ p, (Cr.Xs p).Natural ψ) :
    (K.hostObj ◁ ψ) ≫ Cr.hostCable = (ρ_ K.hostObj).hom ≫ (λ_ K.hostObj).inv ≫ (ψ ▷ K.hostObj) := by
  have h := Cr.hostDetector_natural hψ
  unfold DetectorPassage.Natural at h
  rw [Cr.hostDetector.unit, Category.assoc] at h
  exact h

/-- **A natural state commuting with the vacuum is a loop** (Lemma 15.17): if `ψ` is natural for both strand
detectors and `e ψ = ψ e` in the host product, then `ψ` is fixed by the loop projection of the whole host. -/
theorem CutVacuumCentre.loopProjH_fix_of_natural (W : CutVacuumCentre Cr) (ψ : 𝟙_ C ⟶ K.hostObj)
    (hψ : ∀ p, (Cr.Xs p).Natural ψ)
    (hcomm : (W.V.e ⊗ₘ ψ) ≫ K.hostMul = (ρ_ K.hostObj).hom ≫ (λ_ K.hostObj).inv ≫ (ψ ⊗ₘ W.V.e) ≫ K.hostMul) :
    ψ ≫ W.whole.loopProjH = ψ := by
  refine (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id ψ (Category.comp_id _)).mpr ?_
  rw [hcomm, MonoidalCategory.tensorHom_def W.V.e ψ, Category.assoc, ← Category.assoc (K.hostObj ◁ ψ),
    Cr.hostCable_natural_state ψ hψ]
  simp only [Category.assoc]
  rw [← Category.assoc (W.V.e ▷ 𝟙_ C), MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc W.V.e, MonoidalCategory.leftUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (𝟙_ C ◁ W.V.e), MonoidalCategory.whisker_exchange, ← MonoidalCategory.tensorHom_def]
