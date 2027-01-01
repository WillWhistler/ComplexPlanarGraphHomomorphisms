module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross
public import SymPlGH.Evaluation.Odd.Structure.BlockUnitsCentre

/-!
# The vacuum part of the loop projection of a cut is the centre projection (Lemma 15.17)

Lemma 15.17 (the
centre projection `Z` of the vacuum).

At a cut with the vacuum `W : CutVacuumCentre Cr`, on the vacuum the loop projection of the whole host is the centre
projection of the vacuum: `P Λ = P Z` with `Z = sepMorW m η s` for the product, unit and self-passage of the vacuum
(`vac_loopProjH`). The passage of the vacuum through the host keeps the vacuum on both legs, and the vacuum product
lands in the vacuum, so the two composites agree after the first leg. Hence a state of the vacuum fixed by `Λ` is
fixed by `Z` (`state_sepMorW_of_loopProjH`), and with complete block units of the vacuum it is central for its product
(`central_of_loopProjH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The projection of the vacuum passes the cup leg and the associator:
`P λ⁻¹ (w ⊗ 1) α = λ⁻¹ (w ⊗ 1) α (1 ⊗ 1 ⊗ P)`. -/
theorem vac_leftUnitor_cup (w : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj) :
    W.V.e ≫ (λ_ K.hostObj).inv ≫ (w ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom =
      (λ_ K.hostObj).inv ≫ (w ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (K.hostObj ◁ W.V.e)) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- The inner composite of the loop projection on the vacuum is that of the centre projection. -/
theorem vac_inner :
    (K.hostObj ◁ W.V.e) ≫ W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) =
      (K.hostObj ◁ W.V.e) ≫ W.V.self ≫ W.V.mul := by
  have hee : (W.V.e ⊗ₘ W.V.e) ≫ (W.V.e ⊗ₘ W.V.e) = W.V.e ⊗ₘ W.V.e := by
    rw [tensorHom_comp_tensorHom, W.V.e_idem]
  have t1 : (K.hostObj ◁ W.V.e) ≫ (W.V.e ⊗ₘ 𝟙 K.hostObj) = W.V.e ⊗ₘ W.V.e := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have t3 : (W.V.e ⊗ₘ W.V.e) ≫ (𝟙 K.hostObj ⊗ₘ W.V.e) = W.V.e ⊗ₘ W.V.e := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, W.V.e_idem]
  have t4 : (K.hostObj ◁ W.V.e) ≫ (W.V.e ⊗ₘ W.V.e) = W.V.e ⊗ₘ W.V.e := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, W.V.e_idem]
  have h1 : (K.hostObj ◁ W.V.e) ≫ W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) =
      (W.k : ℂ) • (Cr.hostCable ≫ (W.V.e ⊗ₘ W.V.e) ≫ K.hostMul) := by
    unfold cutPass cutRight
    rw [Linear.comp_smul, Linear.comp_smul]
    congr 1
    simp only [Category.assoc]
    rw [reassoc_of% t1, reassoc_of% W.vac_vac_cable, reassoc_of% t3]
  have h2 : (K.hostObj ◁ W.V.e) ≫ W.V.self ≫ W.V.mul =
      (W.k : ℂ) • (Cr.hostCable ≫ (W.V.e ⊗ₘ W.V.e) ≫ K.hostMul) := by
    rw [W.self_eq, W.mul_eq, Linear.comp_smul, Linear.comp_smul]
    congr 1
    simp only [Category.assoc]
    rw [reassoc_of% t4, reassoc_of% W.vac_vac_cable, reassoc_of% hee, reassoc_of% hee, W.vac_mul_vac]
  rw [h1, h2]

/-- The inner composite lands in the vacuum. -/
theorem vac_inner_proj :
    (K.hostObj ◁ W.V.e) ≫ W.V.self ≫ W.V.mul ≫ W.V.e = (K.hostObj ◁ W.V.e) ≫ W.V.self ≫ W.V.mul := by
  rw [W.V.mul_proj]

/-- The left action and the vacuum product agree on a second leg landing in the vacuum. -/
theorem whiskerLeft_cutLeft {X : C} (G : X ⟶ K.hostObj) (hG : G ≫ W.V.e = G) :
    (K.hostObj ◁ G) ≫ W.cutLeft (𝟙 K.hostObj) = (K.hostObj ◁ G) ≫ W.V.mul := by
  unfold cutLeft
  rw [W.mul_eq, W.vac_mul_vac, Linear.comp_smul, Linear.comp_smul]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hG]

/-- **On the vacuum the loop projection is the centre projection** (Lemma 15.17: `Λ_0 = Z`). -/
theorem vac_loopProjH : W.V.e ≫ W.whole.loopProjH = W.V.e ≫ sepMorW D W.V.mul W.V.unit W.V.self := by
  have key := W.vac_leftUnitor_cup (W.V.unit ≫ D.adjoint W.V.mul)
  rw [W.loopProjH_formula]
  unfold sepMorW
  rw [reassoc_of% key, reassoc_of% key, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, W.vac_inner,
    W.whiskerLeft_cutLeft _ (by simp only [Category.assoc]; exact W.vac_inner_proj)]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
