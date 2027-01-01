module

public import SymPlGH.Evaluation.Odd.Structure.CentreCode

/-!
# The centre of a vacuum is closed under its product (Lemma 15.17)

Lemma 15.17 (`Z` is the range of the twist-corrected centre projection of `B`; the range of the projection is the
crossed centre: on an equalizing input `x`, `P_t x = m(t) · x`).

* `VacuumPassage.crossed_mul`: the product of two crossed-central maps is crossed central: if `a x = (a x)` after the
  self-passage for `x = f` and `x = g`, then also for `x = f g`;
* `VacuumPassage.tensor_loopProj_mul_loopProj`: the range of the centre projection `Z` is closed under the product,
  `(Z ⊗ Z) m Z = (Z ⊗ Z) m`;
* `VacuumPassage.centreMul₀_eq`: the same for any multiple of the product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- **The product of two crossed-central maps is crossed central** (Lemma 15.17): if the left multiplication of `f`
and of `g` by the vacuum agrees with their right multiplication after the self-passage, so does that of `f g`. -/
theorem crossed_mul {Z Z' : C} (f : Z ⟶ V.obj) (g : Z' ⟶ V.obj)
    (hf : (V.obj ◁ f) ≫ V.mul = (V.obj ◁ f) ≫ V.self.map ≫ V.mul)
    (hg : (V.obj ◁ g) ≫ V.mul = (V.obj ◁ g) ≫ V.self.map ≫ V.mul) :
    (V.obj ◁ ((f ⊗ₘ g) ≫ V.mul)) ≫ V.mul = (V.obj ◁ ((f ⊗ₘ g) ≫ V.mul)) ≫ V.self.map ≫ V.mul := by
  have hA : (V.obj ◁ V.mul) ≫ V.mul = (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) ≫ V.mul := by
    rw [V.mul_assoc, Iso.inv_hom_id_assoc]
  have hA' : (V.mul ▷ V.obj) ≫ V.mul = (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.mul) ≫ V.mul := V.mul_assoc
  have key : (V.obj ◁ V.obj ◁ g) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom =
      (α_ V.obj V.obj Z').inv ≫ (V.self.map ▷ Z') ≫ (α_ V.obj V.obj Z').hom ≫ (V.obj ◁ V.obj ◁ g) := by
    rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_naturality_right]
  have lhs : (V.obj ◁ ((f ⊗ₘ g) ≫ V.mul)) ≫ V.mul =
      (α_ V.obj Z Z').inv ≫ ((V.obj ◁ f) ▷ Z') ≫ (V.self.map ▷ Z') ≫ (α_ V.obj V.obj Z').hom ≫
        (V.obj ◁ V.obj ◁ g) ≫ (V.obj ◁ V.self.map) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) ≫ V.mul := by
    calc (V.obj ◁ ((f ⊗ₘ g) ≫ V.mul)) ≫ V.mul
        = (α_ V.obj Z Z').inv ≫ (((V.obj ◁ f) ≫ V.mul) ▷ Z') ≫ (V.obj ◁ g) ≫ V.mul := by
          rw [MonoidalCategory.tensorHom_def]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hA, MonoidalCategory.associator_inv_naturality_right_assoc,
            MonoidalCategory.associator_inv_naturality_middle_assoc, MonoidalCategory.whisker_exchange_assoc,
            ← MonoidalCategory.comp_whiskerRight_assoc]
      _ = (α_ V.obj Z Z').inv ≫ ((V.obj ◁ f) ▷ Z') ≫ (V.self.map ▷ Z') ≫ (α_ V.obj V.obj Z').hom ≫
            (V.obj ◁ V.obj ◁ g) ≫ (V.obj ◁ V.mul) ≫ V.mul := by
          rw [hf]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [← MonoidalCategory.whisker_exchange_assoc, hA', MonoidalCategory.associator_naturality_right_assoc]
      _ = _ := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hg]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hA]
  have rhs : (V.obj ◁ ((f ⊗ₘ g) ≫ V.mul)) ≫ V.self.map ≫ V.mul =
      (α_ V.obj Z Z').inv ≫ ((V.obj ◁ f) ▷ Z') ≫ (V.self.map ▷ Z') ≫ (α_ V.obj V.obj Z').hom ≫
        (V.obj ◁ V.obj ◁ g) ≫ (V.obj ◁ V.self.map) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) ≫ V.mul := by
    rw [MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% V.self_mul']
    rw [reassoc_of% key, MonoidalCategory.associator_inv_naturality_middle_assoc]
  rw [lhs, rhs]

/-- **The range of the centre projection is closed under the product** (Lemma 15.17): `(Z ⊗ Z) m Z = (Z ⊗ Z) m`. -/
alias tensor_loopProj_mul_loopProj := SymPlGH.Evaluation.Odd.Structure.VacuumPassage.tensor_loopProj_mul

/-- **The range of the centre projection is closed under every multiple of the product**: for `m = k m₀` with
`k ≠ 0`, the unscaled product between the centre projections is `(Z ⊗ Z) m₀`. -/
theorem centreMul₀_eq {k : ℂ} (hk : k ≠ 0) {m₀ : V.obj ⊗ V.obj ⟶ V.obj} (hm : V.mul = k • m₀) :
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ m₀ ≫ V.regular.loopProj =
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ m₀ := by
  have h := V.tensor_loopProj_mul_loopProj
  rw [hm, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul] at h
  have h' := congrArg (fun x => k⁻¹ • x) h
  simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using h'

end VacuumPassage

end SymPlGH.Evaluation.Odd.Structure
