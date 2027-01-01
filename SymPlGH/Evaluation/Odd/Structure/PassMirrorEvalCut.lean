module

public import SymPlGH.Evaluation.Odd.Structure.PassMirror

/-!
# The evaluation form of the mirror of a passage from its form cut by a projection (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The two bends of the adjoints of passages `c : B ⊗ T ⟶ T ⊗ B`, `c' : B ⊗ T' ⟶ T' ⊗ B` through a cap `εQ` of
`T T'` and a cap `εB` of `B` agree (`passMirror_eval_of_cut`) once they agree with every leg of `B` cut by a
projection `e` (the form of the realized bends, where each identity of `B` is realized as `e`): `e` is self-adjoint and
idempotent, its own mate for `εB`, and the passages absorb it on their block leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

variable {B T T' : C} (cT : B ⊗ T ⟶ T ⊗ B) (cT' : B ⊗ T' ⟶ T' ⊗ B) (e : B ⟶ B)

/-- **The two bends of the passages agree when they agree cut by a projection** (Lemmas 15.16 and 15.17): if the
bends with every leg of the block `B` cut by `e` agree, the bends agree; `e` is self-adjoint, idempotent and its own
mate for the cap `εB`, and the passages absorb `e` on the block. -/
theorem passMirror_eval_of_cut (εQ : T ⊗ T' ⟶ 𝟙_ C) (εB : B ⊗ B ⟶ 𝟙_ C) (hea : d.adjoint e = e)
    (hee : e ≫ e = e) (hself : (e ▷ B) ≫ εB = (B ◁ e) ≫ εB) (ha : (e ▷ T) ≫ cT = cT) (ha' : (e ▷ T') ≫ cT' = cT')
    (hΩ : (d.adjoint cT ⊗ₘ (𝟙 T' ⊗ₘ e)) ≫ (α_ B T (T' ⊗ B)).hom ≫
        (e ⊗ₘ ((α_ T T' B).inv ≫ (εQ ⊗ₘ e) ≫ (λ_ B).hom ≫ e)) ≫ ((e ⊗ₘ e) ≫ εB) =
      ((𝟙 T ⊗ₘ e) ⊗ₘ d.adjoint cT') ≫ (α_ T B (B ⊗ T')).hom ≫
        (𝟙 T ⊗ₘ ((α_ B B T').inv ≫ (((e ⊗ₘ e) ≫ εB) ⊗ₘ 𝟙 T') ≫ (λ_ T').hom ≫ 𝟙 T')) ≫ εQ) :
    (d.adjoint cT ▷ (T' ⊗ B)) ≫ (𝟙 _ ⊗≫ B ◁ (εQ ▷ B) ⊗≫ εB) =
      ((T ⊗ B) ◁ d.adjoint cT') ≫ (𝟙 _ ⊗≫ T ◁ (εB ▷ T') ⊗≫ εQ) := by
  -- the adjoints of the passages are cut by `e` on the block
  have e1 : d.adjoint cT ≫ (e ▷ T) = d.adjoint cT := by
    have k := congrArg d.adjoint ha
    rwa [d.adjoint_comp, d.adjoint_whiskerRight, hea] at k
  have e1' : d.adjoint cT' ≫ (e ▷ T') = d.adjoint cT' := by
    have k := congrArg d.adjoint ha'
    rwa [d.adjoint_comp, d.adjoint_whiskerRight, hea] at k
  -- the cut cap
  have hε : (e ⊗ₘ e) ≫ εB = (e ▷ B) ≫ εB := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hself, ← comp_whiskerRight_assoc, hee]
  have hεl : (e ▷ B) ≫ (e ▷ B) ≫ εB = (e ▷ B) ≫ εB := by
    rw [← comp_whiskerRight_assoc, hee]
  have hεr : (B ◁ e) ≫ (e ▷ B) ≫ εB = (e ▷ B) ≫ εB := by
    rw [whisker_exchange_assoc, ← hself, hεl]
  -- the left side
  set Q := (α_ T T' B).inv ≫ (εQ ▷ B) ≫ (λ_ B).hom with hQ
  have hQe : (T ◁ (T' ◁ e)) ≫ Q = Q ≫ e := by
    rw [hQ, associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    simp only [Category.assoc]
  have hinner : (α_ T T' B).inv ≫ (εQ ⊗ₘ e) ≫ (λ_ B).hom ≫ e = Q ≫ e ≫ e := by
    rw [hQ, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, leftUnitor_naturality_assoc]
  have hL : (d.adjoint cT ⊗ₘ (𝟙 T' ⊗ₘ e)) ≫ (α_ B T (T' ⊗ B)).hom ≫
      (e ⊗ₘ ((α_ T T' B).inv ≫ (εQ ⊗ₘ e) ≫ (λ_ B).hom ≫ e)) ≫ ((e ⊗ₘ e) ≫ εB) =
      (d.adjoint cT ▷ (T' ⊗ B)) ≫ (α_ B T (T' ⊗ B)).hom ≫ (B ◁ Q) ≫ εB := by
    rw [hinner, hε, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_def (d.adjoint cT),
      MonoidalCategory.tensorHom_def e]
    simp only [Category.assoc]
    rw [associator_naturality_right_assoc, whisker_exchange_assoc e (T ◁ T' ◁ e),
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, e1, ← whiskerLeft_comp_assoc,
      reassoc_of% hQe]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hεr, hεr, hεr, whisker_exchange_assoc e Q, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, e1]
  -- the right side
  set P := (α_ B B T').inv ≫ (εB ▷ T') ≫ (λ_ T').hom with hP
  have hR : ((𝟙 T ⊗ₘ e) ⊗ₘ d.adjoint cT') ≫ (α_ T B (B ⊗ T')).hom ≫
      (𝟙 T ⊗ₘ ((α_ B B T').inv ≫ (((e ⊗ₘ e) ≫ εB) ⊗ₘ 𝟙 T') ≫ (λ_ T').hom ≫ 𝟙 T')) ≫ εQ =
      (α_ T B (T' ⊗ B)).hom ≫ (T ◁ ((B ◁ d.adjoint cT') ≫ P)) ≫ εQ := by
    have k : (α_ B B T').inv ≫ (((e ⊗ₘ e) ≫ εB) ⊗ₘ 𝟙 T') ≫ (λ_ T').hom ≫ 𝟙 T' = (e ⊗ₘ (e ▷ T')) ≫ P := by
      rw [hP, Category.comp_id, MonoidalCategory.tensorHom_id, comp_whiskerRight, Category.assoc,
        ← MonoidalCategory.tensorHom_id (e ⊗ₘ e), ← associator_inv_naturality_assoc, MonoidalCategory.tensorHom_id]
    have k2 : (e ⊗ₘ d.adjoint cT') ≫ (e ⊗ₘ (e ▷ T')) ≫ P = (B ◁ d.adjoint cT') ≫ P := by
      rw [tensorHom_comp_tensorHom_assoc, hee, e1', MonoidalCategory.tensorHom_def', Category.assoc, hP,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hself, comp_whiskerRight_assoc,
        ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, e1']
    rw [k, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, k2,
      MonoidalCategory.id_tensorHom]
  rw [hL, hR] at hΩ
  have gL : (d.adjoint cT ▷ (T' ⊗ B)) ≫ (𝟙 _ ⊗≫ B ◁ (εQ ▷ B) ⊗≫ εB) =
      (d.adjoint cT ▷ (T' ⊗ B)) ≫ (α_ B T (T' ⊗ B)).hom ≫ (B ◁ Q) ≫ εB := by
    rw [hQ]
    monoidal
  have gR : ((T ⊗ B) ◁ d.adjoint cT') ≫ (𝟙 _ ⊗≫ T ◁ (εB ▷ T') ⊗≫ εQ) =
      (α_ T B (T' ⊗ B)).hom ≫ (T ◁ ((B ◁ d.adjoint cT') ≫ P)) ≫ εQ := by
    rw [hP]
    monoidal
  rw [gL, gR, hΩ]

end SymPlGH.Evaluation.Odd.Structure
