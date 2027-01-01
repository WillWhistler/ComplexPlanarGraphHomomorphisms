module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusClosure
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Evaluation.Odd.Fine.CentreDiagramRays

/-!
# The separability projection of the algebra of a range (Lemma 15.17)

Lemma 15.17 (the centre projection `Z` of an algebra), Lemma 15.17 (the diagram `G`
formed on `J`).

In a symmetric monoidal dagger category, the separability projection of the special dagger Frobenius algebra of the
range of a range Frobenius algebra `B` on `H` has the underlying map `sepMorW D mul unit β` formed on `H` with the
symmetry of `H` (`RangeFrobenius.und_rFrob_sepMor`), and its diagram `G` has the underlying map `centreW D mul unit β`
(`RangeFrobenius.und_rFrob_centreDiagram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear SymPlGH.IdempotentCompletion.symmetric

universe u v

section Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {X : DaggerKaroubi D.toComplexDagger}

local notation "und" => DaggerKaroubi.underlying D.toComplexDagger

/-- The underlying map of a map of ranges absorbs the source projection. -/
theorem und_p_comp {A B : DaggerKaroubi D.toComplexDagger} (f : A ⟶ B) : A.obj.p ≫ und f = und f := by
  show A.obj.p ≫ f.hom.f = f.hom.f
  rw [← f.hom.comm]
  simp only [← Category.assoc, A.obj.idem]

/-- **The separability projection formed in the ranges has the underlying map formed with the underlying maps.** -/
theorem karoubi_und_sepMorW (m : X ⊗ X ⟶ X) (η : 𝟙_ _ ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    und (sepMorW (DaggerKaroubi.monoidalDagger D) m η c) = sepMorW D (und m) (und η) (und c) := by
  change (X.obj.p ≫ (λ_ X.obj.X).inv) ≫ ((und η ≫ D.adjoint (und m)) ⊗ₘ X.obj.p) ≫
      (((X.obj.p ⊗ₘ X.obj.p) ⊗ₘ X.obj.p) ≫ (α_ X.obj.X X.obj.X X.obj.X).hom) ≫
      (X.obj.p ⊗ₘ (und c ≫ und m)) ≫ und m = _
  set p := X.obj.p with hp
  set g := und η ≫ D.adjoint (und m) with hgdef
  set m' := und c ≫ und m with hm'def
  have hpp : p ≫ p = p := X.obj.idem
  have hpa : D.adjoint p = p := X.property
  have hm : (p ⊗ₘ p) ≫ und m = und m := und_p_comp m
  have hg : g ≫ (p ⊗ₘ p) = g := by
    have h := congrArg D.adjoint hm
    rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, hpa] at h
    rw [hgdef, Category.assoc, h]
  have hm' : (p ⊗ₘ p) ≫ m' = m' := by
    rw [hm'def, ← Category.assoc]
    exact congrArg (· ≫ und m) (und_p_comp c)
  have hl : (p ▷ X.obj.X) ≫ und m = und m := by
    rw [← hm, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hpp, Category.id_comp]
  have hr : (X.obj.X ◁ p) ≫ m' = m' := by
    rw [← hm', ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, hpp, Category.id_comp]
  have hg1 : (g ⊗ₘ p) ≫ ((p ⊗ₘ p) ⊗ₘ p) = g ⊗ₘ p := by rw [tensorHom_comp_tensorHom, hg, hpp]
  unfold sepMorW
  calc (p ≫ (λ_ X.obj.X).inv) ≫ (g ⊗ₘ p) ≫ (((p ⊗ₘ p) ⊗ₘ p) ≫ (α_ X.obj.X X.obj.X X.obj.X).hom) ≫
        (p ⊗ₘ m') ≫ und m
      = (λ_ X.obj.X).inv ≫ (g ▷ X.obj.X) ≫ (α_ X.obj.X X.obj.X X.obj.X).hom ≫
          (X.obj.X ◁ ((X.obj.X ◁ (p ≫ p)) ≫ m')) ≫ (p ▷ X.obj.X) ≫ und m := by
        simp only [Category.assoc]
        rw [reassoc_of% hg1, MonoidalCategory.tensorHom_def' p m']
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, ← MonoidalCategory.id_tensorHom (𝟙_ C) p,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, MonoidalCategory.tensorHom_def g (p ≫ p),
          Category.assoc]
        have hα : ((X.obj.X ⊗ X.obj.X) ◁ (p ≫ p)) ≫ (α_ X.obj.X X.obj.X X.obj.X).hom =
            (α_ X.obj.X X.obj.X X.obj.X).hom ≫ (X.obj.X ◁ (X.obj.X ◁ (p ≫ p))) :=
          associator_naturality_right _ _ _
        erw [reassoc_of% hα]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ X.obj.X).inv ≫ (g ▷ X.obj.X) ≫ (α_ X.obj.X X.obj.X X.obj.X).hom ≫ (X.obj.X ◁ m') ≫ und m := by
        rw [hpp, hr, hl]

/-- **The diagram `G` formed in the ranges has the underlying map formed with the underlying maps.** -/
theorem karoubi_und_centreW (m : X ⊗ X ⟶ X) (η : 𝟙_ _ ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    und (centreW (DaggerKaroubi.monoidalDagger D) m η c) = centreW D (und m) (und η) (und c) := by
  change und (sepMorW (DaggerKaroubi.monoidalDagger D) m η c) ≫ D.adjoint (und m) ≫
      (und (sepMorW (DaggerKaroubi.monoidalDagger D) m η c) ⊗ₘ und (sepMorW (DaggerKaroubi.monoidalDagger D) m η c)) ≫
      und m ≫ und (sepMorW (DaggerKaroubi.monoidalDagger D) m η c) = _
  rw [karoubi_und_sepMorW]
  rfl

end RangeFrobenius

end Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {H : C} (B : RangeFrobenius D H)

/-- The separability projection formed with the symmetry is supported on the range. -/
theorem proj_sepMorW_braid : B.e ≫ sepMorW D B.mul B.unit (β_ H H).hom = sepMorW D B.mul B.unit (β_ H H).hom := by
  have hs : (H ◁ (H ◁ B.e)) ≫ (H ◁ ((β_ H H).hom ≫ B.mul)) = H ◁ ((β_ H H).hom ≫ B.mul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, BraidedCategory.braiding_naturality_right_assoc,
      B.whiskerRight_mul]
  unfold sepMorW
  calc B.e ≫ (λ_ H).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ (α_ H H H).hom ≫
        (H ◁ ((β_ H H).hom ≫ B.mul)) ≫ B.mul
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ B.e) ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H)) ⊗≫ (H ◁ ((β_ H H).hom ≫ B.mul)) ≫
          B.mul := by monoidal
    _ = 𝟙 _ ⊗≫ (((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ ((H ⊗ H) ◁ B.e)) ⊗≫ (H ◁ ((β_ H H).hom ≫ B.mul)) ≫
          B.mul := by rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ⊗≫
          ((H ◁ (H ◁ B.e)) ≫ (H ◁ ((β_ H H).hom ≫ B.mul))) ≫ B.mul := by monoidal
    _ = (λ_ H).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ (α_ H H H).hom ≫
          (H ◁ ((β_ H H).hom ≫ B.mul)) ≫ B.mul := by rw [hs]; monoidal

/-- **The separability projection of the algebra of the range** has the underlying map `sepMorW D mul unit β`. -/
theorem und_rFrob_sepMor : DaggerKaroubi.underlying D.toComplexDagger
    (sepMor (DaggerKaroubi.monoidalDagger D) B.rFrob.mul B.rFrob.unit) =
      sepMorW D B.mul B.unit (β_ H H).hom := by
  change (B.e ≫ (λ_ H).inv) ≫ ((B.unit ≫ D.adjoint B.mul) ⊗ₘ B.e) ≫
      (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ (((B.e ⊗ₘ B.e) ≫ (β_ H H).hom) ≫ B.mul)) ≫ B.mul =
    sepMorW D B.mul B.unit (β_ H H).hom
  have hb : ((B.e ⊗ₘ B.e) ≫ (β_ H H).hom) ≫ B.mul = (β_ H H).hom ≫ B.mul := by
    rw [Category.assoc, BraidedCategory.braiding_naturality_assoc, B.tensor_mul]
  have hs : (H ◁ (H ◁ B.e)) ≫ (H ◁ ((β_ H H).hom ≫ B.mul)) = H ◁ ((β_ H H).hom ≫ B.mul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, BraidedCategory.braiding_naturality_right_assoc,
      B.whiskerRight_mul]
  rw [hb]
  simp only [Category.assoc]
  rw [B.e_tensor_mul, tensorHom_comp_tensorHom_assoc, Category.assoc B.unit, B.adjoint_mul_tensor,
    B.e_idem, MonoidalCategory.tensorHom_def (B.unit ≫ D.adjoint B.mul) B.e, Category.assoc,
    MonoidalCategory.associator_naturality_right_assoc, reassoc_of% hs]
  exact B.proj_sepMorW_braid

/-- **The diagram `G` of the algebra of the range** has the underlying map `centreW D mul unit β`. -/
theorem und_rFrob_centreDiagram : DaggerKaroubi.underlying D.toComplexDagger (centreDiagram B.rFrob) =
    centreW D B.mul B.unit (β_ H H).hom := by
  change DaggerKaroubi.underlying D.toComplexDagger (sepMor (DaggerKaroubi.monoidalDagger D) B.rFrob.mul
      B.rFrob.unit) ≫ D.adjoint B.mul ≫
      (DaggerKaroubi.underlying D.toComplexDagger (sepMor (DaggerKaroubi.monoidalDagger D) B.rFrob.mul
        B.rFrob.unit) ⊗ₘ DaggerKaroubi.underlying D.toComplexDagger (sepMor (DaggerKaroubi.monoidalDagger D)
          B.rFrob.mul B.rFrob.unit)) ≫ B.mul ≫
      DaggerKaroubi.underlying D.toComplexDagger (sepMor (DaggerKaroubi.monoidalDagger D) B.rFrob.mul
        B.rFrob.unit) = _
  rw [B.und_rFrob_sepMor]
  rfl


end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
