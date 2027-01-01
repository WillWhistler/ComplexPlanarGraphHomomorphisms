module

public import SymPlGH.Core.IdempotentCompletionRigid
public import SymPlGH.Decision.Spaces.Completion

/-!
# Mates in the projection completion

Section 43 (the mate of a projection is idempotent) and Lemma 13.33. For
right duals of a base category and the induced duals `(Xᘁ, pᘁ)` of a range `(X, p)`, the mate of
a range arrow is the base mate of its underlying arrow (`daggerKaroubi_rightAdjointMate_f`): both
are characterized by their closure with the evaluation. Hence if mates commute with the adjoint in
the base, they commute with the adjoint in the projection completion
(`daggerKaroubi_adjoint_rightAdjointMate`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An arrow into a right dual is determined by its closure with the evaluation. -/
theorem eq_of_whiskerRight_comp_evaluation {A : Type*} [Category A] [MonoidalCategory A] {X W : A}
    [HasRightDual X] {g h : W ⟶ Xᘁ} (e : g ▷ X ≫ ε_ X (Xᘁ) = h ▷ X ≫ ε_ X (Xᘁ)) : g = h := by
  have e' := congrArg (tensorRightHomEquiv W X (Xᘁ) (𝟙_ A)) e
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at e'
  exact (cancel_mono _).mp e'

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal IdempotentCompletion.rightRigid
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- The projection property of the dagger category is monoidal. -/
local instance karoubiMatesProjectionMonoidal : (projectionProperty D.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D

variable (dual : ∀ X : Karoubi C, projectionProperty D.toComplexDagger X →
  projectionProperty D.toComplexDagger (Xᘁ))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The mate of a range arrow is the base mate of its underlying arrow.** -/
theorem daggerKaroubi_rightAdjointMate_f {X Y : DaggerKaroubi D.toComplexDagger} (f : X ⟶ Y) :
    letI := fullRightRigid _ dual
    (fᘁ).hom.f = (f.hom.f)ᘁ := by
  let _ := fullRightRigid _ dual
  have balance : (f.hom.f)ᘁ = (Y.obj.p)ᘁ ≫ (f.hom.f)ᘁ ≫ (X.obj.p)ᘁ := by
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, Category.assoc, Karoubi.comp_p,
      Karoubi.p_comp]
  let g : Yᘁ ⟶ Xᘁ := ObjectProperty.homMk ⟨(f.hom.f)ᘁ, balance.symm⟩
  have hg : g = fᘁ := by
    apply eq_of_whiskerRight_comp_evaluation
    rw [rightAdjointMate_comp_evaluation]
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change ((f.hom.f)ᘁ ⊗ₘ X.obj.p) ≫ ((X.obj.p)ᘁ ⊗ₘ X.obj.p) ≫ ((X.obj.p)ᘁ ⊗ₘ X.obj.p) ≫
        ε_ X.obj.X (X.obj.Xᘁ) =
      ((Y.obj.p)ᘁ ⊗ₘ f.hom.f) ≫ ((Y.obj.p)ᘁ ⊗ₘ Y.obj.p) ≫ ((Y.obj.p)ᘁ ⊗ₘ Y.obj.p) ≫
        ε_ Y.obj.X (Y.obj.Xᘁ)
    simp only [← Category.assoc, tensorHom_comp_tensorHom, X.obj.idem, Y.obj.idem,
      ← comp_rightAdjointMate]
    rw [tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation, ← Category.assoc,
      ← comp_whiskerRight, ← comp_rightAdjointMate, Karoubi.p_comp, rightAdjointMate_comp_evaluation,
      tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation, ← Category.assoc,
      ← whiskerLeft_comp, Karoubi.p_comp]
    simp only [Karoubi.comp_p]
  rw [← hg]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **Mates commute with the adjoint in the projection completion** when they do in the base. -/
theorem daggerKaroubi_adjoint_rightAdjointMate
    (mate : ∀ {A B : C} (f : A ⟶ B), D.adjoint (fᘁ) = (D.adjoint f)ᘁ)
    {X Y : DaggerKaroubi D.toComplexDagger} (f : X ⟶ Y) :
    letI := fullRightRigid _ dual
    (DaggerKaroubi.monoidalDagger D).adjoint (fᘁ) = ((DaggerKaroubi.monoidalDagger D).adjoint f)ᘁ := by
  let _ := fullRightRigid _ dual
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint ((fᘁ).hom.f) = (((DaggerKaroubi.monoidalDagger D).adjoint f)ᘁ).hom.f
  rw [daggerKaroubi_rightAdjointMate_f, daggerKaroubi_rightAdjointMate_f, mate]
  rfl

end SymPlGH.Tensor.Symmetry
