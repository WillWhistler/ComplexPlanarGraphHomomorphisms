module

public import SymPlGH.Core.Matrix.MatrixEnvelopeEmbedding
public import SymPlGH.Core.ConcreteMatrixCategorySemisimple
public import SymPlGH.Core.IdempotentCompletionFunctorMonoidal

/-!
# Linear maps on ordered sums and their supported corners

The scalar acts entrywise on every finite sum and on the
underlying map of each supported corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MatrixEnvelope

open CategoryTheory Idempotents MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C]
variable {R : Type*} [Semiring R] [Linear R C]

instance : Linear R (Mat_ C) where
  homModule X Y := inferInstanceAs (Module R (∀ (i : X.ι) (j : Y.ι), X.X i ⟶ Y.X j))
  smul_comp X Y Z r f g := Mat_.hom_ext _ _ fun i j => by
    change (∑ k : Y.ι, (r • f i k) ≫ g k j) = r • ∑ k : Y.ι, f i k ≫ g k j
    simp only [Linear.smul_comp, Finset.smul_sum]
  comp_smul X Y Z f r g := Mat_.hom_ext _ _ fun i j => by
    change (∑ k : Y.ι, f i k ≫ (r • g k j)) = r • ∑ k : Y.ι, f i k ≫ g k j
    simp only [Linear.comp_smul, Finset.smul_sum]

instance : (Mat_.embedding C).Linear R where
  map_smul := by intros; rfl

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

instance : MonoidalLinear R (Mat_ C) where
  whiskerLeft_smul := by
    intro X Y Z c f
    apply Mat_.hom_ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    change ((𝟙 X : Mat_.Hom X X) i k) ⊗ₘ (c • f j l) =
      c • (((𝟙 X : Mat_.Hom X X) i k) ⊗ₘ f j l)
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  smul_whiskerRight := by
    intro c X Y f Z
    apply Mat_.hom_ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    change (c • f i k) ⊗ₘ ((𝟙 Z : Mat_.Hom Z Z) j l) =
      c • (f i k ⊗ₘ ((𝟙 Z : Mat_.Hom Z Z) j l))
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

end SymPlGH.MatrixEnvelope

namespace SymPlGH.IdempotentCompletion

open CategoryTheory Idempotents MonoidalCategory
variable {C : Type*} [Category* C] [Preadditive C]
variable {R : Type*} [Semiring R] [Linear R C]

/-- The coordinatewise linear structure of the supported corner. -/
abbrev linear : Linear R (Karoubi C) := karoubiLinear R

/-- The Karoubi envelope of an `R`-linear category is `R`-linear. -/
local instance cornerLinear : Linear R (Karoubi C) := linear

instance : (toKaroubi C).Linear R where
  map_smul := by intros; rfl

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
/-- The monoidal structure on the Karoubi envelope. -/
local instance linearCornerMonoidal : MonoidalCategory (Karoubi C) := monoidal

instance : MonoidalPreadditive (Karoubi C) where
  whiskerLeft_zero := by
    intro X Y Z
    apply Karoubi.hom_ext
    exact MonoidalPreadditive.tensor_zero _
  zero_whiskerRight := by
    intro X Y Z
    apply Karoubi.hom_ext
    exact MonoidalPreadditive.zero_tensor _
  whiskerLeft_add := by
    intro X Y Z f g
    apply Karoubi.hom_ext
    exact MonoidalPreadditive.tensor_add _ f.f g.f
  add_whiskerRight := by
    intro X Y Z f g
    apply Karoubi.hom_ext
    exact MonoidalPreadditive.add_tensor f.f g.f _

instance : MonoidalLinear R (Karoubi C) where
  whiskerLeft_smul := by
    intro X Y Z c f
    apply Karoubi.hom_ext
    change X.p ⊗ₘ (c • f.f) = c • (X.p ⊗ₘ f.f)
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  smul_whiskerRight := by
    intro c X Y f Z
    apply Karoubi.hom_ext
    change (c • f.f) ⊗ₘ Z.p = c • (f.f ⊗ₘ Z.p)
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

end SymPlGH.IdempotentCompletion
