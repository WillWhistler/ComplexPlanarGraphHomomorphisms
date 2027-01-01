module

public import SymPlGH.Core.ConcreteMatrixCategorySemisimple
public import SymPlGH.Core.IdempotentCompletionRigid
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Literature.CompactOpeningStructuralKaroubi

/-!
# Balanced grade data on actual idempotent summands

The braiding and twist of a balanced coend restrict to its idempotents.
The resulting Karoubi category supplies the split finite grading and
chosen duals needed by the structural pointedness proof.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The monoidal structure on `Karoubi C`. -/
local instance structuralGradedKaroubiMonoidal : MonoidalCategory (Karoubi C) :=
  IdempotentCompletion.monoidal

/-- Tensoring on the idempotent completion remains additive. -/
theorem karoubi_monoidal_preadditive [MonoidalPreadditive C] : MonoidalPreadditive (Karoubi C) where
  whiskerLeft_zero {X _ _} := Karoubi.hom_ext _ _ (MonoidalPreadditive.tensor_zero X.p)
  zero_whiskerRight {X _ _} := Karoubi.hom_ext _ _ (MonoidalPreadditive.zero_tensor X.p)
  whiskerLeft_add {X _ _} f g := Karoubi.hom_ext _ _ (MonoidalPreadditive.tensor_add X.p f.f g.f)
  add_whiskerRight {X _ _} f g := Karoubi.hom_ext _ _ (MonoidalPreadditive.add_tensor f.f g.f X.p)

variable [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance structuralGradedKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance structuralGradedKaroubiPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
@[simp]
theorem karoubi_smul_f (z : ℂ) {X Y : Karoubi C} (f : X ⟶ Y) : (z • f).f = z • f.f := rfl

/-- The additive tensor on idempotent corners is complex-linear in each factor. -/
theorem karoubi_monoidal_linear : MonoidalLinear ℂ (Karoubi C) where
  whiskerLeft_smul X {Y Z} z f := by
    apply Karoubi.hom_ext
    change X.p ⊗ₘ (z • f.f) = z • (X.p ⊗ₘ f.f)
    simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  smul_whiskerRight z {X Y} f Z := by
    apply Karoubi.hom_ext
    change (z • f.f) ⊗ₘ Z.p = z • (f.f ⊗ₘ Z.p)
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance structuralGradedKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear

variable [BraidedCategory C] [LeftRigidCategory C]

/-- The braiding on `Karoubi C`. -/
local instance structuralGradedKaroubiBraided : BraidedCategory (Karoubi C) := IdempotentCompletion.braided
/-- `Karoubi C` is left rigid: every object has a left dual. -/
local instance structuralGradedKaroubiLeftRigid : LeftRigidCategory (Karoubi C) := IdempotentCompletion.leftRigid

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] in
/-- A balanced tensor equation restricts to the tensor of the actual corners. -/
theorem karoubiTwist_balanced (t : 𝟭 C ⟶ 𝟭 C)
    (balanced : ∀ X Y : C, t.app (X ⊗ Y) =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (t.app X ⊗ₘ t.app Y)) (X Y : Karoubi C) :
    (karoubiNaturalEnd t).app (X ⊗ Y) = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
      ((karoubiNaturalEnd t).app X ⊗ₘ (karoubiNaturalEnd t).app Y) := by
  apply Karoubi.hom_ext
  change ((karoubiNaturalEnd t).app (IdempotentCompletion.tensorObj X Y)).f =
    (((IdempotentCompletion.crossingIso X Y).hom ≫ (IdempotentCompletion.crossingIso Y X).hom) ≫
      IdempotentCompletion.tensorHom ((karoubiNaturalEnd t).app X) ((karoubiNaturalEnd t).app Y)).f
  simp only [karoubiNaturalEnd, IdempotentCompletion.crossingIso, IdempotentCompletion.cornerIso,
    IdempotentCompletion.tensorHom_cornerHom, IdempotentCompletion.cornerHom_comp, IdempotentCompletion.cornerHom_f]
  exact congrArg (fun f => (X.p ⊗ₘ Y.p) ≫ f) (balanced X.X Y.X)

variable {Γ : Type w} [Group Γ] [Fintype Γ] (D : GradeProjectors C Γ)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] in
/-- The physical monodromy sum restricts to the image of each pair of idempotents. -/
theorem karoubi_monodromy_sum (phase : Γ → Γ → ℂ)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)) (X Y : Karoubi C) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, phase a b • ((D.karoubi.projection a).app X ⊗ₘ (D.karoubi.projection b).app Y) := by
  apply Karoubi.hom_ext
  change ((IdempotentCompletion.crossingIso X Y).hom ≫ (IdempotentCompletion.crossingIso Y X).hom).f =
    (∑ a, ∑ b, phase a b • IdempotentCompletion.tensorHom
      ((karoubiNaturalEnd (D.projection a)).app X) ((karoubiNaturalEnd (D.projection b)).app Y)).f
  simp only [Karoubi.sum_hom, karoubi_smul_f, karoubiNaturalEnd, IdempotentCompletion.crossingIso,
    IdempotentCompletion.cornerIso, IdempotentCompletion.tensorHom_cornerHom,
    IdempotentCompletion.cornerHom_comp, IdempotentCompletion.cornerHom_f]
  change (X.p ⊗ₘ Y.p) ≫ ((β_ X.X Y.X).hom ≫ (β_ Y.X X.X).hom) =
    ∑ a, ∑ b, phase a b • ((X.p ⊗ₘ Y.p) ≫ ((D.projection a).app X.X ⊗ₘ (D.projection b).app Y.X))
  simpa only [Preadditive.comp_sum, Linear.comp_smul] using
    congrArg (fun f => (X.p ⊗ₘ Y.p) ≫ f) (monodromy X.X Y.X)

/-- The balanced grading of the actual Karoubi category. -/
def karoubiBalancedOfMonodromySum (twist : 𝟭 C ⟶ 𝟭 C)
    (twistUnit : twist.app (𝟙_ C) = 𝟙 _)
    (balanced : ∀ X Y : C, twist.app (X ⊗ Y) =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (twist.app X ⊗ₘ twist.app Y))
    (phase : Γ → Γ → ℂ) (phaseUnit : ∀ g, phase 1 g = 1)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)) :
    D.karoubi.toStructuralGrading.Balanced :=
  D.karoubi.balancedOfMonodromySum (karoubiNaturalEnd twist)
    (karoubiNaturalEnd_app_eq_id twist (𝟙_ (Karoubi C)) twistUnit)
    (karoubiTwist_balanced twist balanced) phase phaseUnit (karoubi_monodromy_sum D phase monodromy)

end SymPlGH.CompactOpening
