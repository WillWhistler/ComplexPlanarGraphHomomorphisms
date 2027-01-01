module

public import SymPlGH.Core.IdempotentCompletionMonoidal
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided
public import SymPlGH.Literature.CompactOpeningCompletedTensor
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Dagger corners of a complex normed category

Self-adjoint idempotents give a monoidal full subcategory of the
Karoubi envelope. The underlying morphism carries the corner's
adjoint and norm. This lets an invertible summand of an opened object
act on the same unit after adjoining projections.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory MonoidalCategory Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance karoubiCornerLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ

/-- Cut down by a self-adjoint idempotent. -/
def projectionProperty (d : ComplexDagger C) : ObjectProperty (Karoubi C) :=
  fun X => d.adjoint X.p = X.p

/-- The Karoubi subcategory whose objects are projections. -/
abbrev DaggerKaroubi (d : ComplexDagger C) := (projectionProperty d).FullSubcategory

namespace DaggerKaroubi

variable (d : ComplexDagger C)

/-- The underlying morphism of a morphism of dagger corners. -/
abbrev underlying {X Y : DaggerKaroubi d} (f : X ⟶ Y) : X.obj.X ⟶ Y.obj.X := f.hom.f

/-- The underlying map of morphisms of dagger corners is injective. -/
theorem underlying_injective {X Y : DaggerKaroubi d} : Function.Injective (underlying d (X := X) (Y := Y)) :=
  fun _ _ eq => (projectionProperty d).ι.map_injective (Karoubi.hom_ext _ _ eq)

def CompactOpeningDaggerKaroubi.adjointMap {X Y : DaggerKaroubi d} (f : X ⟶ Y) : Y ⟶ X :=
  ObjectProperty.homMk ⟨d.adjoint (underlying d f), by
    have form := congrArg d.adjoint f.hom.comm
    have x : d.adjoint X.obj.p = X.obj.p := X.property
    have y : d.adjoint Y.obj.p = Y.obj.p := Y.property
    simpa only [d.adjoint_comp, x, y, Category.assoc] using form⟩
open CompactOpeningDaggerKaroubi

/-- The adjoint on a corner is the original adjoint of its underlying morphism. -/
def dagger : ComplexDagger (DaggerKaroubi d) where
  adjoint :=
    { toFun := adjointMap d
      map_add' := fun f g => underlying_injective d (map_add d.adjoint (underlying d f) (underlying d g))
      map_smul' := fun z f => underlying_injective d (map_smulₛₗ d.adjoint z (underlying d f)) }
  adjoint_adjoint f := underlying_injective d (d.adjoint_adjoint (underlying d f))
  adjoint_comp f g := underlying_injective d (d.adjoint_comp (underlying d f) (underlying d g))
  adjoint_id X := underlying_injective d X.property

/-- The underlying morphism of an adjoint is the adjoint of the underlying morphism. -/
@[simp]
theorem underlying_adjoint {X Y : DaggerKaroubi d} (f : X ⟶ Y) :
    underlying d ((dagger d).adjoint f) = d.adjoint (underlying d f) := rfl

/-- The C⋆ norm of a corner is the norm of its underlying morphism. -/
def norm (N : CStarNorm d) : CStarNorm (dagger d) where
  homNorm X Y :=
    { toFun := fun f => N.homNorm X.obj.X Y.obj.X (underlying d f)
      map_zero' := map_zero _
      add_le' := fun f g => map_add_le_add _ (underlying d f) (underlying d g)
      neg' := fun f => map_neg_eq_map _ (underlying d f)
      eq_zero_of_map_eq_zero' := fun _ h => underlying_injective d (eq_zero_of_map_eq_zero _ h) }
  smul_le z f := N.smul_le z (underlying d f)
  comp_le f g := N.comp_le (underlying d f) (underlying d g)
  adjoint_isometry f := N.adjoint_isometry (underlying d f)
  cstar f := N.cstar (underlying d f)

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (D : MonoidalDagger C)

/-- The monoidal structure on `Karoubi C`. -/
local instance karoubiCornerMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance karoubiCornerMonoidalPreadditive : MonoidalPreadditive (Karoubi C) := CompactOpening.karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance karoubiCornerMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := CompactOpening.karoubi_monoidal_linear

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem adjoint_tensor {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  simp only [tensorHom_def, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight]
  exact whisker_exchange (D.adjoint f) (D.adjoint g)

/-- The property `projectionProperty D.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
instance projection_monoidal : (projectionProperty D.toComplexDagger).IsMonoidal where
  prop_unit := D.adjoint_id (𝟙_ C)
  prop_tensor X Y hX hY := by
    change D.adjoint (X.p ⊗ₘ Y.p) = X.p ⊗ₘ Y.p
    rw [adjoint_tensor, show D.adjoint X.p = X.p from hX, show D.adjoint Y.p = Y.p from hY]

local notation "P" => DaggerKaroubi D.toComplexDagger

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem adjoint_cornerIso {X Y : Karoubi C} (e : X.X ≅ Y.X)
    (balance : X.p ≫ e.hom = e.hom ≫ Y.p) (self : D.adjoint X.p = X.p)
    (unitary : D.adjoint e.hom = e.inv) :
    D.adjoint (IdempotentCompletion.cornerIso e balance).hom.f =
      (IdempotentCompletion.cornerIso e balance).inv.f := by
  have pass : e.inv ≫ X.p = Y.p ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, balance, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change D.adjoint (X.p ≫ e.hom) = Y.p ≫ e.inv
  rw [D.adjoint_comp, unitary, self, pass]

/-- The projection envelope has the inherited monoidal dagger. -/
def monoidalDagger : MonoidalDagger P where
  toComplexDagger := dagger D.toComplexDagger
  adjoint_whiskerLeft X {_ _} f := underlying_injective _ (adjoint_tensor D X.obj.p (underlying _ f) |>.trans
    (congrArg (fun a => a ⊗ₘ D.adjoint (underlying _ f)) X.property))
  adjoint_whiskerRight f X := underlying_injective _ (adjoint_tensor D (underlying _ f) X.obj.p |>.trans
    (congrArg (fun a => D.adjoint (underlying _ f) ⊗ₘ a) X.property))
  adjoint_associator X Y Z := by
    apply underlying_injective D.toComplexDagger
    change D.adjoint (IdempotentCompletion.associator X.obj Y.obj Z.obj).hom.f =
      (IdempotentCompletion.associator X.obj Y.obj Z.obj).inv.f
    exact adjoint_cornerIso D
      (X := IdempotentCompletion.tensorObj (IdempotentCompletion.tensorObj X.obj Y.obj) Z.obj)
      (Y := IdempotentCompletion.tensorObj X.obj (IdempotentCompletion.tensorObj Y.obj Z.obj))
      (α_ X.obj.X Y.obj.X Z.obj.X) _ ((X ⊗ Y) ⊗ Z).property
      (D.adjoint_associator X.obj.X Y.obj.X Z.obj.X)
  adjoint_leftUnitor X := by
    apply underlying_injective D.toComplexDagger
    change D.adjoint (IdempotentCompletion.leftUnitor X.obj).hom.f = (IdempotentCompletion.leftUnitor X.obj).inv.f
    exact adjoint_cornerIso D (λ_ X.obj.X) _ ((𝟙_ P) ⊗ X).property (D.adjoint_leftUnitor _)
  adjoint_rightUnitor X := by
    apply underlying_injective D.toComplexDagger
    change D.adjoint (IdempotentCompletion.rightUnitor X.obj).hom.f = (IdempotentCompletion.rightUnitor X.obj).inv.f
    exact adjoint_cornerIso D (ρ_ X.obj.X) _ (X ⊗ (𝟙_ P)).property (D.adjoint_rightUnitor _)

variable (N : CStarNorm D.toComplexDagger)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem norm_projection_le_one (W : P) : N.homNorm _ _ W.obj.p ≤ 1 := by
  have square : N.homNorm _ _ W.obj.p = N.homNorm _ _ W.obj.p ^ 2 := by
    simpa only [show D.adjoint W.obj.p = W.obj.p from W.property, W.obj.idem] using N.cstar W.obj.p
  have split : N.homNorm _ _ W.obj.p = 0 ∨ N.homNorm _ _ W.obj.p = 1 := by
    exact mul_eq_zero.mp (show N.homNorm _ _ W.obj.p * (N.homNorm _ _ W.obj.p - 1) = 0 by nlinarith)
      |>.imp id sub_eq_zero.mp
  cases split with
  | inl h => simp [h]
  | inr h => simp [h]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Inherited whiskering stays contractive when restricted to projection objects. -/
theorem norm_tensorContractive (contractive : N.TensorContractive) :
    (norm D.toComplexDagger N).TensorContractive where
  left W {_ _} f := by
    let p := W.obj.p
    let f' := underlying D.toComplexDagger f
    change N.homNorm _ _ (p ⊗ₘ f') ≤ N.homNorm _ _ f'
    rw [tensorHom_def]
    exact (N.comp_le _ _).trans (mul_le_of_le_one_left (apply_nonneg _ _)
      ((contractive.right _ p).trans (norm_projection_le_one D N W)) |>.trans (contractive.left _ f'))
  right W {_ _} f := by
    let p := W.obj.p
    let f' := underlying D.toComplexDagger f
    change N.homNorm _ _ (f' ⊗ₘ p) ≤ N.homNorm _ _ f'
    rw [tensorHom_def]
    exact (N.comp_le _ _).trans (mul_le_of_le_one_right (apply_nonneg _ _)
      ((contractive.left _ p).trans (norm_projection_le_one D N W)) |>.trans (contractive.right _ f'))

end DaggerKaroubi
end SymPlGH.ComplexDagger
