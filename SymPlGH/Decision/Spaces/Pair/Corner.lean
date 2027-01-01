module

public import SymPlGH.Decision.Spaces.Pair.Criterion

/-!
# Simple-unit corners

Lemma 43.6, the pair criterion: for a simple unit `o` the remainder may be compressed as a whole
and each central factor separately. For a self-adjoint idempotent `o`
of the unit of the target, the self-adjoint ranges absorbed by `o` on both sides
(`Absorbs`) form a monoidal category with unit the range of `o` (`Corner`): tensor products
and associators are those of the self-adjoint ranges, the unitors are the restricted unitors
of the target.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable (d) in
/-- A self-adjoint idempotent of the unit. -/
structure UnitProj (o : 𝟙_ C ⟶ 𝟙_ C) : Prop where
  idem : o ≫ o = o
  sa : d.adjoint o = o

variable (d) in
/-- The self-adjoint ranges absorbed by `o` on both sides. -/
def Absorbs (o : 𝟙_ C ⟶ 𝟙_ C) : ObjectProperty (TargetRanges d) := fun X =>
  (o ⊗ₘ X.obj.p) ≫ (λ_ X.obj.X).hom = (λ_ X.obj.X).hom ≫ X.obj.p ∧
    (X.obj.p ⊗ₘ o) ≫ (ρ_ X.obj.X).hom = (ρ_ X.obj.X).hom ≫ X.obj.p

variable (d) in
/-- **The corner** of `o`. -/
abbrev Corner (o : 𝟙_ C ⟶ 𝟙_ C) := (Absorbs d o).FullSubcategory

variable {o : 𝟙_ C ⟶ 𝟙_ C}

/-- The range of `o`. -/
def unitObj (ho : UnitProj d o) : TargetRanges d := ⟨⟨𝟙_ C, o, ho.idem⟩, ho.sa⟩

/-- The unit projection absorbs its unit object. -/
theorem absorbs_unit (ho : UnitProj d o) : Absorbs d o (unitObj ho) := by
  have h1 : (o ⊗ₘ o) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ o := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal, ← Category.assoc,
      rightUnitor_naturality, Category.assoc, ho.idem]
  refine ⟨h1, ?_⟩
  change (o ⊗ₘ o) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom ≫ o
  rw [← unitors_equal]; exact h1

/-- Objects absorbing the unit projection are closed under tensor products. -/
theorem absorbs_tensor {X Y : TargetRanges d} (hX : Absorbs d o X) (hY : Absorbs d o Y) :
    Absorbs d o (X ⊗ Y) := by
  refine ⟨?_, ?_⟩
  · change (o ⊗ₘ (X.obj.p ⊗ₘ Y.obj.p)) ≫ (λ_ (X.obj.X ⊗ Y.obj.X)).hom =
      (λ_ (X.obj.X ⊗ Y.obj.X)).hom ≫ (X.obj.p ⊗ₘ Y.obj.p)
    rw [leftUnitor_tensor_hom, ← Category.assoc, associator_inv_naturality, Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, hX.1, Category.comp_id, Category.assoc,
      tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  · change ((X.obj.p ⊗ₘ Y.obj.p) ⊗ₘ o) ≫ (ρ_ (X.obj.X ⊗ Y.obj.X)).hom =
      (ρ_ (X.obj.X ⊗ Y.obj.X)).hom ≫ (X.obj.p ⊗ₘ Y.obj.p)
    rw [rightUnitor_tensor_hom, ← Category.assoc, associator_naturality, Category.assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, hY.2, Category.comp_id, Category.assoc,
      id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

namespace Corner

variable [ho : Fact (UnitProj d o)]

/-- The tensor data of the corner: those of the self-adjoint ranges, with unit the range of
`o` and the restricted unitors. -/
@[instance_reducible]
def monoidalStruct : MonoidalCategoryStruct (Corner d o) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, absorbs_tensor X.property Y.property⟩
  whiskerLeft X _ _ f := ObjectProperty.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.obj)
  tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨unitObj ho.out, absorbs_unit ho.out⟩
  associator X Y Z := ObjectProperty.isoMk _ (α_ X.obj Y.obj Z.obj)
  leftUnitor X := ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (cornerIso (X := IdempotentCompletion.tensorObj (unitObj ho.out).obj X.obj.obj) (λ_ X.obj.obj.X) X.property.1))
  rightUnitor X := ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (cornerIso (X := IdempotentCompletion.tensorObj X.obj.obj (unitObj ho.out).obj) (ρ_ X.obj.obj.X) X.property.2))

attribute [local instance] monoidalStruct

/-- Maps of corner objects with the same underlying map are equal. -/
theorem hom_ext' {X Y : Corner d o} {f g : X ⟶ Y} (h : f.hom.hom.f = g.hom.hom.f) : f = g :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ h))

/-- The left unitor of corner objects is natural. -/
theorem leftUnitor_natural {X Y : Corner d o} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (Corner d o)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  apply hom_ext'
  change (o ⊗ₘ f.hom.hom.f) ≫ ((o ⊗ₘ Y.obj.obj.p) ≫ (λ_ _).hom) =
    ((o ⊗ₘ X.obj.obj.p) ≫ (λ_ _).hom) ≫ f.hom.hom.f
  have h1 : (o ⊗ₘ f.hom.hom.f) ≫ (o ⊗ₘ Y.obj.obj.p) = (o ⊗ₘ X.obj.obj.p) ≫ (𝟙 _ ⊗ₘ f.hom.hom.f) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ho.out.idem, Karoubi.comp_p,
      Karoubi.p_comp, Category.comp_id]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, id_tensorHom, leftUnitor_naturality]

/-- The right unitor of corner objects is natural. -/
theorem rightUnitor_natural {X Y : Corner d o} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (Corner d o))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  apply hom_ext'
  change (f.hom.hom.f ⊗ₘ o) ≫ ((Y.obj.obj.p ⊗ₘ o) ≫ (ρ_ _).hom) =
    ((X.obj.obj.p ⊗ₘ o) ≫ (ρ_ _).hom) ≫ f.hom.hom.f
  have h1 : (f.hom.hom.f ⊗ₘ o) ≫ (Y.obj.obj.p ⊗ₘ o) = (X.obj.obj.p ⊗ₘ o) ≫ (f.hom.hom.f ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ho.out.idem, Karoubi.comp_p,
      Karoubi.p_comp, Category.comp_id]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, tensorHom_id, rightUnitor_naturality]

/-- The corner unitors satisfy the triangle identity. -/
theorem triangle' (X Y : Corner d o) :
    (α_ X (𝟙_ (Corner d o)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  apply hom_ext'
  change (((X.obj.obj.p ⊗ₘ o) ⊗ₘ Y.obj.obj.p) ≫ (α_ _ _ _).hom) ≫
      (X.obj.obj.p ⊗ₘ ((o ⊗ₘ Y.obj.obj.p) ≫ (λ_ _).hom)) =
    ((X.obj.obj.p ⊗ₘ o) ≫ (ρ_ _).hom) ⊗ₘ Y.obj.obj.p
  have e1 : X.obj.obj.p ⊗ₘ ((o ⊗ₘ Y.obj.obj.p) ≫ (λ_ _).hom) =
      (X.obj.obj.p ⊗ₘ (o ⊗ₘ Y.obj.obj.p)) ≫ (_ ◁ (λ_ _).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : ((X.obj.obj.p ⊗ₘ o) ≫ (ρ_ _).hom) ⊗ₘ Y.obj.obj.p =
      ((X.obj.obj.p ⊗ₘ o) ⊗ₘ Y.obj.obj.p) ≫ ((ρ_ _).hom ▷ _) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e3 : ((X.obj.obj.p ⊗ₘ o) ⊗ₘ Y.obj.obj.p) ≫ ((X.obj.obj.p ⊗ₘ o) ⊗ₘ Y.obj.obj.p) =
      ((X.obj.obj.p ⊗ₘ o) ⊗ₘ Y.obj.obj.p) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.obj.obj.idem, Y.obj.obj.idem,
      ho.out.idem]
  rw [e1, e2, Category.assoc, ← Category.assoc (α_ _ _ _).hom, ← associator_naturality,
    ← Category.assoc, ← Category.assoc, e3, Category.assoc, triangle]

/-- **The corner is monoidal.** -/
@[instance_reducible]
def monoidal : MonoidalCategory (Corner d o) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext'
      (tensorHom_comp_tensorHom f₁.hom.hom.f f₂.hom.hom.f g₁.hom.hom.f g₂.hom.hom.f))
    (associator_naturality := fun f₁ f₂ f₃ =>
      ObjectProperty.hom_ext _ (associator_naturality f₁.hom f₂.hom f₃.hom))
    (leftUnitor_naturality := leftUnitor_natural)
    (rightUnitor_naturality := rightUnitor_natural)
    (pentagon := fun W X Y Z => ObjectProperty.hom_ext _ (by
      change ((α_ W.obj X.obj Y.obj).hom ⊗ₘ 𝟙 Z.obj) ≫ (α_ _ _ _).hom ≫
          (𝟙 W.obj ⊗ₘ (α_ _ _ _).hom) = (α_ _ _ _).hom ≫ (α_ _ _ _).hom
      rw [tensorHom_id, id_tensorHom]; exact pentagon _ _ _ _))
    (triangle := triangle')

attribute [local instance] monoidal

/-- The tensor product on `Corner d o` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (Corner d o) where
  whiskerLeft_zero := ObjectProperty.hom_ext _ MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := ObjectProperty.hom_ext _ MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  add_whiskerRight f g := ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

/-- The tensor product on `Corner d o` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (Corner d o) where
  whiskerLeft_smul X _ _ r f := ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul X.obj r f.hom)
  smul_whiskerRight r _ _ f X := ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight r f.hom X.obj)

/-- The adjoint of a restricted unitary is the restricted inverse. -/
theorem adjoint_restricted {X Y : C} (e : X ≅ Y) {pX : X ⟶ X} {pY : Y ⟶ Y}
    (bal : pX ≫ e.hom = e.hom ≫ pY) (hX : d.adjoint pX = pX) (hu : d.adjoint e.hom = e.inv) :
    d.adjoint (pX ≫ e.hom) = pY ≫ e.inv := by
  have pass : e.inv ≫ pX = pY ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, bal, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [d.adjoint_comp, hu, hX, pass]

/-- The unit projection tensored with a range projection is self-adjoint. -/
theorem adjoint_tensor_p (X : TargetRanges d) : d.adjoint (o ⊗ₘ X.obj.p) = o ⊗ₘ X.obj.p := by
  rw [DaggerKaroubi.adjoint_tensor, ho.out.sa, show d.adjoint X.obj.p = X.obj.p from X.property]

/-- A range projection tensored with the unit projection is self-adjoint. -/
theorem adjoint_tensor_p' (X : TargetRanges d) : d.adjoint (X.obj.p ⊗ₘ o) = X.obj.p ⊗ₘ o := by
  rw [DaggerKaroubi.adjoint_tensor, ho.out.sa, show d.adjoint X.obj.p = X.obj.p from X.property]

/-- **The corner has the inherited monoidal dagger.** -/
def dagger : MonoidalDagger (Corner d o) where
  adjoint :=
    { toFun := fun f => ObjectProperty.homMk ((DaggerKaroubi.monoidalDagger d).adjoint f.hom)
      map_add' := fun f g => ObjectProperty.hom_ext _ (map_add _ f.hom g.hom)
      map_smul' := fun c f => ObjectProperty.hom_ext _ (map_smulₛₗ _ c f.hom) }
  adjoint_adjoint f := ObjectProperty.hom_ext _ ((DaggerKaroubi.monoidalDagger d).adjoint_adjoint f.hom)
  adjoint_comp f g := ObjectProperty.hom_ext _ ((DaggerKaroubi.monoidalDagger d).adjoint_comp f.hom g.hom)
  adjoint_id X := ObjectProperty.hom_ext _ ((DaggerKaroubi.monoidalDagger d).adjoint_id X.obj)
  adjoint_whiskerLeft X _ _ f :=
    ObjectProperty.hom_ext _ ((DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft X.obj f.hom)
  adjoint_whiskerRight f X :=
    ObjectProperty.hom_ext _ ((DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight f.hom X.obj)
  adjoint_associator X Y Z :=
    ObjectProperty.hom_ext _ ((DaggerKaroubi.monoidalDagger d).adjoint_associator X.obj Y.obj Z.obj)
  adjoint_leftUnitor X := hom_ext'
    (adjoint_restricted (λ_ _) X.property.1 (adjoint_tensor_p (o := o) X.obj) (d.adjoint_leftUnitor _))
  adjoint_rightUnitor X := hom_ext'
    (adjoint_restricted (ρ_ _) X.property.2 (adjoint_tensor_p' (o := o) X.obj) (d.adjoint_rightUnitor _))

/-- The underlying arrow of a corner arrow, as a linear map. -/
def underlyingLinear (X Y : Corner d o) : (X ⟶ Y) →ₗ[ℂ] (X.obj.obj.X ⟶ Y.obj.obj.X) where
  toFun f := f.hom.hom.f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Taking underlying maps of corner maps is injective. -/
theorem underlying_injective {X Y : Corner d o} :
    Function.Injective (underlyingLinear X Y) := fun _ _ h => hom_ext' h

/-- When the hom spaces of the ambient category are finite-dimensional, so are those of the corner. -/
theorem finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (X Y : Corner d o) :
    FiniteDimensional ℂ (X ⟶ Y) :=
  haveI := fin X.obj.obj.X Y.obj.obj.X
  FiniteDimensional.of_injective (underlyingLinear X Y) underlying_injective

/-- **Row states of the corner**: the functionals of the underlying objects restricted to the
corner. -/
def rowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (X : Corner d o) :
    (dagger (d := d) (o := o)).toComplexDagger.RowState X where
  functional := (rows X.obj.obj.X).functional ∘ₗ underlyingLinear X X
  hermitian a := (rows X.obj.obj.X).hermitian a.hom.hom.f
  positive Y f := (rows X.obj.obj.X).positive Y.obj.obj.X f.hom.hom.f
  faithful Y f hf := underlying_injective
    (((rows X.obj.obj.X).faithful Y.obj.obj.X f.hom.hom.f hf).trans rfl)

/-- **The unit of the corner is simple** when `o` is minimal. -/
theorem unit_scalarSimple (hne : o ≠ 0) (hmin : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, o ≫ f ≫ o = c • o) :
    ScalarSimple (𝟙_ (Corner d o)) where
  id_ne_zero h := hne (congrArg (fun f : 𝟙_ (Corner d o) ⟶ 𝟙_ (Corner d o) => f.hom.hom.f) h)
  scalar f := by
    obtain ⟨c, hc⟩ := hmin f.hom.hom.f
    refine ⟨c, hom_ext' ?_⟩
    change f.hom.hom.f = c • o
    rw [← hc]
    exact f.hom.hom.comm.symm

end Corner

end SymPlGH.Decision.Spaces.Pair
