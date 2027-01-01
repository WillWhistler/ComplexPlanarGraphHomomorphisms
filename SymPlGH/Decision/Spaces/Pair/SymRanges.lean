module

public import SymPlGH.Decision.Spaces.Pair.CompressCentral
public import SymPlGH.Literature.CompactOpeningNeutralSubcategories

/-!
# The symmetric ranges of a unit projection and the flattening of the corner

See Lemmas 43.1 and 43.6 (the pair criterion in the corner of a simple unit `o`), (Section 44). The
self-adjoint ranges on which `o` acts equally from both sides (`SymRange`) form a full monoidal subcategory
(`SymRanges`) with the unit of the ranges; it contains the corner of `o` (`cornerSym`). A range of the corner, an
idempotent on a corner object, is a range of the symmetric ranges (`flatR`, `flatM`): the flattening keeps the
tensor products and the associators, and the unit of the corner enters through the inclusion of the range of `o`
into the unit (`flatUnitι`, its adjoint `flatUnitπ`), with the unitors of the corner the unitors of the symmetric
ranges after this inclusion (`flatM_leftUnitor`, `flatM_rightUnitor`). The unit acts trivially on flattened ranges
(`flatR_unit_left`, `flatR_unit_right`), so a conjugate pair of the corner flattens to a conjugate pair with its cups
through the projection of the unit (`flatPair`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### The symmetric ranges -/

variable (d o) in
/-- **A symmetric range** of `o`: a self-adjoint range on which `o` acts equally from both sides. -/
def SymRange : ObjectProperty (TargetRanges d) := fun X => lact (unitK d o) X = ract (unitK d o) X

/-- The property `SymRange d o` contains the unit and is closed under the tensor product. -/
instance symRange_isMonoidal : (SymRange d o).IsMonoidal where
  prop_unit := (lact_unit _).trans (ract_unit _).symm
  prop_tensor X Y hX hY := by
    change lact (unitK d o) (X ⊗ Y) = ract (unitK d o) (X ⊗ Y)
    rw [lact_tensor, ract_tensor, show lact (unitK d o) X = ract (unitK d o) X from hX, ← whiskerLeft_lact,
      show lact (unitK d o) Y = ract (unitK d o) Y from hY]

variable (d o) in
/-- **The symmetric ranges** of `o`, a full monoidal subcategory of the self-adjoint ranges. -/
abbrev SymRanges := (SymRange d o).FullSubcategory

variable (d o) in
/-- The monoidal dagger of the symmetric ranges. -/
abbrev symDagger : MonoidalDagger (SymRanges d o) :=
  (DaggerKaroubi.monoidalDagger d).fullSubcategory (SymRange d o)

/-- `o` acts trivially from the left on a range of the corner. -/
theorem lact_absorbs {X : TargetRanges d} (h : Absorbs d o X) : lact (unitK d o) X = 𝟙 X :=
  lact_corner ⟨X, h⟩

/-- `o` acts trivially from the right on a range of the corner. -/
theorem ract_absorbs {X : TargetRanges d} (h : Absorbs d o X) : ract (unitK d o) X = 𝟙 X :=
  ract_corner ⟨X, h⟩

/-- **The ranges of the corner are symmetric.** -/
theorem symRange_of_absorbs {X : TargetRanges d} (h : Absorbs d o X) : SymRange d o X :=
  (lact_absorbs h).trans (ract_absorbs h).symm

variable (o) in
/-- **A corner object as a symmetric range.** -/
abbrev cornerSym (X : Corner d o) : SymRanges d o := ⟨X.obj, symRange_of_absorbs X.property⟩

variable (o) in
/-- A corner arrow as an arrow of symmetric ranges. -/
abbrev cornerSymMap {X Y : Corner d o} (f : X ⟶ Y) : cornerSym o X ⟶ cornerSym o Y := ObjectProperty.homMk f.hom

/-- The underlying map of a corner map as a symmetric map is the map. -/
@[simp]
theorem cornerSymMap_hom {X Y : Corner d o} (f : X ⟶ Y) : (cornerSymMap o f).hom = f.hom := rfl

/-! ### The flattening of the ranges of the corner -/

variable (o) in
/-- **The flattening of a range of the corner**: its idempotent on its corner object, as a range of the symmetric
ranges. -/
abbrev flatR (Y : TargetRanges (Corner.dagger (d := d) (o := o))) : TargetRanges (symDagger d o) :=
  ⟨⟨cornerSym o Y.obj.X, cornerSymMap o Y.obj.p, ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) Y.obj.idem)⟩,
    ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) (show (Corner.dagger (d := d) (o := o)).adjoint Y.obj.p =
      Y.obj.p from Y.property))⟩

variable (o) in
/-- **The flattening of an arrow of ranges of the corner.** -/
def flatM {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : Y ⟶ Y') : flatR o Y ⟶ flatR o Y' :=
  ObjectProperty.homMk ⟨cornerSymMap o f.hom.f, ObjectProperty.hom_ext _ (congrArg (fun g => g.hom) f.hom.comm)⟩

/-- Maps of symmetric target ranges with the same underlying map are equal. -/
theorem flatM_ext {Y Y' : TargetRanges (symDagger d o)} {f g : Y ⟶ Y'} (h : f.hom.f.hom = g.hom.f.hom) : f = g :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (ObjectProperty.hom_ext _ h))

/-- Flattening preserves identities. -/
theorem flatM_id (Y : TargetRanges (Corner.dagger (d := d) (o := o))) : flatM o (𝟙 Y) = 𝟙 (flatR o Y) := rfl

/-- Flattening preserves composition. -/
theorem flatM_comp {Y Y' Y'' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    flatM o (f ≫ g) = flatM o f ≫ flatM o g := rfl

/-- Flattening maps commutes with adjoints. -/
theorem flatM_adjoint {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : Y ⟶ Y') :
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (flatM o f) =
      flatM o ((DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))).adjoint f) := rfl

/-- Flattening commutes with scalar multiplication. -/
theorem flatM_smul {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (c : ℂ) (f : Y ⟶ Y') :
    flatM o (c • f) = c • flatM o f := rfl

/-- **The flattening keeps the tensor products.** -/
theorem flatR_tensor (Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatR o (Y ⊗ Y') = flatR o Y ⊗ flatR o Y' := rfl

/-- Flattening preserves left whiskering. -/
theorem flatM_whiskerLeft (Y : TargetRanges (Corner.dagger (d := d) (o := o))) {Y₁ Y₂ : TargetRanges
    (Corner.dagger (d := d) (o := o))} (f : Y₁ ⟶ Y₂) : flatM o (Y ◁ f) = flatR o Y ◁ flatM o f := rfl

/-- Flattening preserves right whiskering. -/
theorem flatM_whiskerRight {Y₁ Y₂ : TargetRanges (Corner.dagger (d := d) (o := o))} (f : Y₁ ⟶ Y₂)
    (Y : TargetRanges (Corner.dagger (d := d) (o := o))) : flatM o (f ▷ Y) = flatM o f ▷ flatR o Y := rfl

/-- Flattening sends associators to the flattened associators. -/
theorem flatM_associator (Y₁ Y₂ Y₃ : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatM o (α_ Y₁ Y₂ Y₃).hom = (α_ (flatR o Y₁) (flatR o Y₂) (flatR o Y₃)).hom := rfl

/-- Flattening sends inverse associators to the flattened inverse associators. -/
theorem flatM_associator_inv (Y₁ Y₂ Y₃ : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatM o (α_ Y₁ Y₂ Y₃).inv = (α_ (flatR o Y₁) (flatR o Y₂) (flatR o Y₃)).inv := rfl

/-! ### The unit of the corner in the unit -/

variable (o) in
/-- **The inclusion of the flattened unit of the ranges of the corner into the unit.** -/
def flatUnitι : flatR o (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o)))) ⟶ 𝟙_ (TargetRanges (symDagger d o)) :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (unitι (d := d) o), ObjectProperty.hom_ext _ (by
    change 𝟙 _ ≫ unitι (d := d) o ≫ 𝟙 _ = unitι o
    rw [Category.id_comp, Category.comp_id])⟩

variable (o) in
/-- **The projection of the unit onto the flattened unit of the ranges of the corner.** -/
def flatUnitπ : 𝟙_ (TargetRanges (symDagger d o)) ⟶ flatR o (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o)))) :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk ((DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o)),
    ObjectProperty.hom_ext _ (by
      change 𝟙 _ ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o) ≫ 𝟙 _ =
        (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)
      rw [Category.id_comp, Category.comp_id])⟩

/-- The flat unit inclusion followed by the flat unit projection is the identity. -/
theorem flatUnitι_π : flatUnitι o ≫ flatUnitπ o = 𝟙 (flatR o (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o))))) :=
  flatM_ext (unitι_iso (d := d) (o := o))

/-- The projection of the unit followed by the inclusion is `o` on the unit. -/
theorem flatUnitπ_ι : (flatUnitπ o ≫ flatUnitι o).hom.f.hom = unitK d o :=
  unitι_proj (d := d) (o := o)

/-- The adjoint of the flat unit inclusion is the flat unit projection. -/
theorem flatUnitι_adjoint :
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (flatUnitι o) = flatUnitπ o := rfl

/-- The adjoint of the flat unit projection is the flat unit inclusion. -/
theorem flatUnitπ_adjoint :
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (flatUnitπ o) = flatUnitι o :=
  flatM_ext ((DaggerKaroubi.monoidalDagger d).adjoint_adjoint (unitι (d := d) o))

/-- **The unitors of the corner flatten to the unitors after the inclusion of the unit.** -/
theorem flatM_leftUnitor (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatM o (λ_ Y).hom = flatUnitι o ▷ flatR o Y ≫ (λ_ (flatR o Y)).hom := by
  apply flatM_ext
  have hp : Y.obj.p.hom ≫ Y.obj.p.hom = Y.obj.p.hom := congrArg (fun f => f.hom) Y.obj.idem
  change (𝟙 _ ⊗ₘ Y.obj.p.hom) ≫ (λ_ Y.obj.X).hom.hom =
    (unitι (d := d) o ⊗ₘ Y.obj.p.hom) ≫ (𝟙 _ ⊗ₘ Y.obj.p.hom) ≫ (λ_ Y.obj.X.obj).hom
  rw [corner_leftUnitor, ← Category.assoc, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, hp, Category.id_comp, Category.comp_id, Category.comp_id]

/-- Flattening sends the right unitor to the flattened right unitor. -/
theorem flatM_rightUnitor (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatM o (ρ_ Y).hom = flatR o Y ◁ flatUnitι o ≫ (ρ_ (flatR o Y)).hom := by
  apply flatM_ext
  have hp : Y.obj.p.hom ≫ Y.obj.p.hom = Y.obj.p.hom := congrArg (fun f => f.hom) Y.obj.idem
  change (Y.obj.p.hom ⊗ₘ 𝟙 _) ≫ (ρ_ Y.obj.X).hom.hom =
    (Y.obj.p.hom ⊗ₘ unitι (d := d) o) ≫ (Y.obj.p.hom ⊗ₘ 𝟙 _) ≫ (ρ_ Y.obj.X.obj).hom
  rw [corner_rightUnitor, ← Category.assoc, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, hp, Category.id_comp, Category.comp_id, Category.comp_id]

/-- Flattening sends the inverse left unitor to the flattened inverse left unitor. -/
theorem flatM_leftUnitor_inv (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatM o (λ_ Y).inv = (λ_ (flatR o Y)).inv ≫ flatUnitπ o ▷ flatR o Y := by
  apply flatM_ext
  have hp : Y.obj.p.hom ≫ Y.obj.p.hom = Y.obj.p.hom := congrArg (fun f => f.hom) Y.obj.idem
  change Y.obj.p.hom ≫ (λ_ Y.obj.X).inv.hom = (Y.obj.p.hom ≫ (λ_ Y.obj.X.obj).inv) ≫
    ((DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o) ⊗ₘ Y.obj.p.hom)
  rw [corner_leftUnitor_inv', tensorHom_def']
  simp only [Category.assoc]
  rw [← Category.assoc (λ_ Y.obj.X.obj).inv, ← leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc Y.obj.p.hom Y.obj.p.hom, hp]

/-- Flattening an inverse right unitor is the inverse right unitor followed by the unit projection. -/
theorem flatM_rightUnitor_inv (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatM o (ρ_ Y).inv = (ρ_ (flatR o Y)).inv ≫ flatR o Y ◁ flatUnitπ o := by
  apply flatM_ext
  have hp : Y.obj.p.hom ≫ Y.obj.p.hom = Y.obj.p.hom := congrArg (fun f => f.hom) Y.obj.idem
  change Y.obj.p.hom ≫ (ρ_ Y.obj.X).inv.hom = (Y.obj.p.hom ≫ (ρ_ Y.obj.X.obj).inv) ≫
    (Y.obj.p.hom ⊗ₘ (DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o))
  rw [corner_rightUnitor_inv', tensorHom_def]
  simp only [Category.assoc]
  rw [← Category.assoc (ρ_ Y.obj.X.obj).inv, ← rightUnitor_inv_naturality, Category.assoc,
    ← Category.assoc Y.obj.p.hom Y.obj.p.hom, hp]

/-! ### The unit acts trivially on the flattened ranges -/

/-- `o` from the right before the right unitor of a range of the corner. -/
theorem whiskerLeft_unitK_rightUnitor {X : TargetRanges d} (h : Absorbs d o X) :
    X ◁ unitK d o ≫ (ρ_ X).hom = (ρ_ X).hom := by
  have e := ract_absorbs h
  unfold ract at e
  calc X ◁ unitK d o ≫ (ρ_ X).hom = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ X ◁ unitK d o ≫ (ρ_ X).hom) := by
        simp only [Iso.hom_inv_id_assoc]
    _ = (ρ_ X).hom := by rw [e, Category.comp_id]

/-- `o` from the left after the inverse left unitor of a range of the corner. -/
theorem leftUnitor_inv_whiskerRight_unitK {X : TargetRanges d} (h : Absorbs d o X) :
    (λ_ X).inv ≫ unitK d o ▷ X = (λ_ X).inv := by
  have e := lact_absorbs h
  unfold lact at e
  calc (λ_ X).inv ≫ unitK d o ▷ X = ((λ_ X).inv ≫ unitK d o ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (λ_ X).inv := by rw [e, Category.id_comp]

/-- **The unit acts trivially on a flattened range from the right.** -/
theorem flatR_unit_right (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatR o Y ◁ (flatUnitπ o ≫ flatUnitι o) ≫ (ρ_ (flatR o Y)).hom = (ρ_ (flatR o Y)).hom := by
  apply flatM_ext
  have hp : Y.obj.p.hom ≫ Y.obj.p.hom = Y.obj.p.hom := congrArg (fun f => f.hom) Y.obj.idem
  change (Y.obj.p.hom ⊗ₘ ((DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o) ≫ unitι o)) ≫
      (Y.obj.p.hom ⊗ₘ 𝟙 _) ≫ (ρ_ Y.obj.X.obj).hom = (Y.obj.p.hom ⊗ₘ 𝟙 _) ≫ (ρ_ Y.obj.X.obj).hom
  rw [unitι_proj, ← Category.assoc, tensorHom_comp_tensorHom, hp, Category.comp_id, tensorHom_def,
    Category.assoc, whiskerLeft_unitK_rightUnitor Y.obj.X.property, tensorHom_id]

/-- **The unit acts trivially on a flattened range from the left.** -/
theorem flatR_unit_left (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    (λ_ (flatR o Y)).inv ≫ (flatUnitπ o ≫ flatUnitι o) ▷ flatR o Y = (λ_ (flatR o Y)).inv := by
  apply flatM_ext
  have hp : Y.obj.p.hom ≫ Y.obj.p.hom = Y.obj.p.hom := congrArg (fun f => f.hom) Y.obj.idem
  change (Y.obj.p.hom ≫ (λ_ Y.obj.X.obj).inv) ≫
      (((DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o) ≫ unitι o) ⊗ₘ Y.obj.p.hom) =
    Y.obj.p.hom ≫ (λ_ Y.obj.X.obj).inv
  rw [unitι_proj, tensorHom_def']
  simp only [Category.assoc]
  rw [← Category.assoc (λ_ Y.obj.X.obj).inv, ← leftUnitor_inv_naturality, Category.assoc,
    leftUnitor_inv_whiskerRight_unitK Y.obj.X.property, ← Category.assoc, hp]

/-- The flattened unit projection is self-adjoint. -/
theorem flatUnit_adjoint :
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (flatUnitπ o ≫ flatUnitι o) = flatUnitπ o ≫ flatUnitι o := by
  rw [(DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_comp, flatUnitι_adjoint, flatUnitπ_adjoint]

/-- The unit acts trivially on a flattened range from the left, before the left unitor. -/
theorem flatR_unit_left' (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    (flatUnitπ o ≫ flatUnitι o) ▷ flatR o Y ≫ (λ_ (flatR o Y)).hom = (λ_ (flatR o Y)).hom := by
  have h := congrArg (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (flatR_unit_left (o := o) Y)
  rwa [(DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_comp,
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_whiskerRight, flatUnit_adjoint,
    ← (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_leftUnitor,
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_adjoint] at h

/-- The unit acts trivially on a flattened range from the right, after the inverse right unitor. -/
theorem flatR_unit_right' (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    (ρ_ (flatR o Y)).inv ≫ flatR o Y ◁ (flatUnitπ o ≫ flatUnitι o) = (ρ_ (flatR o Y)).inv := by
  have h := congrArg (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (flatR_unit_right (o := o) Y)
  rwa [(DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_comp,
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_whiskerLeft, flatUnit_adjoint,
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_rightUnitor] at h

/-! ### Conjugate pairs -/

variable (o) in
/-- **A conjugate pair of the corner, flattened**: its cups through the projection of the unit. -/
def flatPair {X : TargetRanges (Corner.dagger (d := d) (o := o))}
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) X) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d o)) (flatR o X) where
  dual := flatR o P.dual
  s := flatUnitπ o ≫ flatM o P.s
  r := flatUnitπ o ≫ flatM o P.r
  zig := by
    have key := congrArg (flatM o) P.zig
    simp only [flatM_comp, flatM_whiskerLeft, flatM_whiskerRight, flatM_associator_inv, flatM_rightUnitor,
      flatM_leftUnitor_inv] at key
    rw [MonoidalCategory.whiskerLeft_comp, (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_comp]
    erw [flatM_adjoint]
    rw [flatUnitπ_adjoint, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc] at key ⊢
    rw [← Category.assoc ((α_ _ _ _).inv), ← Category.assoc (flatR o P.dual ◁ flatM o P.s)]
    erw [key]
    simp only [Category.assoc]
    rw [← Category.assoc (flatR o P.dual ◁ flatUnitπ o), ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      flatR_unit_right, ← MonoidalCategory.comp_whiskerRight, flatR_unit_left]
  zag := by
    have key := congrArg (flatM o) P.zag
    simp only [flatM_comp, flatM_whiskerLeft, flatM_whiskerRight, flatM_associator, flatM_leftUnitor,
      flatM_rightUnitor_inv] at key
    rw [MonoidalCategory.comp_whiskerRight, (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint_comp]
    erw [flatM_adjoint]
    rw [flatUnitπ_adjoint, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc] at key ⊢
    rw [← Category.assoc ((α_ _ _ _).hom), ← Category.assoc (flatM o P.s ▷ flatR o X)]
    erw [key]
    simp only [Category.assoc]
    rw [← Category.assoc (flatUnitπ o ▷ flatR o X), ← MonoidalCategory.comp_whiskerRight, ← Category.assoc,
      flatR_unit_left', ← MonoidalCategory.whiskerLeft_comp, flatR_unit_right']

end SymPlGH.Decision.Spaces.Pair
