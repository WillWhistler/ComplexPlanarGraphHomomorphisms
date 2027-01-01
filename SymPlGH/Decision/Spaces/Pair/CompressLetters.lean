module

public import SymPlGH.Decision.Spaces.Pair.CompressPair

/-!
# Compressed central letters

Lemma 43.6, the pair criterion: naturality at `o` gives `o Z = Z o` for a central object, so no intermediate
terms are lost, and its restricted passage is a half-braiding in the corner. A central letter has equal left
and right actions of `o` (`lact_eq_ract`), so the compression projection is absorbed on both sides of any map
past an object of the corner (`cproj_whiskerRight_comp`, `comp_whiskerLeft_cproj`); the restricted
half-braidings are central letters of the corner (`cmpLetters`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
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

/-- The unit projection acts as the identity on the left of every corner object. -/
theorem lact_corner (Y : Corner d o) : lact (unitK d o) Y.obj = 𝟙 _ :=
  DaggerKaroubi.underlying_injective _ (by
    change (Y.obj.obj.p ≫ (λ_ _).inv) ≫ (o ⊗ₘ Y.obj.obj.p) ≫ ((𝟙 _ ⊗ₘ Y.obj.obj.p) ≫ (λ_ _).hom) =
      Y.obj.obj.p
    rw [← Category.assoc (o ⊗ₘ Y.obj.obj.p), tensorHom_comp_tensorHom, Category.comp_id,
      Y.obj.obj.idem, Category.assoc, Y.property.1, Iso.inv_hom_id_assoc, Y.obj.obj.idem])

/-- The unit projection acts as the identity on the right of every corner object. -/
theorem ract_corner (Y : Corner d o) : ract (unitK d o) Y.obj = 𝟙 _ :=
  DaggerKaroubi.underlying_injective _ (by
    change (Y.obj.obj.p ≫ (ρ_ _).inv) ≫ (Y.obj.obj.p ⊗ₘ o) ≫ ((Y.obj.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom) =
      Y.obj.obj.p
    rw [← Category.assoc (Y.obj.obj.p ⊗ₘ o), tensorHom_comp_tensorHom, Category.comp_id,
      Y.obj.obj.idem, Category.assoc, Y.property.2, Iso.inv_hom_id_assoc, Y.obj.obj.idem])

section Central

variable {X : TargetRanges d} (hX : lact (unitK d o) X = ract (unitK d o) X)
include hX

/-- The corner projection of a central object is the left action of the unit projection. -/
theorem cproj_eq_lact : cproj o X = lact (unitK d o) X := by
  rw [cproj, ← hX, lact_idem]

/-- The corner projection of a central object is the right action of the unit projection. -/
theorem cproj_eq_ract : cproj o X = ract (unitK d o) X := by
  rw [cproj_eq_lact hX, hX]

/-- The corner projection whiskered on the right moves past a map into a range as the left unit
    action. -/
theorem cproj_whiskerRight_comp (Y : Corner d o) {Z : TargetRanges d} (g : X ⊗ Y.obj ⟶ Z) :
    cproj o X ▷ Y.obj ≫ g = g ≫ lact (unitK d o) Z := by
  rw [cproj_eq_lact hX, ← lact_tensor, lact_natural]

/-- The corner projection whiskered on the left moves past a map out of a range as the right unit
    action. -/
theorem comp_whiskerLeft_cproj (Y : Corner d o) {Z : TargetRanges d} (g : Z ⟶ Y.obj ⊗ X) :
    g ≫ Y.obj ◁ cproj o X = ract (unitK d o) Z ≫ g := by
  rw [cproj_eq_ract hX, ← ract_tensor, ract_natural]

/-- A passage past a corner object absorbs the corner projection on the left. -/
theorem cproj_whiskerRight_pass (Y : Corner d o) (g : X ⊗ Y.obj ⟶ Y.obj ⊗ X) :
    cproj o X ▷ Y.obj ≫ g = g := by
  rw [cproj_whiskerRight_comp hX, lact_tensor, lact_corner, id_whiskerRight, Category.comp_id]

/-- A passage past a corner object absorbs the corner projection on the right. -/
theorem pass_whiskerLeft_cproj (Y : Corner d o) (g : X ⊗ Y.obj ⟶ Y.obj ⊗ X) :
    g ≫ Y.obj ◁ cproj o X = g := by
  rw [comp_whiskerLeft_cproj hX, ract_tensor, ract_corner, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end Central

section Letters

variable {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

include Z in
/-- Every letter is central for the unit projection. -/
theorem letter_central (b : Λ) : lact (unitK d o) (D b) = ract (unitK d o) (D b) :=
  lact_eq_ract (unitK d o) (Z.hb b) (Z.natural b (unitK d o)) (Z.unit b)

variable (o) in
/-- The restricted half-braiding of a compressed letter. -/
def cmpHb (b : Λ) (Y : Corner d o) : cmp o (D b) ⊗ Y ⟶ Y ⊗ cmp o (D b) :=
  ObjectProperty.homMk
    (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b)))

/-- The compressed swap is natural. -/
theorem cmpHb_natural (b : Λ) {Y Y' : Corner d o} (f : Y ⟶ Y') :
    cmp o (D b) ◁ f ≫ cmpHb o Z b Y' = cmpHb o Z b Y ≫ f ▷ cmp o (D b) := by
  apply ObjectProperty.hom_ext
  change cmpRange o (D b) ◁ f.hom ≫
      (cmpι o (D b) ▷ Y'.obj ≫ Z.hb b Y'.obj ≫ Y'.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) =
    (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) ≫
      f.hom ▷ cmpRange o (D b)
  rw [whisker_exchange_assoc, reassoc_of% (Z.natural b f.hom),
    ← whisker_exchange]
  simp only [Category.assoc]

/-- The compressed swap times its adjoint is the identity. -/
theorem cmpHb_unitary' (b : Λ) (Y : Corner d o) :
    cmpHb o Z b Y ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpHb o Z b Y) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) ≫
      (DaggerKaroubi.monoidalDagger d).adjoint
        (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) =
    𝟙 (cmpRange o (D b) ⊗ Y.obj)
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]
  rw [← whiskerLeft_comp_assoc, cmpι_proj, reassoc_of% (pass_whiskerLeft_cproj (letter_central Z b) Y _),
    reassoc_of% (Z.unitary' b Y.obj), ← comp_whiskerRight, cmpι_iso, id_whiskerRight]

/-- The adjoint compressed swap times the swap is the identity. -/
theorem cmpHb_unitary (b : Λ) (Y : Corner d o) :
    (Corner.dagger (d := d) (o := o)).adjoint (cmpHb o Z b Y) ≫ cmpHb o Z b Y = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (DaggerKaroubi.monoidalDagger d).adjoint
        (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) ≫
      (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) =
    𝟙 (Y.obj ⊗ cmpRange o (D b))
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]
  rw [← comp_whiskerRight_assoc, cmpι_proj, reassoc_of% (cproj_whiskerRight_pass (letter_central Z b) Y),
    reassoc_of% (Z.unitary b Y.obj), ← whiskerLeft_comp, cmpι_iso, MonoidalCategory.whiskerLeft_id]

/-- Swapping two compressed letters twice is the identity. -/
theorem cmpHb_symm_aux (a b : Λ) :
    (cmpι o (D a) ▷ cmpRange o (D b) ≫ Z.hb a (cmpRange o (D b)) ≫
      cmpRange o (D b) ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D a))) ≫ cmpι o (D b) ▷ cmpRange o (D a) ≫
      Z.hb b (cmpRange o (D a)) ≫ cmpRange o (D a) ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b)) =
        𝟙 (cmpRange o (D a) ⊗ cmpRange o (D b)) := by
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← reassoc_of% (Z.natural a (cmpι o (D b))),
    reassoc_of% (Z.natural b ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D a)))), reassoc_of% (Z.symm a b),
    whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, cmpι_iso, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp,
    cmpι_iso, MonoidalCategory.whiskerLeft_id]

/-- The compressed swaps of two letters are inverse. -/
theorem cmpHb_symm (a b : Λ) :
    cmpHb o Z a (cmp o (D b)) ≫ cmpHb o Z b (cmp o (D a)) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  exact cmpHb_symm_aux (o := o) Z a b

/-- The compressed swap with a tensor is the swaps with each factor between associators. -/
theorem cmpHb_tensor_aux (b : Λ) (Y Y' : Corner d o) :
    cmpι o (D b) ▷ (Y.obj ⊗ Y'.obj) ≫ Z.hb b (Y.obj ⊗ Y'.obj) ≫
        (Y.obj ⊗ Y'.obj) ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b)) =
      (α_ _ _ _).inv ≫
        (cmpι o (D b) ▷ Y.obj ≫ Z.hb b Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) ▷
          Y'.obj ≫
        (α_ _ _ _).hom ≫ Y.obj ◁ (cmpι o (D b) ▷ Y'.obj ≫ Z.hb b Y'.obj ≫
          Y'.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b))) ≫ (α_ _ _ _).inv := by
  rw [Z.tensor]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, cmpι_proj,
    ← whiskerLeft_comp_assoc, cproj_whiskerRight_pass (letter_central Z b) Y',
    associator_inv_naturality_right, associator_inv_naturality_left_assoc]

/-- The inverse left unitor of the corner: the inverse left unitor of the ranges, then the projection onto the range
of `o`. -/
theorem corner_leftUnitor_inv' (X : Corner d o) :
    (λ_ X).inv.hom = (λ_ X.obj).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι (d := d) o) ▷ X.obj := by
  rw [← (Corner.dagger (d := d) (o := o)).adjoint_leftUnitor]
  change (DaggerKaroubi.monoidalDagger d).adjoint (λ_ X).hom.hom = _
  rw [corner_leftUnitor, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    MonoidalDagger.adjoint_leftUnitor]

include Z in
/-- The inverse left unitor of a corner object is the inverse left unitor followed by the adjoint
    unit inclusion. -/
theorem corner_leftUnitor_inv (X : Corner d o) :
    (λ_ X).inv.hom = (λ_ X.obj).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) ▷ X.obj :=
  corner_leftUnitor_inv' X

/-- The compressed swap with the corner unit is the unitors through the unit inclusion. -/
theorem cmpHb_unit_aux (b : Λ) :
    cmpι o (D b) ▷ (𝟙_ (Corner d o)).obj ≫ Z.hb b (𝟙_ (Corner d o)).obj ≫
        (𝟙_ (Corner d o)).obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D b)) =
      (cmpRange o (D b) ◁ unitι o ≫ (ρ_ _).hom) ≫
        ((λ_ _).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) ▷ cmpRange o (D b)) := by
  have hU : Z.hb b (𝟙_ (Corner d o)).obj =
      D b ◁ unitι o ≫ Z.hb b (𝟙_ _) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) ▷ D b := by
    rw [reassoc_of% (Z.natural b (unitι o)), ← comp_whiskerRight, unitι_iso, id_whiskerRight,
      Category.comp_id]
  rw [hU, Z.unit]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, ← whiskerLeft_comp, cmpι_iso, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

variable (o) in
/-- **The compressed letters are central letters of the corner.** -/
def cmpLetters : CentralLetters (fun b => cmp o (D b)) (Corner.dagger (d := d) (o := o)) where
  hb := cmpHb o Z
  natural b _ _ f := cmpHb_natural Z b f
  tensor b Y Y' := ObjectProperty.hom_ext _ (cmpHb_tensor_aux (o := o) Z b Y Y')
  unit b := by
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, corner_rightUnitor, corner_leftUnitor_inv Z]
    exact cmpHb_unit_aux (o := o) Z b
  unitary b Y := cmpHb_unitary Z b Y
  unitary' b Y := cmpHb_unitary' Z b Y
  symm a b := cmpHb_symm Z a b

end Letters

end SymPlGH.Decision.Spaces.Pair
