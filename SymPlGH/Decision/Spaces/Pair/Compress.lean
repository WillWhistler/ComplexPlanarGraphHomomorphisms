module

public import SymPlGH.Decision.Spaces.Pair.Corner
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Compression to a corner

Lemma 43.6, the pair criterion: for a simple unit `o` the remainder may be compressed as a whole and each
central factor separately; and Theorem 44.4, the alphabet: the two symmetric letters and each whole remainder are
restricted to `o` at both ends. A
self-adjoint range `X` is compressed to the range of the product of the left and right actions
of `o` (`cmp`), an object of the corner, with its isometric inclusion (`cmpι`). The unit of the
corner includes into the unit (`unitι`), and the unitors of the corner are those of the ranges
after this inclusion (`corner_leftUnitor`, `corner_rightUnitor`).
-/

@[expose] public section

noncomputable section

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

variable (d o) in
/-- `o` as an endomorphism of the unit of the self-adjoint ranges. -/
def unitK : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d) :=
  ObjectProperty.homMk ⟨o, by
    change 𝟙 _ ≫ o ≫ 𝟙 _ = o
    rw [Category.id_comp, Category.comp_id]⟩

/-- The unit projection is idempotent. -/
theorem unitK_idem : unitK d o ≫ unitK d o = unitK d o :=
  DaggerKaroubi.underlying_injective _ ho.out.idem

/-- The unit projection is self-adjoint. -/
theorem unitK_adjoint : (DaggerKaroubi.monoidalDagger d).adjoint (unitK d o) = unitK d o :=
  DaggerKaroubi.underlying_injective _ ho.out.sa

/-- The left action of the unit projection is self-adjoint. -/
theorem lact_adjoint (X : TargetRanges d) :
    (DaggerKaroubi.monoidalDagger d).adjoint (lact (unitK d o) X) = lact (unitK d o) X := by
  simp only [lact, (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight, unitK_adjoint, (DaggerKaroubi.monoidalDagger d).adjoint_leftUnitor,
    MonoidalDagger.adjoint_leftUnitor_inv, Category.assoc]

/-- The right action of a unit projection is self-adjoint. -/
theorem ract_adjoint (X : TargetRanges d) :
    (DaggerKaroubi.monoidalDagger d).adjoint (ract (unitK d o) X) = ract (unitK d o) X := by
  simp only [ract, (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, unitK_adjoint, (DaggerKaroubi.monoidalDagger d).adjoint_rightUnitor,
    MonoidalDagger.adjoint_rightUnitor_inv, Category.assoc]

/-- The left action of the unit projection is idempotent. -/
theorem lact_idem (X : TargetRanges d) :
    lact (unitK d o) X ≫ lact (unitK d o) X = lact (unitK d o) X := by
  rw [lact_comp, unitK_idem]

/-- The right action of the unit projection is idempotent. -/
theorem ract_idem (X : TargetRanges d) :
    ract (unitK d o) X ≫ ract (unitK d o) X = ract (unitK d o) X := by
  rw [ract_comp, unitK_idem]

variable (o) in
/-- The projection onto the part of `X` absorbed by `o` on both sides. -/
def cproj (X : TargetRanges d) : X ⟶ X := lact (unitK d o) X ≫ ract (unitK d o) X

/-- The corner projection is fixed by the left action of the unit projection. -/
theorem cproj_lact (X : TargetRanges d) : cproj o X ≫ lact (unitK d o) X = cproj o X := by
  rw [cproj, Category.assoc, ← lact_ract, ← Category.assoc, lact_idem]

/-- The corner projection is fixed by the right action of the unit projection. -/
theorem cproj_ract (X : TargetRanges d) : cproj o X ≫ ract (unitK d o) X = cproj o X := by
  rw [cproj, Category.assoc, ract_idem]

/-- The corner projection is idempotent. -/
theorem cproj_idem (X : TargetRanges d) : cproj o X ≫ cproj o X = cproj o X := by
  nth_rewrite 2 [cproj]
  rw [← Category.assoc, cproj_lact, cproj_ract]

/-- The corner projection is self-adjoint. -/
theorem cproj_adjoint (X : TargetRanges d) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cproj o X) = cproj o X := by
  rw [cproj, (DaggerKaroubi.monoidalDagger d).adjoint_comp, lact_adjoint, ract_adjoint, ← lact_ract]

/-- The corner projection is natural. -/
theorem cproj_natural {X Y : TargetRanges d} (f : X ⟶ Y) : cproj o X ≫ f = f ≫ cproj o Y := by
  rw [cproj, cproj, Category.assoc, ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- A range on which `o` acts trivially from both sides is in the corner. -/
theorem absorbs_of_lact {Y : TargetRanges d} (hl : lact (unitK d o) Y = 𝟙 Y)
    (hr : ract (unitK d o) Y = 𝟙 Y) : Absorbs d o Y := by
  have hl' : (Y.obj.p ≫ (λ_ Y.obj.X).inv) ≫ (o ⊗ₘ Y.obj.p) ≫ ((𝟙 _ ⊗ₘ Y.obj.p) ≫ (λ_ _).hom) =
      Y.obj.p := congrArg (fun f : Y ⟶ Y => f.hom.f) hl
  have hr' : (Y.obj.p ≫ (ρ_ Y.obj.X).inv) ≫ (Y.obj.p ⊗ₘ o) ≫ ((Y.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom) =
      Y.obj.p := congrArg (fun f : Y ⟶ Y => f.hom.f) hr
  have kl : (λ_ Y.obj.X).inv ≫ (o ⊗ₘ Y.obj.p) ≫ (λ_ _).hom = Y.obj.p := by
    refine Eq.trans ?_ hl'
    rw [← Category.assoc (o ⊗ₘ Y.obj.p), tensorHom_comp_tensorHom, Category.comp_id, Y.obj.idem,
      leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (_ ◁ _), ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Y.obj.idem]
  have kr : (ρ_ Y.obj.X).inv ≫ (Y.obj.p ⊗ₘ o) ≫ (ρ_ _).hom = Y.obj.p := by
    refine Eq.trans ?_ hr'
    rw [← Category.assoc (Y.obj.p ⊗ₘ o), tensorHom_comp_tensorHom, Category.comp_id, Y.obj.idem,
      rightUnitor_inv_naturality, Category.assoc, ← Category.assoc (_ ▷ _), ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp, Y.obj.idem]
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← kl]
    rw [Iso.hom_inv_id_assoc]
  · conv_rhs => rw [← kr]
    rw [Iso.hom_inv_id_assoc]

variable (o) in
/-- The part of a range absorbed by `o` on both sides. -/
def cmpRange (X : TargetRanges d) : TargetRanges d :=
  rangeOfProj d.toComplexDagger (cproj o X) (cproj_idem X) (cproj_adjoint X)

variable (o) in
/-- Its isometric inclusion. -/
def cmpι (X : TargetRanges d) : cmpRange o X ⟶ X :=
  rangeOfProjι d.toComplexDagger (cproj o X) (cproj_idem X) (cproj_adjoint X)

/-- The corner inclusion is an isometry. -/
theorem cmpι_iso (X : TargetRanges d) :
    cmpι o X ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X) = 𝟙 _ :=
  rangeOfProjι_iso _ _ _ _

/-- The corner inclusion has range the corner projection. -/
theorem cmpι_proj (X : TargetRanges d) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X) ≫ cmpι o X = cproj o X :=
  rangeOfProjι_proj _ _ _ _

/-- The corner projection fixes the corner inclusion. -/
theorem cmpι_cproj (X : TargetRanges d) : cmpι o X ≫ cproj o X = cmpι o X := by
  rw [← cmpι_proj, ← Category.assoc, cmpι_iso, Category.id_comp]

/-- The left action of the unit projection fixes the corner inclusion. -/
theorem cmpι_lact (X : TargetRanges d) : cmpι o X ≫ lact (unitK d o) X = cmpι o X := by
  rw [← cmpι_cproj, Category.assoc, cproj_lact]

/-- The right action of the unit projection fixes the corner inclusion. -/
theorem cmpι_ract (X : TargetRanges d) : cmpι o X ≫ ract (unitK d o) X = cmpι o X := by
  rw [← cmpι_cproj, Category.assoc, cproj_ract]

/-- The unit projection acts trivially on the left of a compressed range. -/
theorem lact_cmpRange (X : TargetRanges d) : lact (unitK d o) (cmpRange o X) = 𝟙 _ := by
  rw [← Category.comp_id (lact _ _), ← cmpι_iso, ← Category.assoc, lact_natural, Category.assoc,
    ← Category.assoc (cmpι o X), cmpι_lact, cmpι_iso]

/-- The unit projection acts trivially on the right of a compressed range. -/
theorem ract_cmpRange (X : TargetRanges d) : ract (unitK d o) (cmpRange o X) = 𝟙 _ := by
  rw [← Category.comp_id (ract _ _), ← cmpι_iso, ← Category.assoc, ract_natural, Category.assoc,
    ← Category.assoc (cmpι o X), cmpι_ract, cmpι_iso]

variable (o) in
/-- **The compression** of a range to the corner. -/
def cmp (X : TargetRanges d) : Corner d o :=
  ⟨cmpRange o X, absorbs_of_lact (lact_cmpRange X) (ract_cmpRange X)⟩

variable (o) in
/-- The inclusion of the unit of the corner into the unit. -/
def unitι : (𝟙_ (Corner d o)).obj ⟶ 𝟙_ (TargetRanges d) :=
  ObjectProperty.homMk ⟨o, by
    change o ≫ o ≫ 𝟙 _ = o
    rw [Category.comp_id, ho.out.idem]⟩

/-- The unit inclusion is an isometry. -/
theorem unitι_iso : unitι o ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) = 𝟙 _ :=
  DaggerKaroubi.underlying_injective _ (by
    change o ≫ d.adjoint o = o
    rw [ho.out.sa, ho.out.idem])

/-- The unit inclusion has range the unit projection. -/
theorem unitι_proj : (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) ≫ unitι o = unitK d o :=
  DaggerKaroubi.underlying_injective _ (by
    change d.adjoint o ≫ o = o
    rw [ho.out.sa, ho.out.idem])

/-- The left unitor of a corner object is the unit inclusion tensored, followed by the left unitor. -/
theorem corner_leftUnitor (X : Corner d o) :
    (λ_ X).hom.hom = unitι o ▷ X.obj ≫ (λ_ X.obj).hom :=
  DaggerKaroubi.underlying_injective _ (by
    change (o ⊗ₘ X.obj.obj.p) ≫ (λ_ _).hom = (o ⊗ₘ X.obj.obj.p) ≫ (𝟙 _ ⊗ₘ X.obj.obj.p) ≫ (λ_ _).hom
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, X.obj.obj.idem])

/-- The right unitor of a corner object is the unit inclusion tensored, followed by the right
    unitor. -/
theorem corner_rightUnitor (X : Corner d o) :
    (ρ_ X).hom.hom = X.obj ◁ unitι o ≫ (ρ_ X.obj).hom :=
  DaggerKaroubi.underlying_injective _ (by
    change (X.obj.obj.p ⊗ₘ o) ≫ (ρ_ _).hom = (X.obj.obj.p ⊗ₘ o) ≫ (X.obj.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, X.obj.obj.idem])

end SymPlGH.Decision.Spaces.Pair
