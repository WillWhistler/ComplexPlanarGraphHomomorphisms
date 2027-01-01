module

public import SymPlGH.Decision.Spaces.Pair.SymRanges
public import SymPlGH.Decision.Spaces.Pair.CornerRemainders

/-!
# The half-braidings of the flattened letters of the corner

See Lemmas 43.1 and 43.6. A range `Y` of the symmetric ranges of `o` has a part in the corner
(`partR`): its idempotent on the
compression of its symmetric range, with the projection `partπ` and the inclusion `partι`, `partι ≫ partπ = 1`. A
flattened range of the corner does not see the rest of `Y` (`whiskerLeft_partπι`, `partπι_whiskerRight`): an absorbed
range does not see the compression of a symmetric range (`whiskerLeft_cproj`, `cproj_whiskerRight`). So a
half-braiding of a range of the corner extends to the ranges of the symmetric ranges through the parts (`flatHb`).

The part of a tensor product is the tensor product of the parts (`part_tensor_iso`), the part of the unit is the
flattened unit of the corner (`part_unit_iso`) and the part of a flattened range is the range itself (`partπι_flatR`);
an arrow between flattened ranges is the flattening of an arrow of the corner (`unflat`). Hence the extended
half-braidings are natural, unitary, cabled on tensor products and trivial on the unit, and on flattened letters they
are the flattened half-braidings (`flatHb_flatR`): central letters of the corner flatten to central letters of the
symmetric ranges (`flatLetters`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Sharp

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

local notation "dR" => DaggerKaroubi.monoidalDagger d

/-! ### Compressions of symmetric ranges -/

/-- An absorbed range does not see the compression of a symmetric range on its right. -/
theorem whiskerLeft_cproj {A X : TargetRanges d} (hA : Absorbs d o A) (hX : SymRange d o X) :
    A ◁ cproj o X = 𝟙 (A ⊗ X) := by
  have hX' : lact (unitK d o) X = ract (unitK d o) X := hX
  rw [cproj, MonoidalCategory.whiskerLeft_comp, whiskerLeft_lact, ract_absorbs hA, ← hX', whiskerLeft_lact,
    ract_absorbs hA, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- An absorbed range does not see the compression of a symmetric range on its left. -/
theorem cproj_whiskerRight {X A : TargetRanges d} (hX : SymRange d o X) (hA : Absorbs d o A) :
    cproj o X ▷ A = 𝟙 (X ⊗ A) := by
  have hX' : lact (unitK d o) X = ract (unitK d o) X := hX
  rw [cproj, MonoidalCategory.comp_whiskerRight, ← whiskerLeft_lact, lact_absorbs hA, hX', ← whiskerLeft_lact,
    lact_absorbs hA, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The adjoint of the inclusion of a compression is fixed by the compression. -/
theorem cproj_cmpιa (X : TargetRanges d) : cproj o X ≫ (dR).adjoint (cmpι o X) = (dR).adjoint (cmpι o X) := by
  have h := congrArg (dR).adjoint (cmpι_cproj (o := o) X)
  rwa [(dR).adjoint_comp, cproj_adjoint] at h

/-! ### The part in the corner -/

/-- The idempotent of a range of the symmetric ranges, on its self-adjoint range. -/
abbrev rp (Y : TargetRanges (symDagger d o)) : Y.obj.X.obj ⟶ Y.obj.X.obj := Y.obj.p.hom

/-- The range projection of a symmetric range is idempotent. -/
theorem rp_idem (Y : TargetRanges (symDagger d o)) : rp Y ≫ rp Y = rp Y :=
  congrArg (fun f => f.hom) Y.obj.idem

/-- The range projection of a symmetric range is self-adjoint. -/
theorem rp_adjoint (Y : TargetRanges (symDagger d o)) : (dR).adjoint (rp Y) = rp Y :=
  congrArg (fun f => f.hom) (show (symDagger d o).adjoint Y.obj.p = Y.obj.p from Y.property)

/-- Maps of symmetric ranges are fixed by the range projections. -/
theorem rp_comm {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') : rp Y ≫ f.hom.f.hom ≫ rp Y' = f.hom.f.hom :=
  congrArg (fun g => g.hom) f.hom.comm

/-- The idempotent of the part in the corner, on the compression. -/
abbrev partP (Y : TargetRanges (symDagger d o)) : cmpRange o Y.obj.X.obj ⟶ cmpRange o Y.obj.X.obj :=
  cmpι o _ ≫ rp Y ≫ (dR).adjoint (cmpι o _)

/-- The part projection is idempotent. -/
theorem partP_idem (Y : TargetRanges (symDagger d o)) : partP Y ≫ partP Y = partP Y := by
  simp only [partP, Category.assoc]
  rw [← Category.assoc ((dR).adjoint (cmpι o _)) (cmpι o _), cmpι_proj, ← Category.assoc (rp Y) (cproj o _),
    ← cproj_natural, Category.assoc, ← Category.assoc (cmpι o _) (cproj o _), cmpι_cproj,
    ← Category.assoc (rp Y) (rp Y), rp_idem]

/-- The part projection is self-adjoint. -/
theorem partP_adjoint (Y : TargetRanges (symDagger d o)) : (dR).adjoint (partP Y) = partP Y := by
  simp only [partP, (dR).adjoint_comp, (dR).adjoint_adjoint, rp_adjoint, Category.assoc]

variable (o) in
/-- **The part in the corner of a range of the symmetric ranges**: its idempotent on the compression of its range. -/
abbrev partR (Y : TargetRanges (symDagger d o)) : TargetRanges (Corner.dagger (d := d) (o := o)) :=
  ⟨⟨cmp o Y.obj.X.obj, ObjectProperty.homMk (partP Y), ObjectProperty.hom_ext _ (partP_idem Y)⟩,
    ObjectProperty.hom_ext _ (partP_adjoint Y)⟩

/-- The part projection commutes with the compressed range projection. -/
theorem partπ_comm (Y : TargetRanges (symDagger d o)) :
    rp Y ≫ (rp Y ≫ (dR).adjoint (cmpι o _)) ≫ partP Y = rp Y ≫ (dR).adjoint (cmpι o _) := by
  simp only [partP, Category.assoc]
  rw [← Category.assoc (rp Y) (rp Y), rp_idem, ← Category.assoc ((dR).adjoint (cmpι o _)) (cmpι o _), cmpι_proj,
    ← Category.assoc (rp Y) (cproj o _), ← cproj_natural, Category.assoc, ← Category.assoc (rp Y) (rp Y), rp_idem,
    ← Category.assoc (cproj o _) (rp Y), cproj_natural, Category.assoc, cproj_cmpιa]

/-- The part inclusion commutes with the compressed range projection. -/
theorem partι_comm (Y : TargetRanges (symDagger d o)) :
    partP Y ≫ (cmpι o _ ≫ rp Y) ≫ rp Y = cmpι o _ ≫ rp Y := by
  simp only [partP, Category.assoc]
  rw [rp_idem, ← Category.assoc ((dR).adjoint (cmpι o _)) (cmpι o _), cmpι_proj, ← Category.assoc (rp Y) (cproj o _),
    ← cproj_natural, Category.assoc, rp_idem, ← Category.assoc (cmpι o _) (cproj o _), cmpι_cproj]

variable (o) in
/-- **The projection onto the part in the corner.** -/
def partπ (Y : TargetRanges (symDagger d o)) : Y ⟶ flatR o (partR o Y) :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (rp Y ≫ (dR).adjoint (cmpι o _)), ObjectProperty.hom_ext _ (partπ_comm Y)⟩

variable (o) in
/-- **The inclusion of the part in the corner.** -/
def partι (Y : TargetRanges (symDagger d o)) : flatR o (partR o Y) ⟶ Y :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (cmpι o _ ≫ rp Y), ObjectProperty.hom_ext _ (partι_comm Y)⟩

/-- The part inclusion followed by the part projection is the identity. -/
theorem partι_π (Y : TargetRanges (symDagger d o)) : partι o Y ≫ partπ o Y = 𝟙 _ := by
  apply flatM_ext
  change (cmpι o _ ≫ rp Y) ≫ (rp Y ≫ (dR).adjoint (cmpι o _)) = partP Y
  rw [Category.assoc, ← Category.assoc (rp Y) (rp Y), rp_idem]

/-- The part projection followed by the part inclusion is the corner projection times the range
    projection. -/
theorem partπι (Y : TargetRanges (symDagger d o)) :
    (partπ o Y ≫ partι o Y).hom.f.hom = cproj o _ ≫ rp Y := by
  change (rp Y ≫ (dR).adjoint (cmpι o _)) ≫ (cmpι o _ ≫ rp Y) = _
  rw [Category.assoc, ← Category.assoc ((dR).adjoint (cmpι o _)) (cmpι o _), cmpι_proj, ← Category.assoc,
    ← cproj_natural, Category.assoc, rp_idem]

/-- The adjoint part projection is the part inclusion. -/
theorem partπ_adjoint (Y : TargetRanges (symDagger d o)) :
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (partπ o Y) = partι o Y := by
  apply flatM_ext
  change (dR).adjoint (rp Y ≫ (dR).adjoint (cmpι o _)) = cmpι o _ ≫ rp Y
  rw [(dR).adjoint_comp, (dR).adjoint_adjoint, rp_adjoint]

/-- The adjoint part inclusion is the part projection. -/
theorem partι_adjoint (Y : TargetRanges (symDagger d o)) :
    (DaggerKaroubi.monoidalDagger (symDagger d o)).adjoint (partι o Y) = partπ o Y := by
  apply flatM_ext
  change (dR).adjoint (cmpι o _ ≫ rp Y) = rp Y ≫ (dR).adjoint (cmpι o _)
  rw [(dR).adjoint_comp, rp_adjoint]

/-- **A flattened range of the corner does not see the rest of a range on its right.** -/
theorem whiskerLeft_partπι (A : TargetRanges (Corner.dagger (d := d) (o := o))) (Y : TargetRanges (symDagger d o)) :
    flatR o A ◁ (partπ o Y ≫ partι o Y) = 𝟙 _ := by
  apply flatM_ext
  change A.obj.p.hom ⊗ₘ (partπ o Y ≫ partι o Y).hom.f.hom = A.obj.p.hom ⊗ₘ rp Y
  rw [partπι]
  calc A.obj.p.hom ⊗ₘ (cproj o _ ≫ rp Y) = (A.obj.p.hom ⊗ₘ cproj o _) ≫ (𝟙 _ ⊗ₘ rp Y) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
    _ = (A.obj.p.hom ▷ _) ≫ (𝟙 _ ⊗ₘ rp Y) := by
        rw [tensorHom_def A.obj.p.hom (cproj o _), whiskerLeft_cproj A.obj.X.property Y.obj.X.property,
          Category.comp_id]
    _ = A.obj.p.hom ⊗ₘ rp Y := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- **A flattened range of the corner does not see the rest of a range on its left.** -/
theorem partπι_whiskerRight (Y : TargetRanges (symDagger d o)) (A : TargetRanges (Corner.dagger (d := d) (o := o))) :
    (partπ o Y ≫ partι o Y) ▷ flatR o A = 𝟙 _ := by
  apply flatM_ext
  change (partπ o Y ≫ partι o Y).hom.f.hom ⊗ₘ A.obj.p.hom = rp Y ⊗ₘ A.obj.p.hom
  rw [partπι]
  calc (cproj o _ ≫ rp Y) ⊗ₘ A.obj.p.hom = (cproj o _ ⊗ₘ A.obj.p.hom) ≫ (rp Y ⊗ₘ 𝟙 _) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
    _ = (_ ◁ A.obj.p.hom) ≫ (rp Y ⊗ₘ 𝟙 _) := by
        rw [tensorHom_def' (cproj o _) A.obj.p.hom, cproj_whiskerRight Y.obj.X.property A.obj.X.property,
          Category.comp_id]
    _ = rp Y ⊗ₘ A.obj.p.hom := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-! ### The half-braidings through the parts -/

variable (o) in
/-- **The flattened half-braiding** of a range of the corner through a range of the corner. -/
def flatK {A : TargetRanges (Corner.dagger (d := d) (o := o))}
    (h : ∀ Y : TargetRanges (Corner.dagger (d := d) (o := o)), A ⊗ Y ⟶ Y ⊗ A)
    (Y : TargetRanges (Corner.dagger (d := d) (o := o))) : flatR o A ⊗ flatR o Y ⟶ flatR o Y ⊗ flatR o A :=
  flatM o (h Y)

variable (o) in
/-- **The half-braiding of a flattened range of the corner** through a range of the symmetric ranges: through the part
of the range in the corner. -/
def flatHb {A : TargetRanges (Corner.dagger (d := d) (o := o))}
    (h : ∀ Y : TargetRanges (Corner.dagger (d := d) (o := o)), A ⊗ Y ⟶ Y ⊗ A) (Y : TargetRanges (symDagger d o)) :
    flatR o A ⊗ Y ⟶ Y ⊗ flatR o A :=
  flatR o A ◁ partπ o Y ≫ flatK o h (partR o Y) ≫ partι o Y ▷ flatR o A

/-- Maps of symmetric ranges are fixed by the source projection. -/
theorem rp_comp {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') : rp Y ≫ f.hom.f.hom = f.hom.f.hom := by
  conv_lhs => rw [← rp_comm f]
  rw [← Category.assoc, rp_idem, rp_comm]

/-- Maps of symmetric ranges are fixed by the target projection. -/
theorem comp_rp {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') : f.hom.f.hom ≫ rp Y' = f.hom.f.hom := by
  conv_lhs => rw [← rp_comm f]
  rw [Category.assoc, Category.assoc, rp_idem, rp_comm]

/-- The part map of a map is fixed by the part projections. -/
theorem partMap_comm {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') :
    partP Y ≫ (cmpι o _ ≫ f.hom.f.hom ≫ (dR).adjoint (cmpι o _)) ≫ partP Y' =
      cmpι o _ ≫ f.hom.f.hom ≫ (dR).adjoint (cmpι o _) := by
  simp only [partP, Category.assoc]
  rw [← Category.assoc ((dR).adjoint (cmpι o Y.obj.X.obj)) (cmpι o _), cmpι_proj,
    ← Category.assoc ((dR).adjoint (cmpι o Y'.obj.X.obj)) (cmpι o _), cmpι_proj,
    ← Category.assoc (cproj o Y.obj.X.obj) f.hom.f.hom, cproj_natural, Category.assoc,
    ← Category.assoc (cproj o Y'.obj.X.obj) (cproj o _), cproj_idem,
    ← Category.assoc (cproj o Y'.obj.X.obj) (rp Y'), cproj_natural, Category.assoc,
    ← Category.assoc (rp Y) f.hom.f.hom, rp_comp, ← Category.assoc f.hom.f.hom (rp Y'), comp_rp, cproj_cmpιa]

variable (o) in
/-- **The part of an arrow of ranges of the symmetric ranges in the corner.** -/
def partMap {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') : partR o Y ⟶ partR o Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (cmpι o _ ≫ f.hom.f.hom ≫ (dR).adjoint (cmpι o _)),
    ObjectProperty.hom_ext _ (partMap_comm f)⟩

/-- Flattening the part map is the map between the part inclusion and projection. -/
theorem flatM_partMap {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') :
    flatM o (partMap o f) = partι o Y ≫ f ≫ partπ o Y' := by
  apply flatM_ext
  change cmpι o _ ≫ f.hom.f.hom ≫ (dR).adjoint (cmpι o _) =
    (cmpι o _ ≫ rp Y) ≫ f.hom.f.hom ≫ (rp Y' ≫ (dR).adjoint (cmpι o _))
  rw [Category.assoc, ← Category.assoc f.hom.f.hom (rp Y'), comp_rp, ← Category.assoc (rp Y), rp_comp]

/-- The part in the corner after an arrow. -/
theorem partι_comp_π_ι {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') :
    partι o Y ≫ f ≫ partπ o Y' ≫ partι o Y' = partι o Y ≫ f := by
  apply flatM_ext
  change (cmpι o _ ≫ rp Y) ≫ f.hom.f.hom ≫ (partπ o Y' ≫ partι o Y').hom.f.hom = (cmpι o _ ≫ rp Y) ≫ f.hom.f.hom
  rw [partπι]
  simp only [Category.assoc]
  rw [← Category.assoc f.hom.f.hom (cproj o _), ← cproj_natural, Category.assoc, comp_rp,
    ← Category.assoc (rp Y) (cproj o _), ← cproj_natural, Category.assoc,
    ← Category.assoc (cmpι o _) (cproj o _), cmpι_cproj]

/-! ### Arrows between flattened ranges -/

variable (o) in
/-- **The arrow of the corner of an arrow between flattened ranges.** -/
def unflat {X Y : TargetRanges (Corner.dagger (d := d) (o := o))} (f : flatR o X ⟶ flatR o Y) : X ⟶ Y :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk f.hom.f.hom,
    ObjectProperty.hom_ext _ (congrArg (fun g => g.hom) f.hom.comm)⟩

/-- Flattening the unflattened map gives the map. -/
theorem flatM_unflat {X Y : TargetRanges (Corner.dagger (d := d) (o := o))} (f : flatR o X ⟶ flatR o Y) :
    flatM o (unflat o f) = f :=
  flatM_ext rfl

/-! ### Parts of flattened ranges, tensor products and the unit -/

/-- The compression of a range in the corner is the identity. -/
theorem cproj_absorbs {X : TargetRanges d} (h : Absorbs d o X) : cproj o X = 𝟙 X := by
  rw [cproj, lact_absorbs h, ract_absorbs h, Category.comp_id]

/-- The part in the corner of a flattened range is all of it. -/
theorem partπι_flatR (X : TargetRanges (Corner.dagger (d := d) (o := o))) :
    partπ o (flatR o X) ≫ partι o (flatR o X) = 𝟙 _ := by
  apply flatM_ext
  rw [partπι]
  change cproj o X.obj.X.obj ≫ X.obj.p.hom = X.obj.p.hom
  rw [cproj_absorbs X.obj.X.property, Category.id_comp]

/-- The parts in the corner of the factors of a tensor product are the part of the tensor product. -/
theorem partπι_tensor (Y Y' : TargetRanges (symDagger d o)) :
    (partπ o Y ≫ partι o Y) ⊗ₘ (partπ o Y' ≫ partι o Y') = partπ o (Y ⊗ Y') ≫ partι o (Y ⊗ Y') := by
  apply flatM_ext
  change (partπ o Y ≫ partι o Y).hom.f.hom ⊗ₘ (partπ o Y' ≫ partι o Y').hom.f.hom =
    (partπ o (Y ⊗ Y') ≫ partι o (Y ⊗ Y')).hom.f.hom
  rw [partπι, partπι, partπι]
  change (cproj o _ ≫ rp Y) ⊗ₘ (cproj o _ ≫ rp Y') = cproj o (Y.obj.X.obj ⊗ Y'.obj.X.obj) ≫ (rp Y ⊗ₘ rp Y')
  rw [← tensorHom_comp_tensorHom, ← cproj_tensor_of_central_left _ Y.obj.X.property]

/-- The part in the corner of a tensor product is the tensor product of the parts. -/
theorem part_tensor_iso (Y Y' : TargetRanges (symDagger d o)) :
    (partι o (Y ⊗ Y') ≫ (partπ o Y ⊗ₘ partπ o Y')) ≫ ((partι o Y ⊗ₘ partι o Y') ≫ partπ o (Y ⊗ Y')) = 𝟙 _ := by
  rw [Category.assoc, ← Category.assoc (partπ o Y ⊗ₘ partπ o Y'), tensorHom_comp_tensorHom, partπι_tensor,
    ← Category.assoc, ← Category.assoc, partι_π, Category.id_comp, partι_π]

/-- The inclusion of the part of the unit in the corner is fixed by `o`. -/
theorem partι_unitK :
    partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ (flatUnitπ o ≫ flatUnitι o) =
      partι o (𝟙_ (TargetRanges (symDagger d o))) := by
  apply flatM_ext
  change (partι o (𝟙_ (TargetRanges (symDagger d o)))).hom.f.hom ≫ (flatUnitπ o ≫ flatUnitι o).hom.f.hom =
    (partι o (𝟙_ (TargetRanges (symDagger d o)))).hom.f.hom
  rw [flatUnitπ_ι]
  change (cmpι o (𝟙_ (TargetRanges d)) ≫ 𝟙 _) ≫ unitK d o = cmpι o (𝟙_ (TargetRanges d)) ≫ 𝟙 _
  rw [Category.comp_id, ← lact_unit (unitK d o), cmpι_lact]

/-- The part of the unit in the corner is the flattened unit of the corner. -/
theorem part_unit_iso :
    (partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ flatUnitπ o) ≫
      (flatUnitι o ≫ partπ o (𝟙_ (TargetRanges (symDagger d o)))) = 𝟙 _ := by
  rw [Category.assoc, ← Category.assoc (flatUnitπ o), ← Category.assoc, partι_unitK, partι_π]

/-! ### The half-braidings of the flattened letters -/

section Cable

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- A half-braiding cabled through two factors and conjugated by parts of both: the cable of the conjugated
half-braidings. -/
theorem cable_parts {A Y Y' P P' : M} (π : Y ⟶ P) (ι : P ⟶ Y) (π' : Y' ⟶ P') (ι' : P' ⟶ Y')
    (k : A ⊗ P ⟶ P ⊗ A) (k' : A ⊗ P' ⟶ P' ⊗ A) :
    A ◁ (π ⊗ₘ π') ≫ (α_ A P P').inv ≫ k ▷ P' ≫ (α_ P A P').hom ≫ P ◁ k' ≫ (α_ P P' A).inv ≫ (ι ⊗ₘ ι') ▷ A =
      (α_ A Y Y').inv ≫ (A ◁ π ≫ k ≫ ι ▷ A) ▷ Y' ≫ (α_ Y A Y').hom ≫ Y ◁ (A ◁ π' ≫ k' ≫ ι' ▷ A) ≫
        (α_ Y Y' A).inv := by
  rw [tensorHom_def π π', tensorHom_def ι ι']
  calc _ = 𝟙 _ ⊗≫ A ◁ π ▷ Y' ⊗≫ ((A ⊗ P) ◁ π' ≫ k ▷ P') ⊗≫ P ◁ k' ⊗≫ ι ▷ P' ▷ A ⊗≫ Y ◁ ι' ▷ A ⊗≫
        𝟙 ((Y ⊗ Y') ⊗ A) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ π ▷ Y' ⊗≫ k ▷ Y' ⊗≫ (P ◁ (A ◁ π' ≫ k') ≫ ι ▷ (P' ⊗ A)) ⊗≫ Y ◁ ι' ▷ A ⊗≫
        𝟙 ((Y ⊗ Y') ⊗ A) := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ π ▷ Y' ⊗≫ k ▷ Y' ⊗≫ (ι ▷ (A ⊗ Y') ≫ Y ◁ (A ◁ π' ≫ k')) ⊗≫ Y ◁ ι' ▷ A ⊗≫
        𝟙 ((Y ⊗ Y') ⊗ A) := by rw [whisker_exchange]
    _ = _ := by monoidal

end Cable

section Hb

local notation "dE" => DaggerKaroubi.monoidalDagger (symDagger d o)
local notation "dC" => DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))

variable {A : TargetRanges (Corner.dagger (d := d) (o := o))}
  {h : ∀ Y : TargetRanges (Corner.dagger (d := d) (o := o)), A ⊗ Y ⟶ Y ⊗ A}

/-- The flattened half-braiding of a coisometric half-braiding is a coisometry. -/
theorem flatK_unitary (hu : ∀ Y, (dC).adjoint (h Y) ≫ h Y = 𝟙 _) (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    (dE).adjoint (flatK o h Y) ≫ flatK o h Y = 𝟙 _ :=
  congrArg (flatM o) (hu Y)

/-- The flattened half-braiding is an isometry. -/
theorem flatK_unitary' (hu : ∀ Y, h Y ≫ (dC).adjoint (h Y) = 𝟙 _)
    (Y : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatK o h Y ≫ (dE).adjoint (flatK o h Y) = 𝟙 _ :=
  congrArg (flatM o) (hu Y)

/-- The flattened half-braiding is natural. -/
theorem flatK_natural (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A)
    {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y') :
    flatR o A ◁ flatM o g ≫ flatK o h Y' = flatK o h Y ≫ flatM o g ▷ flatR o A :=
  congrArg (flatM o) (hn g)

/-- The flattened half-braiding through a tensor product of ranges of the corner, after a flattened arrow. -/
theorem flatK_natural_tensor (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A)
    (ht : ∀ Y Y' : TargetRanges (Corner.dagger (d := d) (o := o)),
      h (Y ⊗ Y') = (α_ _ _ _).inv ≫ h Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ h Y' ≫ (α_ _ _ _).inv)
    {Q P P' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : flatR o Q ⟶ flatR o P ⊗ flatR o P') :
    flatR o A ◁ f ≫ (α_ _ _ _).inv ≫ flatK o h P ▷ flatR o P' ≫ (α_ _ _ _).hom ≫ flatR o P ◁ flatK o h P' ≫
      (α_ _ _ _).inv = flatK o h Q ≫ f ▷ flatR o A := by
  have e := congrArg (flatM o) (hn (unflat o (Y := P ⊗ P') f))
  rw [ht] at e
  simp only [flatM_comp, flatM_whiskerLeft, flatM_whiskerRight, flatM_associator, flatM_associator_inv] at e
  exact e

/-- The flattened half-braiding through the unit of the ranges of the corner, after a flattened arrow. -/
theorem flatK_natural_unit (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A)
    (h1 : h (𝟙_ _) = (ρ_ A).hom ≫ (λ_ A).inv) {Q : TargetRanges (Corner.dagger (d := d) (o := o))}
    (f : flatR o Q ⟶ flatR o (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o))))) :
    flatR o A ◁ f ≫ flatR o A ◁ flatUnitι o ≫ (ρ_ (flatR o A)).hom ≫ (λ_ (flatR o A)).inv ≫
      flatUnitπ o ▷ flatR o A = flatK o h Q ≫ f ▷ flatR o A := by
  have e := congrArg (flatM o) (hn (unflat o f))
  rw [h1] at e
  simp only [flatM_comp, flatM_whiskerLeft, flatM_whiskerRight, flatM_rightUnitor, flatM_leftUnitor_inv,
    Category.assoc] at e
  exact e

/-- The adjoint of the flattened half-braiding at a symmetric range is the adjoint at its part. -/
theorem flatHb_adjoint (Y : TargetRanges (symDagger d o)) :
    (dE).adjoint (flatHb o h Y) =
      partπ o Y ▷ flatR o A ≫ (dE).adjoint (flatK o h (partR o Y)) ≫ flatR o A ◁ partι o Y := by
  unfold flatHb
  rw [(dE).adjoint_comp, (dE).adjoint_comp, (dE).adjoint_whiskerLeft, (dE).adjoint_whiskerRight, partπ_adjoint,
    partι_adjoint, Category.assoc]

/-- The flattened half-braiding at symmetric ranges is a coisometry when the half-braiding is. -/
theorem flatHb_unitary (hu : ∀ Y, (dC).adjoint (h Y) ≫ h Y = 𝟙 _) (Y : TargetRanges (symDagger d o)) :
    (dE).adjoint (flatHb o h Y) ≫ flatHb o h Y = 𝟙 _ := by
  rw [flatHb_adjoint]
  unfold flatHb
  simp only [Category.assoc]
  rw [← Category.assoc (flatR o A ◁ partι o Y) (flatR o A ◁ partπ o Y), ← MonoidalCategory.whiskerLeft_comp,
    partι_π, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc ((dE).adjoint _),
    flatK_unitary hu, Category.id_comp, ← MonoidalCategory.comp_whiskerRight, partπι_whiskerRight]

/-- The flattened half-braiding at symmetric ranges is an isometry. -/
theorem flatHb_unitary' (hu : ∀ Y, h Y ≫ (dC).adjoint (h Y) = 𝟙 _) (Y : TargetRanges (symDagger d o)) :
    flatHb o h Y ≫ (dE).adjoint (flatHb o h Y) = 𝟙 _ := by
  rw [flatHb_adjoint]
  unfold flatHb
  simp only [Category.assoc]
  rw [← Category.assoc (partι o Y ▷ flatR o A) (partπ o Y ▷ flatR o A), ← MonoidalCategory.comp_whiskerRight,
    partι_π, MonoidalCategory.id_whiskerRight, Category.id_comp, ← Category.assoc (flatK o h _),
    flatK_unitary' hu, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_partπι]

/-- The flattened half-braiding at symmetric ranges is natural. -/
theorem flatHb_natural (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A)
    {Y Y' : TargetRanges (symDagger d o)} (f : Y ⟶ Y') :
    flatR o A ◁ f ≫ flatHb o h Y' = flatHb o h Y ≫ f ▷ flatR o A := by
  have e1 : flatR o A ◁ f ≫ flatR o A ◁ partπ o Y' =
      flatR o A ◁ partπ o Y ≫ flatR o A ◁ flatM o (partMap o f) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, flatM_partMap,
      ← Category.id_comp (flatR o A ◁ (f ≫ partπ o Y')), ← whiskerLeft_partπι A Y,
      ← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  have e3 : flatM o (partMap o f) ≫ partι o Y' = partι o Y ≫ f := by
    rw [flatM_partMap, Category.assoc, Category.assoc, partι_comp_π_ι]
  unfold flatHb
  rw [← Category.assoc, e1, Category.assoc, ← Category.assoc (flatR o A ◁ flatM o (partMap o f)),
    flatK_natural hn, Category.assoc, ← MonoidalCategory.comp_whiskerRight, e3,
    MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]

/-- **The half-braiding through a flattened range** is the flattened half-braiding. -/
theorem flatHb_flatR (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A) (X : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatHb o h (flatR o X) = flatK o h X := by
  have e := flatK_natural hn (unflat o (partι o (flatR o X)))
  rw [flatM_unflat] at e
  unfold flatHb
  rw [← e, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, partπι_flatR, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The half-braiding through a tensor product** is cabled from the half-braidings through the factors. -/
theorem flatHb_tensor (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A)
    (ht : ∀ Y Y' : TargetRanges (Corner.dagger (d := d) (o := o)),
      h (Y ⊗ Y') = (α_ _ _ _).inv ≫ h Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ h Y' ≫ (α_ _ _ _).inv)
    (Y Y' : TargetRanges (symDagger d o)) :
    flatHb o h (Y ⊗ Y') =
      (α_ _ _ _).inv ≫ flatHb o h Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ flatHb o h Y' ≫ (α_ _ _ _).inv := by
  have key := flatK_natural_tensor hn ht (partι o (Y ⊗ Y') ≫ (partπ o Y ⊗ₘ partπ o Y'))
  have e1 : flatK o h (partR o (Y ⊗ Y')) = flatR o A ◁ (partι o (Y ⊗ Y') ≫ (partπ o Y ⊗ₘ partπ o Y')) ≫
      (α_ _ _ _).inv ≫ flatK o h (partR o Y) ▷ flatR o (partR o Y') ≫ (α_ _ _ _).hom ≫
        flatR o (partR o Y) ◁ flatK o h (partR o Y') ≫ (α_ _ _ _).inv ≫
          ((partι o Y ⊗ₘ partι o Y') ≫ partπ o (Y ⊗ Y')) ▷ flatR o A := by
    calc _ = flatK o h (partR o (Y ⊗ Y')) ≫ ((partι o (Y ⊗ Y') ≫ (partπ o Y ⊗ₘ partπ o Y')) ≫
          ((partι o Y ⊗ₘ partι o Y') ≫ partπ o (Y ⊗ Y'))) ▷ flatR o A := by
          rw [part_tensor_iso, MonoidalCategory.id_whiskerRight, Category.comp_id]
      _ = _ := by
          rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc, ← key]
          simp only [Category.assoc]
  have wl : flatR o A ◁ partπ o (Y ⊗ Y') ≫ flatR o A ◁ (partι o (Y ⊗ Y') ≫ (partπ o Y ⊗ₘ partπ o Y')) =
      flatR o A ◁ (partπ o Y ⊗ₘ partπ o Y') := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_partπι, Category.id_comp]
  have wr : ((partι o Y ⊗ₘ partι o Y') ≫ partπ o (Y ⊗ Y')) ▷ flatR o A ≫ partι o (Y ⊗ Y') ▷ flatR o A =
      (partι o Y ⊗ₘ partι o Y') ▷ flatR o A := by
    rw [← MonoidalCategory.comp_whiskerRight, Category.assoc, MonoidalCategory.comp_whiskerRight,
      partπι_whiskerRight, Category.comp_id]
  unfold flatHb
  rw [e1]
  calc _ = (flatR o A ◁ partπ o (Y ⊗ Y') ≫ flatR o A ◁ (partι o (Y ⊗ Y') ≫ (partπ o Y ⊗ₘ partπ o Y'))) ≫
        (α_ _ _ _).inv ≫ flatK o h (partR o Y) ▷ flatR o (partR o Y') ≫ (α_ _ _ _).hom ≫
          flatR o (partR o Y) ◁ flatK o h (partR o Y') ≫ (α_ _ _ _).inv ≫
            (((partι o Y ⊗ₘ partι o Y') ≫ partπ o (Y ⊗ Y')) ▷ flatR o A ≫ partι o (Y ⊗ Y') ▷ flatR o A) := by
        simp only [Category.assoc]
    _ = _ := by
        rw [wl, wr]
        exact cable_parts _ _ _ _ _ _

/-- **The half-braiding through the unit** is the composite of the unitors. -/
theorem flatHb_unit (hn : ∀ {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (g : Y ⟶ Y'),
      A ◁ g ≫ h Y' = h Y ≫ g ▷ A) (h1 : h (𝟙_ _) = (ρ_ A).hom ≫ (λ_ A).inv) :
    flatHb o h (𝟙_ (TargetRanges (symDagger d o))) = (ρ_ _).hom ≫ (λ_ _).inv := by
  have key := flatK_natural_unit hn h1 (partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ flatUnitπ o)
  have e1 : flatK o h (partR o (𝟙_ (TargetRanges (symDagger d o)))) =
      flatR o A ◁ (partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ flatUnitπ o) ≫ flatR o A ◁ flatUnitι o ≫
        (ρ_ (flatR o A)).hom ≫ (λ_ (flatR o A)).inv ≫ flatUnitπ o ▷ flatR o A ≫
          (flatUnitι o ≫ partπ o (𝟙_ (TargetRanges (symDagger d o)))) ▷ flatR o A := by
    calc _ = flatK o h (partR o (𝟙_ (TargetRanges (symDagger d o)))) ≫
          ((partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ flatUnitπ o) ≫
            (flatUnitι o ≫ partπ o (𝟙_ (TargetRanges (symDagger d o))))) ▷ flatR o A := by
          rw [part_unit_iso, MonoidalCategory.id_whiskerRight, Category.comp_id]
      _ = _ := by
          rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc, ← key]
          simp only [Category.assoc]
  have wl : flatR o A ◁ partπ o (𝟙_ (TargetRanges (symDagger d o))) ≫
      flatR o A ◁ (partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ flatUnitπ o) ≫ flatR o A ◁ flatUnitι o ≫
        (ρ_ (flatR o A)).hom = (ρ_ (flatR o A)).hom := by
    calc _ = flatR o A ◁ (partπ o (𝟙_ (TargetRanges (symDagger d o))) ≫
          partι o (𝟙_ (TargetRanges (symDagger d o)))) ≫ flatR o A ◁ (flatUnitπ o ≫ flatUnitι o) ≫
            (ρ_ (flatR o A)).hom := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by rw [whiskerLeft_partπι, Category.id_comp, flatR_unit_right]
  have wr : (λ_ (flatR o A)).inv ≫ flatUnitπ o ▷ flatR o A ≫
      (flatUnitι o ≫ partπ o (𝟙_ (TargetRanges (symDagger d o)))) ▷ flatR o A ≫
        partι o (𝟙_ (TargetRanges (symDagger d o))) ▷ flatR o A = (λ_ (flatR o A)).inv := by
    calc _ = (λ_ (flatR o A)).inv ≫ (flatUnitπ o ≫ flatUnitι o) ▷ flatR o A ≫
          (partπ o (𝟙_ (TargetRanges (symDagger d o))) ≫ partι o (𝟙_ (TargetRanges (symDagger d o)))) ▷
            flatR o A := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = _ := by rw [partπι_whiskerRight, Category.comp_id, flatR_unit_left]
  unfold flatHb
  rw [e1]
  calc _ = (flatR o A ◁ partπ o (𝟙_ (TargetRanges (symDagger d o))) ≫
        flatR o A ◁ (partι o (𝟙_ (TargetRanges (symDagger d o))) ≫ flatUnitπ o) ≫ flatR o A ◁ flatUnitι o ≫
          (ρ_ (flatR o A)).hom) ≫ ((λ_ (flatR o A)).inv ≫ flatUnitπ o ▷ flatR o A ≫
        (flatUnitι o ≫ partπ o (𝟙_ (TargetRanges (symDagger d o)))) ▷ flatR o A ≫
          partι o (𝟙_ (TargetRanges (symDagger d o))) ▷ flatR o A) := by
        simp only [Category.assoc]
    _ = _ := by rw [wl, wr]

end Hb

variable (o) in
/-- **The flattened central letters of the corner** (Lemmas 43.1 and 43.6): the half-braidings of the flattened letters
through the parts in the corner. -/
def flatLetters {Λ : Type} {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))}
    (Z : CentralLetters D (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o)))) :
    CentralLetters (fun a => flatR o (D a)) (DaggerKaroubi.monoidalDagger (symDagger d o)) where
  hb a Y := flatHb o (Z.hb a) Y
  natural a := fun f => flatHb_natural (Z.natural a) f
  tensor a Y Y' := flatHb_tensor (Z.natural a) (Z.tensor a) Y Y'
  unit a := flatHb_unit (Z.natural a) (Z.unit a)
  unitary a Y := flatHb_unitary (Z.unitary a) Y
  unitary' a Y := flatHb_unitary' (Z.unitary' a) Y
  symm a b := by
    change flatHb o (Z.hb a) (flatR o (D b)) ≫ flatHb o (Z.hb b) (flatR o (D a)) = 𝟙 _
    rw [flatHb_flatR (Z.natural a), flatHb_flatR (Z.natural b)]
    exact congrArg (flatM o) (Z.symm a b)

/-- The flattened half-braiding of a letter through a flattened range. -/
theorem flatLetters_hb {Λ : Type} {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))}
    (Z : CentralLetters D (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o)))) (a : Λ)
    (X : TargetRanges (Corner.dagger (d := d) (o := o))) :
    (flatLetters o Z).hb a (flatR o X) = flatM o (Z.hb a X) :=
  flatHb_flatR (Z.natural a) X

end SymPlGH.Decision.Spaces.Pair
