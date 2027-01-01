module

public import SymPlGH.Evaluation.Symmetric.FermionBraidingIso
public import SymPlGH.Core.IdempotentCompletionHalfBraiding
public import SymPlGH.Core.CentralRetract
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# Half-braidings on projection corners

See Lemma 17.16 (the half-braiding of the fermion of the pointed cut category, a
projection corner, natural for every morphism; the projection completions). A
half-braiding of an object of a monoidal full subcategory restricts to the subcategory
(`fullSubcategoryHalfBraiding`). In a monoidal dagger category, a retract `(i, i†)` of an object with a unitary
half-braiding along an isometry `i`, whose range projection `i† i` commutes with the half-braiding, inherits a unitary
half-braiding (`retractHalfBraiding_unitary`). The range projection of a central idempotent is central
(`rangeProjection_central`): conjugation by a unitary half-braiding preserves the adjoint, so the two candidate
projections with the range of the idempotent coincide. In the projection completion of a monoidal dagger category, the
half-braiding of an object read at its trivial corner is unitary (`cornerHalfBraiding`), and an isometry `v` from a
projection corner into the object with central range projection gives the corner a unitary half-braiding
(`isometryHalfBraiding`, `isometryHalfBraiding_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

section Restrict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]

/-- **A half-braiding restricted to a monoidal full subcategory.** -/
def fullSubcategoryHalfBraiding {X : P.FullSubcategory} (b : HalfBraiding X.obj) : HalfBraiding X where
  β U := P.isoMk (b.β U.obj)
  monoidal U U' := ObjectProperty.hom_ext _ (b.monoidal U.obj U'.obj)
  naturality f := ObjectProperty.hom_ext _ (b.naturality f.hom)

end Restrict

section Dagger

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q)

/-- **Projections with the range of an idempotent coincide**: two self-adjoint `y, y'` with `y a = y`, `a y = a`
(composition from the left) are equal. -/
theorem projection_eq_of_range {X : Q} {a y y' : X ⟶ X} (hy : d.adjoint y = y) (hy' : d.adjoint y' = y')
    (h1 : y ≫ a = y) (h2 : a ≫ y = a) (h1' : y' ≫ a = y') (h2' : a ≫ y' = a) : y = y' := by
  have e1 : y ≫ y' = y := by rw [← h1, Category.assoc, h2']
  have e2 : y' ≫ y = y' := by rw [← h1', Category.assoc, h2]
  calc y = d.adjoint y := hy.symm
    _ = d.adjoint (y ≫ y') := by rw [e1]
    _ = y' ≫ y := by rw [d.adjoint_comp, hy, hy']
    _ = y' := e2

variable {Z : Q} (b : HalfBraiding Z) (hb : ∀ U, d.adjoint (b.β U).hom = (b.β U).inv)

include hb in
/-- For a unitary half-braiding, the adjoint of the inverse at an object is the half-braiding at
    that object. -/
theorem adjoint_halfBraiding_inv (U : Q) : d.adjoint (b.β U).inv = (b.β U).hom := by
  rw [← hb, d.adjoint_adjoint]

include hb in
/-- **The range projection of a central idempotent is central**: if `a` commutes with a unitary half-braiding and
the projection `e` has the range of `a` (`e a = e`, `a e = a`), then `e` commutes with the half-braiding. -/
theorem rangeProjection_central {a e : Z ⟶ Z} (ha : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))
    (he : d.adjoint e = e) (h1 : e ≫ a = e) (h2 : a ≫ e = a) (U : Q) :
    (e ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ e) := by
  have hA : a ▷ U = (b.β U).hom ≫ (U ◁ a) ≫ (b.β U).inv := by
    rw [← reassoc_of% (ha U), Iso.hom_inv_id, Category.comp_id]
  have key : e ▷ U = (b.β U).hom ≫ (U ◁ e) ≫ (b.β U).inv := by
    apply projection_eq_of_range d (a := a ▷ U)
    · rw [d.adjoint_whiskerRight, he]
    · rw [d.adjoint_comp, d.adjoint_comp, adjoint_halfBraiding_inv d b hb, hb, d.adjoint_whiskerLeft, he,
        Category.assoc]
    · rw [← comp_whiskerRight, h1]
    · rw [← comp_whiskerRight, h2]
    · rw [hA]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, h1]
    · rw [hA]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, h2]
  rw [key]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {E : Q} (Zc : Center Q) (hZc : ∀ U, d.adjoint (Zc.2.β U).hom = (Zc.2.β U).inv) (r : Retract E Zc.1)
  (comm : ∀ U : Q, ((r.r ≫ r.i) ▷ U) ≫ (Zc.2.β U).hom = (Zc.2.β U).hom ≫ (U ◁ (r.r ≫ r.i)))

/-- The half-braiding of a retract is the retract inclusion, then the half-braiding, then the
    retraction. -/
theorem retractHalfBraiding_β (U : Q) :
    ((retractHalfBraiding Zc r comm).β U).hom = (r.i ▷ U) ≫ (Zc.2.β U).hom ≫ (U ◁ r.r) := rfl

/-- The inverse of the retracted half-braiding at an object is the inverse half-braiding conjugated
    by the retraction. -/
theorem retractHalfBraiding_β_inv (U : Q) :
    ((retractHalfBraiding Zc r comm).β U).inv = (U ◁ r.i) ≫ (Zc.2.β U).inv ≫ (r.r ▷ U) := rfl

include hZc in
/-- **The half-braiding of an isometric retract is unitary.** -/
theorem retractHalfBraiding_unitary (hr : r.r = d.adjoint r.i) (U : Q) :
    d.adjoint ((retractHalfBraiding Zc r comm).β U).hom = ((retractHalfBraiding Zc r comm).β U).inv := by
  rw [retractHalfBraiding_β, retractHalfBraiding_β_inv, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft,
    d.adjoint_whiskerRight, hZc, hr, d.adjoint_adjoint, Category.assoc]

end Dagger

section Corner

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance projectionHBKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance projectionHBKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance projectionHBKaroubiPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance projectionHBKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear
/-- The property `projectionProperty D.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
local instance projectionHBMonoidal : (projectionProperty D.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D

local notation "DK" => DaggerKaroubi D.toComplexDagger
local notation "DD" => DaggerKaroubi.monoidalDagger D

/-- The trivial corner of an object, as a projection corner. -/
def trivialCorner (Z : C) : DK := ⟨(toKaroubi C).obj Z, D.adjoint_id Z⟩

variable {Z : C} (b : HalfBraiding Z) (hb : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)

/-- **The half-braiding of an object at its trivial projection corner.** -/
def cornerHalfBraiding : HalfBraiding (trivialCorner D Z) :=
  fullSubcategoryHalfBraiding (projectionProperty D.toComplexDagger) (IdempotentCompletion.includeHalfBraiding b)

/-- The underlying half-braiding of a projection corner is the projection beside `Z` followed by
    the half-braiding. -/
theorem cornerHalfBraiding_β_f (U : DK) :
    ((cornerHalfBraiding D b).β U).hom.hom.f = (Z ◁ U.obj.p) ≫ (b.β U.obj.X).hom := by
  change (𝟙 Z ⊗ₘ U.obj.p) ≫ (b.β U.obj.X).hom = _
  rw [id_tensorHom]

include hb in
/-- **The corner half-braiding of a unitary half-braiding is unitary.** -/
theorem cornerHalfBraiding_unitary (U : DK) :
    (DD).adjoint ((cornerHalfBraiding D b).β U).hom = ((cornerHalfBraiding D b).β U).inv := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint ((𝟙 Z ⊗ₘ U.obj.p) ≫ (b.β U.obj.X).hom) = (U.obj.p ⊗ₘ 𝟙 Z) ≫ (b.β U.obj.X).inv
  rw [D.adjoint_comp, hb, id_tensorHom, tensorHom_id, D.adjoint_whiskerLeft,
    show D.adjoint U.obj.p = U.obj.p from U.property, halfBraiding_inv_naturality]

/-- The corner half-braiding as an object of the centre. -/
abbrev cornerCentral : Center DK := ⟨trivialCorner D Z, cornerHalfBraiding D b⟩

/-- **A map commuting with a half-braiding commutes with its corner half-braiding.** -/
theorem cornerHalfBraiding_central {Z' : C} {b' : HalfBraiding Z'} {g : Z ⟶ Z'}
    (hg : ∀ U, (g ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g)) (U : DK) :
    ((ObjectProperty.homMk ((toKaroubi C).map g) : trivialCorner D Z ⟶ trivialCorner D Z') ▷ U) ≫
        ((cornerHalfBraiding D b').β U).hom =
      ((cornerHalfBraiding D b).β U).hom ≫ (U ◁ (ObjectProperty.homMk ((toKaroubi C).map g) :
        trivialCorner D Z ⟶ trivialCorner D Z')) := by
  apply ObjectProperty.hom_ext
  exact IdempotentCompletion.includeCentral_passage (B := ⟨Z, b⟩) (D := ⟨Z', b'⟩) ⟨g, hg⟩ U.obj

variable {P : DaggerKaroubi D.toComplexDagger} (w : P.obj.X ⟶ Z) (hw : P.obj.p ≫ w = w)
  (hww : w ≫ D.adjoint w = P.obj.p)

/-- The isometry from a projection corner into the trivial corner. -/
def isometryHom : P ⟶ trivialCorner D Z :=
  ObjectProperty.homMk ⟨w, by
    change P.obj.p ≫ w ≫ 𝟙 Z = w
    rw [Category.comp_id, hw]⟩

include hw hww in
/-- **The isometric retract of the trivial corner onto a projection corner.** -/
def isometryRetract : Retract P (trivialCorner D Z) where
  i := isometryHom D w hw
  r := (DD).adjoint (isometryHom D w hw)
  retract := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change w ≫ D.adjoint w = P.obj.p
    exact hww

variable (he : ∀ U, ((D.adjoint w ≫ w) ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ (D.adjoint w ≫ w)))

include he in
/-- The isometry retract commutes with the half-braiding. -/
theorem isometryRetract_comm (U : DK) :
    (((isometryRetract D w hw hww).r ≫ (isometryRetract D w hw hww).i) ▷ U) ≫
        ((cornerCentral D b).2.β U).hom =
      ((cornerCentral D b).2.β U).hom ≫ (U ◁ ((isometryRetract D w hw hww).r ≫ (isometryRetract D w hw hww).i)) := by
  have e : (isometryRetract D w hw hww).r ≫ (isometryRetract D w hw hww).i =
      ObjectProperty.homMk ((toKaroubi C).map (D.adjoint w ≫ w)) :=
    ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)
  rw [e]
  exact cornerHalfBraiding_central D b (b' := b) he U

/-- **The half-braiding of a projection corner along an isometry into an object with a half-braiding**, when the
range projection of the isometry is central. -/
def isometryHalfBraiding : HalfBraiding P :=
  retractHalfBraiding (cornerCentral D b) (isometryRetract D w hw hww) (isometryRetract_comm D b w hw hww he)

include hb in
/-- **The isometric half-braiding of a projection corner is unitary.** -/
theorem isometryHalfBraiding_unitary (U : DK) :
    (DD).adjoint ((isometryHalfBraiding D b w hw hww he).β U).hom = ((isometryHalfBraiding D b w hw hww he).β U).inv :=
  retractHalfBraiding_unitary (DD) (cornerCentral D b) (cornerHalfBraiding_unitary D b hb)
    (isometryRetract D w hw hww) (isometryRetract_comm D b w hw hww he) rfl U

end Corner

end SymPlGH.Evaluation.Symmetric
