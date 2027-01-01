module

public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraidingSquare

/-!
# The half-braiding of a projection corner along an isometry onto a central summand

See Lemma 17.16. In the projection completion of a monoidal dagger category,
an isometry `w` from a projection corner onto the range of an idempotent `a` central for a unitary half-braiding
(`w a = w`, `a w† w = a`) has a central range projection, so the corner carries a unitary half-braiding
(`isometricSummandHalfBraiding`). A self-passage `-1` on `a ⊗ a` gives the self-passage `-1` of the corner
(`isometricSummandHalfBraiding_self`), and the centre condition of a square of the object passes to the square of the
corner along `w` (`isometricSummandHalfBraiding_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance isoSummandKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance isoSummandKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance isoSummandKaroubiPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance isoSummandKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear
/-- The property `projectionProperty D.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
local instance isoSummandProjectionMonoidal : (projectionProperty D.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D

local notation "DK" => DaggerKaroubi D.toComplexDagger
local notation "DD" => DaggerKaroubi.monoidalDagger D

variable {Z : C} {a : Z ⟶ Z} {b : HalfBraiding Z} (hb : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))
  {P : DaggerKaroubi D.toComplexDagger} (w : P.obj.X ⟶ Z) (hw : P.obj.p ≫ w = w) (hww : w ≫ D.adjoint w = P.obj.p)
  (hwa : w ≫ a = w) (har : a ≫ D.adjoint w ≫ w = a)

include hb hac hwa har in
/-- **The range projection of an isometry onto a central summand is central.** -/
theorem isometricSummand_range_central (U : C) :
    ((D.adjoint w ≫ w) ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ (D.adjoint w ≫ w)) :=
  rangeProjection_central D b hb hac (by rw [D.adjoint_comp, D.adjoint_adjoint])
    (by rw [Category.assoc, hwa]) har U

/-- **The half-braiding of a projection corner along an isometry onto a central summand.** -/
def isometricSummandHalfBraiding : HalfBraiding P :=
  isometryHalfBraiding D b w hw hww (isometricSummand_range_central D hb hac w hwa har)

/-- **The half-braiding of the corner along an isometry onto a central summand is unitary.** -/
theorem isometricSummandHalfBraiding_unitary (U : DK) :
    (DD).adjoint ((isometricSummandHalfBraiding D hb hac w hw hww hwa har).β U).hom =
      ((isometricSummandHalfBraiding D hb hac w hw hww hwa har).β U).inv :=
  isometryHalfBraiding_unitary D b hb w hw hww _ U

/-- **A self-passage `-1` on the summand gives the self-passage `-1` of the corner.** -/
theorem isometricSummandHalfBraiding_self (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a)) :
    ((isometricSummandHalfBraiding D hb hac w hw hww hwa har).β P).hom = -𝟙 _ := by
  refine retractHalfBraiding_self _ _
    (a := (ObjectProperty.homMk ((toKaroubi C).map a) : trivialCorner D Z ⟶ trivialCorner D Z)) ?_
    (cornerHalfBraiding_sign D b sign)
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change w ≫ a = w
  exact hwa

/-- The square of the corner carried from a square of the object along the isometry. -/
def isometricSummandSquare (e : Z ⊗ Z ⟶ 𝟙_ C) : P ⊗ P ⟶ 𝟙_ DK :=
  (isometryHom D w hw ⊗ₘ isometryHom D w hw) ≫ cornerSquare D e

/-- **The centre condition passes to the square of the corner along the isometry.** -/
theorem isometricSummandHalfBraiding_centre {e : Z ⊗ Z ⟶ 𝟙_ C} (h : CentreCondition b e) :
    CentreCondition (isometricSummandHalfBraiding D hb hac w hw hww hwa har) (isometricSummandSquare D w hw e) :=
  retractHalfBraiding_centre (cornerCentral D b) _ _ (cornerHalfBraiding_centre D b h)

variable {e : Z ⊗ Z ⟶ 𝟙_ C} {e' : 𝟙_ C ⟶ Z ⊗ Z} (he1 : e' ≫ e = 𝟙 _) (he2 : e ≫ e' = a ⊗ₘ a)

/-- The inverse of the square of the corner, carried from an inverse of the square on the summand. -/
def isometricSummandSquareInv : 𝟙_ DK ⟶ P ⊗ P :=
  (ObjectProperty.homMk ((toKaroubi C).map e' ≫ (IdempotentCompletion.includeTensorIso Z Z).inv) :
    𝟙_ DK ⟶ trivialCorner D Z ⊗ trivialCorner D Z) ≫
    ((DD).adjoint (isometryHom D w hw) ⊗ₘ (DD).adjoint (isometryHom D w hw))

/-- The underlying arrow of the inverse square of an isometric summand is the inverse square
    conjugated by the isometry. -/
theorem isometricSummandSquareInv_f :
    (isometricSummandSquareInv D w hw (e' := e')).hom.f = e' ≫ (D.adjoint w ⊗ₘ D.adjoint w) := by
  change ((toKaroubi C).map e' ≫ (IdempotentCompletion.includeTensorIso Z Z).inv).f ≫
    (D.adjoint w ⊗ₘ D.adjoint w) = _
  rw [Karoubi.comp_f, IdempotentCompletion.includeTensorIso_inv_f, toKaroubi_map_f]
  erw [Category.comp_id]

/-- The underlying arrow of the square of an isometric summand is the tensor square of the isometry
    followed by the square. -/
theorem isometricSummandSquare_f : (isometricSummandSquare D w hw e).hom.f = (w ⊗ₘ w) ≫ e := by
  change (w ⊗ₘ w) ≫ (cornerSquare D e).hom.f = _
  rw [cornerSquare_f]

include he1 he2 hwa har in
/-- The inverse square of an isometric summand followed by its square is the identity. -/
theorem isometricSummandSquareInv_comp :
    isometricSummandSquareInv D w hw (e' := e') ≫ isometricSummandSquare D w hw e = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  erw [Karoubi.comp_f, isometricSummandSquareInv_f, isometricSummandSquare_f]
  have ha' : e' ≫ (a ⊗ₘ a) = e' := by rw [← he2, ← Category.assoc, he1, Category.id_comp]
  have hae : (a ⊗ₘ a) ≫ e = e := by rw [← he2, Category.assoc, he1, Category.comp_id]
  calc (e' ≫ (D.adjoint w ⊗ₘ D.adjoint w)) ≫ (w ⊗ₘ w) ≫ e
      = e' ≫ ((D.adjoint w ≫ w) ⊗ₘ (D.adjoint w ≫ w)) ≫ e := by
        rw [Category.assoc, ← Category.assoc (D.adjoint w ⊗ₘ D.adjoint w), tensorHom_comp_tensorHom]
    _ = (e' ≫ (a ⊗ₘ a)) ≫ ((D.adjoint w ≫ w) ⊗ₘ (D.adjoint w ≫ w)) ≫ e := by rw [ha']
    _ = e' ≫ ((a ≫ D.adjoint w ≫ w) ⊗ₘ (a ≫ D.adjoint w ≫ w)) ≫ e := by
        rw [Category.assoc, ← Category.assoc (a ⊗ₘ a), tensorHom_comp_tensorHom]
    _ = 𝟙 _ := by rw [har, hae, he1]

include he1 he2 hwa hww in
/-- The square of an isometric summand followed by its inverse is the identity. -/
theorem isometricSummandSquare_comp_inv :
    isometricSummandSquare D w hw e ≫ isometricSummandSquareInv D w hw (e' := e') = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  erw [Karoubi.comp_f, isometricSummandSquareInv_f, isometricSummandSquare_f]
  calc ((w ⊗ₘ w) ≫ e) ≫ e' ≫ (D.adjoint w ⊗ₘ D.adjoint w)
      = (w ⊗ₘ w) ≫ (e ≫ e') ≫ (D.adjoint w ⊗ₘ D.adjoint w) := by simp only [Category.assoc]
    _ = (w ⊗ₘ w) ≫ (a ⊗ₘ a) ≫ (D.adjoint w ⊗ₘ D.adjoint w) := by rw [he2]
    _ = (w ≫ a ≫ D.adjoint w) ⊗ₘ (w ≫ a ≫ D.adjoint w) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    _ = P.obj.p ⊗ₘ P.obj.p := by rw [← Category.assoc w a, hwa, hww]

/-- **The square of the corner along the isometry is an isomorphism** when the square of the summand has an inverse
on the summand. -/
def isometricSummandSquareIso : P ⊗ P ≅ 𝟙_ DK where
  hom := isometricSummandSquare D w hw e
  inv := isometricSummandSquareInv D w hw (e' := e')
  hom_inv_id := isometricSummandSquare_comp_inv D w hw hww hwa he1 he2
  inv_hom_id := isometricSummandSquareInv_comp D w hw hwa har he1 he2

end SymPlGH.Evaluation.Symmetric
