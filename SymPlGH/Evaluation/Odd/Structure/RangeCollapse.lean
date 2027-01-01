module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
public import SymPlGH.Decision.Spaces.Pair.Realize
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent
public import SymPlGH.Literature.RightTensorCurl

/-!
# A vacuum of ranges written on the underlying object (Lemma 15.17)

Lemma 15.17 (a dagger `B`-bimodule `X`, with the unitary passage `c` of `B` through `X` natural for the actions,
unit and product and braided with the self-passage; the vacuum and the pieces of the host are ranges of projections of
the opened host) and Lemma 15.16 (the vacuum `B` of the symmetric family, with the symmetry restricted to it).

The converse of `RangePassage.toVacuumPassage`: a vacuum whose maps are maps of self-adjoint ranges is a
vacuum written on the underlying object, its projection the projection of the range. Every law of
`RangePassage` is the underlying identity of the law of the ranges, after the projections that the
coherence maps and the whiskerings of the ranges carry are absorbed into the maps of the vacuum, which are
supported on the range.

* `VacuumPassage.toRangePassage`, `VacuumCentre.toRangeCentre`: a vacuum is a range vacuum of its own
  object, with the identity as projection.
* `RangePassage.collapse`, `RangeCentre.collapse`: a range vacuum in the self-adjoint ranges
  `DaggerKaroubi D` of a category, on a range `Y` whose projection is the underlying map of the projection of
  the vacuum, is a range vacuum on the underlying object `Y.X`, with the underlying maps
  (`RangePassage.collapse_und_sepMorW`: the separability projection is carried).
* `VacuumCentre.realize`: the realization of the ranges of central words among the ranges of the target
  carries a vacuum with its centre projection (all its identities hold on the nose).
* `RangeCentre.toAmbient`: a range vacuum of the component category `Tc` of natural maps is a range vacuum of
  the ambient category, with the same maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric (sepMorW)
open RangeMaps

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### A vacuum as a range vacuum of its own object -/

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- **A vacuum passage as a range passage of its object**, the projection being the identity. -/
def toRangePassage : RangePassage D V.obj where
  e := 𝟙 V.obj
  e_idem := Category.id_comp _
  e_adj := D.adjoint_id _
  mul := V.mul
  mul_supp := by rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  unit := V.unit
  unit_supp := Category.comp_id _
  self := V.self.map
  self_supp := by rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  mul_assoc := V.mul_assoc
  unit_mul := V.unit_mul
  mul_unit := V.mul_unit
  special := V.special
  frobenius := V.frobenius
  self_unitary := by rw [V.self.unitary_left, tensorHom_id, id_whiskerRight]
  self_adjoint := V.self_adjoint
  self_mul := V.self_mul
  self_unit := by rw [Category.id_comp]; exact V.self_unit
  self_braid := V.self_braid

end VacuumPassage

namespace VacuumCentre

variable {D : MonoidalDagger C} (V : VacuumCentre D)

/-- **A vacuum with its centre projection as a range vacuum of its object.** -/
def toRangeCentre : RangeCentre D V.obj where
  toRangePassage := V.toRangePassage
  dB := V.dB
  dB_pos := V.dB_pos
  centre_adjoint := V.centre_adjoint
  centre_column := V.centre_column

end VacuumCentre

/-! ### Collapsing the ranges -/

namespace RangePassage

variable {D : MonoidalDagger C} {Y : DaggerKaroubi D.toComplexDagger}
  (B : RangePassage (DaggerKaroubi.monoidalDagger D) Y)

/-- The underlying map of the product. -/
abbrev cMul : Y.obj.X ⊗ Y.obj.X ⟶ Y.obj.X := DaggerKaroubi.underlying D.toComplexDagger B.mul

/-- The underlying map of the unit. -/
abbrev cUnit : 𝟙_ C ⟶ Y.obj.X := DaggerKaroubi.underlying D.toComplexDagger B.unit

/-- The underlying map of the self-passage. -/
abbrev cSelf : Y.obj.X ⊗ Y.obj.X ⟶ Y.obj.X ⊗ Y.obj.X := DaggerKaroubi.underlying D.toComplexDagger B.self

/-- The range projection is self-adjoint. -/
theorem c_proj_adj : D.adjoint Y.obj.p = Y.obj.p := Y.property

/-- The collapsed product is supported on the range on both sides. -/
theorem c_mul_supp : (Y.obj.p ⊗ₘ Y.obj.p) ≫ B.cMul ≫ Y.obj.p = B.cMul := B.mul.hom.comm

/-- The collapsed unit lands in the range. -/
theorem c_unit_supp : B.cUnit ≫ Y.obj.p = B.cUnit := by
  have h : 𝟙 (𝟙_ C) ≫ B.cUnit ≫ Y.obj.p = B.cUnit := B.unit.hom.comm
  rwa [Category.id_comp] at h

/-- The collapsed self-duality is supported on the range on both sides. -/
theorem c_self_supp : (Y.obj.p ⊗ₘ Y.obj.p) ≫ B.cSelf ≫ (Y.obj.p ⊗ₘ Y.obj.p) = B.cSelf :=
  B.self.hom.comm

/-- The collapsed product absorbs the range projection on both inputs. -/
theorem c_tensor_mul : (Y.obj.p ⊗ₘ Y.obj.p) ≫ B.cMul = B.cMul := by
  conv_lhs => rw [← B.c_mul_supp]
  rw [← Category.assoc, tensor_proj_idem Y.obj.idem, B.c_mul_supp]

/-- The collapsed product absorbs the range projection on the second input. -/
theorem c_whiskerLeft_mul : (Y.obj.X ◁ Y.obj.p) ≫ B.cMul = B.cMul :=
  whiskerLeft_proj_comp Y.obj.idem B.c_tensor_mul

/-- The collapsed product absorbs the range projection on the first input. -/
theorem c_whiskerRight_mul : (Y.obj.p ▷ Y.obj.X) ≫ B.cMul = B.cMul :=
  whiskerRight_proj_comp Y.obj.idem B.c_tensor_mul

/-- The collapsed self-duality absorbs the range projection on both inputs. -/
theorem c_tensor_self : (Y.obj.p ⊗ₘ Y.obj.p) ≫ B.cSelf = B.cSelf := by
  conv_lhs => rw [← B.c_self_supp]
  rw [← Category.assoc, tensor_proj_idem Y.obj.idem, B.c_self_supp]

/-- The collapsed self-duality lands in the tensor square of the range. -/
theorem c_self_tensor : B.cSelf ≫ (Y.obj.p ⊗ₘ Y.obj.p) = B.cSelf := by
  conv_lhs => rw [← B.c_self_supp]
  rw [Category.assoc, Category.assoc, tensor_proj_idem Y.obj.idem]
  exact B.c_self_supp

/-- The collapsed self-duality absorbs the range projection on the second input. -/
theorem c_whiskerLeft_self : (Y.obj.X ◁ Y.obj.p) ≫ B.cSelf = B.cSelf :=
  whiskerLeft_proj_comp Y.obj.idem B.c_tensor_self

/-- The collapsed self-duality absorbs the range projection on the first input. -/
theorem c_whiskerRight_self : (Y.obj.p ▷ Y.obj.X) ≫ B.cSelf = B.cSelf :=
  whiskerRight_proj_comp Y.obj.idem B.c_tensor_self

/-- The collapsed self-duality is fixed by the range projection on the second output. -/
theorem c_self_whiskerLeft : B.cSelf ≫ (Y.obj.X ◁ Y.obj.p) = B.cSelf :=
  comp_whiskerLeft_of_supp Y.obj.idem B.c_self_tensor

/-- The collapsed self-duality is fixed by the range projection on the first output. -/
theorem c_self_whiskerRight : B.cSelf ≫ (Y.obj.p ▷ Y.obj.X) = B.cSelf :=
  comp_whiskerRight_of_supp Y.obj.idem B.c_self_tensor

/-- The collapsed coproduct lands in the tensor square of the range. -/
theorem c_adjoint_mul_tensor : D.adjoint B.cMul ≫ (Y.obj.p ⊗ₘ Y.obj.p) = D.adjoint B.cMul := by
  have h := congrArg D.adjoint B.c_tensor_mul
  rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, c_proj_adj] at h
  exact h

/-- The collapsed coproduct is fixed by the range projection on the second output. -/
theorem c_adjoint_mul_whiskerLeft : D.adjoint B.cMul ≫ (Y.obj.X ◁ Y.obj.p) = D.adjoint B.cMul :=
  comp_whiskerLeft_of_supp Y.obj.idem B.c_adjoint_mul_tensor

/-- The collapsed coproduct is fixed by the range projection on the first output. -/
theorem c_adjoint_mul_whiskerRight : D.adjoint B.cMul ≫ (Y.obj.p ▷ Y.obj.X) = D.adjoint B.cMul :=
  comp_whiskerRight_of_supp Y.obj.idem B.c_adjoint_mul_tensor

/-- The projection of a triple, moved through the associator. -/
theorem c_proj3_assoc :
    ((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom =
      (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) :=
  associator_naturality _ _ _

/-- The threefold range projection commutes with the inverse associator. -/
theorem c_proj3_assoc_inv :
    (Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv =
      (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫ ((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) :=
  associator_inv_naturality _ _ _

/-! #### The laws on the underlying object -/

section Laws

variable (hp : DaggerKaroubi.underlying D.toComplexDagger B.e = Y.obj.p)
include hp

/-- The collapsed product is associative. -/
theorem c_mul_assoc : (B.cMul ▷ Y.obj.X) ≫ B.cMul =
    (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cMul) ≫ B.cMul := by
  have h : (B.cMul ⊗ₘ Y.obj.p) ≫ B.cMul =
      (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫
        (Y.obj.p ⊗ₘ B.cMul) ≫ B.cMul :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.mul_assoc
  rw [← tensor_proj_right B.cMul B.c_whiskerLeft_mul, h, c_proj3_assoc, Category.assoc,
    ← Category.assoc (Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)), tensorHom_comp_tensorHom, Y.obj.idem, B.c_tensor_mul,
    tensor_proj_left B.cMul B.c_whiskerRight_mul]

/-- The collapsed unit is a left unit, with the range projection as identity. -/
theorem c_unit_mul : (λ_ Y.obj.X).inv ≫ (B.cUnit ▷ Y.obj.X) ≫ B.cMul = Y.obj.p := by
  have h : (Y.obj.p ≫ (λ_ Y.obj.X).inv) ≫ (B.cUnit ⊗ₘ Y.obj.p) ≫ B.cMul =
      DaggerKaroubi.underlying D.toComplexDagger B.e :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.unit_mul
  rw [hp, tensor_proj_right B.cUnit B.c_whiskerLeft_mul, Category.assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, B.c_whiskerLeft_mul] at h
  exact h

/-- The collapsed unit is a right unit, with the range projection as identity. -/
theorem c_mul_unit : (ρ_ Y.obj.X).inv ≫ (Y.obj.X ◁ B.cUnit) ≫ B.cMul = Y.obj.p := by
  have h : (Y.obj.p ≫ (ρ_ Y.obj.X).inv) ≫ (Y.obj.p ⊗ₘ B.cUnit) ≫ B.cMul =
      DaggerKaroubi.underlying D.toComplexDagger B.e :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.mul_unit
  rw [hp, tensor_proj_left B.cUnit B.c_whiskerRight_mul, Category.assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, B.c_whiskerRight_mul] at h
  exact h

/-- The collapsed algebra is special: coproduct followed by product is the range projection. -/
theorem c_special : D.adjoint B.cMul ≫ B.cMul = Y.obj.p := by
  have h : D.adjoint B.cMul ≫ B.cMul = DaggerKaroubi.underlying D.toComplexDagger B.e :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.special
  rw [hp] at h
  exact h

/-- The collapsed product and coproduct satisfy the Frobenius law. -/
theorem c_frobenius : (Y.obj.X ◁ D.adjoint B.cMul) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫
    (B.cMul ▷ Y.obj.X) = B.cMul ≫ D.adjoint B.cMul := by
  have h : (Y.obj.p ⊗ₘ D.adjoint B.cMul) ≫ ((Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) ≫
      (α_ Y.obj.X Y.obj.X Y.obj.X).inv) ≫ (B.cMul ⊗ₘ Y.obj.p) = B.cMul ≫ D.adjoint B.cMul :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.frobenius
  simp only [Category.assoc] at h
  rw [← Category.assoc (Y.obj.p ⊗ₘ D.adjoint B.cMul), tensorHom_comp_tensorHom, Y.obj.idem,
    B.c_adjoint_mul_tensor, assoc_inv_absorb Y.obj.p B.c_adjoint_mul_whiskerLeft B.cMul,
    MonoidalCategory.tensorHom_def' Y.obj.p (D.adjoint B.cMul), Category.assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, B.c_whiskerRight_mul] at h
  exact h

/-- The collapsed self-duality is unitary on the tensor square of the range. -/
theorem c_self_unitary : B.cSelf ≫ D.adjoint B.cSelf = Y.obj.p ⊗ₘ Y.obj.p := by
  have h : B.cSelf ≫ D.adjoint B.cSelf = DaggerKaroubi.underlying D.toComplexDagger B.e ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger B.e :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.self_unitary
  rw [hp] at h
  exact h

omit hp in
/-- The collapsed self-duality is self-adjoint. -/
theorem c_self_adjoint : D.adjoint B.cSelf = B.cSelf :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.self_adjoint

omit hp in
/-- The underlying map of `α ≫ (A ◁ s) ≫ α⁻¹ ≫ (s ▷ A) ≫ α` on the ranges, with the projections
absorbed. -/
theorem c_cable_self :
    (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫ (Y.obj.p ⊗ₘ B.cSelf) ≫
      ((Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv) ≫ (B.cSelf ⊗ₘ Y.obj.p) ≫
        (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) =
    (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.p ⊗ₘ B.cSelf) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫
      (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) := by
  rw [c_proj3_assoc, c_proj3_assoc_inv]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Y.obj.idem, B.c_tensor_self]
  rw [reassoc_of% (assoc_inv_absorb Y.obj.p B.c_self_whiskerLeft B.cSelf)]

omit hp in
/-- The projection of the first leg before `α⁻¹ ≫ (s ▷ A)` is absorbed by `s`. -/
theorem c_first_absorb {W W' : C} (g : W' ⟶ Y.obj.X ⊗ Y.obj.X) (k : (Y.obj.X ⊗ Y.obj.X) ⊗ Y.obj.X ⟶ W) :
    (Y.obj.p ⊗ₘ g) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫ (B.cSelf ▷ Y.obj.X) ≫ k =
      (Y.obj.X ◁ g) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫ (B.cSelf ▷ Y.obj.X) ≫ k := by
  rw [MonoidalCategory.tensorHom_def' Y.obj.p g, Category.assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, B.c_whiskerRight_self]

omit hp in
/-- The projection of the first leg after `(s ▷ A) ≫ α` is absorbed by `s`. -/
theorem c_last_absorb {X W : C} (k : X ⟶ (Y.obj.X ⊗ Y.obj.X) ⊗ Y.obj.X) (g : Y.obj.X ⊗ Y.obj.X ⟶ W) :
    k ≫ (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.p ⊗ₘ g) =
      k ≫ (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ g) := by
  rw [assoc_absorb B.c_self_whiskerRight g]

/-- The collapsed self-duality is natural for the product. -/
theorem c_self_mul : (B.cMul ▷ Y.obj.X) ≫ B.cSelf =
    (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cSelf) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫
      (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cMul) := by
  have h : (B.cMul ⊗ₘ Y.obj.p) ≫ B.cSelf =
      (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫ (Y.obj.p ⊗ₘ B.cSelf) ≫
        ((Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv) ≫ (B.cSelf ⊗ₘ Y.obj.p) ≫
          (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫ (Y.obj.p ⊗ₘ B.cMul) :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.self_mul
  have hc := B.c_cable_self
  simp only [Category.assoc] at hc h
  rw [← tensor_proj_right B.cMul B.c_whiskerLeft_self, h, reassoc_of% hc, tensorHom_comp_tensorHom,
    Y.obj.idem, B.c_tensor_mul, B.c_last_absorb _ B.cMul, B.c_first_absorb B.cSelf]

/-- The collapsed self-duality passes the unit from the left factor to the right factor. -/
theorem c_self_unit : (λ_ Y.obj.X).inv ≫ (B.cUnit ▷ Y.obj.X) ≫ B.cSelf =
    Y.obj.p ≫ (ρ_ Y.obj.X).inv ≫ (Y.obj.X ◁ B.cUnit) := by
  have h : (Y.obj.p ≫ (λ_ Y.obj.X).inv) ≫ (B.cUnit ⊗ₘ Y.obj.p) ≫ B.cSelf =
      DaggerKaroubi.underlying D.toComplexDagger B.e ≫ (Y.obj.p ≫ (ρ_ Y.obj.X).inv) ≫
        (Y.obj.p ⊗ₘ B.cUnit) :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.self_unit
  rw [hp, tensor_proj_right B.cUnit B.c_whiskerLeft_self, Category.assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, B.c_whiskerLeft_self,
    MonoidalCategory.tensorHom_def Y.obj.p B.cUnit, Category.assoc, ← Category.assoc (ρ_ Y.obj.X).inv,
    ← rightUnitor_inv_naturality, Category.assoc, ← Category.assoc Y.obj.p Y.obj.p, Y.obj.idem,
    ← Category.assoc Y.obj.p Y.obj.p, Y.obj.idem] at h
  exact h

omit hp in
/-- The projection of the third leg before `α ≫ (p ⊗ s)` is absorbed by `s`, and so is the projection of
the first leg after `(s ▷ A) ≫ α`. -/
theorem c_braid_front {W : C} (k : Y.obj.X ⊗ (Y.obj.X ⊗ Y.obj.X) ⟶ W) :
    (B.cSelf ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.p ⊗ₘ B.cSelf) ≫ k =
      (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cSelf) ≫ k := by
  have h1 : (Y.obj.X ◁ (Y.obj.X ◁ Y.obj.p)) ≫ (Y.obj.p ⊗ₘ B.cSelf) = Y.obj.p ⊗ₘ B.cSelf := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, B.c_whiskerLeft_self]
  rw [MonoidalCategory.tensorHom_def B.cSelf Y.obj.p, Category.assoc, associator_naturality_right_assoc,
    reassoc_of% h1, reassoc_of% (assoc_absorb B.c_self_whiskerRight B.cSelf)]

omit hp in
/-- The projections of the outputs after the braid are absorbed by the two passages producing them. -/
theorem c_braid_back :
    (Y.obj.X ◁ B.cSelf) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫ (B.cSelf ▷ Y.obj.X) ≫
        (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) =
      (Y.obj.X ◁ B.cSelf) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫ (B.cSelf ▷ Y.obj.X) ≫
        (α_ Y.obj.X Y.obj.X Y.obj.X).hom := by
  have h1 : (B.cSelf ▷ Y.obj.X) ≫ ((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) = B.cSelf ⊗ₘ Y.obj.p := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, B.c_self_tensor, Category.id_comp]
  rw [← c_proj3_assoc, reassoc_of% h1, MonoidalCategory.tensorHom_def' B.cSelf Y.obj.p, Category.assoc,
    ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, B.c_self_whiskerLeft]

/-- The collapsed self-duality satisfies the braid relation. -/
theorem c_self_braid : (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cSelf) ≫
    (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫ (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom =
    (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cSelf) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv ≫
      (B.cSelf ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ B.cSelf) := by
  have h : (B.cSelf ⊗ₘ Y.obj.p) ≫ (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫
      (Y.obj.p ⊗ₘ B.cSelf) ≫ ((Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv) ≫
        (B.cSelf ⊗ₘ Y.obj.p) ≫ (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) =
      (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫ (Y.obj.p ⊗ₘ B.cSelf) ≫
        ((Y.obj.p ⊗ₘ (Y.obj.p ⊗ₘ Y.obj.p)) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).inv) ≫ (B.cSelf ⊗ₘ Y.obj.p) ≫
          (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫ (Y.obj.p ⊗ₘ B.cSelf) :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.self_braid
  have hc := B.c_cable_self
  simp only [Category.assoc] at hc h
  rw [hc, reassoc_of% hc, B.c_braid_front, B.c_braid_back, tensorHom_comp_tensorHom, Y.obj.idem,
    B.c_tensor_self, B.c_last_absorb _ B.cSelf, B.c_first_absorb B.cSelf] at h
  exact h

end Laws

/-- **A range vacuum of the ranges, written on the underlying object** (Lemma 15.17): on a range `Y` whose
projection is the underlying map of the projection of the vacuum, the underlying maps form a range vacuum on
`Y.X` with the projection of `Y`. -/
def collapse (hp : DaggerKaroubi.underlying D.toComplexDagger B.e = Y.obj.p) : RangePassage D Y.obj.X where
  e := Y.obj.p
  e_idem := Y.obj.idem
  e_adj := Y.property
  mul := B.cMul
  mul_supp := B.c_mul_supp
  unit := B.cUnit
  unit_supp := B.c_unit_supp
  self := B.cSelf
  self_supp := B.c_self_supp
  mul_assoc := B.c_mul_assoc hp
  unit_mul := B.c_unit_mul hp
  mul_unit := B.c_mul_unit hp
  special := B.c_special hp
  frobenius := B.c_frobenius hp
  self_unitary := B.c_self_unitary hp
  self_adjoint := B.c_self_adjoint
  self_mul := B.c_self_mul hp
  self_unit := B.c_self_unit hp
  self_braid := B.c_self_braid hp

/-- The separability projection of the collapsed vacuum is supported on the range. -/
theorem c_proj_sepMorW : Y.obj.p ≫ sepMorW D B.cMul B.cUnit B.cSelf = sepMorW D B.cMul B.cUnit B.cSelf := by
  have hs : (Y.obj.X ◁ (Y.obj.X ◁ Y.obj.p)) ≫ (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) =
      Y.obj.X ◁ (B.cSelf ≫ B.cMul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, B.c_whiskerLeft_self]
  unfold sepMorW
  calc Y.obj.p ≫ (λ_ Y.obj.X).inv ≫ ((B.cUnit ≫ D.adjoint B.cMul) ▷ Y.obj.X) ≫
        (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫ (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) ≫ B.cMul
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ Y.obj.p) ≫ ((B.cUnit ≫ D.adjoint B.cMul) ▷ Y.obj.X)) ⊗≫
          (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) ≫ B.cMul := by monoidal
    _ = 𝟙 _ ⊗≫ (((B.cUnit ≫ D.adjoint B.cMul) ▷ Y.obj.X) ≫ ((Y.obj.X ⊗ Y.obj.X) ◁ Y.obj.p)) ⊗≫
          (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) ≫ B.cMul := by rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((B.cUnit ≫ D.adjoint B.cMul) ▷ Y.obj.X) ⊗≫
          ((Y.obj.X ◁ (Y.obj.X ◁ Y.obj.p)) ≫ (Y.obj.X ◁ (B.cSelf ≫ B.cMul))) ≫ B.cMul := by monoidal
    _ = (λ_ Y.obj.X).inv ≫ ((B.cUnit ≫ D.adjoint B.cMul) ▷ Y.obj.X) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom ≫
          (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) ≫ B.cMul := by rw [hs]; monoidal

/-- **The separability projection of the ranges has the underlying map `sepMorW D m η s`.** -/
theorem collapse_und_sepMorW : DaggerKaroubi.underlying D.toComplexDagger
    (sepMorW (DaggerKaroubi.monoidalDagger D) B.mul B.unit B.self) = sepMorW D B.cMul B.cUnit B.cSelf := by
  change (Y.obj.p ≫ (λ_ Y.obj.X).inv) ≫ ((B.cUnit ≫ D.adjoint B.cMul) ⊗ₘ Y.obj.p) ≫
      (((Y.obj.p ⊗ₘ Y.obj.p) ⊗ₘ Y.obj.p) ≫ (α_ Y.obj.X Y.obj.X Y.obj.X).hom) ≫
        (Y.obj.p ⊗ₘ (B.cSelf ≫ B.cMul)) ≫ B.cMul = sepMorW D B.cMul B.cUnit B.cSelf
  have hs : (Y.obj.X ◁ (Y.obj.X ◁ Y.obj.p)) ≫ (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) =
      Y.obj.X ◁ (B.cSelf ≫ B.cMul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, B.c_whiskerLeft_self]
  have hm : (Y.obj.p ⊗ₘ (B.cSelf ≫ B.cMul)) ≫ B.cMul = (Y.obj.X ◁ (B.cSelf ≫ B.cMul)) ≫ B.cMul :=
    tensor_proj_left _ B.c_whiskerRight_mul
  simp only [Category.assoc]
  rw [hm, tensorHom_comp_tensorHom_assoc, Category.assoc B.cUnit, B.c_adjoint_mul_tensor, Y.obj.idem,
    MonoidalCategory.tensorHom_def (B.cUnit ≫ D.adjoint B.cMul) Y.obj.p, Category.assoc,
    MonoidalCategory.associator_naturality_right_assoc, reassoc_of% hs]
  exact B.c_proj_sepMorW

end RangePassage

namespace RangeCentre

variable {D : MonoidalDagger C} {Y : DaggerKaroubi D.toComplexDagger}
  (B : RangeCentre (DaggerKaroubi.monoidalDagger D) Y)
  (hp : DaggerKaroubi.underlying D.toComplexDagger B.e = Y.obj.p)

/-- The separability map of the collapsed algebra is self-adjoint. -/
theorem c_centre_adjoint : D.adjoint (sepMorW D B.cMul B.cUnit B.cSelf) = sepMorW D B.cMul B.cUnit B.cSelf := by
  have h : D.adjoint (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.mul B.unit B.self)) =
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.mul B.unit B.self) :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.centre_adjoint
  have hz := B.toRangePassage.collapse_und_sepMorW
  exact (congrArg D.adjoint hz).symm.trans (h.trans hz)

include hp in
/-- The separability map of the collapsed algebra, inserted between coproduct and product, is `1 /
    d_B` times the range projection. -/
theorem c_centre_column : D.adjoint B.cMul ≫ (Y.obj.X ◁ sepMorW D B.cMul B.cUnit B.cSelf) ≫ B.cMul =
    ((B.dB : ℂ)⁻¹) • Y.obj.p := by
  have h : D.adjoint B.cMul ≫ (Y.obj.p ⊗ₘ DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.mul B.unit B.self)) ≫ B.cMul =
      ((B.dB : ℂ)⁻¹) • DaggerKaroubi.underlying D.toComplexDagger B.e :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.centre_column
  have hz := B.toRangePassage.collapse_und_sepMorW
  have key : D.adjoint B.cMul ≫ (Y.obj.p ⊗ₘ sepMorW D B.cMul B.cUnit B.cSelf) ≫ B.cMul =
      D.adjoint B.cMul ≫ (Y.obj.X ◁ sepMorW D B.cMul B.cUnit B.cSelf) ≫ B.cMul := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (D.adjoint B.cMul),
      B.toRangePassage.c_adjoint_mul_whiskerRight]
  rw [hp] at h
  rw [← key]
  exact (congrArg (fun z : Y.obj.X ⟶ Y.obj.X => D.adjoint B.cMul ≫ (Y.obj.p ⊗ₘ z) ≫ B.cMul) hz).symm.trans h

/-- **A range vacuum with its centre projection, written on the underlying object** (Lemma 15.17). -/
def collapse : RangeCentre D Y.obj.X where
  toRangePassage := B.toRangePassage.collapse hp
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := B.c_centre_adjoint
  centre_column := B.c_centre_column hp

end RangeCentre

/-! ### Realizing the ranges of central words -/

section Realize

open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Sharp

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C']
  {Λ : Type} {Zl : Λ → C'} {d : MonoidalDagger C'} {Z : CentralLetters Zl d}

attribute [local instance] IdempotentCompletion.symmetric

/-- **The realization carries a vacuum passage** to the ranges of the target: all its identities hold on the
nose. -/
def VacuumPassage.realize (V : VacuumPassage (DaggerKaroubi.monoidalDagger (centralDagger Z))) :
    VacuumPassage (DaggerKaroubi.monoidalDagger d) where
  obj := realizeObj Z V.obj
  mul := SymPlGH.Decision.Spaces.Pair.realize V.mul
  unit := SymPlGH.Decision.Spaces.Pair.realize V.unit
  mul_assoc := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.mul_assoc
  unit_mul := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.unit_mul
  mul_unit := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.mul_unit
  special := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.special
  frobenius := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.frobenius
  self :=
    { map := SymPlGH.Decision.Spaces.Pair.realize V.self.map
      unitary_left := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.self.unitary_left
      unitary_right := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.self.unitary_right }
  self_adjoint := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.self_adjoint
  self_mul := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.self_mul
  self_unit := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.self_unit
  self_braid := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.self_braid

/-- **The realization carries a vacuum with its centre projection** to the ranges of the target. -/
def VacuumCentre.realize (V : VacuumCentre (DaggerKaroubi.monoidalDagger (centralDagger Z))) :
    VacuumCentre (DaggerKaroubi.monoidalDagger d) where
  toVacuumPassage := V.toVacuumPassage.realize
  dB := V.dB
  dB_pos := V.dB_pos
  centre_adjoint := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.centre_adjoint
  centre_column := congrArg (fun f => SymPlGH.Decision.Spaces.Pair.realize f) V.centre_column

end Realize

/-! ### From the component category to the ambient category -/

section Ambient

open SymPlGH.Decision.Spaces.Pair

variable {D : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage D} {gens : Set (NaturalCat Xs)}
  {X : NaturalComponent Xs gens}

/-- The underlying map of an arrow of `Tc`. -/
abbrev tcUnd {A A' : NaturalComponent Xs gens} (f : A ⟶ A') : A.obj.obj ⟶ A'.obj.obj := f.hom.hom

/-- **A range passage of `Tc` is a range passage of the ambient category**, with the same maps. -/
def RangePassage.toAmbient (B : RangePassage (tcDagger Xs gens) X) : RangePassage D X.obj.obj where
  e := tcUnd B.e
  e_idem := congrArg tcUnd B.e_idem
  e_adj := congrArg tcUnd B.e_adj
  mul := tcUnd B.mul
  mul_supp := congrArg tcUnd B.mul_supp
  unit := tcUnd B.unit
  unit_supp := congrArg tcUnd B.unit_supp
  self := tcUnd B.self
  self_supp := congrArg tcUnd B.self_supp
  mul_assoc := congrArg tcUnd B.mul_assoc
  unit_mul := congrArg tcUnd B.unit_mul
  mul_unit := congrArg tcUnd B.mul_unit
  special := congrArg tcUnd B.special
  frobenius := congrArg tcUnd B.frobenius
  self_unitary := congrArg tcUnd B.self_unitary
  self_adjoint := congrArg tcUnd B.self_adjoint
  self_mul := congrArg tcUnd B.self_mul
  self_unit := congrArg tcUnd B.self_unit
  self_braid := congrArg tcUnd B.self_braid

/-- **A range vacuum of `Tc` is a range vacuum of the ambient category**, with the same maps. -/
def RangeCentre.toAmbient (B : RangeCentre (tcDagger Xs gens) X) : RangeCentre D X.obj.obj where
  toRangePassage := B.toRangePassage.toAmbient
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := congrArg tcUnd B.centre_adjoint
  centre_column := congrArg tcUnd B.centre_column

end Ambient

end SymPlGH.Evaluation.Odd.Structure
