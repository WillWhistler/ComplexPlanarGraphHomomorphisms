module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerCategory
public import SymPlGH.Evaluation.Odd.Fine.CodedRepeat

/-!
# The vacuum of a cut on a component, written on the host (Lemma 15.17)

Lemma 15.17 (on every simple component of the endomorphisms of the unit the symmetric
family has a simple unit; at the matching cut, on one common unit
component, the vacuum `B` with its centre projection, one block dimension `d_B`).

* `RangePassage.ofCorner`, `RangeCentre.ofCorner`: a range vacuum of the corner of a projection of the unit is a
  range vacuum of the base on the underlying object, with the underlying maps; the projections of the ranges and
  the restricted unitors are absorbed into the maps of the vacuum, which are supported on the range
  (`RangePassage.ofCorner_sepMorW`: the separability projection is carried).
* `RangeCentre.ofNatural`: a range vacuum of the natural category of a family of detectors is a range vacuum of the
  ambient category, with the same maps.
* For the crossings of the vacua of a cut up to the closed arrows (`VacuumCrossingsCore`) and a component `o`: the
  representatives of the vacuum maps of the cut strands (`rep_cutVacMul`, …), the finite power rays of their
  diagram `G` from those of the cut of `G` (`cut_powers`), and
  `VacuumCrossingsCore.exists_cutRangeCentre`: **the vacuum of the cut on the component `o` is a range vacuum of
  the host**, with the projection, product, unit and self-passage the cuts by `o` of the vacuum maps of the cut,
  of the dimension of a `VacuumBlocksRead` of its graded blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### A range vacuum of a corner, written on the base -/

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)
open RangeMaps

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangePassage

variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Y : Corner d o}
  (B : RangePassage (Corner.dagger (d := d) (o := o)) Y)

/-- The underlying map of the projection. -/
abbrev kE : Y.obj.obj.X ⟶ Y.obj.obj.X := Corner.und B.e

/-- The underlying map of the product. -/
abbrev kMul : Y.obj.obj.X ⊗ Y.obj.obj.X ⟶ Y.obj.obj.X := Corner.und B.mul

/-- The underlying map of the unit. -/
abbrev kUnit : 𝟙_ C ⟶ Y.obj.obj.X := Corner.und B.unit

/-- The underlying map of the self-passage. -/
abbrev kSelf : Y.obj.obj.X ⊗ Y.obj.obj.X ⟶ Y.obj.obj.X ⊗ Y.obj.obj.X := Corner.und B.self

/-- The corner vacuum is fixed by the corner projection. -/
theorem k_e_proj : B.kE ≫ Y.obj.obj.p = B.kE := Corner.und_p B.e

/-- The corner multiplication absorbs the projections. -/
theorem k_tensor_mul : (Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ≫ B.kMul = B.kMul := Corner.p_und B.mul

/-- The corner multiplication absorbs the projection on the right factor. -/
theorem k_whiskerLeft_mul : (Y.obj.obj.X ◁ Y.obj.obj.p) ≫ B.kMul = B.kMul :=
  whiskerLeft_proj_comp Y.obj.obj.idem B.k_tensor_mul

/-- The corner multiplication absorbs the projection on the left factor. -/
theorem k_whiskerRight_mul : (Y.obj.obj.p ▷ Y.obj.obj.X) ≫ B.kMul = B.kMul :=
  whiskerRight_proj_comp Y.obj.obj.idem B.k_tensor_mul

/-- The corner self-crossing absorbs the projections on its source. -/
theorem k_tensor_self : (Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ≫ B.kSelf = B.kSelf := Corner.p_und B.self

/-- The corner self-crossing lands in the tensor of projections. -/
theorem k_self_tensor : B.kSelf ≫ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p) = B.kSelf := Corner.und_p B.self

/-- The corner self-crossing absorbs the projection on the second factor. -/
theorem k_whiskerLeft_self : (Y.obj.obj.X ◁ Y.obj.obj.p) ≫ B.kSelf = B.kSelf :=
  whiskerLeft_proj_comp Y.obj.obj.idem B.k_tensor_self

/-- The corner self-crossing absorbs the projection on the first factor. -/
theorem k_whiskerRight_self : (Y.obj.obj.p ▷ Y.obj.obj.X) ≫ B.kSelf = B.kSelf :=
  whiskerRight_proj_comp Y.obj.obj.idem B.k_tensor_self

/-- The corner self-crossing is fixed by the projection on its second output. -/
theorem k_self_whiskerLeft : B.kSelf ≫ (Y.obj.obj.X ◁ Y.obj.obj.p) = B.kSelf :=
  comp_whiskerLeft_of_supp Y.obj.obj.idem B.k_self_tensor

/-- The corner self-crossing is fixed by the projection on its first output. -/
theorem k_self_whiskerRight : B.kSelf ≫ (Y.obj.obj.p ▷ Y.obj.obj.X) = B.kSelf :=
  comp_whiskerRight_of_supp Y.obj.obj.idem B.k_self_tensor

/-- The adjoint corner multiplication lands in the tensor of projections. -/
theorem k_adjoint_mul_tensor : d.adjoint B.kMul ≫ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p) = d.adjoint B.kMul := by
  have h := congrArg d.adjoint B.k_tensor_mul
  rw [d.adjoint_comp, DaggerKaroubi.adjoint_tensor d,
    show d.adjoint Y.obj.obj.p = Y.obj.obj.p from Y.obj.property] at h
  exact h

/-- The adjoint corner multiplication is fixed on the second factor. -/
theorem k_adjoint_mul_whiskerLeft : d.adjoint B.kMul ≫ (Y.obj.obj.X ◁ Y.obj.obj.p) = d.adjoint B.kMul :=
  comp_whiskerLeft_of_supp Y.obj.obj.idem B.k_adjoint_mul_tensor

/-- The adjoint corner multiplication is fixed on the first factor. -/
theorem k_adjoint_mul_whiskerRight : d.adjoint B.kMul ≫ (Y.obj.obj.p ▷ Y.obj.obj.X) = d.adjoint B.kMul :=
  comp_whiskerRight_of_supp Y.obj.obj.idem B.k_adjoint_mul_tensor

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Triple tensors of `p` commute with the associator. -/
theorem k_proj3_assoc (p : Y.obj.obj.X ⟶ Y.obj.obj.X) :
    ((p ⊗ₘ p) ⊗ₘ p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom =
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (p ⊗ₘ (p ⊗ₘ p)) :=
  associator_naturality _ _ _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Triple tensors of `p` commute with the inverse associator. -/
theorem k_proj3_assoc_inv (p : Y.obj.obj.X ⟶ Y.obj.obj.X) :
    (p ⊗ₘ (p ⊗ₘ p)) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv =
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ ((p ⊗ₘ p) ⊗ₘ p) :=
  associator_inv_naturality _ _ _

/-- The corner multiplication is associative. -/
theorem k_mul_assoc : (B.kMul ▷ Y.obj.obj.X) ≫ B.kMul =
    (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ B.kMul) ≫ B.kMul := by
  have h : (B.kMul ⊗ₘ Y.obj.obj.p) ≫ B.kMul =
      (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
        (Y.obj.obj.p ⊗ₘ B.kMul) ≫ B.kMul :=
    congrArg Corner.und B.mul_assoc
  rw [← tensor_proj_right B.kMul B.k_whiskerLeft_mul, h, k_proj3_assoc, Category.assoc,
    ← Category.assoc (Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)), tensorHom_comp_tensorHom, Y.obj.obj.idem,
    B.k_tensor_mul, tensor_proj_left B.kMul B.k_whiskerRight_mul]

/-- The corner unit is a left unit. -/
theorem k_unit_mul : (λ_ Y.obj.obj.X).inv ≫ (B.kUnit ▷ Y.obj.obj.X) ≫ B.kMul = B.kE := by
  have h : (Y.obj.obj.p ≫ (λ_ Y.obj.obj.X).inv) ≫ (B.kUnit ⊗ₘ Y.obj.obj.p) ≫ B.kMul = B.kE :=
    congrArg Corner.und B.unit_mul
  rw [tensor_proj_right B.kUnit B.k_whiskerLeft_mul, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, B.k_whiskerLeft_mul] at h
  exact h

/-- The corner unit is a right unit. -/
theorem k_mul_unit : (ρ_ Y.obj.obj.X).inv ≫ (Y.obj.obj.X ◁ B.kUnit) ≫ B.kMul = B.kE := by
  have h : (Y.obj.obj.p ≫ (ρ_ Y.obj.obj.X).inv) ≫ (Y.obj.obj.p ⊗ₘ B.kUnit) ≫ B.kMul = B.kE :=
    congrArg Corner.und B.mul_unit
  rw [tensor_proj_left B.kUnit B.k_whiskerRight_mul, Category.assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, B.k_whiskerRight_mul] at h
  exact h

/-- The corner algebra is special. -/
theorem k_special : d.adjoint B.kMul ≫ B.kMul = B.kE := congrArg Corner.und B.special

/-- The corner algebra satisfies the Frobenius law. -/
theorem k_frobenius : (Y.obj.obj.X ◁ d.adjoint B.kMul) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫
    (B.kMul ▷ Y.obj.obj.X) = B.kMul ≫ d.adjoint B.kMul := by
  have h : (Y.obj.obj.p ⊗ₘ d.adjoint B.kMul) ≫ ((Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) ≫
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv) ≫ (B.kMul ⊗ₘ Y.obj.obj.p) = B.kMul ≫ d.adjoint B.kMul :=
    congrArg Corner.und B.frobenius
  simp only [Category.assoc] at h
  rw [← Category.assoc (Y.obj.obj.p ⊗ₘ d.adjoint B.kMul), tensorHom_comp_tensorHom, Y.obj.obj.idem,
    B.k_adjoint_mul_tensor, assoc_inv_absorb Y.obj.obj.p B.k_adjoint_mul_whiskerLeft B.kMul,
    MonoidalCategory.tensorHom_def' Y.obj.obj.p (d.adjoint B.kMul), Category.assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, B.k_whiskerRight_mul] at h
  exact h

/-- The corner self-crossing is unitary on the vacuum. -/
theorem k_self_unitary : B.kSelf ≫ d.adjoint B.kSelf = B.kE ⊗ₘ B.kE := congrArg Corner.und B.self_unitary

/-- The corner self-crossing is self-adjoint. -/
theorem k_self_adjoint : d.adjoint B.kSelf = B.kSelf := congrArg Corner.und B.self_adjoint

/-- The underlying map of `α ≫ (A ◁ s) ≫ α⁻¹ ≫ (s ▷ A) ≫ α` on the corner, with the projections absorbed. -/
theorem k_cable_self :
    (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
      (Y.obj.obj.p ⊗ₘ B.kSelf) ≫
      ((Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv) ≫
      (B.kSelf ⊗ₘ Y.obj.obj.p) ≫
        (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) =
    (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.p ⊗ₘ B.kSelf) ≫
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫
        (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) := by
  rw [k_proj3_assoc, k_proj3_assoc_inv]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Y.obj.obj.idem, B.k_tensor_self]
  rw [reassoc_of% (assoc_inv_absorb Y.obj.obj.p B.k_self_whiskerLeft B.kSelf)]

/-- The projection of the first leg before `α⁻¹ ≫ (s ▷ A)` is absorbed by `s`. -/
theorem k_first_absorb {W W' : C} (g : W' ⟶ Y.obj.obj.X ⊗ Y.obj.obj.X)
    (k : (Y.obj.obj.X ⊗ Y.obj.obj.X) ⊗ Y.obj.obj.X ⟶ W) :
    (Y.obj.obj.p ⊗ₘ g) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫ k =
      (Y.obj.obj.X ◁ g) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫ k := by
  rw [MonoidalCategory.tensorHom_def' Y.obj.obj.p g, Category.assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, B.k_whiskerRight_self]

/-- The projection of the first leg after `(s ▷ A) ≫ α` is absorbed by `s`. -/
theorem k_last_absorb {X W : C} (k : X ⟶ (Y.obj.obj.X ⊗ Y.obj.obj.X) ⊗ Y.obj.obj.X)
    (g : Y.obj.obj.X ⊗ Y.obj.obj.X ⟶ W) :
    k ≫ (B.kSelf ▷ Y.obj.obj.X) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.p ⊗ₘ g) =
      k ≫ (B.kSelf ▷ Y.obj.obj.X) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ g) := by
  rw [assoc_absorb B.k_self_whiskerRight g]

/-- The corner self-crossing is natural for the multiplication. -/
theorem k_self_mul : (B.kMul ▷ Y.obj.obj.X) ≫ B.kSelf =
    (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ B.kSelf) ≫
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫
        (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ B.kMul) := by
  have h : (B.kMul ⊗ₘ Y.obj.obj.p) ≫ B.kSelf =
      (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
        (Y.obj.obj.p ⊗ₘ B.kSelf) ≫
        ((Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv) ≫
          (B.kSelf ⊗ₘ Y.obj.obj.p) ≫
          (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
            (Y.obj.obj.p ⊗ₘ B.kMul) :=
    congrArg Corner.und B.self_mul
  have hc := B.k_cable_self
  simp only [Category.assoc] at hc h
  rw [← tensor_proj_right B.kMul B.k_whiskerLeft_self, h, reassoc_of% hc, tensorHom_comp_tensorHom,
    Y.obj.obj.idem, B.k_tensor_mul, B.k_last_absorb _ B.kMul, B.k_first_absorb B.kSelf]

/-- The corner self-crossing moves the unit across. -/
theorem k_self_unit : (λ_ Y.obj.obj.X).inv ≫ (B.kUnit ▷ Y.obj.obj.X) ≫ B.kSelf =
    B.kE ≫ (ρ_ Y.obj.obj.X).inv ≫ (Y.obj.obj.X ◁ B.kUnit) := by
  have h : (Y.obj.obj.p ≫ (λ_ Y.obj.obj.X).inv) ≫ (B.kUnit ⊗ₘ Y.obj.obj.p) ≫ B.kSelf =
      B.kE ≫ (Y.obj.obj.p ≫ (ρ_ Y.obj.obj.X).inv) ≫ (Y.obj.obj.p ⊗ₘ B.kUnit) :=
    congrArg Corner.und B.self_unit
  rw [tensor_proj_right B.kUnit B.k_whiskerLeft_self, Category.assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, B.k_whiskerLeft_self,
    MonoidalCategory.tensorHom_def Y.obj.obj.p B.kUnit, Category.assoc, ← Category.assoc (ρ_ Y.obj.obj.X).inv,
    ← rightUnitor_inv_naturality, Category.assoc, ← Category.assoc Y.obj.obj.p Y.obj.obj.p, Y.obj.obj.idem,
    ← Category.assoc B.kE Y.obj.obj.p, B.k_e_proj] at h
  exact h

/-- The projection of the third leg before `α ≫ (p ⊗ s)` is absorbed by `s`, and so is the projection of the first
leg after `(s ▷ A) ≫ α`. -/
theorem k_braid_front {W : C} (k : Y.obj.obj.X ⊗ (Y.obj.obj.X ⊗ Y.obj.obj.X) ⟶ W) :
    (B.kSelf ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.p ⊗ₘ B.kSelf) ≫ k =
      (B.kSelf ▷ Y.obj.obj.X) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ B.kSelf) ≫ k := by
  have h1 : (Y.obj.obj.X ◁ (Y.obj.obj.X ◁ Y.obj.obj.p)) ≫ (Y.obj.obj.p ⊗ₘ B.kSelf) =
      Y.obj.obj.p ⊗ₘ B.kSelf := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, B.k_whiskerLeft_self]
  rw [MonoidalCategory.tensorHom_def B.kSelf Y.obj.obj.p, Category.assoc, associator_naturality_right_assoc,
    reassoc_of% h1, reassoc_of% (assoc_absorb B.k_self_whiskerRight B.kSelf)]

/-- The projections of the outputs after the braid are absorbed by the two passages producing them. -/
theorem k_braid_back :
    (Y.obj.obj.X ◁ B.kSelf) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫
        (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) =
      (Y.obj.obj.X ◁ B.kSelf) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫
        (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom := by
  have h1 : (B.kSelf ▷ Y.obj.obj.X) ≫ ((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) =
      B.kSelf ⊗ₘ Y.obj.obj.p := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, B.k_self_tensor, Category.id_comp]
  rw [← k_proj3_assoc, reassoc_of% h1, MonoidalCategory.tensorHom_def' B.kSelf Y.obj.obj.p, Category.assoc,
    ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, B.k_self_whiskerLeft]

/-- The corner self-crossing satisfies the braid relation. -/
theorem k_self_braid : (B.kSelf ▷ Y.obj.obj.X) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫
    (Y.obj.obj.X ◁ B.kSelf) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom =
    (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ B.kSelf) ≫
      (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv ≫ (B.kSelf ▷ Y.obj.obj.X) ≫
        (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ B.kSelf) := by
  have h : (B.kSelf ⊗ₘ Y.obj.obj.p) ≫
      (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
      (Y.obj.obj.p ⊗ₘ B.kSelf) ≫
      ((Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv) ≫
        (B.kSelf ⊗ₘ Y.obj.obj.p) ≫
        (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) =
      (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
        (Y.obj.obj.p ⊗ₘ B.kSelf) ≫
        ((Y.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Y.obj.obj.p)) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).inv) ≫
          (B.kSelf ⊗ₘ Y.obj.obj.p) ≫
          (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
            (Y.obj.obj.p ⊗ₘ B.kSelf) :=
    congrArg Corner.und B.self_braid
  have hc := B.k_cable_self
  simp only [Category.assoc] at hc h
  rw [hc, reassoc_of% hc, B.k_braid_front, B.k_braid_back, tensorHom_comp_tensorHom, Y.obj.obj.idem,
    B.k_tensor_self, B.k_last_absorb _ B.kSelf, B.k_first_absorb B.kSelf] at h
  exact h

/-- **A range vacuum of a corner, written on the base** (Lemma 15.17): the underlying maps form a range vacuum on
the underlying object. -/
def ofCorner : RangePassage d Y.obj.obj.X where
  e := B.kE
  e_idem := congrArg Corner.und B.e_idem
  e_adj := congrArg Corner.und B.e_adj
  mul := B.kMul
  mul_supp := congrArg Corner.und B.mul_supp
  unit := B.kUnit
  unit_supp := congrArg Corner.und B.unit_supp
  self := B.kSelf
  self_supp := congrArg Corner.und B.self_supp
  mul_assoc := B.k_mul_assoc
  unit_mul := B.k_unit_mul
  mul_unit := B.k_mul_unit
  special := B.k_special
  frobenius := B.k_frobenius
  self_unitary := B.k_self_unitary
  self_adjoint := B.k_self_adjoint
  self_mul := B.k_self_mul
  self_unit := B.k_self_unit
  self_braid := B.k_self_braid

/-- The separability projection of the underlying maps is supported on the range. -/
theorem k_proj_sepMorW :
    Y.obj.obj.p ≫ sepMorW d B.kMul B.kUnit B.kSelf = sepMorW d B.kMul B.kUnit B.kSelf := by
  have hs : (Y.obj.obj.X ◁ (Y.obj.obj.X ◁ Y.obj.obj.p)) ≫ (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) =
      Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, B.k_whiskerLeft_self]
  unfold sepMorW
  calc Y.obj.obj.p ≫ (λ_ Y.obj.obj.X).inv ≫ ((B.kUnit ≫ d.adjoint B.kMul) ▷ Y.obj.obj.X) ≫
        (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) ≫ B.kMul
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ Y.obj.obj.p) ≫ ((B.kUnit ≫ d.adjoint B.kMul) ▷ Y.obj.obj.X)) ⊗≫
          (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) ≫ B.kMul := by monoidal
    _ = 𝟙 _ ⊗≫ (((B.kUnit ≫ d.adjoint B.kMul) ▷ Y.obj.obj.X) ≫ ((Y.obj.obj.X ⊗ Y.obj.obj.X) ◁ Y.obj.obj.p)) ⊗≫
          (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) ≫ B.kMul := by rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((B.kUnit ≫ d.adjoint B.kMul) ▷ Y.obj.obj.X) ⊗≫
          ((Y.obj.obj.X ◁ (Y.obj.obj.X ◁ Y.obj.obj.p)) ≫ (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul))) ≫ B.kMul := by
        monoidal
    _ = (λ_ Y.obj.obj.X).inv ≫ ((B.kUnit ≫ d.adjoint B.kMul) ▷ Y.obj.obj.X) ≫
          (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom ≫ (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) ≫ B.kMul := by
        rw [hs]; monoidal

/-- **The separability projection of the corner has the underlying map `sepMorW d m η s`.** -/
theorem ofCorner_sepMorW : Corner.und (sepMorW (Corner.dagger (d := d) (o := o)) B.mul B.unit B.self) =
    sepMorW d B.kMul B.kUnit B.kSelf := by
  change (Y.obj.obj.p ≫ (λ_ Y.obj.obj.X).inv) ≫ ((B.kUnit ≫ d.adjoint B.kMul) ⊗ₘ Y.obj.obj.p) ≫
      (((Y.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Y.obj.obj.p) ≫ (α_ Y.obj.obj.X Y.obj.obj.X Y.obj.obj.X).hom) ≫
        (Y.obj.obj.p ⊗ₘ (B.kSelf ≫ B.kMul)) ≫ B.kMul = sepMorW d B.kMul B.kUnit B.kSelf
  have hs : (Y.obj.obj.X ◁ (Y.obj.obj.X ◁ Y.obj.obj.p)) ≫ (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) =
      Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, B.k_whiskerLeft_self]
  have hm : (Y.obj.obj.p ⊗ₘ (B.kSelf ≫ B.kMul)) ≫ B.kMul = (Y.obj.obj.X ◁ (B.kSelf ≫ B.kMul)) ≫ B.kMul :=
    tensor_proj_left _ B.k_whiskerRight_mul
  simp only [Category.assoc]
  rw [hm, tensorHom_comp_tensorHom_assoc, Category.assoc B.kUnit, B.k_adjoint_mul_tensor, Y.obj.obj.idem,
    MonoidalCategory.tensorHom_def (B.kUnit ≫ d.adjoint B.kMul) Y.obj.obj.p, Category.assoc,
    MonoidalCategory.associator_naturality_right_assoc, reassoc_of% hs]
  exact B.k_proj_sepMorW

end RangePassage

namespace RangeCentre

variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Y : Corner d o}
  (B : RangeCentre (Corner.dagger (d := d) (o := o)) Y)

/-- The separability morphism of the corner is self-adjoint. -/
theorem k_centre_adjoint : d.adjoint (sepMorW d B.kMul B.kUnit B.kSelf) = sepMorW d B.kMul B.kUnit B.kSelf := by
  have h : d.adjoint (Corner.und (sepMorW (Corner.dagger (d := d) (o := o)) B.mul B.unit B.self)) =
      Corner.und (sepMorW (Corner.dagger (d := d) (o := o)) B.mul B.unit B.self) :=
    congrArg Corner.und B.centre_adjoint
  have hz := B.toRangePassage.ofCorner_sepMorW
  exact (congrArg d.adjoint hz).symm.trans (h.trans hz)

/-- The separability column of the corner is `dB⁻¹` times the vacuum. -/
theorem k_centre_column : d.adjoint B.kMul ≫ (Y.obj.obj.X ◁ sepMorW d B.kMul B.kUnit B.kSelf) ≫ B.kMul =
    ((B.dB : ℂ)⁻¹) • B.kE := by
  have h : d.adjoint B.kMul ≫ (Y.obj.obj.p ⊗ₘ Corner.und
      (sepMorW (Corner.dagger (d := d) (o := o)) B.mul B.unit B.self)) ≫ B.kMul = ((B.dB : ℂ)⁻¹) • B.kE :=
    congrArg Corner.und B.centre_column
  have hz := B.toRangePassage.ofCorner_sepMorW
  have key : d.adjoint B.kMul ≫ (Y.obj.obj.p ⊗ₘ sepMorW d B.kMul B.kUnit B.kSelf) ≫ B.kMul =
      d.adjoint B.kMul ≫ (Y.obj.obj.X ◁ sepMorW d B.kMul B.kUnit B.kSelf) ≫ B.kMul := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (d.adjoint B.kMul),
      B.toRangePassage.k_adjoint_mul_whiskerRight]
  rw [← key]
  exact (congrArg (fun z : Y.obj.obj.X ⟶ Y.obj.obj.X => d.adjoint B.kMul ≫ (Y.obj.obj.p ⊗ₘ z) ≫ B.kMul)
    hz).symm.trans h

/-- **A range vacuum with its centre projection of a corner, written on the base** (Lemma 15.17). -/
def ofCorner : RangeCentre d Y.obj.obj.X where
  toRangePassage := B.toRangePassage.ofCorner
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := B.k_centre_adjoint
  centre_column := B.k_centre_column

end RangeCentre

/-! ### A range vacuum of the natural category, read in the ambient category -/

namespace RangeCentre

variable {D : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage D} {X : NaturalCat Xs}
  (B : RangeCentre (naturalDagger Xs) X)

/-- **A range vacuum of the natural category of a family of detectors is a range vacuum of the ambient
category**, with the same maps. -/
def ofNatural : RangeCentre D X.obj where
  e := B.e.hom
  e_idem := congrArg (fun f => f.hom) B.e_idem
  e_adj := congrArg (fun f => f.hom) B.e_adj
  mul := B.mul.hom
  mul_supp := congrArg (fun f => f.hom) B.mul_supp
  unit := B.unit.hom
  unit_supp := congrArg (fun f => f.hom) B.unit_supp
  self := B.self.hom
  self_supp := congrArg (fun f => f.hom) B.self_supp
  mul_assoc := congrArg (fun f => f.hom) B.mul_assoc
  unit_mul := congrArg (fun f => f.hom) B.unit_mul
  mul_unit := congrArg (fun f => f.hom) B.mul_unit
  special := congrArg (fun f => f.hom) B.special
  frobenius := congrArg (fun f => f.hom) B.frobenius
  self_unitary := congrArg (fun f => f.hom) B.self_unitary
  self_adjoint := congrArg (fun f => f.hom) B.self_adjoint
  self_mul := congrArg (fun f => f.hom) B.self_mul
  self_unit := congrArg (fun f => f.hom) B.self_unit
  self_braid := congrArg (fun f => f.hom) B.self_braid
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := congrArg (fun f => f.hom) B.centre_adjoint
  centre_column := congrArg (fun f => f.hom) B.centre_column

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure

/-! ### The vacuum of a cut on a component -/

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {K : CutVacua D}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

/-- Objects on which a closed arrow acts equally on both sides are closed under tensor products. -/
theorem comm_tensor {o : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} (hX : lact o X = ract o X) (hY : lact o Y = ract o Y) :
    lact o (X ⊗ Y) = ract o (X ⊗ Y) := by
  rw [lact_tensor, hX, ← whiskerLeft_lact, hY, ract_tensor]

namespace VacuumCrossingsCore

variable (Cr : VacuumCrossingsCore K) {o : 𝟙_ C ⟶ 𝟙_ C} (hco : Cr.Component o)

include hco in
/-- The component projection acts equally on both sides of the host. -/
theorem host_comm : lact o K.hostObj = ract o K.hostObj :=
  comm_tensor (Cr.strand_comm hco true) (Cr.strand_comm hco false)

/-- The projection of the cut host is the left action of `o`. -/
theorem cutHost_p :
    (Cr.cutVacua hco).hostObj.obj.obj.p.hom = lact o (Cr.cutVacua hco).hostObj.obj.obj.X.obj :=
  Cr.cutA2_p hco true false

/-- The projection of the tensor square of the cut host is the left action of `o`. -/
theorem cutHost2_p : ((Cr.cutVacua hco).hostObj ⊗ (Cr.cutVacua hco).hostObj).obj.obj.p.hom =
    lact o ((Cr.cutVacua hco).hostObj ⊗ (Cr.cutVacua hco).hostObj).obj.obj.X.obj :=
  Cr.tensor_p hco (Cr.cutHost_p hco) (Cr.cutHost_p hco) (Cr.host_comm hco)

/-! #### Representatives of the vacuum maps of the cut strands -/

/-- A strand object in the natural category. -/
abbrev nA (p : Bool) : NaturalCat Cr.Xs := ⟨(K.strand p).A.obj⟩

/-- The host in the natural category. -/
abbrev nH : NaturalCat Cr.Xs := Cr.nA true ⊗ Cr.nA false

/-- The vacuum projection of the host as an arrow of the natural category. -/
abbrev nVacE : Cr.nH ⟶ Cr.nH := Cr.nProj true ⊗ₘ Cr.nProj false

/-- The product of the host as an arrow of the natural category. -/
abbrev nHostMul : Cr.nH ⊗ Cr.nH ⟶ Cr.nH :=
  SymPlGH.Evaluation.Odd.Fine.twist (Cr.nA true) (Cr.nA false) Cr.nTau ≫ (Cr.nMul true ⊗ₘ Cr.nMul false)

/-- The vacuum product of the host as an arrow of the natural category. -/
abbrev nVacMul : Cr.nH ⊗ Cr.nH ⟶ Cr.nH :=
  ((Real.sqrt (((K.strand true).s : ℝ) * (K.strand false).s) : ℝ) : ℂ) •
    ((Cr.nVacE ⊗ₘ Cr.nVacE) ≫ Cr.nHostMul ≫ Cr.nVacE)

/-- The vacuum unit of the host as an arrow of the natural category. -/
abbrev nVacUnit : 𝟙_ (NaturalCat Cr.Xs) ⟶ Cr.nH :=
  (((Real.sqrt (((K.strand true).s : ℝ) * (K.strand false).s))⁻¹ : ℝ) : ℂ) •
    ((λ_ (𝟙_ (NaturalCat Cr.Xs))).inv ≫ (Cr.nUnit true ⊗ₘ Cr.nUnit false))

/-- The cable of the host as an arrow of the natural category. -/
abbrev nHostCable : Cr.nH ⊗ Cr.nH ⟶ Cr.nH ⊗ Cr.nH :=
  (α_ (Cr.nA true) (Cr.nA false) Cr.nH).hom ≫ (Cr.nA true ◁ Cr.nPass false Cr.nH) ≫
    (α_ (Cr.nA true) Cr.nH (Cr.nA false)).inv ≫ (Cr.nPass true Cr.nH ▷ Cr.nA false) ≫
      (α_ Cr.nH (Cr.nA true) (Cr.nA false)).hom

/-- The self-passage of the vacuum of the host as an arrow of the natural category. -/
abbrev nVacSelf : Cr.nH ⊗ Cr.nH ⟶ Cr.nH ⊗ Cr.nH :=
  (Cr.nVacE ⊗ₘ Cr.nVacE) ≫ Cr.nHostCable ≫ (Cr.nVacE ⊗ₘ Cr.nVacE)

/-- The cut vacuum projection is represented by the natural vacuum projection. -/
theorem rep_cutVacE : Corner.Rep (Cr.cutVacua hco).vacE Cr.nVacE :=
  Corner.rep_tensorHom (Cr.rep_cutProj hco true) (Cr.rep_cutProj hco false)

/-- The cut host multiplication is represented by the natural one. -/
theorem rep_cutHostMul : Corner.Rep (Cr.cutVacua hco).hostMul Cr.nHostMul := by
  unfold CutVacua.hostMul nHostMul SymPlGH.Evaluation.Odd.Fine.twist
  exact Corner.rep_comp (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
    (Corner.rep_comp (Corner.rep_tensorHom (Corner.rep_id _) (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
      (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutTau hco) (Corner.rep_id _))
        (Corner.rep_associator_hom _ _ _)))) (Corner.rep_associator_inv _ _ _)))
    (Corner.rep_tensorHom (Cr.rep_cutMul hco true) (Cr.rep_cutMul hco false))

/-- The cut vacuum multiplication is represented by the natural one. -/
theorem rep_cutVacMul : Corner.Rep (Cr.cutVacua hco).vacMul Cr.nVacMul := by
  unfold CutVacua.vacMul
  exact Corner.rep_smul _ (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutVacE hco) (Cr.rep_cutVacE hco))
    (Corner.rep_comp (Cr.rep_cutHostMul hco) (Cr.rep_cutVacE hco)))

/-- The cut vacuum unit is represented by the natural one. -/
theorem rep_cutVacUnit : Corner.Rep (Cr.cutVacua hco).vacUnit Cr.nVacUnit := by
  unfold CutVacua.vacUnit
  exact Corner.rep_smul _ (Corner.rep_comp (Corner.rep_leftUnitor_inv _)
    (Corner.rep_tensorHom (Cr.rep_cutUnit hco true) (Cr.rep_cutUnit hco false)))

/-- The cut vacuum self-crossing is represented by the natural one. -/
theorem rep_cutVacSelf : Corner.Rep (Cr.cutCrossings hco).vacSelf Cr.nVacSelf := by
  unfold VacuumCrossings.vacSelf VacuumCrossings.hostCable DetectorPassage.cablePass
  exact Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutVacE hco) (Cr.rep_cutVacE hco))
    (Corner.rep_comp (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
      (Corner.rep_comp (Corner.rep_whiskerLeft _ (Cr.rep_cutPass hco false (Cr.cutVacua hco).hostObj))
        (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
          (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutPass hco true (Cr.cutVacua hco).hostObj) _)
            (Corner.rep_associator_hom _ _ _)))))
      (Corner.rep_tensorHom (Cr.rep_cutVacE hco) (Cr.rep_cutVacE hco)))

/-- The natural vacuum multiplication commutes with the corner projections. -/
theorem cutVacMul_comm : ((Cr.cutVacua hco).hostObj ⊗ (Cr.cutVacua hco).hostObj).obj.obj.p ≫ Cr.nVacMul =
    Cr.nVacMul ≫ (Cr.cutVacua hco).hostObj.obj.obj.p :=
  Cr.cutMap_comm hco (Cr.cutHost2_p hco) (Cr.cutHost_p hco) Cr.nVacMul

/-- The centre projection of the vacuum of the host as an arrow of the natural category. -/
abbrev nVacZ : (⟨K.hostObj⟩ : NaturalCat Cr.Xs) ⟶ ⟨K.hostObj⟩ :=
  sepMorW (naturalDagger Cr.Xs) Cr.nVacMul Cr.nVacUnit Cr.nVacSelf

/-- The diagram `G` of the vacuum of the host as an arrow of the natural category. -/
abbrev nVacG : (⟨K.hostObj⟩ : NaturalCat Cr.Xs) ⟶ ⟨K.hostObj⟩ :=
  Cr.nVacZ ≫ (naturalDagger Cr.Xs).adjoint Cr.nVacMul ≫ (Cr.nVacZ ⊗ₘ Cr.nVacZ) ≫ Cr.nVacMul ≫ Cr.nVacZ

/-- The cut vacuum centre is represented by the natural one. -/
theorem rep_cutVacZ : Corner.Rep (Cr.cutCrossings hco).vacZ Cr.nVacZ := by
  unfold VacuumCrossings.vacZ nVacZ sepMorW
  exact Corner.rep_comp (Corner.rep_leftUnitor_inv _)
    (Corner.rep_comp (Corner.rep_whiskerRight (Corner.rep_comp (Cr.rep_cutVacUnit hco)
      (Corner.rep_adjoint (Cr.rep_cutVacMul hco) (Cr.cutVacMul_comm hco))) _)
      (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
        (Corner.rep_comp (Corner.rep_whiskerLeft _ (Corner.rep_comp (Cr.rep_cutVacSelf hco) (Cr.rep_cutVacMul hco)))
          (Cr.rep_cutVacMul hco))))

/-- The cut vacuum diagram `G` is represented by the natural one. -/
theorem rep_cutVacG : Corner.Rep (Cr.cutCrossings hco).vacG Cr.nVacG := by
  unfold VacuumCrossings.vacG nVacG
  exact Corner.rep_comp (Cr.rep_cutVacZ hco)
    (Corner.rep_comp (Corner.rep_adjoint (Cr.rep_cutVacMul hco) (Cr.cutVacMul_comm hco))
      (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutVacZ hco) (Cr.rep_cutVacZ hco))
        (Corner.rep_comp (Cr.rep_cutVacMul hco) (Cr.rep_cutVacZ hco))))

/-! #### The ambient arrows of the vacuum maps of the cut strands -/

/-- The underlying map of the cut vacuum projection is the cut host vacuum projection. -/
theorem cund_cutVacE : Cr.cund hco (Cr.cutVacua hco).vacE = lact o K.hostObj ≫ K.vacE := by
  change (Corner.und (Cr.cutVacua hco).vacE).hom = _
  rw [Cr.rep_cutVacE hco]
  change (lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj) ≫ K.vacE = _
  rw [lact_tensorHom_of hco.proj.idem (Cr.strand_comm hco true)]

/-- The underlying map of the cut vacuum multiplication is the cut host vacuum multiplication. -/
theorem cund_cutVacMul : Cr.cund hco (Cr.cutVacua hco).vacMul = lact o (K.hostObj ⊗ K.hostObj) ≫ K.vacMul := by
  change (Corner.und (Cr.cutVacua hco).vacMul).hom = _
  rw [Cr.rep_cutVacMul hco]
  change ((lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj) ⊗ₘ
    (lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj)) ≫ K.vacMul = _
  rw [lact_tensorHom_of hco.proj.idem (Cr.strand_comm hco true),
    lact_tensorHom_of hco.proj.idem (Cr.host_comm hco)]

/-- The underlying map of the cut vacuum unit is the cut host vacuum unit. -/
theorem cund_cutVacUnit : Cr.cund hco (Cr.cutVacua hco).vacUnit = K.vacUnit ≫ lact o K.hostObj := by
  change (Corner.und (Cr.cutVacua hco).vacUnit).hom = _
  rw [Cr.rep_cutVacUnit hco]
  change o ≫ K.vacUnit = _
  rw [← lact_natural o K.vacUnit, lact_unit]

/-- The underlying map of the cut vacuum self-crossing is the cut host vacuum self-crossing. -/
theorem cund_cutVacSelf : Cr.cund hco (Cr.cutCrossings hco).vacSelf =
    lact o (K.hostObj ⊗ K.hostObj) ≫ Cr.vacSelf := by
  change (Corner.und (Cr.cutCrossings hco).vacSelf).hom = _
  rw [Cr.rep_cutVacSelf hco]
  change ((lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj) ⊗ₘ
    (lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj)) ≫ Cr.vacSelf = _
  rw [lact_tensorHom_of hco.proj.idem (Cr.strand_comm hco true),
    lact_tensorHom_of hco.proj.idem (Cr.host_comm hco)]

/-- The underlying cut vacuum diagram `G` is the cut host diagram. -/
theorem cund_cutVacG : Cr.cund hco (Cr.cutCrossings hco).vacG = lact o K.hostObj ≫ Cr.vacG := by
  change (Corner.und (Cr.cutCrossings hco).vacG).hom = _
  rw [Cr.rep_cutVacG hco]
  change (lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj) ≫ Cr.vacG = _
  rw [lact_tensorHom_of hco.proj.idem (Cr.strand_comm hco true)]

/-! #### The power rays and the range vacuum -/

/-- The ambient arrows of the endomorphisms of an object of the corner, as a linear map. -/
def cundLinear (X : Cr.CutCorner hco) : (X ⟶ X) →ₗ[ℂ] (X.obj.obj.X.obj ⟶ X.obj.obj.X.obj) :=
  (NaturalCat.valLinear X.obj.obj.X X.obj.obj.X).comp (Corner.underlyingLinear X X)

/-- The linear underlying-map reading of cut corner maps is injective. -/
theorem cundLinear_injective (X : Cr.CutCorner hco) : Function.Injective (Cr.cundLinear hco X) :=
  fun _ _ h => Cr.cund_ext hco h

/-- **The finite power rays of the diagram `G` of the cut strands**, from those of the cut of `G` by the
component. -/
theorem cut_powers (h : Cr.CutPowers o) :
    (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (Cr.cutCrossings hco).vacG ^ (n + 1)).asHom).Finite :=
  finitePowerRays_of_linearMap (Cr.cundLinear hco _) (Cr.cundLinear_injective hco _) (fun _ _ => rfl) _ (by
    change (projectiveRay ℂ '' Set.range fun n : ℕ =>
      (End.of (Cr.cund hco (Cr.cutCrossings hco).vacG) ^ (n + 1)).asHom).Finite
    rw [Cr.cund_cutVacG hco]
    exact h)

end VacuumCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
