module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentre
public import SymPlGH.Decision.Spaces.Pair.Lift

/-!
# The vacuum on the range of a projection (Lemma 15.17)

Lemmas 15.17 and 15.16 (a dagger `B`-bimodule `X`, with the unitary passage `c` of `B` through `X` natural for
the actions, unit and product and braided with the self-passage; the vacuum and the pieces of the host are ranges of
projections of the opened host; `C_0 = B` is special with the product `μ` and the unit `ι`).

The objects of `CrossedLoops.lean` and `CrossedLoopsCentre.lean` are here ranges of self-adjoint
idempotents: in the self-adjoint ranges `DaggerKaroubi D.toComplexDagger` (the monoidal dagger envelope),
the range of a projection `e` of an object `H` is `rangeObj e`, and a map of `H` supported on the ranges is
a map of ranges (`RangeMaps.rangeHom`); maps of ranges are compared by their underlying maps
(`DaggerKaroubi.underlying`).

* `RangeFrobenius D H`: a product and a unit of `H` supported on the range of `e`, with the laws of a
  special dagger Frobenius algebra written on `H`, the identity of the range being `e`;
  `RangeFrobenius.rFrob` is the special dagger Frobenius algebra of the ranges.
* `RangePassage D H`: a range Frobenius algebra with a self-passage of `H` supported on the range of `e`,
  with the laws of a `VacuumPassage` written on `H`; `RangePassage.toVacuumPassage` is the vacuum passage
  of the ranges, and `RangePassage.und_sepMorW` identifies the underlying map of its separability
  projection with `sepMorW D mul unit self`.
* `RangeCentre D H`: a range passage with `d_B > 0` and the two identities of a `VacuumCentre` written on
  `H` (`Z^* = Z` and `m^* (1 ⊗ Z) m = d_B⁻¹ e` for `Z = sepMorW D mul unit self`);
  `RangeCentre.toVacuumCentre`.
* `RangeBlock D H`: a range passage with the unit norm and the neutral identity written on `H`;
  `RangeBlock.toVacuumBlock`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces.Pair (rangeObj)
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeMaps

variable {D : MonoidalDagger C}

/-- A map supported on two ranges, as a map of ranges. -/
def rangeHom {A B : DaggerKaroubi D.toComplexDagger} (f : A.obj.X ⟶ B.obj.X)
    (hf : A.obj.p ≫ f ≫ B.obj.p = f) : A ⟶ B :=
  ObjectProperty.homMk ⟨f, hf⟩

/-! ### Absorbing a projection into a supported map -/

section Absorb

variable {H : C} {e : H ⟶ H}

/-- The tensor square of an idempotent is idempotent. -/
theorem tensor_proj_idem (he : e ≫ e = e) : (e ⊗ₘ e) ≫ (e ⊗ₘ e) = e ⊗ₘ e := by
  rw [tensorHom_comp_tensorHom, he]

/-- For an idempotent `e`, `e ⊗ e` absorbs `e` on the second factor. -/
theorem whiskerLeft_proj_tensor (he : e ≫ e = e) : (H ◁ e) ≫ (e ⊗ₘ e) = e ⊗ₘ e := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, he]

/-- For an idempotent `e`, `e ⊗ e` absorbs `e` on the first factor. -/
theorem whiskerRight_proj_tensor (he : e ≫ e = e) : (e ▷ H) ≫ (e ⊗ₘ e) = e ⊗ₘ e := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, he]

/-- A map supported on `e ⊗ e` absorbs `e` on its right leg. -/
theorem whiskerLeft_proj_comp {Z : C} (he : e ≫ e = e) {f : H ⊗ H ⟶ Z} (hf : (e ⊗ₘ e) ≫ f = f) :
    (H ◁ e) ≫ f = f := by
  rw [← hf, ← Category.assoc, whiskerLeft_proj_tensor he]

/-- A map supported on `e ⊗ e` absorbs `e` on its left leg. -/
theorem whiskerRight_proj_comp {Z : C} (he : e ≫ e = e) {f : H ⊗ H ⟶ Z} (hf : (e ⊗ₘ e) ≫ f = f) :
    (e ▷ H) ≫ f = f := by
  rw [← hf, ← Category.assoc, whiskerRight_proj_tensor he]

/-- A projection on the second factor may be dropped before a map absorbing it. -/
theorem tensor_proj_right {X Z : C} (f : X ⟶ H) {g : H ⊗ H ⟶ Z} (hg : (H ◁ e) ≫ g = g) :
    (f ⊗ₘ e) ≫ g = (f ▷ H) ≫ g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hg]

/-- A projection on the first factor may be dropped before a map absorbing it. -/
theorem tensor_proj_left {X Z : C} (f : X ⟶ H) {g : H ⊗ H ⟶ Z} (hg : (e ▷ H) ≫ g = g) :
    (e ⊗ₘ f) ≫ g = (H ◁ f) ≫ g := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, hg]

end Absorb

section AbsorbTwo

variable {X₁ X₂ : C} {p₁ : X₁ ⟶ X₁} {p₂ : X₂ ⟶ X₂}

/-- `p₁ ⊗ p₂` absorbs `X₁ ◁ p₂` on the left. -/
theorem whiskerLeft_tensor_absorb (h₂ : p₂ ≫ p₂ = p₂) : (X₁ ◁ p₂) ≫ (p₁ ⊗ₘ p₂) = p₁ ⊗ₘ p₂ := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, h₂]

/-- `p₁ ⊗ p₂` absorbs `p₁ ▷ X₂` on the left. -/
theorem whiskerRight_tensor_absorb (h₁ : p₁ ≫ p₁ = p₁) : (p₁ ▷ X₂) ≫ (p₁ ⊗ₘ p₂) = p₁ ⊗ₘ p₂ := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, h₁]

/-- `p₁ ⊗ p₂` absorbs `X₁ ◁ p₂` on the right. -/
theorem tensor_whiskerLeft_absorb (h₂ : p₂ ≫ p₂ = p₂) : (p₁ ⊗ₘ p₂) ≫ (X₁ ◁ p₂) = p₁ ⊗ₘ p₂ := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, h₂]

/-- `p₁ ⊗ p₂` absorbs `p₁ ▷ X₂` on the right. -/
theorem tensor_whiskerRight_absorb (h₁ : p₁ ≫ p₁ = p₁) : (p₁ ⊗ₘ p₂) ≫ (p₁ ▷ X₂) = p₁ ⊗ₘ p₂ := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, h₁]

/-- A map supported on `p₁ ⊗ p₂` absorbs `p₂` on its right leg. -/
theorem whiskerLeft_comp_of_supp {Z : C} (h₂ : p₂ ≫ p₂ = p₂) {f : X₁ ⊗ X₂ ⟶ Z}
    (hf : (p₁ ⊗ₘ p₂) ≫ f = f) : (X₁ ◁ p₂) ≫ f = f := by
  rw [← hf, ← Category.assoc, whiskerLeft_tensor_absorb h₂]

/-- A map supported on `p₁ ⊗ p₂` absorbs `p₁` on its left leg. -/
theorem whiskerRight_comp_of_supp {Z : C} (h₁ : p₁ ≫ p₁ = p₁) {f : X₁ ⊗ X₂ ⟶ Z}
    (hf : (p₁ ⊗ₘ p₂) ≫ f = f) : (p₁ ▷ X₂) ≫ f = f := by
  rw [← hf, ← Category.assoc, whiskerRight_tensor_absorb h₁]

/-- A map into the range of `p₁ ⊗ p₂` absorbs `p₂` after it. -/
theorem comp_whiskerLeft_of_supp {Z : C} (h₂ : p₂ ≫ p₂ = p₂) {f : Z ⟶ X₁ ⊗ X₂}
    (hf : f ≫ (p₁ ⊗ₘ p₂) = f) : f ≫ (X₁ ◁ p₂) = f := by
  rw [← hf, Category.assoc, tensor_whiskerLeft_absorb h₂]

/-- A map into the range of `p₁ ⊗ p₂` absorbs `p₁` after it. -/
theorem comp_whiskerRight_of_supp {Z : C} (h₁ : p₁ ≫ p₁ = p₁) {f : Z ⟶ X₁ ⊗ X₂}
    (hf : f ≫ (p₁ ⊗ₘ p₂) = f) : f ≫ (p₁ ▷ X₂) = f := by
  rw [← hf, Category.assoc, tensor_whiskerRight_absorb h₁]

/-- A projection on the second factor may be dropped before a map absorbing it. -/
theorem tensor_right_of_absorb {W Z : C} (f : W ⟶ X₁) {g : X₁ ⊗ X₂ ⟶ Z} (hg : (X₁ ◁ p₂) ≫ g = g) :
    (f ⊗ₘ p₂) ≫ g = (f ▷ X₂) ≫ g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hg]

/-- A projection on the first factor may be dropped before a map absorbing it. -/
theorem tensor_left_of_absorb {W Z : C} (f : W ⟶ X₂) {g : X₁ ⊗ X₂ ⟶ Z} (hg : (p₁ ▷ X₂) ≫ g = g) :
    (p₁ ⊗ₘ f) ≫ g = (X₁ ◁ f) ≫ g := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, hg]

/-- A map whose right output leg is in the range of `p₂` absorbs `p₂` on the third leg after the inverse
associator. -/
theorem assoc_inv_absorb {X₀ Y₁ Y₂ W : C} (a : Y₁ ⟶ X₀) {f : Y₂ ⟶ X₁ ⊗ X₂}
    (hf : f ≫ (X₁ ◁ p₂) = f) (g : X₀ ⊗ X₁ ⟶ W) :
    (a ⊗ₘ f) ≫ (α_ X₀ X₁ X₂).inv ≫ (g ⊗ₘ p₂) = (a ⊗ₘ f) ≫ (α_ X₀ X₁ X₂).inv ≫ (g ▷ X₂) := by
  rw [MonoidalCategory.tensorHom_def' g p₂, ← Category.assoc (α_ X₀ X₁ X₂).inv,
    ← MonoidalCategory.associator_inv_naturality_right, ← Category.assoc, ← Category.assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hf, Category.assoc]

/-- A map whose left output leg is in the range of `p₁` absorbs `p₁` on the first leg after the
associator. -/
theorem assoc_absorb {X₃ Y W : C} {f : Y ⟶ X₁ ⊗ X₂} (hf : f ≫ (p₁ ▷ X₂) = f)
    (g : X₂ ⊗ X₃ ⟶ W) :
    (f ▷ X₃) ≫ (α_ X₁ X₂ X₃).hom ≫ (p₁ ⊗ₘ g) = (f ▷ X₃) ≫ (α_ X₁ X₂ X₃).hom ≫ (X₁ ◁ g) := by
  rw [MonoidalCategory.tensorHom_def p₁ g, ← Category.assoc (α_ X₁ X₂ X₃).hom,
    ← MonoidalCategory.associator_naturality_left, ← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, hf, Category.assoc]

end AbsorbTwo

end RangeMaps

open RangeMaps

/-- **A special dagger Frobenius algebra on the range of a projection** (for Lemma 15.17): a projection
`e` of an object `H`, a product and a unit of `H` supported on the range of `e`, with the laws of a
special dagger Frobenius algebra written on `H`, the identity of the range being `e`. -/
structure RangeFrobenius (D : MonoidalDagger C) (H : C) where
  e : H ⟶ H
  e_idem : e ≫ e = e
  e_adj : D.adjoint e = e
  mul : H ⊗ H ⟶ H
  mul_supp : (e ⊗ₘ e) ≫ mul ≫ e = mul
  unit : 𝟙_ C ⟶ H
  unit_supp : unit ≫ e = unit
  mul_assoc : (mul ▷ H) ≫ mul = (α_ H H H).hom ≫ (H ◁ mul) ≫ mul
  unit_mul : (λ_ H).inv ≫ (unit ▷ H) ≫ mul = e
  mul_unit : (ρ_ H).inv ≫ (H ◁ unit) ≫ mul = e
  special : D.adjoint mul ≫ mul = e
  frobenius : (H ◁ D.adjoint mul) ≫ (α_ H H H).inv ≫ (mul ▷ H) = mul ≫ D.adjoint mul

namespace RangeFrobenius

variable {D : MonoidalDagger C} {H : C} (B : RangeFrobenius D H)

/-- The range multiplication absorbs the projections. -/
theorem tensor_mul : (B.e ⊗ₘ B.e) ≫ B.mul = B.mul := by
  conv_lhs => rw [← B.mul_supp]
  rw [← Category.assoc, tensor_proj_idem B.e_idem, B.mul_supp]

/-- The range multiplication lands in the range. -/
theorem mul_proj : B.mul ≫ B.e = B.mul := by
  conv_lhs => rw [← B.mul_supp]
  rw [Category.assoc, Category.assoc, B.e_idem]
  exact B.mul_supp

/-- The range multiplication absorbs the projection on the second factor. -/
theorem whiskerLeft_mul : (H ◁ B.e) ≫ B.mul = B.mul := whiskerLeft_proj_comp B.e_idem B.tensor_mul

/-- The range multiplication absorbs the projection on the first factor. -/
theorem whiskerRight_mul : (B.e ▷ H) ≫ B.mul = B.mul := whiskerRight_proj_comp B.e_idem B.tensor_mul

/-- The adjoint multiplication absorbs the projection. -/
theorem proj_adjoint_mul : B.e ≫ D.adjoint B.mul = D.adjoint B.mul := by
  rw [← B.e_adj, ← D.adjoint_comp, B.mul_proj]

/-- The adjoint multiplication lands in the tensor of ranges. -/
theorem adjoint_mul_tensor : D.adjoint B.mul ≫ (B.e ⊗ₘ B.e) = D.adjoint B.mul := by
  have h := congrArg D.adjoint B.tensor_mul
  rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, B.e_adj] at h
  exact h

/-- The adjoint multiplication is fixed by the projection on the second factor. -/
theorem adjoint_mul_whiskerLeft : D.adjoint B.mul ≫ (H ◁ B.e) = D.adjoint B.mul := by
  rw [← B.adjoint_mul_tensor, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, B.e_idem]

/-- The adjoint multiplication is fixed by the projection on the first factor. -/
theorem adjoint_mul_whiskerRight : D.adjoint B.mul ≫ (B.e ▷ H) = D.adjoint B.mul := by
  rw [← B.adjoint_mul_tensor, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.comp_id, B.e_idem]

/-- The ranges: the object `rangeObj e`. -/
abbrev rObj : DaggerKaroubi D.toComplexDagger := rangeObj B.e B.e_idem B.e_adj

/-- The product as a map of ranges. -/
def rMul : B.rObj ⊗ B.rObj ⟶ B.rObj := rangeHom B.mul B.mul_supp

/-- The unit as a map of ranges. -/
def rUnit : 𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ B.rObj :=
  rangeHom B.unit (by change 𝟙 (𝟙_ C) ≫ B.unit ≫ B.e = B.unit; rw [Category.id_comp, B.unit_supp])

/-! #### Projections next to the structure maps -/

/-- The projection on the second factor may be dropped before the multiplication. -/
theorem tensor_e_mul {X : C} (f : X ⟶ H) : (f ⊗ₘ B.e) ≫ B.mul = (f ▷ H) ≫ B.mul :=
  tensor_proj_right f B.whiskerLeft_mul

/-- The projection on the first factor may be dropped before the multiplication. -/
theorem e_tensor_mul {X : C} (f : X ⟶ H) : (B.e ⊗ₘ f) ≫ B.mul = (H ◁ f) ≫ B.mul :=
  tensor_proj_left f B.whiskerRight_mul

/-- The threefold tensor power of the unit projection commutes with the associator. -/
theorem proj3_assoc :
    ((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom = (α_ H H H).hom ≫ (B.e ⊗ₘ (B.e ⊗ₘ B.e)) :=
  associator_naturality _ _ _

/-- The threefold tensor power of the unit projection commutes with the inverse associator. -/
theorem proj3_assoc_inv :
    (B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv = (α_ H H H).inv ≫ ((B.e ⊗ₘ B.e) ⊗ₘ B.e) :=
  associator_inv_naturality _ _ _

/-- The two right legs of `e ⊗ (e ⊗ e)` are absorbed by a map supported on `e ⊗ e`. -/
theorem proj3_whiskerLeft {Z : C} {f : H ⊗ H ⟶ Z} (hf : (B.e ⊗ₘ B.e) ≫ f = f) :
    (B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (H ◁ f) = B.e ⊗ₘ f := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hf]

/-- The two left legs of `(e ⊗ e) ⊗ e` are absorbed by a map supported on `e ⊗ e`. -/
theorem proj3_whiskerRight {Z : C} {f : H ⊗ H ⟶ Z} (hf : (B.e ⊗ₘ B.e) ≫ f = f) :
    ((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (f ▷ H) = f ⊗ₘ B.e := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hf]

/-- A map whose right output leg is in the range absorbs `e` on the third leg after the inverse
associator. -/
theorem tensor_assoc_inv_absorb {W : C} {f : H ⊗ H ⟶ H ⊗ H} (hf : f ≫ (H ◁ B.e) = f)
    (g : H ⊗ H ⟶ W) :
    (B.e ⊗ₘ f) ≫ (α_ H H H).inv ≫ (g ⊗ₘ B.e) = (B.e ⊗ₘ f) ≫ (α_ H H H).inv ≫ (g ▷ H) := by
  rw [MonoidalCategory.tensorHom_def' g B.e, ← Category.assoc (α_ H H H).inv,
    ← MonoidalCategory.associator_inv_naturality_right, ← Category.assoc, ← Category.assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hf, Category.assoc]

/-- The same with the identity on the first leg. -/
theorem whiskerLeft_assoc_inv_absorb {W : C} {f : H ⊗ H ⟶ H ⊗ H} (hf : f ≫ (H ◁ B.e) = f)
    (g : H ⊗ H ⟶ W) :
    (H ◁ f) ≫ (α_ H H H).inv ≫ (g ⊗ₘ B.e) = (H ◁ f) ≫ (α_ H H H).inv ≫ (g ▷ H) := by
  rw [MonoidalCategory.tensorHom_def' g B.e, ← Category.assoc (α_ H H H).inv,
    ← MonoidalCategory.associator_inv_naturality_right, ← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hf, Category.assoc]

/-- A map whose left output leg is in the range absorbs `e` on the first leg after the associator. -/
theorem whiskerRight_assoc_absorb {W : C} {f : H ⊗ H ⟶ H ⊗ H} (hf : f ≫ (B.e ▷ H) = f)
    (g : H ⊗ H ⟶ W) :
    (f ▷ H) ≫ (α_ H H H).hom ≫ (B.e ⊗ₘ g) = (f ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ g) := by
  rw [MonoidalCategory.tensorHom_def B.e g, ← Category.assoc (α_ H H H).hom,
    ← MonoidalCategory.associator_naturality_left, ← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, hf, Category.assoc]

/-! #### The laws on the ranges -/

/-- The product of the vacuum on its range is associative. -/
theorem r_mul_assoc : (B.rMul ▷ B.rObj) ≫ B.rMul =
    (α_ B.rObj B.rObj B.rObj).hom ≫ (B.rObj ◁ B.rMul) ≫ B.rMul := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.mul ⊗ₘ B.e) ≫ B.mul =
    (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.mul) ≫ B.mul
  rw [B.tensor_e_mul, B.e_tensor_mul, B.mul_assoc, B.proj3_assoc, Category.assoc,
    ← Category.assoc (B.e ⊗ₘ (B.e ⊗ₘ B.e)), B.proj3_whiskerLeft B.tensor_mul, B.e_tensor_mul]

/-- The unit of the vacuum on its range is a left unit. -/
theorem r_unit_mul : (λ_ B.rObj).inv ≫ (B.rUnit ▷ B.rObj) ≫ B.rMul = 𝟙 B.rObj := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.e ≫ (λ_ H).inv) ≫ (B.unit ⊗ₘ B.e) ≫ B.mul = B.e
  rw [B.tensor_e_mul, Category.assoc, B.unit_mul, B.e_idem]

/-- The unit of the vacuum on its range is a right unit. -/
theorem r_mul_unit : (ρ_ B.rObj).inv ≫ (B.rObj ◁ B.rUnit) ≫ B.rMul = 𝟙 B.rObj := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.e ≫ (ρ_ H).inv) ≫ (B.e ⊗ₘ B.unit) ≫ B.mul = B.e
  rw [B.e_tensor_mul, Category.assoc, B.mul_unit, B.e_idem]

/-- The vacuum on its range is special. -/
theorem r_special : (DaggerKaroubi.monoidalDagger D).adjoint B.rMul ≫ B.rMul = 𝟙 B.rObj := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint B.mul ≫ B.mul = B.e
  exact B.special

/-- The vacuum on its range satisfies the Frobenius law. -/
theorem r_frobenius : (B.rObj ◁ (DaggerKaroubi.monoidalDagger D).adjoint B.rMul) ≫
    (α_ B.rObj B.rObj B.rObj).inv ≫ (B.rMul ▷ B.rObj) =
      B.rMul ≫ (DaggerKaroubi.monoidalDagger D).adjoint B.rMul := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.e ⊗ₘ D.adjoint B.mul) ≫ ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫
    (B.mul ⊗ₘ B.e) = B.mul ≫ D.adjoint B.mul
  have h1 : (B.e ⊗ₘ D.adjoint B.mul) ≫ (H ◁ (H ◁ B.e)) = B.e ⊗ₘ D.adjoint B.mul := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, B.adjoint_mul_whiskerLeft]
  rw [B.proj3_assoc_inv, Category.assoc,
    tensorHom_comp_tensorHom, B.tensor_mul, B.e_idem, MonoidalCategory.tensorHom_def' B.mul B.e,
    ← Category.assoc (α_ H H H).inv, ← MonoidalCategory.associator_inv_naturality_right,
    ← Category.assoc, ← Category.assoc, h1, MonoidalCategory.tensorHom_def, Category.assoc,
    Category.assoc, B.frobenius, ← Category.assoc, B.whiskerRight_mul]

/-- The special dagger Frobenius algebra of the ranges. -/
def rFrob : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger D) where
  obj := B.rObj
  mul := B.rMul
  unit := B.rUnit
  mul_assoc := B.r_mul_assoc
  unit_mul := B.r_unit_mul
  mul_unit := B.r_mul_unit
  special := B.r_special
  frobenius := B.r_frobenius

end RangeFrobenius

/-- **A vacuum passage on the range of a projection** (Lemmas 15.17 and 15.16): a projection
`e` of an object `H`, a product, a unit and a self-passage of `H` supported on the range of `e`, with the
laws of a `VacuumPassage` written on `H`, the identity of the range being `e`. -/
structure RangePassage (D : MonoidalDagger C) (H : C) extends RangeFrobenius D H where
  self : H ⊗ H ⟶ H ⊗ H
  self_supp : (e ⊗ₘ e) ≫ self ≫ (e ⊗ₘ e) = self
  self_unitary : self ≫ D.adjoint self = e ⊗ₘ e
  self_adjoint : D.adjoint self = self
  self_mul : (mul ▷ H) ≫ self = (α_ H H H).hom ≫ (H ◁ self) ≫ (α_ H H H).inv ≫ (self ▷ H) ≫
    (α_ H H H).hom ≫ (H ◁ mul)
  self_unit : (λ_ H).inv ≫ (unit ▷ H) ≫ self = e ≫ (ρ_ H).inv ≫ (H ◁ unit)
  self_braid : (self ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ self) ≫ (α_ H H H).inv ≫ (self ▷ H) ≫
      (α_ H H H).hom =
    (α_ H H H).hom ≫ (H ◁ self) ≫ (α_ H H H).inv ≫ (self ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ self)

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- The self-crossing absorbs the projections on its source. -/
theorem tensor_self : (B.e ⊗ₘ B.e) ≫ B.self = B.self := by
  conv_lhs => rw [← B.self_supp]
  rw [← Category.assoc, tensor_proj_idem B.e_idem, B.self_supp]

/-- The self-crossing lands in the tensor of ranges. -/
theorem self_tensor : B.self ≫ (B.e ⊗ₘ B.e) = B.self := by
  conv_lhs => rw [← B.self_supp]
  rw [Category.assoc, Category.assoc, tensor_proj_idem B.e_idem]
  exact B.self_supp

/-- The self-crossing absorbs the projection on the second factor. -/
theorem whiskerLeft_self : (H ◁ B.e) ≫ B.self = B.self := whiskerLeft_proj_comp B.e_idem B.tensor_self

/-- The self-duality absorbs the unit projection on the first input. -/
theorem whiskerRight_self : (B.e ▷ H) ≫ B.self = B.self :=
  whiskerRight_proj_comp B.e_idem B.tensor_self

/-- The self-crossing is fixed by the projection on its second output. -/
theorem self_whiskerLeft : B.self ≫ (H ◁ B.e) = B.self := by
  rw [← B.self_tensor, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    B.e_idem]

/-- The self-crossing is fixed by the projection on its first output. -/
theorem self_whiskerRight : B.self ≫ (B.e ▷ H) = B.self := by
  rw [← B.self_tensor, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    B.e_idem]

/-- The self-passage as a map of ranges. -/
def rSelf : B.rObj ⊗ B.rObj ⟶ B.rObj ⊗ B.rObj := rangeHom B.self B.self_supp

/-- In the self-duality, the unit projection on the second input can be dropped. -/
theorem tensor_e_self {X : C} (f : X ⟶ H) : (f ⊗ₘ B.e) ≫ B.self = (f ▷ H) ≫ B.self :=
  tensor_proj_right f B.whiskerLeft_self

/-- The projection on the first factor may be dropped before the self-crossing. -/
theorem e_tensor_self {X : C} (f : X ⟶ H) : (B.e ⊗ₘ f) ≫ B.self = (H ◁ f) ≫ B.self :=
  tensor_proj_left f B.whiskerRight_self

/-- The self-crossing squares to the projection of the tensor. -/
theorem self_self : B.self ≫ B.self = B.e ⊗ₘ B.e := by
  have h := B.self_unitary
  rwa [B.self_adjoint] at h

/-- The self-duality moves the unit from the left factor to the right factor, on underlying maps. -/
theorem r_unitFlip_und : (B.e ≫ (λ_ H).inv) ≫ (B.unit ⊗ₘ B.e) ≫ B.self =
    (B.e ≫ (ρ_ H).inv) ≫ (B.e ⊗ₘ B.unit) := by
  rw [B.tensor_e_self, Category.assoc, B.self_unit, ← Category.assoc, B.e_idem,
    MonoidalCategory.tensorHom_def B.e B.unit, Category.assoc, ← Category.assoc (ρ_ H).inv,
    ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, ← Category.assoc B.e B.e,
    B.e_idem]

/-- The self-passage as a passage of ranges. -/
def rPass : Passage (DaggerKaroubi.monoidalDagger D) B.rObj B.rObj where
  map := B.rSelf
  unitary_left := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change B.self ≫ D.adjoint B.self = B.e ⊗ₘ B.e
    exact B.self_unitary
  unitary_right := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change D.adjoint B.self ≫ B.self = B.e ⊗ₘ B.e
    rw [B.self_adjoint]
    exact B.self_self

/-- The underlying map of `α ≫ (A ◁ s) ≫ α⁻¹ ≫ (s ▷ A) ≫ α` on the ranges, with the projections
absorbed. -/
theorem und_cable_self :
    (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) ≫
      ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫ (B.self ⊗ₘ B.e) ≫
        (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) =
    (α_ H H H).hom ≫ (B.e ⊗ₘ B.self) ≫ (α_ H H H).inv ≫ (B.self ▷ H) ≫ (α_ H H H).hom ≫
      (B.e ⊗ₘ (B.e ⊗ₘ B.e)) := by
  rw [B.proj3_assoc, B.proj3_assoc_inv]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, B.e_idem, B.tensor_self]
  rw [reassoc_of% (B.tensor_assoc_inv_absorb B.self_whiskerLeft B.self)]

/-- The self-passage of the vacuum on its range is natural for the product. -/
theorem r_self_mul : B.rPass.MulNatural B.rFrob := by
  unfold Passage.MulNatural
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.mul ⊗ₘ B.e) ≫ B.self = (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) ≫
    ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫ (B.self ⊗ₘ B.e) ≫
    (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.mul)
  have hc := B.und_cable_self
  simp only [Category.assoc] at hc ⊢
  rw [reassoc_of% hc, tensorHom_comp_tensorHom, B.e_idem, B.tensor_mul,
    B.whiskerRight_assoc_absorb B.self_whiskerRight, ← B.proj3_whiskerLeft B.tensor_self]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ H H H).hom (B.e ⊗ₘ (B.e ⊗ₘ B.e)), ← B.proj3_assoc, Category.assoc,
    ← B.self_mul, ← Category.assoc, B.proj3_whiskerRight B.tensor_mul]

/-- The self-passage of the vacuum on its range flips the unit. -/
theorem r_self_unit : B.rPass.UnitFlip B.rFrob := by
  unfold Passage.UnitFlip
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.e ≫ (λ_ H).inv) ≫ (B.unit ⊗ₘ B.e) ≫ B.self = (B.e ≫ (ρ_ H).inv) ≫ (B.e ⊗ₘ B.unit)
  exact B.r_unitFlip_und

/-- The self-passage of the vacuum on its range satisfies the braid relation. -/
theorem r_self_braid : (B.rPass.map ▷ B.rObj) ≫ (α_ B.rObj B.rObj B.rObj).hom ≫
    (B.rObj ◁ B.rPass.map) ≫ (α_ B.rObj B.rObj B.rObj).inv ≫ (B.rPass.map ▷ B.rObj) ≫
      (α_ B.rObj B.rObj B.rObj).hom =
    (α_ B.rObj B.rObj B.rObj).hom ≫ (B.rObj ◁ B.rPass.map) ≫ (α_ B.rObj B.rObj B.rObj).inv ≫
      (B.rPass.map ▷ B.rObj) ≫ (α_ B.rObj B.rObj B.rObj).hom ≫ (B.rObj ◁ B.rPass.map) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.self ⊗ₘ B.e) ≫ (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) ≫
      ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫ (B.self ⊗ₘ B.e) ≫
      (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) =
    (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) ≫
      ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫ (B.self ⊗ₘ B.e) ≫
      (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self)
  have hc := B.und_cable_self
  have htail : (B.self ▷ H) ≫ (α_ H H H).hom ≫ (B.e ⊗ₘ (B.e ⊗ₘ B.e)) =
      (B.self ⊗ₘ B.e) ≫ (α_ H H H).hom := by
    rw [← B.proj3_assoc, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, B.self_tensor,
      Category.id_comp]
  have hL : (B.self ⊗ₘ B.e) ≫ (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) ≫
      ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫ (B.self ⊗ₘ B.e) ≫
      (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) =
      ((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (B.self ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.self) ≫
        (α_ H H H).inv ≫ (B.self ▷ H) ≫ (α_ H H H).hom := by
    rw [hc, ← B.proj3_whiskerRight B.tensor_self]
    simp only [Category.assoc]
    rw [reassoc_of% (B.whiskerRight_assoc_absorb B.self_whiskerRight B.self), htail,
      reassoc_of% (B.whiskerLeft_assoc_inv_absorb B.self_whiskerLeft B.self)]
  have hR : (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) ≫
      ((B.e ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ H H H).inv) ≫ (B.self ⊗ₘ B.e) ≫
      (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ B.self) =
      ((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom ≫ (H ◁ B.self) ≫ (α_ H H H).inv ≫ (B.self ▷ H) ≫
        (α_ H H H).hom ≫ (H ◁ B.self) := by
    simp only [Category.assoc] at hc ⊢
    rw [reassoc_of% hc, tensorHom_comp_tensorHom, B.e_idem, B.tensor_self,
      B.whiskerRight_assoc_absorb B.self_whiskerRight, ← B.proj3_whiskerLeft B.tensor_self]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ H H H).hom (B.e ⊗ₘ (B.e ⊗ₘ B.e)), ← B.proj3_assoc, Category.assoc]
  rw [hL, hR, B.self_braid]

/-- **The vacuum passage of the ranges.** -/
def toVacuumPassage : VacuumPassage (DaggerKaroubi.monoidalDagger D) where
  toFrobeniusAlgebra := B.rFrob
  self := B.rPass
  self_adjoint := DaggerKaroubi.underlying_injective D.toComplexDagger
    (by change D.adjoint B.self = B.self; exact B.self_adjoint)
  self_mul := B.r_self_mul
  self_unit := B.r_self_unit
  self_braid := B.r_self_braid

/-- The separability projection of `H` formed with the range maps is supported on the range. -/
theorem proj_sepMorW : B.e ≫ sepMorW D B.mul B.unit B.self = sepMorW D B.mul B.unit B.self := by
  have hs : (H ◁ (H ◁ B.e)) ≫ (H ◁ (B.self ≫ B.mul)) = H ◁ (B.self ≫ B.mul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, B.whiskerLeft_self]
  unfold sepMorW
  calc B.e ≫ (λ_ H).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ (α_ H H H).hom ≫
        (H ◁ (B.self ≫ B.mul)) ≫ B.mul
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ B.e) ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H)) ⊗≫ (H ◁ (B.self ≫ B.mul)) ≫
          B.mul := by monoidal
    _ = 𝟙 _ ⊗≫ (((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ ((H ⊗ H) ◁ B.e)) ⊗≫ (H ◁ (B.self ≫ B.mul)) ≫
          B.mul := by rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ⊗≫
          ((H ◁ (H ◁ B.e)) ≫ (H ◁ (B.self ≫ B.mul))) ≫ B.mul := by monoidal
    _ = (λ_ H).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ (α_ H H H).hom ≫
          (H ◁ (B.self ≫ B.mul)) ≫ B.mul := by rw [hs]; monoidal

/-- **The separability projection of the ranges** has the underlying map `sepMorW D mul unit self`. -/
theorem und_sepMorW : DaggerKaroubi.underlying D.toComplexDagger
    (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
      sepMorW D B.mul B.unit B.self := by
  change (B.e ≫ (λ_ H).inv) ≫ ((B.unit ≫ D.adjoint B.mul) ⊗ₘ B.e) ≫
      (((B.e ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ H H H).hom) ≫ (B.e ⊗ₘ (B.self ≫ B.mul)) ≫ B.mul =
    sepMorW D B.mul B.unit B.self
  have hs : (H ◁ (H ◁ B.e)) ≫ (H ◁ (B.self ≫ B.mul)) = H ◁ (B.self ≫ B.mul) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, B.whiskerLeft_self]
  simp only [Category.assoc]
  rw [B.e_tensor_mul, tensorHom_comp_tensorHom_assoc, Category.assoc B.unit, B.adjoint_mul_tensor,
    B.e_idem, MonoidalCategory.tensorHom_def (B.unit ≫ D.adjoint B.mul) B.e, Category.assoc,
    MonoidalCategory.associator_naturality_right_assoc, reassoc_of% hs]
  exact B.proj_sepMorW

end RangePassage

/-- **A vacuum with its centre projection on the range of a projection** (Lemma 15.17): a range passage
with `d_B > 0` whose separability projection `Z = sepMorW D mul unit self` is self-adjoint and satisfies
`m^* (1 ⊗ Z) m = d_B⁻¹ e`, written on `H`. -/
structure RangeCentre (D : MonoidalDagger C) (H : C) extends RangePassage D H where
  dB : ℝ
  dB_pos : 0 < dB
  centre_adjoint : D.adjoint (sepMorW D mul unit self) = sepMorW D mul unit self
  centre_column : D.adjoint mul ≫ (H ◁ sepMorW D mul unit self) ≫ mul = ((dB : ℂ)⁻¹) • e

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- The separability morphism of the range algebra is self-adjoint. -/
theorem r_centre_adjoint :
    (DaggerKaroubi.monoidalDagger D).adjoint
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
      sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  have h := B.und_sepMorW
  exact (congrArg D.adjoint h).trans (B.centre_adjoint.trans h.symm)

/-- The column identity of the vacuum on its range: coproduct, separability map and product give `1
    / d_B` times the identity. -/
theorem r_centre_column : (DaggerKaroubi.monoidalDagger D).adjoint B.rMul ≫
    (B.rObj ◁ sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ≫ B.rMul =
      ((B.dB : ℂ)⁻¹) • 𝟙 B.rObj := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  have h := B.und_sepMorW
  have key : D.adjoint B.mul ≫ (B.e ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul =
      ((B.dB : ℂ)⁻¹) • B.e := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (D.adjoint B.mul),
      B.adjoint_mul_whiskerRight, B.centre_column]
  exact (congrArg (fun z : H ⟶ H => D.adjoint B.mul ≫ (B.e ⊗ₘ z) ≫ B.mul) h).trans key

/-- **The vacuum with its centre projection of the ranges.** -/
def toVacuumCentre : VacuumCentre (DaggerKaroubi.monoidalDagger D) where
  toVacuumPassage := B.toVacuumPassage
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := B.r_centre_adjoint
  centre_column := B.r_centre_column

end RangeCentre

/-- **A vacuum block on the range of a projection** (Lemmas 15.17 and 15.21): a range passage whose
unit has squared norm `d_B > 0` and whose separability projection is `d_B⁻¹ η^* η`, written on `H`. -/
structure RangeBlock (D : MonoidalDagger C) (H : C) extends RangePassage D H where
  dB : ℝ
  dB_pos : 0 < dB
  unit_norm : unit ≫ D.adjoint unit = (dB : ℂ) • 𝟙 (𝟙_ C)
  neutral : sepMorW D mul unit self = ((dB : ℂ)⁻¹) • (D.adjoint unit ≫ unit)

namespace RangeBlock

variable {D : MonoidalDagger C} {H : C} (B : RangeBlock D H)

end RangeBlock

end SymPlGH.Evaluation.Odd.Structure
