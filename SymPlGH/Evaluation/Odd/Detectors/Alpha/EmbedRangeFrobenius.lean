module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.EmbedFrobenius
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# Range Frobenius algebras of one-summand objects of the matrix envelope (Section 44)

Section 44 and Lemma 15.17: a range Frobenius
algebra of `C` on an object is one on its one-summand object in `Mat_ C`, with the same projection, product and unit
as the single blocks (`embedRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmbR (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnitR : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensorR (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- **The range Frobenius algebra of a one-summand object**, with the same projection, product and unit. -/
def embedRange {H : C} (B : RangeFrobenius d H) : RangeFrobenius (monoidalDagger d) ((E).obj H) where
  e := blockMap (X := (E).obj H) (Y := (E).obj H) fun _ _ => B.e
  e_idem := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    exact B.e_idem
  e_adj := by
    apply Mat_.hom_ext
    intro i j
    rw [monoidalDagger_adjoint_apply]
    exact B.e_adj
  mul := blockMap (X := (E).obj H ⊗ (E).obj H) (Y := (E).obj H) fun _ _ => B.mul
  mul_supp := by
    apply Mat_.hom_ext
    intro i j
    rw [MonoidalCategory.tensorHom_def]
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerRight_entry, whiskerLeft_entry, id_entry, id_entry]
    change ((B.e ⊗ₘ 𝟙 H) ≫ (𝟙 H ⊗ₘ B.e)) ≫ B.mul ≫ B.e = B.mul
    rw [tensorHom_id, id_tensorHom, ← MonoidalCategory.tensorHom_def]
    exact B.mul_supp
  unit := unitMap fun _ => B.unit
  unit_supp := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    exact B.unit_supp
  mul_assoc := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerRight_entry, whiskerLeft_entry, id_entry, id_entry, assoc_hom_entry]
    change (B.mul ⊗ₘ 𝟙 H) ≫ B.mul = (α_ H H H).hom ≫ (𝟙 H ⊗ₘ B.mul) ≫ B.mul
    rw [id_tensorHom, tensorHom_id]
    exact B.mul_assoc
  unit_mul := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerRight_entry, id_entry, leftUnitor_inv_entry]
    change (λ_ H).inv ≫ (B.unit ⊗ₘ 𝟙 H) ≫ B.mul = B.e
    rw [tensorHom_id]
    exact B.unit_mul
  mul_unit := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerLeft_entry, id_entry, rightUnitor_inv_entry]
    change (ρ_ H).inv ≫ (𝟙 H ⊗ₘ B.unit) ≫ B.mul = B.e
    rw [id_tensorHom]
    exact B.mul_unit
  special := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [monoidalDagger_adjoint_apply]
    exact B.special
  frobenius := by
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    rw [whiskerLeft_entry, whiskerRight_entry, id_entry, id_entry, assoc_inv_entry,
      monoidalDagger_adjoint_apply, monoidalDagger_adjoint_apply]
    change (𝟙 H ⊗ₘ d.adjoint B.mul) ≫ (α_ H H H).inv ≫ (B.mul ⊗ₘ 𝟙 H) = B.mul ≫ d.adjoint B.mul
    rw [id_tensorHom, tensorHom_id]
    exact B.frobenius

/-- Every entry of the projection of an embedded range Frobenius algebra is the projection `B.e`. -/
theorem embedRange_e_apply {H : C} (B : RangeFrobenius d H) (i j) :
    ((embedRange B).e : Mat_.Hom _ _) i j = B.e := rfl

/-- Every entry of the multiplication of an embedded range Frobenius algebra is the multiplication
    `B.mul`. -/
theorem embedRange_mul_apply {H : C} (B : RangeFrobenius d H) (i j) :
    ((embedRange B).mul : Mat_.Hom _ _) i j = B.mul := rfl

/-- Every entry of the unit of an embedded range Frobenius algebra is the unit `B.unit`. -/
theorem embedRange_unit_apply {H : C} (B : RangeFrobenius d H) (i j) :
    ((embedRange B).unit : Mat_.Hom _ _) i j = B.unit := rfl

end SymPlGH.Evaluation.Odd.Detectors.Envelope
