module

public import SymPlGH.Evaluation.Odd.Structure.Opened
public import SymPlGH.Tensor.Symmetry.Changed

/-!
# A Frobenius algebra carried onto the range of an isometry (Section 15)

Lemma 15.17, Lemma 15.16 (the code is spanned by its atoms, on which the product is the
copying product).

For a special dagger Frobenius algebra `A`, an isometry `b : A → Z` (`b b^* = 1`, composition read left to right), and
maps `m₀ : Z ⊗ Z → Z`, `u₀ : 1 → Z` with `(b ⊗ b) m₀ = c (m_A b)` and `u₀ = c' (η_A b)`:

* `isoRangeE d b := b^* b`, the range projection: idempotent and self-adjoint (`isoRangeE_idem`, `isoRangeE_adj`);
* `isoRangeMul d b m₀ := (e ⊗ e) m₀ e`, with `isoRangeMul_eq`: `= c ((b^* ⊗ b^*) m_A b)`, and the closure
  `isoRange_closure`: `(e ⊗ e) m₀ e = (e ⊗ e) m₀`;
* **the laws of a special dagger Frobenius algebra on the range**, cut by `e` on the passive legs:
  `isoRangeMul_proj`, `tensor_isoRangeMul`, `isoRange_unit_proj`, `isoRangeMul_assoc`, `isoRange_unit_mul`,
  `isoRange_mul_unit` (when `c c' = 1`), `isoRangeMul_special` (with the scalar `c̄ c`) and `isoRangeMul_frobenius`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

private theorem smul_tensorHom' {W X Y Z : C} (c : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    ← MonoidalCategory.tensorHom_def]

private theorem tensorHom_smul' {W X Y Z : C} (c : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    ← MonoidalCategory.tensorHom_def]

namespace FrobeniusAlgebra

section Range

variable {X Z : C}

/-- **The range projection of a map** `b`: `b^* b`. -/
def isoRangeE (d : MonoidalDagger C) (b : X ⟶ Z) : Z ⟶ Z := d.adjoint b ≫ b

/-- **The compression of a product of `Z` to the range of `b`**: `(e ⊗ e) m₀ e`. -/
def isoRangeMul (d : MonoidalDagger C) (b : X ⟶ Z) (m₀ : Z ⊗ Z ⟶ Z) : Z ⊗ Z ⟶ Z :=
  (isoRangeE d b ⊗ₘ isoRangeE d b) ≫ m₀ ≫ isoRangeE d b

/-- The range projection is self-adjoint. -/
theorem isoRangeE_adj (b : X ⟶ Z) : d.adjoint (isoRangeE d b) = isoRangeE d b := by
  rw [isoRangeE, d.adjoint_comp, d.adjoint_adjoint]

variable {b : X ⟶ Z} (hb : b ≫ d.adjoint b = 𝟙 X)
include hb

/-- The isometry `b` is fixed by its range projection. -/
theorem comp_isoRangeE : b ≫ isoRangeE d b = b := by
  rw [isoRangeE, ← Category.assoc, hb, Category.id_comp]

/-- The adjoint of `b` absorbs the range projection of `b`. -/
theorem isoRangeE_comp_adjoint : isoRangeE d b ≫ d.adjoint b = d.adjoint b := by
  rw [isoRangeE, Category.assoc, hb, Category.comp_id]

/-- The range projection is idempotent. -/
theorem isoRangeE_idem : isoRangeE d b ≫ isoRangeE d b = isoRangeE d b := by
  rw [isoRangeE, Category.assoc, ← Category.assoc b, hb, Category.id_comp]

/-- The tensor square of the isometry `b` followed by its adjoint is the identity. -/
theorem tensor_comp_adjoint : (b ⊗ₘ b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) = 𝟙 (X ⊗ X) := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, hb, MonoidalCategory.id_tensorHom_id]

end Range

/-- **The adjoint of the carried product.** -/
theorem adjoint_carried (A : FrobeniusAlgebra d) {Z : C} (b : A.obj ⟶ Z) (c : ℂ) :
    d.adjoint (c • ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b)) =
      (starRingEnd ℂ c) • (d.adjoint b ≫ d.adjoint A.mul ≫ (b ⊗ₘ b)) := by
  rw [map_smulₛₗ, d.adjoint_comp, d.adjoint_comp, SymPlGH.Tensor.Symmetry.adjoint_tensorHom d, d.adjoint_adjoint,
    Category.assoc]

section Carried

variable (A : FrobeniusAlgebra d) {Z : C} {b : A.obj ⟶ Z} (hb : b ≫ d.adjoint b = 𝟙 A.obj)
  {m₀ : Z ⊗ Z ⟶ Z} {c : ℂ} (hm : (b ⊗ₘ b) ≫ m₀ = c • (A.mul ≫ b))
include hb hm

private theorem tensorE_m₀ : (isoRangeE d b ⊗ₘ isoRangeE d b) ≫ m₀ =
    c • ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b) := by
  have e : (isoRangeE d b ⊗ₘ isoRangeE d b) = (d.adjoint b ⊗ₘ d.adjoint b) ≫ (b ⊗ₘ b) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    rfl
  rw [e, Category.assoc, hm, Linear.comp_smul]

/-- **The compressed product is the product of `A` carried by `b`**: `(e ⊗ e) m₀ e = c (b^* ⊗ b^*) m_A b`. -/
theorem isoRangeMul_eq : isoRangeMul d b m₀ = c • ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b) := by
  rw [isoRangeMul, ← Category.assoc, tensorE_m₀ A hb hm, Linear.smul_comp]
  simp only [Category.assoc, comp_isoRangeE hb]

/-- The compressed product lands in the range. -/
theorem isoRangeMul_proj : isoRangeMul d b m₀ ≫ isoRangeE d b = isoRangeMul d b m₀ := by
  rw [isoRangeMul_eq A hb hm, Linear.smul_comp]
  simp only [Category.assoc, comp_isoRangeE hb]

/-- The compressed product sees only the range. -/
theorem tensor_isoRangeMul :
    (isoRangeE d b ⊗ₘ isoRangeE d b) ≫ isoRangeMul d b m₀ = isoRangeMul d b m₀ := by
  rw [isoRangeMul_eq A hb hm, Linear.comp_smul, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    isoRangeE_comp_adjoint hb]

/-- **The compressed product is associative on the range.** -/
theorem isoRangeMul_assoc :
    (isoRangeMul d b m₀ ⊗ₘ isoRangeE d b) ≫ isoRangeMul d b m₀ =
      (α_ Z Z Z).hom ≫ (isoRangeE d b ⊗ₘ isoRangeMul d b m₀) ≫ isoRangeMul d b m₀ := by
  have l : ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b ⊗ₘ isoRangeE d b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) =
      ((d.adjoint b ⊗ₘ d.adjoint b) ⊗ₘ d.adjoint b) ≫ (A.mul ⊗ₘ 𝟙 A.obj) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      isoRangeE_comp_adjoint hb, Category.assoc, Category.assoc, hb, Category.comp_id, Category.comp_id]
  have r : (isoRangeE d b ⊗ₘ (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) =
      (d.adjoint b ⊗ₘ (d.adjoint b ⊗ₘ d.adjoint b)) ≫ (𝟙 A.obj ⊗ₘ A.mul) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      isoRangeE_comp_adjoint hb, Category.assoc, Category.assoc, hb, Category.comp_id, Category.comp_id]
  rw [isoRangeMul_eq A hb hm]
  simp only [smul_tensorHom', tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  calc ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b ⊗ₘ isoRangeE d b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b
      = ((d.adjoint b ⊗ₘ d.adjoint b) ⊗ₘ d.adjoint b) ≫ ((A.mul ▷ A.obj) ≫ A.mul) ≫ b := by
        rw [← Category.assoc, l, MonoidalCategory.tensorHom_id]
        simp only [Category.assoc]
    _ = (α_ Z Z Z).hom ≫ (d.adjoint b ⊗ₘ (d.adjoint b ⊗ₘ d.adjoint b)) ≫ ((A.obj ◁ A.mul) ≫ A.mul) ≫ b := by
        rw [A.mul_assoc]
        simp only [Category.assoc]
        rw [MonoidalCategory.associator_naturality_assoc]
    _ = (α_ Z Z Z).hom ≫ (isoRangeE d b ⊗ₘ (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b) ≫
          (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b := by
        rw [← Category.assoc (isoRangeE d b ⊗ₘ _), r, MonoidalCategory.id_tensorHom]
        simp only [Category.assoc]

/-- **The compressed product is special up to the scalar `c̄ c`**: `m^* m = c̄ c e`. -/
theorem isoRangeMul_special :
    d.adjoint (isoRangeMul d b m₀) ≫ isoRangeMul d b m₀ = (starRingEnd ℂ c * c) • isoRangeE d b := by
  rw [isoRangeMul_eq A hb hm, adjoint_carried A b c, Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  calc (d.adjoint b ≫ d.adjoint A.mul ≫ (b ⊗ₘ b)) ≫ (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b
      = d.adjoint b ≫ (d.adjoint A.mul ≫ ((b ⊗ₘ b) ≫ (d.adjoint b ⊗ₘ d.adjoint b)) ≫ A.mul) ≫ b := by
        simp only [Category.assoc]
    _ = isoRangeE d b := by
        rw [tensor_comp_adjoint hb, Category.id_comp, A.special, Category.id_comp]
        rfl

/-- **The compressed product satisfies the Frobenius law on the range**, cut by `e` on the passive legs. -/
theorem isoRangeMul_frobenius :
    (isoRangeE d b ⊗ₘ d.adjoint (isoRangeMul d b m₀)) ≫ (α_ Z Z Z).inv ≫ (isoRangeMul d b m₀ ⊗ₘ isoRangeE d b) =
      isoRangeMul d b m₀ ≫ d.adjoint (isoRangeMul d b m₀) := by
  rw [isoRangeMul_eq A hb hm, adjoint_carried A b c, tensorHom_smul', smul_tensorHom', Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, smul_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have left : isoRangeE d b ⊗ₘ (d.adjoint b ≫ d.adjoint A.mul ≫ (b ⊗ₘ b)) =
      (d.adjoint b ⊗ₘ d.adjoint b) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (b ⊗ₘ (b ⊗ₘ b)) := by
    rw [isoRangeE, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have right : ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b) ⊗ₘ isoRangeE d b =
      ((d.adjoint b ⊗ₘ d.adjoint b) ⊗ₘ d.adjoint b) ≫ (A.mul ▷ A.obj) ≫ (b ⊗ₘ b) := by
    rw [isoRangeE, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have mid : (b ⊗ₘ (b ⊗ₘ b)) ≫ (α_ Z Z Z).inv ≫ ((d.adjoint b ⊗ₘ d.adjoint b) ⊗ₘ d.adjoint b) =
      (α_ A.obj A.obj A.obj).inv := by
    rw [← Category.assoc, MonoidalCategory.associator_inv_naturality, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hb,
      MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id]
  calc (isoRangeE d b ⊗ₘ (d.adjoint b ≫ d.adjoint A.mul ≫ (b ⊗ₘ b))) ≫ (α_ Z Z Z).inv ≫
        ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b ⊗ₘ isoRangeE d b)
      = (d.adjoint b ⊗ₘ d.adjoint b) ≫
          ((A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj)) ≫ (b ⊗ₘ b) := by
        rw [left, right, ← mid]
        simp only [Category.assoc]
    _ = ((d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b) ≫ d.adjoint b ≫ d.adjoint A.mul ≫ (b ⊗ₘ b) := by
        rw [A.frobenius]
        simp only [Category.assoc]
        rw [← Category.assoc b, hb, Category.id_comp]

variable {u₀ : 𝟙_ C ⟶ Z} {c' : ℂ} (hu : u₀ = c' • (A.unit ≫ b))
include hu

/-- The unit lies in the range. -/
theorem isoRange_unit_proj : u₀ ≫ isoRangeE d b = u₀ := by
  rw [hu, Linear.smul_comp, Category.assoc, comp_isoRangeE hb]

variable (hcc : c * c' = 1)
include hcc

/-- **The unit is a left unit of the compressed product on the range.** -/
theorem isoRange_unit_mul : (λ_ Z).inv ≫ (u₀ ⊗ₘ isoRangeE d b) ≫ isoRangeMul d b m₀ = isoRangeE d b := by
  have t : (A.unit ≫ b ⊗ₘ isoRangeE d b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) = A.unit ⊗ₘ d.adjoint b := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hb, Category.comp_id,
      isoRangeE_comp_adjoint hb]
  have n : (λ_ Z).inv ≫ (A.unit ⊗ₘ d.adjoint b) = d.adjoint b ≫ (λ_ A.obj).inv ≫ (A.unit ▷ A.obj) := by
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality,
      Category.assoc]
  rw [isoRangeMul_eq A hb hm, hu]
  simp only [smul_tensorHom', Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [hcc, one_smul]
  calc (λ_ Z).inv ≫ (A.unit ≫ b ⊗ₘ isoRangeE d b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b
      = ((λ_ Z).inv ≫ (A.unit ⊗ₘ d.adjoint b)) ≫ A.mul ≫ b := by
        rw [reassoc_of% t, Category.assoc]
    _ = d.adjoint b ≫ ((λ_ A.obj).inv ≫ (A.unit ▷ A.obj) ≫ A.mul) ≫ b := by
        rw [n]
        simp only [Category.assoc]
    _ = isoRangeE d b := by
        rw [A.unit_mul, Category.id_comp]
        rfl

/-- **The unit is a right unit of the compressed product on the range.** -/
theorem isoRange_mul_unit : (ρ_ Z).inv ≫ (isoRangeE d b ⊗ₘ u₀) ≫ isoRangeMul d b m₀ = isoRangeE d b := by
  have t : (isoRangeE d b ⊗ₘ A.unit ≫ b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) = d.adjoint b ⊗ₘ A.unit := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hb, Category.comp_id,
      isoRangeE_comp_adjoint hb]
  have n : (ρ_ Z).inv ≫ (d.adjoint b ⊗ₘ A.unit) = d.adjoint b ≫ (ρ_ A.obj).inv ≫ (A.obj ◁ A.unit) := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← MonoidalCategory.rightUnitor_inv_naturality,
      Category.assoc]
  rw [isoRangeMul_eq A hb hm, hu]
  simp only [tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [hcc, one_smul]
  calc (ρ_ Z).inv ≫ (isoRangeE d b ⊗ₘ A.unit ≫ b) ≫ (d.adjoint b ⊗ₘ d.adjoint b) ≫ A.mul ≫ b
      = ((ρ_ Z).inv ≫ (d.adjoint b ⊗ₘ A.unit)) ≫ A.mul ≫ b := by
        rw [reassoc_of% t, Category.assoc]
    _ = d.adjoint b ≫ ((ρ_ A.obj).inv ≫ (A.obj ◁ A.unit) ≫ A.mul) ≫ b := by
        rw [n]
        simp only [Category.assoc]
    _ = isoRangeE d b := by
        rw [A.mul_unit, Category.id_comp]
        rfl

end Carried

end FrobeniusAlgebra

end SymPlGH.Evaluation.Odd.Structure
