module

public import SymPlGH.Evaluation.Odd.Structure.Opened
public import SymPlGH.Decision.Spaces.Pair.Lift

/-!
# The range of a closed projection of a Frobenius algebra (Lemma 15.16)

Lemma 15.16 (`D_0` and `A_0` are special dagger Frobenius subalgebras, with the products `s_R^(1/2) μ` and
`s_L^(1/2) μ` restricted; `μ := s^(1/2) m_C`, `ι := η_C / s^(1/2)`, and `C_0 = B` is special with the product `μ` and
the unit `ι`).

Let `(A, m, η)` be a special dagger Frobenius algebra of a monoidal dagger category and `P` a self-adjoint
idempotent of `A` such that
* the range of `P` is closed under the product with the range on the left: `(P ⊗ 1) m P = (P ⊗ P) m`;
* the unit lies in the range: `η P = η`;
* the restricted product is special up to `c > 0`: `m (P ⊗ P) m^* = c P`.

Then the range of `P`, with the product `c^(-1/2) (P ⊗ P) m P` and the unit `c^(1/2) η`, is a special
dagger Frobenius algebra of the self-adjoint ranges (`RangeClosure.algebra`). The laws are proved on the
underlying maps (`RangeClosure.assoc_under`, `unitLeft_under`, `unitRight_under`, `special_under`,
`frobenius_under`): the projections inside the products are absorbed by the closure, and the coproduct
followed by the projections is the restriction of the coproduct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable (A : FrobeniusAlgebra d) (P : A.obj ⟶ A.obj) (c : ℝ)

/-- **A self-adjoint idempotent of a Frobenius algebra closed under the product**, with the unit in its
range and the restricted product special up to the positive scalar `c`. -/
structure RangeClosure : Prop where
  idem : P ≫ P = P
  sa : d.adjoint P = P
  closed : (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul
  unit : A.unit ≫ P = A.unit
  special : d.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul = (c : ℂ) • P
  pos : 0 < c

/-- The restricted product `(P ⊗ P) m P`. -/
abbrev rangeMul : A.obj ⊗ A.obj ⟶ A.obj := (P ⊗ₘ P) ≫ A.mul ≫ P

omit A P c in
theorem StructureRangeFrobenius.smul_tensorHom' (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.tensorHom_def]
open StructureRangeFrobenius

omit A P c in
theorem StructureRangeFrobenius.tensorHom_smul' (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

omit A P c in
private theorem adjoint_tensorHom' {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
    MonoidalCategory.tensorHom_def']

namespace RangeClosure

variable {A P c} (h : RangeClosure A P c)
include h

/-- The tensor square of the projection is idempotent. -/
theorem pp_idem : (P ⊗ₘ P) ≫ (P ⊗ₘ P) = P ⊗ₘ P := by
  rw [tensorHom_comp_tensorHom, h.idem]

/-- The restricted product needs no projection on its output: `(P ⊗ P) m P = (P ⊗ P) m`. -/
theorem rmul_eq : (P ⊗ₘ P) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul := by
  calc (P ⊗ₘ P) ≫ A.mul ≫ P
      = ((𝟙 A.obj ⊗ₘ P) ≫ (P ⊗ₘ 𝟙 A.obj)) ≫ A.mul ≫ P := by
        rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    _ = (𝟙 A.obj ⊗ₘ P) ≫ ((P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P) := by rw [Category.assoc]
    _ = ((𝟙 A.obj ⊗ₘ P) ≫ (P ⊗ₘ P)) ≫ A.mul := by rw [h.closed, Category.assoc]
    _ = (P ⊗ₘ P) ≫ A.mul := by rw [tensorHom_comp_tensorHom, Category.id_comp, h.idem]

/-- The restricted product absorbs the projection on its left input. -/
theorem rmul_left : (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = rangeMul A P := by
  rw [h.closed, rangeMul, h.rmul_eq]

/-- The range multiplication lands in the range. -/
theorem rmul_P : rangeMul A P ≫ P = rangeMul A P := by
  rw [rangeMul, Category.assoc, Category.assoc, h.idem]

/-- The range multiplication absorbs the projections. -/
theorem pp_rmul : (P ⊗ₘ P) ≫ rangeMul A P = rangeMul A P := by
  rw [rangeMul, ← Category.assoc, h.pp_idem]

/-- The adjoint of the range multiplication is `P`, then the adjoint multiplication, then `P ⊗ P`. -/
theorem adjoint_rmul : d.adjoint (rangeMul A P) = P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by
  rw [rangeMul, d.adjoint_comp, d.adjoint_comp, h.sa, adjoint_tensorHom', h.sa, Category.assoc]

/-- **Associativity of the restricted product**, on the underlying maps of the ranges. -/
theorem assoc_under : (rangeMul A P ⊗ₘ P) ≫ rangeMul A P =
    (((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom) ≫ (P ⊗ₘ rangeMul A P) ≫ rangeMul A P := by
  have hl : (rangeMul A P ⊗ₘ P) ≫ rangeMul A P =
      ((P ⊗ₘ P) ⊗ₘ P) ≫ (A.mul ▷ A.obj) ≫ A.mul ≫ P := by
    calc (rangeMul A P ⊗ₘ P) ≫ rangeMul A P
        = ((rangeMul A P ⊗ₘ P) ≫ (P ⊗ₘ P)) ≫ A.mul ≫ P := by
          rw [rangeMul]; simp only [Category.assoc]
      _ = (rangeMul A P ⊗ₘ P) ≫ A.mul ≫ P := by
          rw [tensorHom_comp_tensorHom, h.rmul_P, h.idem]
      _ = (((P ⊗ₘ P) ≫ A.mul) ⊗ₘ (P ≫ 𝟙 A.obj)) ≫ A.mul ≫ P := by
          rw [Category.comp_id, rangeMul, h.rmul_eq]
      _ = ((P ⊗ₘ P) ⊗ₘ P) ≫ (A.mul ▷ A.obj) ≫ A.mul ≫ P := by
          rw [← tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc]
  have hr : (((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom) ≫ (P ⊗ₘ rangeMul A P) ≫ rangeMul A P =
      ((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul) ≫ A.mul ≫ P := by
    have e1 : (P ⊗ₘ rangeMul A P) ≫ rangeMul A P =
        (P ⊗ₘ (P ⊗ₘ P)) ≫ (A.obj ◁ A.mul) ≫ A.mul ≫ P := by
      calc (P ⊗ₘ rangeMul A P) ≫ rangeMul A P
          = ((P ⊗ₘ rangeMul A P) ≫ (P ⊗ₘ P)) ≫ A.mul ≫ P := by
            rw [rangeMul]; simp only [Category.assoc]
        _ = (P ⊗ₘ rangeMul A P) ≫ A.mul ≫ P := by rw [tensorHom_comp_tensorHom, h.rmul_P, h.idem]
        _ = ((P ≫ 𝟙 A.obj) ⊗ₘ ((P ⊗ₘ P) ≫ A.mul)) ≫ A.mul ≫ P := by
            rw [Category.comp_id, rangeMul, h.rmul_eq]
        _ = (P ⊗ₘ (P ⊗ₘ P)) ≫ (A.obj ◁ A.mul) ≫ A.mul ≫ P := by
            rw [← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom, Category.assoc]
    have e2 : (α_ A.obj A.obj A.obj).hom ≫ (P ⊗ₘ (P ⊗ₘ P)) =
        ((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom := (associator_naturality P P P).symm
    have e3 : ((P ⊗ₘ P) ⊗ₘ P) ≫ ((P ⊗ₘ P) ⊗ₘ P) = (P ⊗ₘ P) ⊗ₘ P := by
      rw [tensorHom_comp_tensorHom, h.pp_idem, h.idem]
    calc (((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom) ≫ (P ⊗ₘ rangeMul A P) ≫ rangeMul A P
        = ((P ⊗ₘ P) ⊗ₘ P) ≫ ((α_ A.obj A.obj A.obj).hom ≫ (P ⊗ₘ (P ⊗ₘ P))) ≫
            (A.obj ◁ A.mul) ≫ A.mul ≫ P := by rw [e1]; simp only [Category.assoc]
      _ = (((P ⊗ₘ P) ⊗ₘ P) ≫ ((P ⊗ₘ P) ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).hom ≫
            (A.obj ◁ A.mul) ≫ A.mul ≫ P := by rw [e2]; simp only [Category.assoc]
      _ = ((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul) ≫ A.mul ≫ P := by rw [e3]
  rw [hl, hr, ← Category.assoc (A.mul ▷ A.obj), A.mul_assoc]
  simp only [Category.assoc]

/-- **The left unit law of the range**, on the underlying maps. -/
theorem unitLeft_under :
    (P ≫ (λ_ A.obj).inv) ≫ (A.unit ⊗ₘ P) ≫ rangeMul A P = P := by
  calc (P ≫ (λ_ A.obj).inv) ≫ (A.unit ⊗ₘ P) ≫ rangeMul A P
      = (P ≫ (λ_ A.obj).inv) ≫ ((A.unit ⊗ₘ P) ≫ (P ⊗ₘ P)) ≫ A.mul ≫ P := by
        rw [rangeMul]; simp only [Category.assoc]
    _ = (P ≫ (λ_ A.obj).inv) ≫ (A.unit ⊗ₘ P) ≫ A.mul ≫ P := by
        rw [tensorHom_comp_tensorHom, h.unit, h.idem]
    _ = (P ≫ (λ_ A.obj).inv ≫ (𝟙_ C ◁ P)) ≫ (A.unit ▷ A.obj) ≫ A.mul ≫ P := by
        rw [MonoidalCategory.tensorHom_def']; simp only [Category.assoc]
    _ = (P ≫ P) ≫ ((λ_ A.obj).inv ≫ (A.unit ▷ A.obj) ≫ A.mul) ≫ P := by
        rw [← leftUnitor_inv_naturality]; simp only [Category.assoc]
    _ = P := by rw [A.unit_mul, Category.id_comp, h.idem, h.idem]

/-- **The right unit law of the range**, on the underlying maps. -/
theorem unitRight_under :
    (P ≫ (ρ_ A.obj).inv) ≫ (P ⊗ₘ A.unit) ≫ rangeMul A P = P := by
  calc (P ≫ (ρ_ A.obj).inv) ≫ (P ⊗ₘ A.unit) ≫ rangeMul A P
      = (P ≫ (ρ_ A.obj).inv) ≫ ((P ⊗ₘ A.unit) ≫ (P ⊗ₘ P)) ≫ A.mul ≫ P := by
        rw [rangeMul]; simp only [Category.assoc]
    _ = (P ≫ (ρ_ A.obj).inv) ≫ (P ⊗ₘ A.unit) ≫ A.mul ≫ P := by
        rw [tensorHom_comp_tensorHom, h.unit, h.idem]
    _ = (P ≫ (ρ_ A.obj).inv ≫ (P ▷ 𝟙_ C)) ≫ (A.obj ◁ A.unit) ≫ A.mul ≫ P := by
        rw [MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
    _ = (P ≫ P) ≫ ((ρ_ A.obj).inv ≫ (A.obj ◁ A.unit) ≫ A.mul) ≫ P := by
        rw [← rightUnitor_inv_naturality]; simp only [Category.assoc]
    _ = P := by rw [A.mul_unit, Category.id_comp, h.idem, h.idem]

/-- **The restricted product is special up to `c`**, on the underlying maps. -/
theorem special_under : d.adjoint (rangeMul A P) ≫ rangeMul A P = (c : ℂ) • P := by
  rw [h.adjoint_rmul, rangeMul]
  calc (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P)) ≫ (P ⊗ₘ P) ≫ A.mul ≫ P
      = P ≫ (d.adjoint A.mul ≫ ((P ⊗ₘ P) ≫ (P ⊗ₘ P)) ≫ A.mul) ≫ P := by
        simp only [Category.assoc]
    _ = (c : ℂ) • P := by
        rw [h.pp_idem, h.special, Linear.smul_comp, Linear.comp_smul, h.idem, h.idem]

/-- The coproduct of the range followed by the product on its left two legs, on the underlying maps:
the projection on the middle leg is absorbed by the closure. -/
theorem frob_left :
    (P ⊗ₘ d.adjoint (rangeMul A P)) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
        (rangeMul A P ⊗ₘ P) =
      (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) ≫
        (P ⊗ₘ P) := by
  rw [h.adjoint_rmul]
  have e1 : (P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ (P ⊗ₘ (P ⊗ₘ P)) =
      (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (P ⊗ₘ (P ⊗ₘ P)) := by
    have l : (P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ (P ⊗ₘ (P ⊗ₘ P)) =
        P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P)) := by
      rw [tensorHom_comp_tensorHom, h.idem, Category.assoc, Category.assoc, h.pp_idem]
    have r : (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (P ⊗ₘ (P ⊗ₘ P)) =
        P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P)) := by
      rw [← MonoidalCategory.id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, h.idem, Category.assoc]
    rw [l, r]
  have e2 : (P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv =
      (α_ A.obj A.obj A.obj).inv ≫ ((P ⊗ₘ P) ⊗ₘ P) := associator_inv_naturality P P P
  have e3 : ((P ⊗ₘ P) ⊗ₘ P) ≫ (rangeMul A P ⊗ₘ P) =
      ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj) ≫ ((A.mul ≫ P) ⊗ₘ P) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.pp_rmul, h.idem, Category.id_comp,
      ← h.rmul_left]
  have e4 : (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
      ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj) =
        (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv := by
    have n1 : (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj) =
        (P ▷ A.obj) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv := by
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
        ← associator_inv_naturality_left, ← Category.assoc, whisker_exchange, Category.assoc]
    rw [n1, ← Category.assoc (P ⊗ₘ P), ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, h.idem,
      Category.comp_id]
  calc (P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
        (rangeMul A P ⊗ₘ P)
      = ((P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ (P ⊗ₘ (P ⊗ₘ P))) ≫
          (α_ A.obj A.obj A.obj).inv ≫ (rangeMul A P ⊗ₘ P) := by simp only [Category.assoc]
    _ = (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
          (rangeMul A P ⊗ₘ P) := by rw [e1]; simp only [Category.assoc]
    _ = (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
          (((P ⊗ₘ P) ⊗ₘ P) ≫ (rangeMul A P ⊗ₘ P)) := by rw [e2]; simp only [Category.assoc]
    _ = ((P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
          ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj)) ≫ ((A.mul ≫ P) ⊗ₘ P) := by
        rw [e3]; simp only [Category.assoc]
    _ = (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) ≫
          (P ⊗ₘ P) := by
        rw [e4, show (A.mul ≫ P) ⊗ₘ P = (A.mul ▷ A.obj) ≫ (P ⊗ₘ P) by
          rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]]
        simp only [Category.assoc]

/-- **The Frobenius law of the range**, on the underlying maps. -/
theorem frobenius_under :
    (P ⊗ₘ d.adjoint (rangeMul A P)) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
        (rangeMul A P ⊗ₘ P) = rangeMul A P ≫ d.adjoint (rangeMul A P) := by
  rw [h.frob_left]
  have hf : (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) =
      A.mul ≫ d.adjoint A.mul := A.frobenius
  calc (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) ≫ (P ⊗ₘ P)
      = (P ⊗ₘ P) ≫ ((A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj)) ≫
          (P ⊗ₘ P) := by simp only [Category.assoc]
    _ = ((P ⊗ₘ P) ≫ A.mul) ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [hf]; simp only [Category.assoc]
    _ = ((P ⊗ₘ P) ≫ A.mul ≫ P) ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [h.rmul_eq]
    _ = ((P ⊗ₘ P) ≫ A.mul ≫ (P ≫ P)) ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [h.idem]
    _ = rangeMul A P ≫ d.adjoint (rangeMul A P) := by
        rw [h.adjoint_rmul, rangeMul]; simp only [Category.assoc]

/-! ### The Frobenius algebra of the range -/

/-- The range of the projection, a self-adjoint range. -/
abbrev obj : DaggerKaroubi d.toComplexDagger := rangeObj P h.idem h.sa

omit h in
/-- The scale `c^(-1/2)` of the product. -/
abbrev k (c : ℝ) : ℂ := ((Real.sqrt c)⁻¹ : ℝ)

omit h in
/-- The scale `c^(1/2)` of the unit. -/
abbrev k' (c : ℝ) : ℂ := (Real.sqrt c : ℝ)

/-- The scalars `k` and `k'` are inverse. -/
theorem k_mul_k' : k c * k' c = 1 := by
  rw [k, k', ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr h.pos).ne', Complex.ofReal_one]

/-- The scalar `k` squared times `c` is one. -/
theorem k_sq_mul_c : k c * k c * (c : ℂ) = 1 := by
  rw [k, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.pos.le,
    inv_mul_cancel₀ h.pos.ne', Complex.ofReal_one]

omit h in
/-- The scalar `k` is real. -/
theorem conj_k : (starRingEnd ℂ) (k c) = k c := Complex.conj_ofReal _

/-- **The product of the range**: `c^(-1/2) (P ⊗ P) m P`. -/
def rangeMulHom : h.obj ⊗ h.obj ⟶ h.obj :=
  ObjectProperty.homMk ⟨k c • rangeMul A P, by
    change (P ⊗ₘ P) ≫ (k c • rangeMul A P) ≫ P = k c • rangeMul A P
    rw [Linear.smul_comp, Linear.comp_smul, ← Category.assoc, h.pp_rmul, h.rmul_P]⟩

/-- **The unit of the range**: `c^(1/2) η`. -/
def rangeUnitHom : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ h.obj :=
  ObjectProperty.homMk ⟨k' c • A.unit, by
    change 𝟙 (𝟙_ C) ≫ (k' c • A.unit) ≫ P = k' c • A.unit
    rw [Category.id_comp, Linear.smul_comp, h.unit]⟩

/-- **The range of a closed projection is a special dagger Frobenius algebra** (Lemma 15.16). -/
def algebra : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger d) where
  obj := h.obj
  mul := h.rangeMulHom
  unit := h.rangeUnitHom
  mul_assoc := by
    apply DaggerKaroubi.underlying_injective
    change ((k c • rangeMul A P) ⊗ₘ P) ≫ (k c • rangeMul A P) =
      (((P ⊗ₘ P) ⊗ₘ P) ≫ (α_ A.obj A.obj A.obj).hom) ≫ (P ⊗ₘ (k c • rangeMul A P)) ≫
        (k c • rangeMul A P)
    simp only [smul_tensorHom', tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [h.assoc_under]
  unit_mul := by
    apply DaggerKaroubi.underlying_injective
    change (P ≫ (λ_ A.obj).inv) ≫ ((k' c • A.unit) ⊗ₘ P) ≫ (k c • rangeMul A P) = P
    simp only [smul_tensorHom', Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [h.k_mul_k', one_smul, h.unitLeft_under]
  mul_unit := by
    apply DaggerKaroubi.underlying_injective
    change (P ≫ (ρ_ A.obj).inv) ≫ (P ⊗ₘ (k' c • A.unit)) ≫ (k c • rangeMul A P) = P
    simp only [tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [h.k_mul_k', one_smul, h.unitRight_under]
  special := by
    apply DaggerKaroubi.underlying_injective
    change d.adjoint (k c • rangeMul A P) ≫ (k c • rangeMul A P) = P
    rw [map_smulₛₗ, conj_k]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [h.special_under, smul_smul, h.k_sq_mul_c, one_smul]
  frobenius := by
    apply DaggerKaroubi.underlying_injective
    change (P ⊗ₘ d.adjoint (k c • rangeMul A P)) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
        ((k c • rangeMul A P) ⊗ₘ P) = (k c • rangeMul A P) ≫ d.adjoint (k c • rangeMul A P)
    rw [map_smulₛₗ, conj_k]
    simp only [smul_tensorHom', tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [h.frobenius_under]

end RangeClosure

end SymPlGH.Evaluation.Odd.Structure
