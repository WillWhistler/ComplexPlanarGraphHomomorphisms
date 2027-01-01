module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftCables

/-!
# The product, the unit and the passages of the whole lifts on the underlying objects

Lemma 15.17 (the whole algebra `A = T_a T_b^op` of an ordered pair of blocks, `T_a = X_a^op`),
Lemma 15.16 (the passages and crossings of the whole lifts, the block `b` first).

For range vacua with their crossings (`RangeVacua`) and two blocks `a`, `b`, on the underlying objects:

* `RangeVacua.wholeBlock_mul`: the product of the whole lift is the twist of the two copies by the crossing of `b`
  with `a`, beside the block cuts, followed by the braided-opposite product of `a` and the product of `b`;
* `RangeVacua.wholeBlock_unit`: its unit is the tensor product of the units of the blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeVacua

variable {V : Type} (R : RangeVacua D V)

/-- **The product of the whole lift on the underlying objects** (Lemma 15.17). -/
theorem wholeBlock_mul (a b : Σ v, R.ι v) :
    (R.wholeBlock a b).mul =
      ((((R.bQ a ⊗ₘ R.bQ b) ⊗ₘ (R.bQ a ⊗ₘ R.bQ b)) ≫ (α_ (R.H a.1) (R.H b.1) (R.H a.1 ⊗ R.H b.1)).hom) ≫
        ((R.bQ a ⊗ₘ (((R.bQ b ⊗ₘ (R.bQ a ⊗ₘ R.bQ b)) ≫ (α_ (R.H b.1) (R.H a.1) (R.H b.1)).inv) ≫
            (R.bCross b a ⊗ₘ R.bQ b) ≫ ((R.bQ a ⊗ₘ R.bQ b) ⊗ₘ R.bQ b) ≫
              (α_ (R.H a.1) (R.H b.1) (R.H b.1)).hom)) ≫
          (R.bQ a ⊗ₘ (R.bQ a ⊗ₘ (R.bQ b ⊗ₘ R.bQ b))) ≫ (α_ (R.H a.1) (R.H a.1) (R.H b.1 ⊗ R.H b.1)).inv)) ≫
        ((D.adjoint ((R.bQ a ⊗ₘ R.bQ a) ≫ (R.vac a.1).self) ≫ ((R.vac a.1).mul ≫ R.bQ a)) ⊗ₘ
          ((R.vac b.1).mul ≫ R.bQ b)) := by
  change DaggerKaroubi.underlying D.toComplexDagger (Fine.twistedMul _ _ _) = _
  unfold Fine.twistedMul Fine.twist
  simp only [RangeUnd.und_comp, RangeUnd.und_tensorHom, RangeUnd.und_assoc_hom, RangeUnd.und_assoc_inv,
    RangeUnd.und_id]
  rfl

/-- **The unit of the whole lift on the underlying objects.** -/
theorem wholeBlock_unit (a b : Σ v, R.ι v) :
    (R.wholeBlock a b).unit =
      (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ (((R.vac a.1).unit ≫ R.bQ a) ⊗ₘ ((R.vac b.1).unit ≫ R.bQ b)) := by
  change DaggerKaroubi.underlying D.toComplexDagger (Fine.twistedUnit _ _) = _
  unfold Fine.twistedUnit
  simp only [RangeUnd.und_comp, RangeUnd.und_tensorHom, RangeUnd.und_leftUnitor_inv]
  rfl

end RangeVacua

end SymPlGH.Evaluation.Odd.Structure
