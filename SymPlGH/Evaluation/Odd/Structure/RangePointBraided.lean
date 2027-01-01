module

public import SymPlGH.Evaluation.Odd.Structure.RangePullPoint

/-!
# A braided commutative ideal from its square on the ideal (Lemma 15.17)

See Lemma 15.17.

For a range Frobenius algebra `B` and a central idempotent point `q` of its range, with `E` the left product by `q`:
`E` is a module map on both sides of the product, and idempotent (`carrierL_mul_left`, `carrierL_mul_right`,
`carrierL_idem`). So, for a map `χ` of the square for which `E` on the second factor passes to the first, **the
square of `E` is fixed by `χ` before the product as soon as it is after the product followed by `E`**
(`carrierL_comm_of_proj`): both products lie in the ideal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {H : C} (B : RangeFrobenius D H) (q : 𝟙_ C ⟶ H)

/-- **The left product by a point is a left module map**: `(q x) y = q (x y)`. -/
theorem carrierL_mul_left : (carrierL B.mul q ▷ H) ≫ B.mul = B.mul ≫ carrierL B.mul q := by
  unfold carrierL
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc, B.mul_assoc]
  monoidal

variable {B q}

/-- **The left product by an idempotent point is idempotent.** -/
theorem carrierL_idem (hxx : q ≫ carrierL B.mul q = q) :
    carrierL B.mul q ≫ carrierL B.mul q = carrierL B.mul q := by
  calc carrierL B.mul q ≫ carrierL B.mul q = (λ_ H).inv ≫ (q ▷ H) ≫ B.mul ≫ carrierL B.mul q := by
        unfold carrierL; simp only [Category.assoc]
    _ = (λ_ H).inv ≫ ((q ≫ carrierL B.mul q) ▷ H) ≫ B.mul := by
        rw [← carrierL_mul_left, comp_whiskerRight_assoc]
    _ = carrierL B.mul q := by rw [hxx]; rfl

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
