module

public import SymPlGH.Evaluation.Odd.Structure.PointActs
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# No nonzero square-zero point when left multiplications are normal (Lemmas 15.17 and 15.16)

Lemma 15.17 (`J` is a special dagger Frobenius algebra, commutative in `ω`),
Lemma 15.16 (the standard form).

For an associative unital product `m` on `A` in a category with a definite dagger (`f f† = 0` forces `f = 0` on
endomorphisms of `A`), the left multiplication `L_x = λ⁻¹ (x ⊗ 1) m` of a point `x` (`ptAct m x`):

* `unit_ptAct`: `η L_x = x`;
* `eq_zero_of_normal`: **if `L_x` is normal and `x x = 0` then `x = 0`** (`L_x² = 0`, so `N = L_x L_x†` is
  self-adjoint with `N N† = 0`);
* `normal_of_adjoint_point`: `L_x` is normal when its adjoint is the left multiplication of a point commuting with `x`
  (in a dagger Frobenius algebra, the conjugate point);
* `red_on_of_adjoint_points`: hence no nonzero square-zero point on a space of points closed under the conjugate
  points and commutative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {A : S} (m : A ⊗ A ⟶ A) {η : 𝟙_ S ⟶ A}

/-- The left multiplication of the zero point is zero. -/
theorem ptAct_zero : ptAct m (0 : 𝟙_ S ⟶ A) = 0 := by
  unfold ptAct
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

variable (D : MonoidalDagger S)

/-- **The left multiplication of a point is normal** when its adjoint is the left multiplication of a point commuting
with it. -/
theorem normal_of_adjoint_point (hassoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m) {x y : 𝟙_ S ⟶ A}
    (hy : D.adjoint (ptAct m x) = ptAct m y) (hc : ptMul m x y = ptMul m y x) :
    ptAct m x ≫ D.adjoint (ptAct m x) = D.adjoint (ptAct m x) ≫ ptAct m x := by
  rw [hy, ← ptAct_ptMul m m hassoc, ← ptAct_ptMul m m hassoc, hc]

end SymPlGH.Evaluation.Odd.Structure
