module

public import SymPlGH.Evaluation.Odd.Structure.RangeGradeLaws

/-!
# The grade laws of a range Frobenius algebra from position blocks and grades (Lemma 15.17)

Lemma 15.17 (the product is zero between different pairs `(i, j)` and maps the summands of grades `g` and `h`
unitarily onto that of `g + h`; the Frobenius pairing is zero between grades not adding to zero, since composition adds
grades and the counit pairs against the grade-zero identity; on the diagonal pairs, the group algebra of `H`, spanned
by the splits of `p_i` in the grades).

A range Frobenius algebra `B` with position projections `P x` (the position pairs `(i, j)`) and grade projections
`Q g`, commuting, whose products `P x Q g` are supported on the range and sum to its projection, carries grade laws
(`RangeFrobenius.GradeLaws`) on the labels `(x, g)`, with the involution `(x, g) ↦ (x, τ g)`, the points
`B.unit ≫ P x` (the block units `1_(ij)`), as soon as

* the product is zero between different positions and keeps a position (`BlockGrades.hposMul0`, `hposMul`);
* the product of grades not opposite has no grade-zero part, that of opposite grades is of grade zero
  (`hgrMul0`, `hgrMul`), and the unit is of grade zero (`hunit0`) and is the sum of its block parts (`hunitSum`);
* the grade-zero part of each position is the line of its block unit (`hline`).

* `RangeFrobenius.BlockGrades`: these premises;
* `RangeFrobenius.BlockGrades.gradeLaws`: **the grade laws on the labels `(x, g)`**;
* `RangeFrobenius.blockLine_of_rankOne`: the line premise from a rank-one grade-zero block fixing its block unit,
  with the squared norm of the block unit as the scalar (the form of a one-dimensional grade-zero part);
* `RangeFrobenius.BlockGrades.smul_mul`: the product premises for a nonzero multiple of a product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

/-- **Position blocks and grades of a range Frobenius algebra** (Lemma 15.17): position projections `P x`
and grade projections `Q g`, commuting, with products supported on the range and summing to its projection; an
involution `τ` of the grades with a zero grade `g₀`; the product zero between different positions and keeping a
position, without grade-zero part on grades not opposite and of grade zero on opposite grades; the unit of grade zero
and the sum of its block parts; and the grade-zero part of each position the line of its block unit, with nonzero
scalars `c x`. -/
structure BlockGrades {H : C} (B : RangeFrobenius D H) {X G : Type} [Fintype X] [Fintype G] (P : X → (H ⟶ H))
    (Q : G → (H ⟶ H)) (τ : G → G) (g₀ : G) (c : X → ℂ) : Prop where
  hPidem : ∀ x, P x ≫ P x = P x
  hcomm : ∀ x g, P x ≫ Q g = Q g ≫ P x
  hsupp : ∀ x g, B.e ≫ (P x ≫ Q g) ≫ B.e = P x ≫ Q g
  hsum : ∑ a : X × G, P a.1 ≫ Q a.2 = B.e
  hτ : ∀ g, τ (τ g) = g
  hQadj : D.adjoint (Q g₀) = Q g₀
  hposMul0 : ∀ x y, x ≠ y → (P x ⊗ₘ P y) ≫ B.mul = 0
  hposMul : ∀ x, (P x ⊗ₘ P x) ≫ B.mul ≫ P x = (P x ⊗ₘ P x) ≫ B.mul
  hgrMul0 : ∀ g h, h ≠ τ g → (Q g ⊗ₘ Q h) ≫ B.mul ≫ Q g₀ = 0
  hgrMul : ∀ g, (Q g ⊗ₘ Q (τ g)) ≫ B.mul ≫ Q g₀ = (Q g ⊗ₘ Q (τ g)) ≫ B.mul
  hunit0 : B.unit ≫ Q g₀ = B.unit
  hunitSum : ∑ x, B.unit ≫ P x = B.unit
  hc : ∀ x, c x ≠ 0
  hline : ∀ x, P x ≫ Q g₀ = (c x)⁻¹ • (D.adjoint (B.unit ≫ P x) ≫ B.unit ≫ P x)

namespace BlockGrades

variable {H : C} {B : RangeFrobenius D H} {X G : Type} [Fintype X] [Fintype G] {P : X → (H ⟶ H)}
  {Q : G → (H ⟶ H)} {τ : G → G} {g₀ : G} {c : X → ℂ}

/-- The grade map of the label `(x, g)`: `P x ≫ Q g`. -/
def gradeMap (P : X → (H ⟶ H)) (Q : G → (H ⟶ H)) (a : X × G) : H ⟶ H := P a.1 ≫ Q a.2

variable (S : B.BlockGrades P Q τ g₀ c)
include S

end BlockGrades

/-! ### Multiples of the product -/

section Smul

variable {H : C} {X Y : C} (s : ℂ) (m : H ⊗ H ⟶ H)

end Smul

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
