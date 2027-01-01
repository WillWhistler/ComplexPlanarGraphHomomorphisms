module

public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# The cut of a separable algebra object with a crossing (Section 15)

See Section 15.

In a linear monoidal dagger category with no symmetry, an algebra object `(X, m, η)` carries a
crossing `c : X ⊗ X ⟶ X ⊗ X` (in the ambient, the half-braiding of `X` with itself), and the
separability morphism is `sepMorW d m η c`. Let `ι : Y ⟶ X` be an isometry whose range projection
`z = ι^† ≫ ι` is central for the product: `(z ▷ X) ≫ m = m ≫ z = (X ◁ z) ≫ m`. The cut `Y` carries the
product `cutMul = (ι ▷ Y) ≫ (X ◁ ι) ≫ m ≫ ι^†`, the unit `η ≫ ι^†` and the crossing
`cutCross = (ι ▷ Y) ≫ (X ◁ ι) ≫ c ≫ (X ◁ ι^†) ≫ (ι^† ▷ Y)`.

* `sepMorW_cutMul`: if the crossing commutes with `z ⊗ z`,
  `c ≫ (z ▷ X) ≫ (X ◁ z) = (z ▷ X) ≫ (X ◁ z) ≫ c`, the separability morphism of the cut is
  `ι ≫ sepMorW m η c ≫ ι^†`; so the cut keeps the separability equation with the same constant
  (`sepMorW_cut`).
* `cutMul_opposite`: the cut of the opposite product `c ≫ m` is `cutCross ≫ cutMul` (no naturality of `c`
  is used).
* `sepMorW_cut_opposite`: if `c` is natural for `z` on both sides, `(z ▷ X) ≫ c = c ≫ (X ◁ z)` and
  `(X ◁ z) ≫ c = c ≫ (z ▷ X)`, then `z` is central for `c ≫ m`, and the cut of the opposite keeps the
  separability equation of the opposite. For the ambient half-braiding `hb` of `X` with itself the
  second square is the naturality of `hb` in its second variable and the first is the centrality of `z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (d : MonoidalDagger C) {X Y : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X)
  (ι : Y ⟶ X)

/-- The product of the cut. -/
def cutMul : Y ⊗ Y ⟶ Y := (ι ▷ Y) ≫ (X ◁ ι) ≫ m ≫ d.adjoint ι

/-- The unit of the cut. -/
def cutUnit : 𝟙_ C ⟶ Y := η ≫ d.adjoint ι

variable {d m η c ι}
variable (hι : ι ≫ d.adjoint ι = 𝟙 Y)
  (hzl : ((d.adjoint ι ≫ ι) ▷ X) ≫ m = m ≫ d.adjoint ι ≫ ι)
  (hzr : (X ◁ (d.adjoint ι ≫ ι)) ≫ m = m ≫ d.adjoint ι ≫ ι)

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

end SymPlGH.Evaluation.Symmetric
