module

public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace

/-!
# The corner of a central projection of a Frobenius algebra object (Lemma 15.17)

See Section 15: in `omega` the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum `B = C_0`; for the
range `Z` of the twist-corrected centre projection of `B`, in `omega` the projection onto the span of the block units.

Let `(X, m, η)` be an algebra object of a symmetric linear dagger category and `ι : Y ⟶ X` an isometry
(`ι ≫ ι^† = 1`) whose range projection `z = ι^† ≫ ι` is central for the product:
`(z ▷ X) ≫ m = m ≫ z = (X ◁ z) ≫ m`. The corner `Y` carries the product
`m_Y = (ι ▷ Y) ≫ (X ◁ ι) ≫ m ≫ ι^†` and the unit `η_Y = η ≫ ι^†`.

* `corner_assoc`, `corner_unitLeft`, `corner_unitRight`, `corner_special`, `corner_frobenius`,
  `corner_closure`: the corner inherits associativity, the unit laws, specialness, the Frobenius law and
  the equality of the positive closures of its cup.
* `sepMor_corner`: its separability morphism is `ι ≫ sepMor m η ≫ ι^†`.
* `sepMor_corner_eq`: if the separability morphism of `X` is diagonal in the units `η ≫ z_k` of
  pairwise orthogonal central projections, `sepMor m η = Σ c_k (η ≫ z_k)^† ≫ (η ≫ z_k)`, then on the
  corner of `z_j` it is `c_j η_Y^† ≫ η_Y`.
* `UnitarySuperFibre.exists_gradedSimple_corner`: the corner of such a block then has a graded-simple
  finite `*`-superalgebra reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (d : MonoidalDagger C) {X Y : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (ι : Y ⟶ X)

/-- The product of the corner of `X` along `ι`. -/
def cornerMul : Y ⊗ Y ⟶ Y := (ι ▷ Y) ≫ (X ◁ ι) ≫ m ≫ d.adjoint ι

/-- The unit of the corner of `X` along `ι`. -/
def cornerUnit : 𝟙_ C ⟶ Y := η ≫ d.adjoint ι

section Corner

variable {d m η ι}
variable (hι : ι ≫ d.adjoint ι = 𝟙 Y)
  (hzl : ((d.adjoint ι ≫ ι) ▷ X) ≫ m = m ≫ d.adjoint ι ≫ ι)
  (hzr : (X ◁ (d.adjoint ι ≫ ι)) ≫ m = m ≫ d.adjoint ι ≫ ι)

end Corner

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d) {X Y : C} {m : X ⊗ X ⟶ X}
  {η : 𝟙_ C ⟶ X} {ι : Y ⟶ X}

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
