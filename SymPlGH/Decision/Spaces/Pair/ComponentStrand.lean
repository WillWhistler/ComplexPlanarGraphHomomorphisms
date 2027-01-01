module

public import SymPlGH.Evaluation.Structural.OpenedCopy
public import SymPlGH.Evaluation.Structural.CodeRangeLaws
public import SymPlGH.Evaluation.Symmetric.CodeMonodromy
public import SymPlGH.Evaluation.Symmetric.ComponentInputs
public import SymPlGH.Evaluation.Structural.OpenedSelfDual
public import SymPlGH.Decision.Spaces.Pair.GradedStrand

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened strand on a unit component as a graded strand

Sections 17 and 43.

The coordinate COPY of the strand is a special dagger Frobenius coalgebra on the ranges: besides the
coassociativity and the two unit laws of the product, it is an isometry
(`strandCopy_special`) and satisfies the Frobenius law (`strandCopy_frobenius`). The inclusion into a
unit component is strict monoidal and preserves the dagger, so the product `COPY†` and the unit `η` make
the strand of the component a special dagger Frobenius algebra (`strandAlgebraC`).

With the opened grades of the component (`OpenedGrades`) and self-adjoint grade projections (from the
reader bending to the cap, `gP_adjoint_of_capReading`), the strand is a graded strand
(`OpenedGrades.toGradedStrand`): the coisometry law is the coisometry of `√s μ_ab`, and the
fusion law follows from it by faithfulness of the row states of the component (`componentRows`): with
`W = Δ (Π_a ⊗ Π_b)` and `W W† = Π_(a+b)/s`, the arrow `(1 − Π_(a+b)) W` has zero square, hence vanishes.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure
open Matrix OrderedCoordinateMatrix
open scoped Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- The copy matrix satisfies the left unit law with the all-ones vector. -/
theorem copy_unit_left_matrix (m : ℕ) :
    ((copyMatrix (Fin m))ᴴ * ((Matrix.of fun (_ : Fin m) (_ : Unit) => (1 : ℂ)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))) *
        (ofEquiv (Equiv.uniqueProd (Fin m) Unit).symm * (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [Matrix.mul_one]
  ext i j
  simp [Matrix.mul_apply, ofEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, copyMatrix, Matrix.conjTranspose_apply, ite_and]

/-- The copy matrix is special: its adjoint times itself is the identity. -/
theorem copy_special_matrix (m : ℕ) : (copyMatrix (Fin m))ᴴ * copyMatrix (Fin m) = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, copyMatrix,
    Matrix.conjTranspose_apply, ite_and]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- The copy matrix satisfies the Frobenius identity. -/
theorem copy_frobenius_matrix (m : ℕ) :
    ((copyMatrix (Fin m))ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m)).symm *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ copyMatrix (Fin m))) =
      copyMatrix (Fin m) * (copyMatrix (Fin m))ᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, copyMatrix, ofEquiv_apply,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq, conjTranspose_apply]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> by_cases h3 : i = k <;>
    simp [h1, h2, h3, ite_and, Finset.sum_ite_eq', apply_ite star]
  all_goals grind

variable (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
  (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ()))

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance csInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance csInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance csInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

end CodeOpeningData

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} {K : CodeOpeningData Φ Kin}

/-- The monoidal structure on `K.Opened₁`. -/
local instance csInst4 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance csInst5 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance csInst6 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

variable (G : K.OpenedGrades χ)

/-- The grade projection of the strand at a grade of the additive group. -/
abbrev gP (a : Additive G.Γ) : K.strandC χ ⟶ K.strandC χ :=
  (G.grades.projection (Additive.toMul a)).app (K.strandC χ)

variable (hsa : ∀ g, (K.componentDagger χ).adjoint ((G.grades.projection g).app (K.strandC χ)) =
  (G.grades.projection g).app (K.strandC χ))
include hsa

end OpenedGrades

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
