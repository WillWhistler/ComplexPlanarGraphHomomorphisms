module

public import SymPlGH.Evaluation.Symmetric.CodeComponent

/-!
# The grade projectors of the strand are self-adjoint

Lemma 17.15 (`√s μ_ab` is a coisometry onto `V_(a+b)`). The grade projector of the strand
at a product of grades is a positive multiple of `X† X` for `X` the projected adjoint product
(`OpenedGrades.coisometry`), so every grade projector of the strand is self-adjoint
(`OpenedGrades.projection_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

/-- **A positive multiple of `f† f` is self-adjoint.** -/
theorem MonoidalDagger.adjoint_natCast_smul_adjoint_comp {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] (d : MonoidalDagger C) {X Y : C} (n : ℕ) (f : X ⟶ Y) :
    d.adjoint ((n : ℂ) • (d.adjoint f ≫ f)) = (n : ℂ) • (d.adjoint f ≫ f) := by
  rw [map_smulₛₗ, d.adjoint_comp, d.adjoint_adjoint, map_natCast]

namespace CodeOpeningData

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal openedBraided monoidal_opened_preadditive
  monoidal_opened_linear

variable {K} {χ : K.ComponentDatum}

attribute [local instance] componentPreadditive componentLinear componentMonoidal componentBraided
  component_monoidal_preadditive component_monoidal_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The grade projectors of the strand are self-adjoint** (Lemma 17.15): each is a positive multiple of
`X† X`. -/
theorem OpenedGrades.projection_adjoint (G : K.OpenedGrades χ) (a : G.Γ) :
    (K.componentDagger χ).adjoint ((G.grades.projection a).app ((toComponent χ).obj K.openedStrand)) =
      (G.grades.projection a).app ((toComponent χ).obj K.openedStrand) := by
  have h := G.coisometry a 1
  rw [mul_one] at h
  rw [← h]
  exact MonoidalDagger.adjoint_natCast_smul_adjoint_comp (K.componentDagger χ) _ _

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
