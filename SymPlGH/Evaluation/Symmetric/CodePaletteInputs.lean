module

public import SymPlGH.Evaluation.Symmetric.CodeBalanced

/-!
# The grade inputs of the pointed palette of a unit component

See Lemma 17.16 and Theorem 13.32.

On the idempotent completion of a unit component, with the balanced grading of the opened grades:
every grade is carried by a nonzero object, the grade block `V_g` of the strand
(`exists_homogeneous`); the twist is the identity on grade one, since the quadratic refinement is
one at the identity (`twist_grade_one`); and the double crossing is the sum of the phases on the
grade blocks (`balanced_monodromy`). These are the grade inputs `support`, `sourceSquare` and
`monodromy` of the structural pointed palette (`structural_finitePointedPalette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence

attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear

attribute [local instance] componentRightRigid componentLeftRigid

attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid

variable (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

/-- The grade block `V_g` of the strand as an object of the idempotent completion. -/
def gradeBlock (g : G.Γ) : Karoubi (K.Component χ) :=
  ⟨V (K := K) (χ := χ), G.P g, G.grades.idempotent _ g⟩

end OpenedGrades

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
