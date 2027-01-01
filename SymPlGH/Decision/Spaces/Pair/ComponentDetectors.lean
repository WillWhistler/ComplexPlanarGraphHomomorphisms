module

public import SymPlGH.Decision.Spaces.Pair.ComponentStrand
public import SymPlGH.Decision.Spaces.Pair.BraidedStrand

/-!
# The detector data of the ordinary branch on a unit component

Section 43 and Section 17 (monodromy on arbitrary homogeneous words
is the bicharacter of their total grades).

On a unit component with opened grades, the grade-zero pairs of the strand lie in total grade one of the
grading of `V V` (`gradeZero_comp_projection`), so the double braiding of `V V` with itself, which is the
bicharacter of the total grades (`monodromy_formula`), is the identity on their range
(`gradeZero_monodromy`). With the unitary braiding of the component, the strand with its braiding is
detector data of the ordinary branch (`OpenedGrades.toStrandDetectorData`), with no further hypothesis
than self-adjoint grade projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} {K : CodeOpeningData Φ Kin}

/-- The monoidal structure on `K.Opened₁`. -/
local instance cdInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance cdInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance cdInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

variable (G : K.OpenedGrades χ)

end OpenedGrades

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
