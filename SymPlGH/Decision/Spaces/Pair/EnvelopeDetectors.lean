module

public import SymPlGH.Decision.Spaces.Pair.BraidedDuals
public import SymPlGH.Decision.Spaces.Pair.EnvelopeEmbedding
public import SymPlGH.Evaluation.Odd.Detectors.AmbientStates

/-!
# The detector data of the ordinary branch in the matrix envelope of a unit component

See Section 43: in the concrete category take the structural maps with adjoints, sums and ranges; the
structural half-braiding of `Z_P` is natural also for the new maps.

For the braiding as the strand's passage every map is natural for the passage
(`StrandDetectorData.ofBraided_natural`), so orthogonal sums are natural as soon as they exist. A unit
component has no sums; its matrix envelope has them (`Envelope.envSumDecomp`), is braided with unitary
braiding (`matBraided`, `braiding_unitary`), and receives the graded strand of the opened grades along
the one-summand embedding, with its trivial double braiding on the grade-zero pairs
(`GradedStrand.map_gradeZero_monodromy`). Hence the envelope carries detector data with conjugate
detectors (`OpenedGrades.envelopeDetectorData`, `OpenedGrades.envelopeDetectorDuals`), orthogonal sums
natural for the passage (`OpenedGrades.envelope_sums`), row states (`Envelope.rowState`) and, for finite
Hom spaces of the component, finite Hom spaces (`Envelope.finiteDimensional`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {d : MonoidalDagger C}

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Tensor.Symmetry

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} {K : CodeOpeningData Φ Kin}

/-- The monoidal structure on `K.Opened₁`. -/
local instance edInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance edInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance edInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] matBraided

namespace OpenedGrades

variable (G : K.OpenedGrades χ)

end OpenedGrades

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
