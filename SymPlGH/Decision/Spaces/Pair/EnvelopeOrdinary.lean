module

public import SymPlGH.Decision.Spaces.Pair.EnvelopeDetectors
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent

/-!
# The ambient of the ordinary branch at a unit component

See Section 43.

The component category `Tc` of any detector data in an ambient with row states, finite Hom spaces and a
nonzero unit has a simple unit (`exists_tcSimpleUnit`). The matrix envelope of a category with nonzero
unit has nonzero unit (`Envelope.unit_ne_zero`). On a unit component with opened grades and finite Hom
spaces, the envelope therefore carries the ambient inputs of the ordinary pair criterion: orthogonal sums
natural for the passage, finite Hom spaces, and a simple unit of `Tc` (`OpenedGrades.envelope_ambient`);
its row states are `Envelope.rowState`, its detector data and conjugate detectors are
`OpenedGrades.envelopeDetectorData` and `OpenedGrades.envelopeDetectorDuals`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- **The unit of the matrix envelope is nonzero** if the unit of `C` is. -/
theorem unit_ne_zero (hne : 𝟙 (𝟙_ C) ≠ 0) : 𝟙 (𝟙_ (Mat_ C)) ≠ 0 := fun h =>
  hne ((Mat_.id_apply_self (𝟙_ (Mat_ C)) ()).symm.trans (congrFun (congrFun h ()) ()))

end SymPlGH.Evaluation.Odd.Detectors.Envelope

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Tensor.Symmetry

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} {K : CodeOpeningData Φ Kin}

/-- The monoidal structure on `K.Opened₁`. -/
local instance eoInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance eoInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance eoInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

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
