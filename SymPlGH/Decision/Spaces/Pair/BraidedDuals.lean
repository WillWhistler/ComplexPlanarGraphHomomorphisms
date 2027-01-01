module

public import SymPlGH.Decision.Spaces.Pair.ComponentDetectors
public import SymPlGH.Decision.Spaces.Pair.StrandPassLaws
public import SymPlGH.Evaluation.Symmetric.CodePalette

/-!
# The conjugate detectors in a braided category

Section 43 (its own unit passes by the unit flips and `Ω_Y` passes by the mate
equations).

For the braiding as the strand's passage, the unit flip and the multiplication square are naturality of
the braiding in its first argument, so `Ω_A` is transparent and the detector data have conjugate detectors
(`StrandDetectorData.ofBraided_ambientDuals`). On a unit component with opened grades the grade projectors
are central idempotents, hence self-adjoint (`grade_adjoint`), so the detector data and their conjugates
need no hypothesis at all (`OpenedGrades.detectorData`, `OpenedGrades.detectorDuals`).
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
open SymPlGH.Decision.Spaces.Pair

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} {K : CodeOpeningData Φ Kin}

/-- The monoidal structure on `K.Opened₁`. -/
local instance bdInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance bdInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance bdInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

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
