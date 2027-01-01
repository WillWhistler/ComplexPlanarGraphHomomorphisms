module

public import SymPlGH.Evaluation.Symmetric.ExtrasSelection
public import SymPlGH.Evaluation.Symmetric.PaletteGenerator

/-!
# The selected orbit of the palette with the extras of a realized code

See Lemma 17.16, at a realized code. The unitary coordinates of the
even fibre exist (`OpenedGrades.palette_evenUnitaryCoordinates_of_letter`) and the scalars of the
component with the extras carry a faithful state (`CodeRealization.component₂UnitState`), so the
selection `extrasSelection` exists with no hypothesis beyond the sector curl, the unitary curl of the
strand letter and the passage of the extras by the total-grade-one blocks (`ZeroGradePasses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeRealization

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.NeutralReconstruction CodeOpeningData
open scoped Matrix

variable {n : ℕ} {x₀ : Fin n} {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}
  {Kin : Structural.CodeOpeningInput Φ.passage} (R : CodeRealization Φ Kin n x₀)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

end SymPlGH.Evaluation.Symmetric.CodeRealization
