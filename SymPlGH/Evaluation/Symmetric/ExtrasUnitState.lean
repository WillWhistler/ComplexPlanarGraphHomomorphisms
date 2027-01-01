module

public import SymPlGH.Tensor.Opening.NullUnitState
public import SymPlGH.Evaluation.Symmetric.ExtendedOpenedFinite
public import SymPlGH.Evaluation.Symmetric.ExtrasRows

/-!
# The faithful state of the component with the extras, and its source rows

See Lemma 17.16, at the component with the
extras. For a realized code the scalars of the component with the extras form a
finite-dimensional space (`CodeRealization.component₂_finiteDimensional`), so the sum of finitely
many context reads spanning all of them is a faithful state (`nullUnitState`), positive at the
identity of the unit since the character reads `1` there (`component₂UnitState_unit_pos`). Its
row states are the source rows of the palette with the extras (`component₂SourceRows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open CodeOpeningData
open scoped ComplexOrder

variable {n : ℕ} {x₀ : Fin n}

namespace CodeRealization

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (R : CodeRealization Φ Kin n x₀)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear
  Extension.openedMonoidal₂
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- The scalars of the component with the extras of a realized code are finite-dimensional. -/
theorem component₂_scalars_finiteDimensional (χ : R.toData.ComponentDatum) :
    FiniteDimensional ℂ (QScalars ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂))) :=
  R.component₂_finiteDimensional χ (𝟙_ _) (𝟙_ _)

/-- **The faithful state of the component with the extras** of a realized code Lemma 17.16. -/
def component₂UnitState (χ : R.toData.ComponentDatum) : UnitState (component₂Dagger χ) :=
  haveI := R.component₂_scalars_finiteDimensional χ
  nullUnitState _

end CodeRealization

end SymPlGH.Evaluation.Symmetric
