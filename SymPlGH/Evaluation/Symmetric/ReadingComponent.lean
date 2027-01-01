module

public import SymPlGH.Evaluation.Symmetric.ExtensionFaithful
public import SymPlGH.Evaluation.Symmetric.CodeComponent
public import SymPlGH.Evaluation.Symmetric.ReadingComp

/-!
# A reading in the ranges with the extras read in the component with the extras

See Lemma 17.16. A reading of generated maps in the ranges with the
extras is a reading in the extended opening through the inclusion of trivial-sector representatives
(`Extension.readingToOpened₂`), and in the component with the extras through the null quotient at the
character of a component datum (`readingToComponent₂`). Both functors are monoidal with identity
comparisons and preserve the daggers; neither kills a nonzero read map, since no nonzero arrow of the
ranges is null for a unit character (`Extension.ι₂_isNull_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] monoidal_opened_preadditive monoidal_opened_linear Extension.openedMonoidal₂
attribute [local instance] component₂Preadditive component₂Linear component₂Monoidal
  to_component₂additive to_component₂linear toComponent₂Monoidal

variable (χ : K.ComponentDatum) (D₁ : LetterDuals F₁) {L : Type} {A : Alphabet L}
  (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)) A)

/-- **A reading in the ranges with the extras, read in the component with the extras.** -/
def readingToComponent₂ : GeneratedReading (component₂Dagger χ) A := by
  refine (Extension.readingToOpened₂ χ.ext D₁ χ.char R).comp (toComponent₂ χ) ?_ ?_ ?_ ?_
  · intro Y Z f
    exact toComponent₂_map_adjoint χ f
  · intro Y Z
    change (component₂Dagger χ).adjoint (𝟙 _) = 𝟙 _
    exact (component₂Dagger χ).adjoint_id _
  · change (component₂Dagger χ).adjoint (𝟙 _) = 𝟙 _
    exact (component₂Dagger χ).adjoint_id _
  · intro Y Z f h
    have hn := (toComponent₂_map_eq_zero_iff χ _).mp h
    have h0 := Extension.ι₂_isNull_eq_zero χ.ext D₁ χ.char _ hn
    change (Extension.ι₂ χ.ext).map (R.G f) = 0
    rw [h0, Functor.map_zero]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
