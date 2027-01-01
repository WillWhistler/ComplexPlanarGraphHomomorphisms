module

public import SymPlGH.Evaluation.Symmetric.CodeOpenedPass
public import SymPlGH.Evaluation.Symmetric.ReadingComponent

/-!
# The opened points of the code range in the component with the extras

See Theorem 17.5 and Lemma 17.16. The projection onto
the component with the extras is a dagger tensor functor (`toComponent₂_daggerTensor`): it preserves the
adjoints by construction and its comparisons are identities. It carries the opened points of the code range
in the extended opening (`Extension.codePoints₂`) to opened points in the component with the extras
(`componentCodePoints`), and their literal passage of the reading of a passage of the code past a word to the
reading in the component (`readingToComponent₂_wordPass`); in particular the passage of the code past the code
(`readingToComponent₂_codePass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal

variable (χ : K.ComponentDatum)

/-- **The projection onto the component with the extras is a dagger tensor functor.** -/
theorem toComponent₂_daggerTensor :
    DaggerTensorFunctor χ.ext.openedDagger₂ (component₂Dagger χ) (toComponent₂ χ) where
  map_adjoint f := toComponent₂_map_adjoint χ f
  μ_unitary _ _ := by
    change (component₂Dagger χ).adjoint (𝟙 _) = 𝟙 _
    exact (component₂Dagger χ).adjoint_id _
  ε_unitary := by
    change (component₂Dagger χ).adjoint (𝟙 _) = 𝟙 _
    exact (component₂Dagger χ).adjoint_id _

/-- **The opened points of the code range in the component with the extras.** -/
def componentCodePoints {Z : χ.ext.Ambient} (v : (rangeInclusion χ.ext.E χ.ext.t Φ).obj (codeRange Φ Kin) ≅ Z)
    (hv : (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)).adjoint v.hom = v.inv) :
    OpenedPoints (component₂Dagger χ) ((toComponent₂ χ).obj ((Extension.ι₂ χ.ext).obj Z)) (Fintype.card K.Point) :=
  (χ.ext.codePoints₂ v hv).map (toComponent₂ χ) (toComponent₂_daggerTensor χ)

set_option maxHeartbeats 1400000 in
/-- **A literal passage of a word at the opened points in the extended opening passes to the component with the
extras** (Theorem 13.16 and Lemma 17.16). -/
theorem readingToComponent₂_wordPass (D₁ : LetterDuals F₁) {ι' : Type} {A : Alphabet (Option ι')}
    (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)) A)
    (v : (rangeInclusion χ.ext.E χ.ext.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)).adjoint v.hom = v.inv) (Y : Word (Option ι'))
    (g : A.homSpan (.tensor (.letter none) Y) (.tensor Y (.letter none)))
    (hpass : ∀ i, ((χ.ext.codePoints₂ v hv).pt i ▷ (χ.ext.readingToOpened₂ D₁ χ.char R).w Y) ≫
        ((χ.ext.readingToOpened₂ D₁ χ.char R).e (.letter none) Y).inv ≫ (χ.ext.readingToOpened₂ D₁ χ.char R).G g ≫
          ((χ.ext.readingToOpened₂ D₁ χ.char R).e Y (.letter none)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((χ.ext.readingToOpened₂ D₁ χ.char R).w Y ◁ (χ.ext.codePoints₂ v hv).pt i))
    (i : Fin (Fintype.card K.Point)) :
    ((componentCodePoints χ v hv).pt i ▷ (readingToComponent₂ χ D₁ R).w Y) ≫
        ((readingToComponent₂ χ D₁ R).e (.letter none) Y).inv ≫ (readingToComponent₂ χ D₁ R).G g ≫
          ((readingToComponent₂ χ D₁ R).e Y (.letter none)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((readingToComponent₂ χ D₁ R).w Y ◁ (componentCodePoints χ v hv).pt i) := by
  unfold readingToComponent₂ componentCodePoints
  exact (χ.ext.readingToOpened₂ D₁ χ.char R).wordPass_comp (toComponent₂ χ)
    (toComponent₂_daggerTensor χ).map_adjoint (toComponent₂_daggerTensor χ).μ_unitary
    (toComponent₂_daggerTensor χ).ε_unitary
    (fun f h => by
      have hn := (toComponent₂_map_eq_zero_iff χ _).mp h
      have h0 := Extension.ι₂_isNull_eq_zero χ.ext D₁ χ.char _ hn
      change (Extension.ι₂ χ.ext).map (R.G f) = 0
      rw [h0, Functor.map_zero])
    (χ.ext.codePoints₂ v hv) Y g hpass i

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
