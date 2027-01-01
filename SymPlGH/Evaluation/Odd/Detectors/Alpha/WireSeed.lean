module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted

/-!
# The seed tensor of a word of the wire is passed literally (Section 15 and Lemma 15.16)

Section 15 (the seed `v` of `W`, the dual seed at `Wᵛ`), Lemma 15.16.

* `wordSeed`: the tensor of the states of the wires along a word of `W`, `Wᵛ`;
* `wordSeed_transparent`: it is passed literally by the cabled passage of every probe of the family;
* `TotalZeroLift.wordSeed_natural`: so it is natural for the word passage of every total-zero lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable (D : ChainData d act) in
/-- **The seed tensor of a word of the wire**: the states of the wires along the word. -/
def wordSeed : ∀ T : List Bool, 𝟙_ C ⟶ D.wordObj T
  | [] => 𝟙 _
  | b :: T => (λ_ (𝟙_ C)).inv ≫ (wireState D b ⊗ₘ wordSeed T)

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- **The seed tensor is passed literally by the cabled passage of every probe of the family.** -/
theorem wordSeed_transparent (a : Pk) :
    ∀ T : List Bool, (D.cablePassage (S a).letterPassage T).Transparent (wordSeed D T)
  | [] => by
    change (Passage.throughUnit (d := d) (S a).probe.obj).Transparent (𝟙 (𝟙_ C))
    unfold Passage.Transparent Passage.throughUnit
    simp
  | b :: T => Passage.transparent_cable (wireState_transparent a b) (wordSeed_transparent a T)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
