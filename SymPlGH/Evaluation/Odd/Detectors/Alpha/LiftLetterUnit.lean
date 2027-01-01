module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua

/-!
# The unit of the probe read in the letter of a lift passes the letters literally (Section 15)

Lemma 15.16 (the anchored realizations), Lemma 15.16 (the unit of the
passing strand passes literally).

For a vacuum `V` on the letter of a lift `x` (`LiftVacuum`), the state `η ι^*` of the letter, the unit of the probe read
through the inclusion `ι`, is natural for the realized passage of the lift through every letter of the alphabet, from
the passage of the unit of the probe through the words in `W`, `Wᵛ` and the naturality of `ι`
(`LiftVacuum.letter_unitState`). This is the unscaled form of `LiftVacuum.flipUnit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {Ξ : Type} {side : Ξ → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage}

namespace LiftVacuum

variable {x : Ξ}

/-- **The unit of the probe read in the letter of a lift passes the realized passage of the lift through every letter
literally** (Section 15). -/
theorem letter_unitState (V : LiftVacuum X x) (l : Bool ⊕ (Pk ⊕ Ξ)) :
    ObjNatural (Passage.ofUnit ((liftAlphabet real ru X hru fix).obj l))
      ((liftFamily real ru X hru fix hut law).letters x l) ((S (side x)).probe.unit ≫ d.adjoint V.ι) := by
  have hn := V.wordNatural (lword real X l)
  have h0 : ObjNatural (Passage.ofUnit (D.wordObj (lword real X l))) ((X x).wordPassage (lword real X l))
      ((S (side x)).probe.unit ≫ d.adjoint V.ι) :=
    ((unitFlip_iff _ _).mp (word_unit (ChainData.FamilyLaws.laws (D := D) (S := S) (side x)) _)).comp hn.adjoint
  exact DetectorFamily.objNatural_letter_unit (liftFamily real ru X hru fix hut law) x l h0

end LiftVacuum

end SymPlGH.Evaluation.Odd.Detectors.Alpha
