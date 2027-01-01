module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# A family of detectors on realized letters (Section 44 and Lemma 15.16)

Section 44 (each detector `X` has its passage `r^X_T`, cabled from its passage through the
letters; the passage of a detector through a letter is itself intertwined by every detector,
by Lemma 15.16 restricted from the full passage, and by cabling this holds on products; the double braidings
are trivial by Lemma 15.16) and Lemma 15.16.

A `DetectorFamily A` on a realized alphabet `A` gives each detector `x` a letter `ℓ_x` of `A` (its object)
and passages through `W`, `Wᵛ`, actual, satisfying the anchor rule of Lemma 15.16 (`AnchorLaw`) and passing
every realized letter state literally. Its passage through a letter `l` is the
cabled passage through the realization word of `l`, compressed by the realization (`letters`); its
detector in the ambient of words over the alphabet is `detector x`.

* `pass_natural` (Lemma 15.16 and Section 44): the passage of every detector through every object of the
  ambient is natural for every detector. On a letter, the passage carries the product state to the
  product state, so Lemma 15.16 with this anchor applies (`natural_of_state`).
* `symm` (Section 15): the double passages of the detectors in the ambient are trivial when those of their
  letters are.
* `natural_of_state'`: every map of words carrying the product state to the product state with an actual
  realization is natural for every detector (used for the products and units of the chains, Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L)

/-- The cable passage of actual letter passages is actual on every word. -/
theorem cablePassage_actual {X : C} {q : ∀ b, Passage d X (D.letter b)}
    (hq : ∀ b, (q b).map ∈ act.actual) : ∀ T, (D.cablePassage q T).map ∈ act.actual
  | [] => act.comp_mem (act.rightUnitor_mem X) (ChainData.leftUnitor_inv_actual (act := act) X)
  | b :: T => by
    have hi := ChainData.associator_inv_actual (act := act) X (D.letter b) (D.wordObj T)
    have hi' := ChainData.associator_inv_actual (act := act) (D.letter b) (D.wordObj T) X
    exact act.comp_mem hi (act.comp_mem (act.whiskerRight_mem _ (hq b))
      (act.comp_mem (act.associator_mem _ _ _) (act.comp_mem
        (act.whiskerLeft_mem _ (cablePassage_actual hq T)) hi')))

/-- The passage of a letter through a letter carries the product state to the product state. -/
theorem state_pass {X : C} {q : ∀ b, Passage d X (D.letter b)} (rule : A.Rule q)
    (states : A.StatesPass q) (σx : 𝟙_ C ⟶ X) (l : L) :
    (λ_ (𝟙_ C)).inv ≫ (σx ⊗ₘ A.σ l) ≫ (A.rLetters rule l).map = (λ_ (𝟙_ C)).inv ≫ (A.σ l ⊗ₘ σx) := by
  have t := transparent_restrictCarrier _ (A.ι l) (A.ι_iso l) (rule l) _ (states l)
  unfold Passage.Transparent at t
  change (ρ_ X).inv ≫ X ◁ A.σ l ≫ (A.rLetters rule l).map = _ at t
  calc (λ_ (𝟙_ C)).inv ≫ (σx ⊗ₘ A.σ l) ≫ (A.rLetters rule l).map
      = σx ≫ ((ρ_ X).inv ≫ X ◁ A.σ l ≫ (A.rLetters rule l).map) := by
        rw [tensorHom_def]; monoidal
    _ = σx ≫ (λ_ X).inv ≫ A.σ l ▷ X := by rw [t]
    _ = _ := by rw [tensorHom_def']; monoidal

end Realized

/-- **A family of detectors on a realized alphabet** (for Lemma 15.17): each detector is a letter
with actual passages through `W` and `Wᵛ` satisfying the anchor rule of Lemma 15.16, and passing every realized
letter state literally. -/
structure DetectorFamily {D : ChainData d act} {L : Type} (A : Realized D L) where
  Ξ : Type
  letter : Ξ → L
  q : ∀ x b, Passage d (A.obj (letter x)) (D.letter b)
  actual : ∀ x b, (q x b).map ∈ act.actual
  law : ∀ x, AnchorLaw (D.cablePassage (q x))
  states : ∀ x, A.StatesPass (q x)

namespace DetectorFamily

variable {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

/-- The range projections of the realizations pass the cabled passages (Lemma 15.16). -/
theorem rule (x : F.Ξ) : A.Rule (F.q x) := A.rule_of_law (F.q x) (F.law x) (F.states x)

/-- The passages of a detector through the letters. -/
def letters (x : F.Ξ) : ALetters d A.obj (A.obj (F.letter x)) := A.rLetters (F.rule x)

/-- **The detector** `x` in the ambient of words over the alphabet. -/
def detector (x : F.Ξ) : DetectorPassage (aAmbientDagger d A.obj) :=
  aDetector (w := FreeMonoidalCategory.of (F.letter x)) (F.letters x)

/-- The letter passages of a detector family are actual. -/
theorem letters_actual (x : F.Ξ) (l : L) : (F.letters x l).map ∈ act.actual :=
  act.comp_mem (act.whiskerLeft_mem _ (A.ι_actual l)) (act.comp_mem
    (Realized.cablePassage_actual (F.actual x) _) (act.whiskerRight_mem _ (act.adjoint_mem (A.ι_actual l))))

/-- **The anchor rule of Lemma 15.16, with the unit anchor**: a map of words carrying the product state to the
product state, with an actual realization, is natural for every detector, on words. -/
theorem wordNatural_of_state {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (hg : A.rstate U ≫ g = A.rstate V) (actual : A.realize g ∈ act.actual) (y : F.Ξ) :
    (aWordDetector (w := FreeMonoidalCategory.of (F.letter y)) (F.letters y)).Natural (InducedCategory.homMk g : (show AWords A.obj from U) ⟶ V) := by
  unfold DetectorPassage.Natural
  ext
  exact A.natural_of_state (F.law y) (F.rule y) (F.states y) g hg actual

/-- The realization of an actual map of words is actual. -/
theorem realize_actual {U V : FreeMonoidalCategory L} {g : aread A.obj U ⟶ aread A.obj V}
    (hg : g ∈ act.actual) : A.realize g ∈ act.actual :=
  act.comp_mem (act.adjoint_mem (A.rincl_actual U)) (act.comp_mem hg (A.rincl_actual V))

/-- **The passages of the detectors are natural** (Section 44 and Lemma 15.16): the passage of every detector
through every object of the ambient is natural for every detector. -/
theorem pass_natural (x y : F.Ξ) (T : AAmbient A.obj) :
    (F.detector y).Natural ((F.detector x).pass T) := by
  refine aPass_natural_of_letters (w := .of (F.letter x)) (w' := .of (F.letter y)) (F.letters x)
    (F.letters y) (fun l => ?_) T
  exact F.wordNatural_of_state (U := .tensor (.of (F.letter x)) (.of l))
    (V := .tensor (.of l) (.of (F.letter x))) (F.letters x l).map
    (by
      change ((λ_ (𝟙_ C)).inv ≫ (A.σ (F.letter x) ⊗ₘ A.σ l)) ≫ (F.letters x l).map =
        (λ_ (𝟙_ C)).inv ≫ (A.σ l ⊗ₘ A.σ (F.letter x))
      rw [Category.assoc]
      exact A.state_pass (F.rule x) (F.states x) (A.σ (F.letter x)) l)
    (realize_actual (A := A) (F.letters_actual x l)) y

/-- **(Section 15), the double passages of the detectors are trivial** in the ambient, from the double
passages of their letters. -/
theorem symm
    (cross : ∀ x y, (F.letters x (F.letter y)).map ≫ (F.letters y (F.letter x)).map = 𝟙 _)
    (x y : F.Ξ) :
    (F.detector x).pass (F.detector y).obj ≫ (F.detector y).pass (F.detector x).obj = 𝟙 _ := by
  refine aAmbient_symm (w := .of (F.letter x)) (w' := .of (F.letter y)) (F.letters x) (F.letters y) ?_
  ext
  exact cross x y

end DetectorFamily

end SymPlGH.Evaluation.Odd.Detectors.Alpha
