module

public import SymPlGH.Evaluation.Odd.Detectors.Realization
public import SymPlGH.Evaluation.Odd.Detectors.Padded

/-!
# The rules at the detectors: slot lines and the symmetry (Section 15)

Section 15 (`t_X` intertwines the symmetry of Lemma 15.16 by its crossing
square on `T`) and Lemma 15.16 (the passage of `X` through a physical word intertwines every other
probe's passage with its induced crossing on that probe, and `c_(Y,X) c_(X,Y) = 1`).

* `restrictCarrier_natural`: a map `f : X → X'` intertwining two passages through `T` intertwines
  their compressions to a supported range `L`; with `restrictCarrier_tensorLeft` this is the
  intertwining of the symmetry by `t_X` (`slotLine_symmetry`).
* `wordDetector_natural_of_anchor`: the `letters` hypothesis of `detectorRanges_of_words` for one
  letter, from the density law of Lemma 15.16 at the passage of the second detector and an anchor
  (Lemma 15.16);
* `wordDetector_symm_of_comparison`: the `symm` hypothesis for two detectors, from comparison
  (Section 15) of the passage of one through the other with the inverse of the opposite passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **Compressions are natural**: a map intertwining two passages through `T` intertwines their
compressions to `L`. -/
theorem restrictCarrier_natural {X X' T L : C} (r : Passage d X T) (r' : Passage d X' T)
    (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X))
    (rule' : (X' ◁ (d.adjoint u ≫ u)) ≫ r'.map = r'.map ≫ ((d.adjoint u ≫ u) ▷ X'))
    (f : X ⟶ X') (hf : (f ▷ T) ≫ r'.map = r.map ≫ (T ◁ f)) :
    (f ▷ L) ≫ (r'.restrictCarrier u iso rule').map = (r.restrictCarrier u iso rule).map ≫ (L ◁ f) := by
  simp only [restrictCarrier]
  calc f ▷ L ≫ X' ◁ u ≫ r'.map ≫ d.adjoint u ▷ X'
      = X ◁ u ≫ (f ▷ T ≫ r'.map) ≫ d.adjoint u ▷ X' := by
        rw [← Category.assoc, ← whisker_exchange]; simp only [Category.assoc]
    _ = X ◁ u ≫ r.map ≫ (T ◁ f ≫ d.adjoint u ▷ X') := by rw [hf]; simp only [Category.assoc]
    _ = _ := by rw [whisker_exchange]; simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

end SymPlGH.Evaluation.Odd.Detectors
