module

public import SymPlGH.Evaluation.Odd.Record.FineEndCupInputs
public import SymPlGH.Evaluation.Odd.Fine.PresentedTwist
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Decision.Spaces.Pair.CupSymmetric
/-!
# The cup inputs of an end cut descend through readings (Lemma 15.17)

See Lemma 15.17.

`EndCupInputs w E L`: the cup `w` is supported in `E` on both legs and `E ≫ L` slides across `w ≫ (E ⊗ E)`. These
conditions descend from read maps to the maps they read (`endCupInputs_of_reads`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- The cup inputs of an end cut: the conditions on a cup `w` and maps `E`, `L` used by the end cut. -/
def EndCupInputs {A : C} (w : 𝟙_ C ⟶ A ⊗ A) (E L : A ⟶ A) : Prop :=
  w ≫ (A ◁ E) = w ≫ (E ⊗ₘ E) ∧
  (w ≫ (E ⊗ₘ E)) ≫ (A ◁ (E ≫ L)) = (w ≫ (E ⊗ₘ E)) ≫ ((E ≫ L) ▷ A)

/-- The cup inputs of an end cut descend through the readings of a padding presentation. -/
theorem endCupInputs_of_reads {X : C} (P : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g) (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)
    {c : 𝟙_ C ⟶ X ⊗ X} {Φc : (unit (κ := κ) lc rc).Xo ⟶ (tensor P P).Xo}
    (hc : ReadsL₂ (unit (κ := κ) lc rc) (tensor P P) c Φc)
    {e l : X ⟶ X} {Φe Φl : P.Xo ⟶ P.Xo} (he : ReadsL₂ P P e Φe) (hl : ReadsL₂ P P l Φl)
    (h : EndCupInputs Φc Φe Φl) : EndCupInputs c e l := by
  have hV := readsL₂_comp hc (readsL₂_tensor he he)
  have hF := readsL₂_comp he hl
  have hR := readsL₂_comp hV (readsL₂_whiskerLeft P hF)
  have hL := readsL₂_comp hV (readsL₂_whiskerRight P hF)
  exact ⟨readsL₂_unique (readsL₂_comp hc (readsL₂_whiskerLeft P he)) (h.1 ▸ hV),
    readsL₂_unique hR (h.2 ▸ hL)⟩

end SymPlGH.Evaluation.Odd.Fine
