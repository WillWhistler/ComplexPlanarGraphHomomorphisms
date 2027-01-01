module

public import SymPlGH.Evaluation.Odd.Fine.PresentedTwist
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJPartialTrace

/-!
# The partial trace through two cups read by padded presentations (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the positive partial trace of the projection onto `J`).

* `readsL₂_pairPartialTrace`: **the partial trace of read maps through two read cups is read as the partial trace of
  the readings**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The partial trace of read maps through two read cups is read as the partial trace of the readings.** -/
theorem readsL₂_pairPartialTrace {X : C} (P : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g) (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)
    {c : 𝟙_ C ⟶ X ⊗ X} {Φc : (unit (κ := κ) lc rc).Xo ⟶ (tensor P P).Xo}
    (hc : ReadsL₂ (unit (κ := κ) lc rc) (tensor P P) c Φc)
    {m : X ⊗ X ⟶ X} {Φm : (tensor P P).Xo ⟶ P.Xo} (hm : ReadsL₂ (tensor P P) P m Φm)
    {E : X ⊗ X ⟶ X ⊗ X} {ΦE : (tensor P P).Xo ⟶ (tensor P P).Xo} (hE : ReadsL₂ (tensor P P) (tensor P P) E ΦE) :
    ReadsL₂ (unit (κ := κ) lc rc) (tensor P P) (pairPartialTrace c m E) (pairPartialTrace Φc Φm ΦE) := by
  have h1 := readsL₂_leftUnitor_inv (unit (κ := κ) lc rc) lc rc
  have h2 := readsL₂_tensor hc hc
  have h3 := readsL₂_assoc P P (tensor P P)
  have h4 := readsL₂_whiskerLeft P (readsL₂_assoc_inv P P P)
  have h5 := readsL₂_whiskerLeft P (readsL₂_whiskerRight P hE)
  have h6 := readsL₂_whiskerLeft P (readsL₂_assoc P P P)
  have h7 := readsL₂_assoc_inv P P (tensor P P)
  have h8 := readsL₂_tensor hm hm
  have h := readsL₂_comp h1 (readsL₂_comp h2 (readsL₂_comp h3 (readsL₂_comp h4 (readsL₂_comp h5
    (readsL₂_comp h6 (readsL₂_comp h7 h8))))))
  unfold pairPartialTrace
  exact h

end SymPlGH.Evaluation.Odd.Fine
