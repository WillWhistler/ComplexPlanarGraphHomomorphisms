module

public import SymPlGH.Evaluation.Odd.Fine.PresentCutTwo
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters

/-!
# The padded presentations of a probe letter read the cut of a carrier map (Lemma 15.16)

See Lemma 15.16.

* `wordPadding_readsL`, `wordPadding_readsR`: the padded presentations of a probe letter in the coordinates
  of words read a map `g'` of the letter as `Q` when the Morita factor (resp. its mate) carries `g'` to the
  cut of the carrier map `Q`; at the shores of a family, in the words with the projection letters, they give
  `Shores.extPadding_readsL` and `Shores.extPadding_readsR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

private theorem conj_of_intertwine₁ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {U : Matrix α β ℂ}
    {G : Matrix β β ℂ} {T : Matrix α α ℂ} (hu : Uᴴ * U = 1) (h : U * G = T * U) : G = Uᴴ * T * U := by
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hu, Matrix.one_mul]

section WordOne

open ReadWords Detectors

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x : L}
  (χ : D ⊗ read m ⟶ read m ⊗ read x)
  (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
  (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
  (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
  (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
  (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
  (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)

/-- **The padded presentations of a probe letter read a map of the letter as `Q`** when the Morita
factor carries it to the cut of the carrier map `Q`. -/
theorem wordPadding_readsL {g' : read x ⟶ read x} {Q : Matrix Y Y ℂ} (hQ : CodeFamily.Carrier.Hom P P Q)
    (hc : (read m ◁ g') ≫ BimCat.adj χ = BimCat.adj χ ≫ (carrierCut R hV hp P pP ι hQ ▷ read m)) :
    (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).ReadsL (InducedCategory.homMk g')
      (Coord.ofMat (X := ⟨Y⟩) (Y := ⟨Y⟩) Q) := by
  intro A
  ext1
  have rd := padPresentL_carrierCut R hV hp P pP ι χ hQ hc iso range
    (SymPlGH.Decision.Spaces.Words.real read A) (read h)
  have u := (padPresentL_unitary R hV hp P pP ι χ hχ iso range pF hM
    (SymPlGH.Decision.Spaces.Words.real read A) (read h)).2
  change BimCat.mat ((read m ◁ (g' ▷ SymPlGH.Decision.Spaces.Words.real read A)) ▷ read h) =
    (padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h))ᴴ *
      (Q ⊗ₖ (1 : Matrix ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι
        ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι ℂ)) *
      padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h)
  exact conj_of_intertwine₁ u rd

/-- **The right padded presentations of a probe letter read a map of the letter as `Q`** when the mate
carries it to the cut of the carrier map `Q`. -/
theorem wordPadding_readsR {g' : read x ⟶ read x} {Q : Matrix Y Y ℂ} (hQ : CodeFamily.Carrier.Hom P P Q)
    (hc : (g' ▷ read h) ≫ BimCat.adj χ' = BimCat.adj χ' ≫ (read h ◁ carrierCut R hV hp P pP ι hQ)) :
    (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).ReadsR (InducedCategory.homMk g')
      (Coord.ofMat (X := ⟨Y⟩) (Y := ⟨Y⟩) Q) := by
  intro A
  ext1
  have rd := padPresentR_carrierCut R hV hp P pP ι χ' hQ hc iso range (read m)
    (SymPlGH.Decision.Spaces.Words.real read A)
  have u := (padPresentR_unitary R hV hp P pP ι χ' hχ' iso range hH (read m)
    (SymPlGH.Decision.Spaces.Words.real read A)).2
  change BimCat.mat ((read m ◁ (SymPlGH.Decision.Spaces.Words.real read A ◁ g')) ▷ read h) =
    (padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A))ᴴ *
      ((1 : Matrix ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι
        ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι ℂ) ⊗ₖ Q) *
      padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A)
  exact conj_of_intertwine₁ u rd

end WordOne

end SymPlGH.Evaluation.Odd.Fine
