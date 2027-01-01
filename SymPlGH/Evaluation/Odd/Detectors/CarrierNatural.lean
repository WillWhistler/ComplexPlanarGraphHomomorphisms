module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips

/-!
# Passages natural for a map of the carrier (Lemmas 15.16 and 15.17)

Lemma 15.16 (a projection of the carrier that passes the passage of the probe reduces it)
and Section 15 (the crossings are natural for the structural arrows; a product of probes passes
factor after factor).

A map `f : Z ⟶ Z'` of carriers is natural for passages `p` of `A` through `Z` and `p'` through `Z'` when
`(A ◁ f) ≫ p' = p ≫ (f ▷ A)` (`CarrierNatural`). This is preserved by the passage of a tensor product, factor after
factor (`CarrierNatural.tensorLeft`). The cabled passage through a word of the tensor-product passages through the
letters is the tensor-product passage of the cabled passages (the interchange of two cablings), so a map of words
natural for the word passages of two probes is natural for the word passage of every tensor product of them
(`carrierNatural_cable_tensorLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **A map of carriers natural for two passages of one object**: `(A ◁ f) ≫ p' = p ≫ (f ▷ A)`. -/
def CarrierNatural {A Z Z' : C} (p : Passage d A Z) (p' : Passage d A Z') (f : Z ⟶ Z') : Prop :=
  (A ◁ f) ≫ p'.map = p.map ≫ (f ▷ A)

/-- **The passage of a tensor product is natural for every map natural for the passages of its factors.** -/
theorem CarrierNatural.tensorLeft {A B Z Z' : C} {p : Passage d A Z} {p' : Passage d A Z'} {q : Passage d B Z}
    {q' : Passage d B Z'} {f : Z ⟶ Z'} (hp : CarrierNatural p p' f) (hq : CarrierNatural q q' f) :
    CarrierNatural (p.tensorLeft q) (p'.tensorLeft q') f := by
  unfold CarrierNatural at *
  simp only [Passage.tensorLeft]
  calc (A ⊗ B) ◁ f ≫ (α_ A B Z').hom ≫ A ◁ q'.map ≫ (α_ A Z' B).inv ≫ p'.map ▷ B ≫ (α_ Z' A B).hom
      = (α_ A B Z).hom ≫ A ◁ (B ◁ f ≫ q'.map) ≫ (α_ A Z' B).inv ≫ p'.map ▷ B ≫ (α_ Z' A B).hom := by
        rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ (A ◁ f ≫ p'.map) ▷ B ≫ (α_ Z' A B).hom := by
        rw [hq, MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          comp_whiskerRight_assoc]
    _ = _ := by
        rw [hp, comp_whiskerRight_assoc, associator_naturality_left]
        simp only [Category.assoc]

/-- Natural maps compose. -/
theorem CarrierNatural.comp {A Z Z' Z'' : C} {p : Passage d A Z} {p' : Passage d A Z'} {p'' : Passage d A Z''}
    {f : Z ⟶ Z'} {g : Z' ⟶ Z''} (hf : CarrierNatural p p' f) (hg : CarrierNatural p' p'' g) :
    CarrierNatural p p'' (f ≫ g) := by
  unfold CarrierNatural at *
  rw [MonoidalCategory.whiskerLeft_comp_assoc, hg, reassoc_of% hf, comp_whiskerRight]

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **A map of words natural for the word passages of two objects is natural for the word passage of their tensor
product.** -/
theorem carrierNatural_cable_tensorLeft {A B : C} (p : ∀ b, Passage d A (D.letter b))
    (q : ∀ b, Passage d B (D.letter b)) {T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'}
    (hp : Passage.CarrierNatural (D.cablePassage p T) (D.cablePassage p T') f)
    (hq : Passage.CarrierNatural (D.cablePassage q T) (D.cablePassage q T') f) :
    Passage.CarrierNatural (D.cablePassage (fun b => (p b).tensorLeft (q b)) T)
      (D.cablePassage (fun b => (p b).tensorLeft (q b)) T') f := by
  have h := Passage.CarrierNatural.tensorLeft hp hq
  unfold Passage.CarrierNatural at *
  rw [Alpha.cablePassage_tensorLeft_map, Alpha.cablePassage_tensorLeft_map]
  exact h

end SymPlGH.Evaluation.Odd.Chains.ChainData
