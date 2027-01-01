module

public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

/-!
# Double passages of tensor products (Section 15)

Lemma 15.16 (the double passages of the lifts are trivial, hence those of their words).

The passage of `A ⊗ B` through `Z` (pass `B`, then `A`) followed by the passage of `Z` through `A ⊗ B` (pass `A`,
then `B`) is the identity when the double passages of the factors are (`tensorLeft_cable_inv`), and so is the passage
of `W` through `A ⊗ B` followed by the passage of `A ⊗ B` through `W` (`cable_tensorLeft_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The passage of a tensor product through an object, then back, is trivial** when it is for the factors. -/
theorem tensorLeft_cable_inv {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} {rA : Passage d Z A}
    {rB : Passage d Z B} (hA : p.map ≫ rA.map = 𝟙 _) (hB : q.map ≫ rB.map = 𝟙 _) :
    (p.tensorLeft q).map ≫ (rA.cable rB).map = 𝟙 _ := by
  simp only [Passage.cable, Passage.tensorLeft, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hA, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, hB, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- **The passage of an object through a tensor product, then back, is trivial** when it is for the factors. -/
theorem cable_tensorLeft_inv {A B W : C} {cA : Passage d W A} {cB : Passage d W B} {dA : Passage d A W}
    {dB : Passage d B W} (hA : cA.map ≫ dA.map = 𝟙 _) (hB : cB.map ≫ dB.map = 𝟙 _) :
    (cA.cable cB).map ≫ (dA.tensorLeft dB).map = 𝟙 _ := by
  simp only [Passage.cable, Passage.tensorLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, hB, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, hA, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end SymPlGH.Evaluation.Odd.Detectors
