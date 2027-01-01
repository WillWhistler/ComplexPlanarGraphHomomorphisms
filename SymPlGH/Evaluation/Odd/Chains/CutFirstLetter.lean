module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCupCut

/-!
# The cut of the first letter `W` of `Wᵛ W Wᵛ W` (Section 15)

See Lemma 15.16 (the nested cup is cut by the position on its letters `W`).

* `ChainData.cutFirst`: the cut of the first letter `W` of the word `Wᵛ W Wᵛ W` by a closed arrow;
* `ChainData.cutPair_cutFirst`: for an idempotent closed arrow the cut of both letters `W` is followed by the cut of
  the first one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The cut of the first letter `W` of `Wᵛ W Wᵛ W` by a closed arrow.** -/
def cutFirst (b : 𝟙_ C ⟶ 𝟙_ C) : D.wordObj [true, false, true, false] ⟶ D.wordObj [true, false, true, false] :=
  (D.appendIso [true, false] [true, false]).hom ≫ (D.cutW b ▷ D.wordObj [true, false]) ≫
    (D.appendIso [true, false] [true, false]).inv

/-- The cut of the first letter by an actual closed arrow is actual. -/
theorem cutFirst_actual {b : 𝟙_ C ⟶ 𝟙_ C} (hb : b ∈ act.actual) : D.cutFirst b ∈ act.actual := by
  have hl : unitLeft b (D.wordObj [false]) ∈ act.actual :=
    act.comp_mem (ChainData.leftUnitor_inv_actual (act := act) _)
      (act.comp_mem (act.whiskerRight_mem _ hb) (act.leftUnitor_mem _))
  exact act.comp_mem (D.appendIso_hom_actual [true, false] [true, false])
    (act.comp_mem (act.whiskerRight_mem _ (act.whiskerLeft_mem (D.letter true) hl))
      (D.appendIso_inv_actual [true, false] [true, false]))

/-- **The cut of both letters `W` is followed by the cut of the first**, for an idempotent closed arrow. -/
theorem cutPair_cutFirst {b : 𝟙_ C ⟶ 𝟙_ C} (hb : b ≫ b = b) : D.cutPair b ≫ D.cutFirst b = D.cutPair b := by
  have hidem := D.cutW_idem hb
  unfold cutPair cutFirst
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (D.cutW b ⊗ₘ D.cutW b), ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, hidem, Category.comp_id]

end SymPlGH.Evaluation.Odd.Chains.ChainData
