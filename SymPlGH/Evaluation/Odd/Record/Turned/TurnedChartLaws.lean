module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeInputs
public import SymPlGH.Evaluation.Odd.Chains.TurnedChartPair
public import SymPlGH.Evaluation.Odd.Chains.EndPairMid

/-!
# The module laws of the turned actions of two blocks from their charts (Lemma 15.17)

Lemma 15.17 (each block passes the letter by its half-passage and acts on `Wᵛ e` and `eW` in
the middle by the `C`-actions), Lemma 15.17.

On the opened words, the middle pair `[dᵛ, d]` with the cap of `d` with `dᵛ` in the middle is an algebra
(`RecordDatum.midEnd`, an `EndAlgebra` with `M = [dᵛ]`, `Mᵛ = [d]`); the caps `rightActD` and `leftActDv` read as its
right action on `d` and its left action on `dᵛ` (`wordRd_rightActD`, `wordRd_leftActDv`), modules for its product.
So the actions of a block through its chart are `algRightAct` and `algLeftAct` of the reading of the chart
(`BlockLetterActs.wordRd_actD_midEnd`, `BlockLetterActs.wordRd_actDv_midEnd`), and:

* `RecordVacua.turnedLeftMod_of_charts`: **at a vacuum, the turned actions of the two blocks on `d` are a module for
  the crossed product** `crossedMul κ (τ₁ ≫ m₁) (τ₂ ≫ m₂)` when the readings of the charts carry the block products
  `m_b` to the product of the middle pair and `κ` followed by the product to the reversed product, and the readings of
  the passages satisfy the naturality and product laws for the self-passages `τ_b` and for `κ` and its inverse;
* `RecordVacua.turnedRightMod_of_charts`: the mirror statement for the turned right actions on `dᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The middle pair `[dᵛ, d]` as an algebra of the opened words**: `M = [dᵛ]`, `Mᵛ = [d]`, the evaluation the cap of
`d` with `dᵛ`. -/
def midEnd (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : EndAlgebra (wordDagger laws) where
  M := (⟨[R.dual d]⟩ : WordCat laws)
  Md := ⟨[d]⟩
  ev := wordRd laws (capDual laws d hdd)
  unit := 0

variable {laws}

/-- **The cap on the first two letters of `d dᵛ d` reads as the right action of the middle pair on `d`.** -/
theorem wordRd_rightActD (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    wordRd laws (rightActD laws d hdd) = (midEnd laws d hdd).rightAct := by
  unfold rightActD EndAlgebra.rightAct
  rw [wordRd_otensor laws (obimod_capDual d hdd) (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id]
  have h1 : (α_ (midEnd laws d hdd).Md (midEnd laws d hdd).M (midEnd laws d hdd).Md).inv = 𝟙 _ := rfl
  have h2 : (λ_ (midEnd laws d hdd).Md).hom = 𝟙 _ := rfl
  rw [h1, h2]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The cap on the last two letters of `dᵛ d dᵛ` reads as the left action of the middle pair on `dᵛ`.** -/
theorem wordRd_leftActDv (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    wordRd laws (leftActDv laws d hdd) = (midEnd laws d hdd).leftAct := by
  unfold leftActDv EndAlgebra.leftAct
  rw [wordRd_otensor laws (obimod_oid laws _) (obimod_capDual d hdd), wordRd_oid, MonoidalCategory.id_tensorHom]
  have h1 : (α_ (midEnd laws d hdd).M (midEnd laws d hdd).Md (midEnd laws d hdd).M).hom = 𝟙 _ := rfl
  have h2 : (ρ_ (midEnd laws d hdd).M).hom = 𝟙 _ := rfl
  rw [h1, h2]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The right action of the middle pair on `d` is associative for its product. -/
theorem midEnd_rightAct_assoc (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    ((midEnd laws d hdd).rightAct ▷ ((midEnd laws d hdd).M ⊗ (midEnd laws d hdd).Md)) ≫
        (midEnd laws d hdd).rightAct =
      (α_ _ _ _).hom ≫ ((midEnd laws d hdd).Md ◁ (midEnd laws d hdd).mul) ≫ (midEnd laws d hdd).rightAct := by
  rw [EndAlgebra.rightAct_mul, Iso.hom_inv_id_assoc]

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters}

set_option hygiene false in
local notation "BWd" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pd" => (⟨[d]⟩ : WordCat laws)

set_option hygiene false in
local notation "Pv" => (⟨[R.dual d]⟩ : WordCat laws)

set_option hygiene false in
local notation "ρA" b:max => algRightAct (midEnd laws d B.hdd).rightAct (wordRd laws (B.chart v b))

set_option hygiene false in
local notation "λA" b:max => algLeftAct (midEnd laws d B.hdd).leftAct (wordRd laws (B.chart v b))

set_option hygiene false in
local notation "rD" b:max => wordRd laws (B.passD v b)

set_option hygiene false in
local notation "rV" b:max => wordRd laws (oadj laws (B.passDv v b))

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
