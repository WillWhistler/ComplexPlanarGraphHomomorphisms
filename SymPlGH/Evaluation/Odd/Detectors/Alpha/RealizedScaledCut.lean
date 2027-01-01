module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCut

/-!
# The anchor rule at a position for maps carrying the state to a multiple of the cut state (Lemma 15.16 and Section 15)

Lemma 15.16 (the anchor rule on the block of a position: the anchor's left inverse may be
rescaled), Section 15 (the chart actions of the blocks carry the seed to the seed cut by the position,
times the scale of the chart).

* `Realized.natural_of_scaledCutState`: **a map of words carrying the product state to `c • z` times the product state,
  `c ≠ 0`, fixed by the right action of `z` and with actual realization, is natural for the compressed passages of
  `X`**, when `z` acts equally on both sides of `X`: the anchor rule with the anchor `c • z` times the realized state,
  read back as `z` by `c⁻¹` times the left inverse of the state (`Realized.natural_of_cutState` is the case `c = 1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

variable {D : ChainData d act} {L : Type} {A : Realized D L} {X : C} {q : ∀ b, Passage d X (D.letter b)}

/-- **The anchor rule at a position for a multiple of the cut state** (Lemma 15.16 on the block of the position `z`):
a map of words carrying the product state to `c • z` times the product state, `c ≠ 0`, fixed by the right action of `z`
and with actual realization, is natural for the compressed passages, when `z` acts equally on both sides of `X`. -/
theorem natural_of_scaledCutState (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q) (states : A.StatesPass q)
    {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) {z : 𝟙_ C ⟶ 𝟙_ C} (c : ℂ) (hc : c ≠ 0)
    (hz : UnitCommutes z X) (hg : A.rstate U ≫ g = (c • z) ≫ A.rstate V)
    (hgz : g ≫ ract z (aread A.obj V) = g) (actual : A.realize g ∈ act.actual) :
    (X ◁ g) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (g ▷ X) := by
  have e1 : (A.rstate U ≫ A.rincl U) ≫ A.realize g = c • (z ≫ A.rstate V ≫ A.rincl V) := by
    unfold realize
    simp only [Category.assoc]
    rw [reassoc_of% (A.rincl_iso U), ← Category.assoc (A.rstate U), hg]
    simp only [Linear.smul_comp, Category.assoc]
  have e2 : (c • (z ≫ A.rstate V ≫ A.rincl V)) ≫ (c⁻¹ • (d.adjoint (A.rincl V) ≫ A.rretr V)) = z := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    simp only [Category.assoc]
    rw [reassoc_of% (A.rincl_iso V), A.rstate_rretr, Category.comp_id]
  have hh : WordNatural (D.cablePassage q) (T := []) (c • (z ≫ A.rstate V ≫ A.rincl V)) := by
    have h0 := wordNatural_scalar_comp (wordNatural_of_transparent q _ (A.transparent_realized rule states V)) hz
    unfold WordNatural at h0 ⊢
    erw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c • ·) h0
  have e3 : A.realize g ≫ ract z (D.wordObj (A.rword V)) = A.realize g := by
    unfold realize
    simp only [Category.assoc]
    rw [← ract_natural, ← Category.assoc g, hgz]
  exact A.relates_of_realize rule g (law _ _ (A.realize g) actual (A.rstate U ≫ A.rincl U)
    (c • (z ≫ A.rstate V ≫ A.rincl V)) z (c⁻¹ • (d.adjoint (A.rincl V) ≫ A.rretr V)) e1
    (wordNatural_of_transparent q _ (A.transparent_realized rule states U))
    hh e2 e3)

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
