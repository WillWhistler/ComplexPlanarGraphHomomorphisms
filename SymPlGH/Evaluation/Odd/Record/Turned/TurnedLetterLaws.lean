module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterRealized
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Chains.WholeCastLaw

@[expose] public section

attribute [local simp] Function.swap

/-!
# The module laws of the whole turned actions from the laws of the blocks (Lemma 15.17)

Lemma 15.17 (the crossed product; one module law of the whole host serves every block).

When the braided-opposite product `rX ≫ rM` of the host of a vacuum is, through the identification of the host word
with the two blocks, `a • crossedMul κ m₁ m₂`, absorbs the projection of the vacuum, and the action of the two blocks by
their turned actions is a module for `crossedMul κ m₁ m₂` (`turnLeftPair_mul`, `turnRightPair_mul`), the whole turned
actions are modules for `rX ≫ rM` at the scale `a = ξ` (`RecordVacua.wholeTurnedR_law`,
`RecordVacua.wholeTurnedL_law`); these are the premises `hL`, `hR` of `turnedContractLaws_of_whole` before the cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} (hB : B.Obimod) {ξ : L.K}
include hB

/-- The identification of the host word with the two blocks. -/
abbrev hostBlocksIso (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    X.rH v ≅ (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ :=
  eqToIso (congrArg (WordCat.mk (laws := laws)) hH)

omit hB in
/-- The host block isomorphism whiskered on the right is the transport along the word equality. -/
theorem hostBlocksIso_whiskerRight (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (c : Fin R.letters) (h : X.host v ++ [c] = [d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d] ++ [c]) :
    (hostBlocksIso v hH).hom ▷ (⟨[c]⟩ : WordCat laws) = eqToHom (congrArg (WordCat.mk (laws := laws)) h) := by
  simp only [eqToIso.hom, eqToHom_whiskerRight]

omit hB in
/-- The host block isomorphism whiskered on the left is the transport along the word equality. -/
theorem hostBlocksIso_whiskerLeft (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (c : Fin R.letters) (h : [c] ++ X.host v = [c] ++ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])) :
    (⟨[c]⟩ : WordCat laws) ◁ (hostBlocksIso v hH).hom = eqToHom (congrArg (WordCat.mk (laws := laws)) h) := by
  simp only [eqToIso.hom, MonoidalCategory.whiskerLeft_eqToHom]

/-- **The whole turned left action on `d` is a module for the braided-opposite product of the host**, from the
identification of the product with the scaled crossed product of the blocks, its absorption of the projection, and
the module law of the action of the two blocks by their turned actions. -/
theorem wholeTurnedR_law (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    {κ : (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ ⟶
      (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩}
    {m₁ m₂ : (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ ⟶
      ⟨[d, R.dual d, d, R.dual d]⟩}
    (hN : X.rX v v ≫ X.rM v = ((hostBlocksIso v hH).hom ⊗ₘ (hostBlocksIso v hH).hom) ≫
      (L.complexEmbedding ξ • crossedMul κ m₁ m₂) ≫ (hostBlocksIso v hH).inv)
    (hNe : (X.rX v v ≫ X.rM v) ≫ X.rE v = X.rX v v ≫ X.rM v)
    (he : (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v ≫ X.rM v = X.rX v v ≫ X.rM v)
    (hT : (crossedMul κ m₁ m₂ ▷ (⟨[d]⟩ : WordCat laws)) ≫
        tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
          (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false))) =
      (α_ _ _ _).hom ≫ (_ ◁ tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
          (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false)))) ≫
        tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
          (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false)))) :
    ((X.rX v v ≫ X.rM v) ▷ (⟨[d]⟩ : WordCat laws)) ≫ X.wholeTurnedR B ξ v hH =
      (α_ _ _ _).hom ≫ (X.rH v ◁ X.wholeTurnedR B ξ v hH) ≫ X.wholeTurnedR B ξ v hH := by
  have hU := cast_law_of_crossed (P := (⟨[d]⟩ : WordCat laws)) (hostBlocksIso v hH)
    (L.complexEmbedding ξ) hN hT
  have hw := hostBlocksIso_whiskerRight v hH d (by rw [hH]; rfl)
  rw [hw, ← wordRd_turnedSideRU hB v hH] at hU
  exact whole_law_of_uncut (L.complexEmbedding ξ) he hNe hU

/-- **The whole turned right action on `dᵛ` is a module for the braided-opposite product of the host**, from the
identification of the product with the scaled crossed product of the blocks, its absorption of the projection, and
the module law of the right action of the two blocks by their turned right actions. -/
theorem wholeTurnedL_law (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    {κ : (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ ⟶
      (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩}
    {m₁ m₂ : (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ ⟶
      ⟨[d, R.dual d, d, R.dual d]⟩}
    (hN : X.rX v v ≫ X.rM v = ((hostBlocksIso v hH).hom ⊗ₘ (hostBlocksIso v hH).hom) ≫
      (L.complexEmbedding ξ • crossedMul κ m₁ m₂) ≫ (hostBlocksIso v hH).inv)
    (hNe : (X.rX v v ≫ X.rM v) ≫ X.rE v = X.rX v v ≫ X.rM v)
    (he : (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v ≫ X.rM v = X.rX v v ≫ X.rM v)
    (hT : ((⟨[R.dual d]⟩ : WordCat laws) ◁ crossedMul κ m₁ m₂) ≫
        tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
          (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) =
      (α_ _ _ _).inv ≫
        (tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
          (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) ▷ _) ≫
        tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
          (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false)))) :
    ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rX v v ≫ X.rM v)) ≫ X.wholeTurnedL B ξ v hH =
      (α_ _ _ _).inv ≫ (X.wholeTurnedL B ξ v hH ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH := by
  have hU := cast_law_of_crossed_right (P := (⟨[R.dual d]⟩ : WordCat laws)) (hostBlocksIso v hH)
    (L.complexEmbedding ξ) hN hT
  have hw := hostBlocksIso_whiskerLeft v hH (R.dual d) (by rw [hH]; rfl)
  rw [hw] at hU
  unfold tensorActR at hU
  rw [← wordRd_turnedSideLU hB v hH] at hU
  exact whole_law_of_uncut_right (L.complexEmbedding ξ) he hNe hU

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
