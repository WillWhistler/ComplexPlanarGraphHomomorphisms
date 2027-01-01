module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyWordCup
public import SymPlGH.Decision.Spaces.Pair.LetterActionTwoBlocks

/-!
# The chart of two blocks into the middle pair as an opened map (Lemma 15.17)

Lemma 15.17 (each block acts on `Wᵛ e` and `eW` in the middle by the `C`-actions, the second
block first).

For an exact pairing `(dᵛ, d)` of the opened words whose evaluation is the reading of `capDual`:

* `RecordDatum.pairMidO`: the product of the middle pair `[dᵛ, d]` as an opened map, the cap on the two middle letters;
* `RecordDatum.wordRd_pairMidO`: its reading is `pairMidProd`;
* `RecordDatum.wordRd_twoBlockChart`: **the chart of two blocks through a cross read from opened maps is the reading of
  the opened chart** `pairMidO ∘ (F₂ ⊗ F₁) ∘ c`; so the element of the cut copy in `turnedCut_element_of_orbit` is the
  reading of `Φ ∘ c_k` with `Φ` this opened chart after the cast of the host to the two blocks, as
  `RecordVacua.hUA_turnedSideR_of_columnCharts` takes it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (twoBlockChart pairMidProd)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The product of the middle pair `[dᵛ, d]`** as an opened map: the cap of `d` with `dᵛ` on the two middle
letters. -/
def pairMidO (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    R.OMap ([R.dual d, d] ++ [R.dual d, d]) [R.dual d, d] :=
  otensor laws (oid laws [R.dual d]) (otensor laws (capDual laws d hdd) (oid laws [d]))

/-- The middle pair map is a bimodule map. -/
theorem obimod_pairMidO (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OBimod laws (pairMidO laws d hdd) :=
  obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_capDual d hdd) (obimod_oid laws _))

/-- **The reading of the opened product of the middle pair is `pairMidProd`.** -/
theorem wordRd_pairMidO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) :
    letI := P
    pairMidProd (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws (pairMidO laws d hdd) := by
  let _i := P
  have e : ExactPairing.evaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws (capDual laws d hdd) := hε
  have h1 : (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ((⟨[R.dual d]⟩ : WordCat laws) ⊗ ⟨[d]⟩)).hom = 𝟙 _ := by
    show eqToHom (C := WordCat laws) rfl = _
    exact eqToHom_refl _ _
  have h2 : (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ⟨[d]⟩).inv = 𝟙 _ := by
    rw [← eqToHom_word_assoc_symm laws [d] [R.dual d] [d] rfl]; exact eqToHom_refl _ _
  have h3 : (λ_ (⟨[d]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  rw [pairMidProd, e, h1, h2, h3, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.id_comp, Category.comp_id, pairMidO,
    wordRd_otensor laws (obimod_oid laws _) (obimod_otensor (obimod_capDual d hdd) (obimod_oid laws _)),
    wordRd_otensor laws (obimod_capDual d hdd) (obimod_oid laws _), wordRd_oid, wordRd_oid,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]

/-- **The chart of two blocks through a cross, read from opened maps, is the reading of the opened chart**
`pairMidO ∘ (F₂ ⊗ F₁) ∘ c`. -/
theorem wordRd_twoBlockChart {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {B₁ B₂ : List (Fin R.letters)}
    {c : R.OMap (B₁ ++ B₂) (B₂ ++ B₁)} (hc : R.OBimod laws c) {F₁ : R.OMap B₁ [R.dual d, d]}
    (hF₁ : R.OBimod laws F₁) {F₂ : R.OMap B₂ [R.dual d, d]} (hF₂ : R.OBimod laws F₂) :
    letI := P
    twoBlockChart (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws c) (wordRd laws F₁) (wordRd laws F₂) =
      wordRd laws (ocomp laws (pairMidO laws d hdd) (ocomp laws (otensor laws F₂ F₁) c)) := by
  let _i := P
  rw [twoBlockChart, wordRd_pairMidO hdd P hε,
    wordRd_ocomp laws (obimod_ocomp (obimod_otensor hF₂ hF₁) hc) (obimod_pairMidO d hdd),
    wordRd_ocomp laws hc (obimod_otensor hF₂ hF₁), wordRd_otensor laws hF₂ hF₁, Category.assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
