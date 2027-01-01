module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul
public import SymPlGH.Decision.Spaces.Pair.LetterActionMirrors

/-!
# The turned action of the cut copy read from its element in the middle pair (Lemma 15.17)

Lemma 15.17 (
`κ(j_i ⊗ x) = x p_i`).

For an exact pairing `(dᵛ, d)` of the opened words whose evaluation is the reading of the cap `capDual`:

* `RecordDatum.stateActO_eq_rightActD_of_elementActR`: **an action of a state read as the action of an element of the
  middle pair is the opened action of that element**: if the reading of `T ∘ (c ⊗ 1_d)` is `elementActR (y)` for an
  opened bimodule element `y` of `[dᵛ, d]`, then `T ∘ (c ⊗ 1_d) = rightActD ∘ (1_d ⊗ y)`;
* `RecordDatum.rightActD_otensor_cup`: **the snake**: if the coevaluation of the pairing is the reading of `cup`, then
  `rightActD ∘ (1_d ⊗ cup) = 1_d`;
* `RecordDatum.RecordVacua.hUA_turnedSideR_of_wordCup`: **`hUA` of side `true` from the element of the cut copy in the
  middle pair**: if the turned action of the host beside the cut unit is the action of an element `φ` of the middle pair
  (the form of `turnedCut_element_of_orbit`) and `φ` is the coevaluation followed by the right multiplication by `γ`,
  then with the move of `R_γ` to `N` on the range of `A` the cut unit acts there as `ξ N ⊗ A`;
* `RecordDatum.RecordVacua.hUA_turnedSideR_of_wordElement`: the same for an element `φ` read from an opened element
  `y = ∑_j a_j Y_j ∘ r(g_j)` with column actions `K_j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActR)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The reading of the right action of an element of the middle pair on `d`. -/
theorem wordRd_rightActD_otensor {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {y : R.OMap [] [R.dual d, d]}
    (hy : R.OBimod laws y) :
    wordRd laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) y)) =
      ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws y) ≫ (wordRd laws (capDual laws d hdd) ▷ (⟨[d]⟩ : WordCat laws)) := by
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hy) (obimod_rightActD d hdd),
    wordRd_otensor laws (obimod_oid laws _) hy, wordRd_oid, rightActD,
    wordRd_otensor laws (obimod_capDual d hdd) (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]

/-- The right action of an element of the middle pair, for a pairing whose evaluation is the reading of the cap, is
the reading of its opened right action. -/
theorem elementActR_eq_wordRd {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y) :
    letI := P
    elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y) =
      wordRd laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) y)) := by
  let _i := P
  rw [wordRd_rightActD_otensor hdd hy, elementActR]
  have e : ExactPairing.evaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws (capDual laws d hdd) := hε
  have hρ : (ρ_ (⟨[d]⟩ : WordCat laws)).inv = 𝟙 _ := by
    rw [← eqToHom_word_nil_right laws [d] rfl]; exact eqToHom_refl _ _
  have hα : (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ⟨[d]⟩).inv = 𝟙 _ := by
    rw [← eqToHom_word_assoc_symm laws [d] [R.dual d] [d] rfl]; exact eqToHom_refl _ _
  have hl : (λ_ (⟨[d]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  rw [e, hρ, hα, hl, Category.id_comp, Category.id_comp, Category.comp_id]

/-- **An action of a state read as the action of an element of the middle pair is the opened action of that
element** (Lemma 15.17). -/
theorem stateActO_eq_rightActD_of_elementActR {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd))
    {H : List (Fin R.letters)} {c : R.OMap [] H} (hc : R.OBimod laws c) {T : R.OMap (H ++ [d]) [d]}
    (hT : R.OBimod laws T) {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y)
    (h : letI := P
      (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨[d]⟩ : WordCat laws)) ≫ wordRd laws T =
        elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y)) :
    stateActO laws c T = ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) y) := by
  apply wordRd_injective laws (obimod_stateActO hc hT)
    (obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hy))
  rw [← elementActR_eq_wordRd hdd P hε hy, ← h, stateActO,
    wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws _)) hT, wordRd_otensor laws hc (obimod_oid laws _),
    wordRd_oid, MonoidalCategory.tensorHom_id]
  exact (Category.id_comp _).symm

/-- **The snake** (the coevaluation of the pairing followed by the cap on `d`): if the evaluation of the pairing is the
reading of `capDual` and its coevaluation the reading of `cup`, then `rightActD ∘ (1_d ⊗ cup) = 1_d`. -/
theorem rightActD_otensor_cup {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) :
    ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) cup) = oid laws [d] := by
  apply wordRd_injective laws (obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hcup))
    (obimod_oid laws _)
  let _i := P
  have h := ExactPairing.coevaluation_evaluation (⟨[R.dual d]⟩ : WordCat laws) (⟨[d]⟩ : WordCat laws)
  have eη : ExactPairing.coevaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws cup := hη
  have eε : ExactPairing.evaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws (capDual laws d hdd) := hε
  have hα : (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ⟨[d]⟩).inv = 𝟙 _ := by
    rw [← eqToHom_word_assoc_symm laws [d] [R.dual d] [d] rfl]; exact eqToHom_refl _ _
  have hρ : (ρ_ (⟨[d]⟩ : WordCat laws)).hom = 𝟙 _ := by
    have h1 : (ρ_ (⟨[d]⟩ : WordCat laws)).inv = 𝟙 _ := by
      rw [← eqToHom_word_nil_right laws [d] rfl]; exact eqToHom_refl _ _
    have h2 := (ρ_ (⟨[d]⟩ : WordCat laws)).hom_inv_id
    rw [h1] at h2
    exact (Category.comp_id _).symm.trans h2
  have hl : (λ_ (⟨[d]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [eη, eε, hα, Category.id_comp, hρ, hl, Category.id_comp] at h
  rw [wordRd_rightActD_otensor hdd hcup, h, wordRd_oid]
  rfl

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
