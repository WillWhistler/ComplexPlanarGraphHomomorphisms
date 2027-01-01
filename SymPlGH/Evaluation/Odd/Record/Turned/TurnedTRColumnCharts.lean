module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyColumnChart
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRCharts
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitReads

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right turned actions of the cut copy from the charts of its columns (Lemma 15.17)

Lemma 15.17 (the code acts by the `C`-actions in the middle; `κ(j_i ⊗ x) = x p_i`).

The right turned action of the host beside the cut unit on `dᵛ` is the left action of the same element of the middle
pair as the left turned action on `d`: `(ρ⁻¹ ≫ (dᵛ ◁ c) ≫ turnedSideLU) = elementActL φ`. With the cut copy charting
to `cup ∘ r(γ)`, the element sits at the reference beside `dᵛ`, so no passage intervenes: the value of the action
is `ξ R_γ ⊗ 1` (`RecordDatum.RecordVacua.unitValC_turnedSideL_of_columnCharts`).

From a value `M ⊗ 1` of the action on `dᵛ`: on side `false` the reading of the block on a selected piece is `M ⊗ 1`
on any range (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_false_of_value`); on side `true` the action is
carried back through `d`, and on the range of the first reading `A` it is the move `c⁻¹ (1 ⊗ M) c (1 ⊗ A) = E ⊗ A`
(`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_true_of_value`). For `M = ξ R_γ` this move is the premise
`hmove` of the left action of side `true`, so `E = ξ N_γ` with the same `N_γ`
(`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_true_of_columnCharts`,
`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_false_of_columnCharts`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActL)
open scoped Kronecker

section MoveRange

variable {Λ Y Y₁ Y₂ W : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Y₁]
  [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype W] [DecidableEq W]

/-- **A matrix on `Λ × X` as a sum of Kronecker products with the matrix units of `X`.** -/
theorem sum_kron_matrixUnit {X : Type} [Fintype X] [DecidableEq X] (K : Matrix (Λ × X) (Λ × X) ℂ) :
    K = ∑ p : X × X, (Matrix.of fun l l' => K (l, p.1) (l', p.2)) ⊗ₖ
      (Matrix.of fun y y' => if y = p.1 ∧ y' = p.2 then (1 : ℂ) else 0) := by
  ext ⟨l, y⟩ ⟨l', y'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (y, y')]
  · simp [Matrix.kroneckerMap_apply]
  · intro p _ hp
    have hne : ¬ (y = p.1 ∧ y' = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
    simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, hne, ite_false, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end MoveRange

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The reading of the left action of an element of the middle pair on `dᵛ`. -/
theorem wordRd_leftActDv_otensor {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {y : R.OMap [] [R.dual d, d]}
    (hy : R.OBimod laws y) :
    wordRd laws (ocomp laws (leftActDv laws d hdd) (otensor laws y (oid laws [R.dual d]))) =
      (wordRd laws y ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ wordRd laws (capDual laws d hdd)) := by
  rw [wordRd_ocomp laws (obimod_otensor hy (obimod_oid laws _)) (obimod_leftActDv d hdd),
    wordRd_otensor laws hy (obimod_oid laws _), wordRd_oid, leftActDv,
    wordRd_otensor laws (obimod_oid laws _) (obimod_capDual d hdd), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]

/-- The left action of an element of the middle pair, for a pairing whose evaluation is the reading of the cap, is
the reading of its opened left action. -/
theorem elementActL_eq_wordRd {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y) :
    letI := P
    elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y) =
      wordRd laws (ocomp laws (leftActDv laws d hdd) (otensor laws y (oid laws [R.dual d]))) := by
  let _i := P
  rw [wordRd_leftActDv_otensor hdd hy, elementActL]
  have e : ExactPairing.evaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws (capDual laws d hdd) := hε
  have hρ : (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).hom = 𝟙 _ := by
    have h1 : (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv = 𝟙 _ := by
      rw [← eqToHom_word_nil_right laws [R.dual d] rfl]; exact eqToHom_refl _ _
    have h2 := (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).hom_inv_id
    rw [h1] at h2
    exact (Category.comp_id _).symm.trans h2
  have hα : (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ⟨[R.dual d]⟩).hom = 𝟙 _ := by
    rw [← eqToHom_word_assoc laws [R.dual d] [d] [R.dual d] rfl]; exact eqToHom_refl _ _
  have hl : (λ_ (⟨[R.dual d]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [e, hρ, hα, hl, Category.id_comp, Category.id_comp, Category.comp_id]

/-- **An action of a state from the right read as the left action of an element of the middle pair is the opened
left action of that element** (Lemma 15.17). -/
theorem stateActRO_eq_leftActDv_of_elementActL {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd))
    {H : List (Fin R.letters)} {c : R.OMap [] H} (hc : R.OBimod laws c) {T : R.OMap ([R.dual d] ++ H) [R.dual d]}
    (hT : R.OBimod laws T) {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y)
    (h : letI := P
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ wordRd laws c) ≫ wordRd laws T =
        elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y)) :
    stateActRO laws c T = ocomp laws (leftActDv laws d hdd) (otensor laws y (oid laws [R.dual d])) := by
  apply wordRd_injective laws (obimod_stateActRO hc hT)
    (obimod_ocomp (obimod_leftActDv d hdd) (obimod_otensor hy (obimod_oid laws _)))
  rw [← elementActL_eq_wordRd hdd P hε hy, ← h, wordRd_stateActRO hc hT]

/-- **The other snake** (the coevaluation of the pairing followed by the cap on `dᵛ`): if the evaluation of the
pairing is the reading of `capDual` and its coevaluation the reading of `cup`, then
`leftActDv ∘ (cup ⊗ 1_(dᵛ)) = 1_(dᵛ)`. -/
theorem leftActDv_otensor_cup {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) :
    ocomp laws (leftActDv laws d hdd) (otensor laws cup (oid laws [R.dual d])) = oid laws [R.dual d] := by
  apply wordRd_injective laws (obimod_ocomp (obimod_leftActDv d hdd) (obimod_otensor hcup (obimod_oid laws _)))
    (obimod_oid laws [R.dual d])
  let _i := P
  have h := ExactPairing.evaluation_coevaluation (⟨[R.dual d]⟩ : WordCat laws) (⟨[d]⟩ : WordCat laws)
  have eη : ExactPairing.coevaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws cup := hη
  have eε : ExactPairing.evaluation (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ = wordRd laws (capDual laws d hdd) := hε
  have hα : (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ⟨[R.dual d]⟩).hom = 𝟙 _ := by
    rw [← eqToHom_word_assoc laws [R.dual d] [d] [R.dual d] rfl]; exact eqToHom_refl _ _
  have hρ : (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv = 𝟙 _ := by
    rw [← eqToHom_word_nil_right laws [R.dual d] rfl]; exact eqToHom_refl _ _
  have hl : (λ_ (⟨[R.dual d]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  rw [eη, eε, hα, Category.id_comp, hρ, hl, Category.id_comp] at h
  rw [wordRd_leftActDv_otensor hdd hcup, h]
  exact (wordRd_oid ..).symm

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
