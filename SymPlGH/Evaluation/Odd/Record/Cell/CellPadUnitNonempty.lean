module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutGramCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeRootCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The padded unit has a coordinate at the cell (Lemma 15.16)

Lemma 15.16 (the pads cancel).

* `PaddingPresentations.unitNonempty_of_unit_ne`: if the padded unit had no coordinate, the readings of
  `(M ◁ 𝟙) ▷ H` and `(M ◁ 0) ▷ H` would agree, so by the injectivity of the reading and the cancellation of the two
  pads `𝟙 (𝟙_ C) = 0`; hence the padded unit has a coordinate whenever the identity of the unit is nonzero.
* `RNatCell.cellPadUnit_nonempty`: at the cell the identity of the empty word is nonzero (`gradeWords_unit_ne`: the
  whole corner has positive rank), so the padded unit of `(PJ_t ⊗ PJ_f)²` has a coordinate.
* `RNatCell.cellEndMoment_hcut_cell`: the total moment of the passed centre is `hostDB k` from the moment as the trace
  of the end cut in other coordinates and the unit normalization `k hostDB s_T s_F = n |Y|`, with no premise on the
  padding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The padded unit has a coordinate when the identity of the unit is nonzero.** -/
theorem unitNonempty_of_unit_ne {X : C} (Pr : PaddingPresentations κ M H X) (h : 𝟙 (𝟙_ C) ≠ 0) :
    Pr.UnitNonempty := by
  by_contra hY
  have hE : IsEmpty (κ.obj ((M ⊗ 𝟙_ C) ⊗ H)).ι := not_nonempty_iff.mp hY
  have e : κ.map ((M ◁ (𝟙 (𝟙_ C))) ▷ H) = κ.map ((M ◁ (0 : 𝟙_ C ⟶ 𝟙_ C)) ▷ H) :=
    Coord.hom_ext (Matrix.ext fun _ j => (hE.false j).elim)
  exact h (Pr.left_cancel (Pr.right_cancel (κ.map_injective e)))

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.PJY_2

/-- **The padded unit of `(PJ_t ⊗ PJ_f)²` has a coordinate at the cell.** -/
theorem cellPadUnit_nonempty :
    Detectors.PaddingPresentations.UnitNonempty (Detectors.PaddingPresentations.tensor
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))) :=
  Detectors.PaddingPresentations.unitNonempty_of_unit_ne _ (Y.gradeWords_unit_ne)

/-- **The total moment of the passed centre at the cell is `hostDB k`** (the premise `hcut`), from the
moment as the trace of a matrix `Dm` of the end cut (`hmom`), `Dm` the carrier end cut of `Y.jFineCut` at
`jEndScale` in other coordinates (`hDm`) and the unit normalization `k hostDB s_T s_F = n |Y|` with
`n = jCutLawInputsOf.n` (`hk`). -/
theorem cellEndMoment_hcut_cell {Z L : Type} [Fintype Z] [Fintype L] (A : Z → Matrix (Fin q) (Fin q) ℂ)
    (Dm : Matrix L L ℂ) (hmom : ∑ z, star (A z).trace * (A z).trace = Dm.trace)
    (e : L ≃ Y.jFineCut.cHost.Y)
    (hDm : ∀ g y, Dm g y = PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)) {k : ℂ}
    (hk : k * ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ))) =
      (Y.jCutLawInputsOf.n : ℂ) * Fintype.card Y.jFineCut.cHost.Y) :
    ∑ z, star (A z).trace * (A z).trace = (Y.hostDB : ℂ) * k :=
  Y.cellEndMoment_hcut_of A Dm hmom e hDm Y.cellPadUnit_nonempty hk

end RNatCell

end SymPlGH.Evaluation.Odd.Record
