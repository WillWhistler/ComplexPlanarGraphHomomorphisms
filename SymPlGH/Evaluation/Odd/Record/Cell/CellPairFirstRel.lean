module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleRight
public import SymPlGH.Evaluation.Odd.Record.CompReaderParts
public import SymPlGH.Evaluation.Odd.Record.RelUnitPassRestrict
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative units of the comparison codes pass the first letter of the pair (Section 15)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`, with the source identification),
Lemma 15.17 (the relative unit of a bundle), Lemma 15.17 (the action on the pair, brought through
the first letter).

The first letter of the pair of the fused letter `j` is `l(L, −1) = Vᵛ` at `j = 0` and `l(R, 1)` at `j = 1`. At
`j = 0` the passage of a code of the cell through it is the half-passage through the left carrier of the last kept
grade, so the relative units are natural for it (`sortsLeftD_passW_rel`): `sortsLeftD_pairFirst_rel_zero`. At `j = 1`
it is the half-passage through the right carrier of the last kept grade, the one through the left carrier read along
the unitary of the grade (the source identification), and the relative units are natural from the pair passage
through the right carrier (`matrixPassNatural_restrict_of_hom` with `srcMat_hom`): `sortsLeftD_pairFirst_rel_one`.
These are the inputs `hpass` of `openedPointAction_relUnit_of_passUnit`; its input `hpassU`, the unit law of
the passage through the first letter, is `sortsLeftD_pairFirst_unit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NYD

/-- The passage of a new code through the first letter of the pair `0` is its half-passage through the left carrier
of the last kept grade. -/
theorem pairFirst_zero_pass (t : RNatSort) :
    (pairFirstCarrier period (NYD).V' (NYD).W' 0).pass (Sum.inr t) =
      ((NYD).passW (Charged.KeptGrade.last period)).pass t := by
  have e := (NYD).chargedSel_pass_inr
    (Charged.dletter period (decide ((0 : Fin 2) = 1)) (ExpansionTable.pairDeg period (decide ((0 : Fin 2) = 1))))
    (Charged.isKeptD_pairDeg period _) t
  refine e.trans ?_
  unfold chargedSel
  have hd : decide ((0 : Fin 2) = 1) = false := rfl
  have hv : ((ExpansionTable.pairDeg period false : Degree period).charge).val = (Charged.KeptGrade.last period).1 := by
    show ((Degree.negOne : Degree period).charge).val = period - 1
    rw [Degree.charge_negOne]
    exact Charged.negOne_val period
  simp only [Charged.chargeOf_dletter, Charged.letterEquiv_letter, hd, Bool.false_eq_true, ite_false]
  rw [hv, FrobNewCodes.passW'_kept]

/-- **The relative units of the codes of the cell pass the first letter of the pair `0`** (Lemma 15.17): from the
pair passage through the left carrier `W_(N−1)` of `l(L, −1)`. -/
theorem sortsLeftD_pairFirst_rel_zero (t : RNatSort) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter true))))
      ((pairFirstCarrier period (NYD).V' (NYD).W' 0).pass (Sum.inr t)) (Y.sortsRelD hper sc kc Dd t) := by
  rw [pairFirst_zero_pass]
  exact Y.sortsLeftD_passW_rel hper sc kc Dd L true t

/-- The passage of a new code through the first letter of the pair `1` is its half-passage through the right carrier
of the last kept grade. -/
theorem pairFirst_one_pass (t : RNatSort) :
    (pairFirstCarrier period (NYD).V' (NYD).W' 1).pass (Sum.inr t) =
      ((NYD).passV (Charged.KeptGrade.last period)).pass t := by
  have e := (NYD).chargedSel_pass_inr
    (Charged.dletter period true (ExpansionTable.pairDeg period true)) (Charged.isKeptD_pairDeg period _) t
  refine e.trans ?_
  unfold chargedSel
  have hv : Charged.grade period ((ExpansionTable.pairDeg period true : Degree period).charge) =
      (Charged.KeptGrade.last period).1 := by
    show ((-(Degree.one : Degree period).charge : ZMod period)).val = period - 1
    rw [Degree.charge_one]
    exact Charged.negOne_val period
  simp only [Charged.chargeOf_dletter, Charged.letterEquiv_letter, ite_true]
  rw [hv, FrobNewCodes.passV'_kept]

/-- **The relative units of the comparison codes pass the first letter of the pair `1`** (for Lemma 15.17):
from the pair passage through the right carrier `V_(N−1)`, the half-passage through it being the one through the left
carrier read along the unitary of the grade (the source identification `srcMat_hom`). -/
theorem sortsLeftD_pairFirst_rel_one (j : Fin 2) :
    MatrixPassNatural (pairPassage (S.V (Charged.KeptGrade.last period).1))
      ((pairFirstCarrier period (NYD).V' (NYD).W' 1).pass (Sum.inr (RNatSort.comp j)))
      (Y.sortsRelD hper sc kc Dd (RNatSort.comp j)) := by
  rw [pairFirst_one_pass]
  have hW : MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W
      (Charged.dletter period false Degree.negOne))) (((NYD).passW (Charged.KeptGrade.last period)).pass
        (RNatSort.comp j)) (Y.sortsRelD hper sc kc Dd (RNatSort.comp j)) :=
    Y.sortsLeftD_passW_rel hper sc kc Dd L true (RNatSort.comp j)
  rw [chargedDCarrier_dletter_false_negOne] at hW
  exact Carrier.matrixPassNatural_restrict_of_hom (S.V (Charged.KeptGrade.last period).1)
    (S.W (Charged.KeptGrade.last period).1) (srcMat D (Charged.KeptGrade.last period))
    (srcMat_hom Y.M (Charged.KeptGrade.last period)) (srcMat_iso Y.M (Charged.KeptGrade.last period)) _ _ hW

/-- **The passage of a code through the first letter of a pair carries its unit** (the unit law of the half-passages,
`FrobPassLaws.unit`): the input `hpassU` of `openedPointAction_relUnit_of_passUnit`. -/
theorem sortsLeftD_pairFirst_unit (j : Fin 2) (t : RNatSort) :
    MatrixPassNatural unitCarrierPassage ((pairFirstCarrier period (NYD).V' (NYD).W' j).pass (Sum.inr t))
      ((NYD).family.code (Sum.inr t)).η := by
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, pairFirst_zero_pass]
    exact ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).passW_laws (Charged.KeptGrade.last period)).unit
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, pairFirst_one_pass]
    exact ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).passV_laws (Charged.KeptGrade.last period)).unit

end RNatCell

end SymPlGH.Evaluation.Odd.Record
