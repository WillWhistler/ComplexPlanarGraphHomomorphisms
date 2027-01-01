module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement

/-!
# The passage of a code realized in an opened word through the carrier of a pair word (Lemma 15.17)

Lemma 15.17 (the carrier of the pair word of a fused letter), Lemma 13.28.

At the family of the new codes realized in opened words, a new code `t` passes the carrier of the pair word of a fused
letter by the successive passages of its own half-passages at the letters `l(s, e)` and `l(s, −e)` of the pair, and
then the literal exchange with the unit carrier (`openedNewCodes_pairPass_inr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- **The passage of a new code realized in an opened word through the carrier of a pair word** (Lemma 15.17): the
successive passages of its half-passages at the letters `l(s, e)` and `l(s, −e)` of the pair of the shore `s`, then
the literal exchange with the unit carrier. -/
theorem openedNewCodes_pairPass_inr (j : Fin 2) (t : τ) :
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t) =
      successiveCarrierPassage
        (Charged.keptSel period (Dt t).passV (Dt t).passW
          (Charged.chargeOf period
            (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))
          (Charged.isKeptD_pairDeg period _))
        (successiveCarrierPassage
          (Charged.keptSel period (Dt t).passV (Dt t).passW
            (Charged.chargeOf period
              (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))))
            (Charged.isKeptD_pairDegV period _))
          ((FrobCodeFamily.Carrier.unitC (openedNewCodes Dt L).family).pass (Sum.inr t))) := by
  show successiveCarrierPassage _ (successiveCarrierPassage _ _) =
    successiveCarrierPassage _ (successiveCarrierPassage _ _)
  have e1 := (openedNewCodes Dt L).chargedSel_pass_inr
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.isKeptD_pairDeg period _) t
  have e2 := (openedNewCodes Dt L).chargedSel_pass_inr
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1))))
    (Charged.isKeptD_pairDegV period _) t
  have e3 := openedNewCodes_passSel Dt L
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.isKeptD_pairDeg period _) t
  have e4 := openedNewCodes_passSel Dt L
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1))))
    (Charged.isKeptD_pairDegV period _) t
  exact congrArg₂ successiveCarrierPassage (e1.trans e3)
    (congrArg (fun p => successiveCarrierPassage p _) (e2.trans e4))

end SymPlGH.Evaluation.Odd.Record
