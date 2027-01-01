module

public import SymPlGH.Evaluation.Odd.Record.CarriedPairMate
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carried joint traces of the composite pieces at a cell from the left joint traces (Lemma 15.17)

Lemma 15.17 (the composite pieces; the dual readers), Lemma 15.17 (the transported index at the far end
of a passage; the opposite and the right trace), Section 15.

Through the carrier of the pair word of a fused letter:

* the carried fibre of the adjoint slices of the head action of an old code at its copied point is the mate of its
  slice, when the passage of the old code through the second letter is the mate of its passage through the first at
  the copied point (`headAction_carriedFibre_mate`);
* the carried fibres of the centre and of the comparison code are their adjoint slices, when their half-passages have
  scalar blocks on the support (`carriedFibre_adj_of_supportScalar`, `openedNewCodes_pair_supportScalar`).

So when the adjoint slices of the centre and the comparison code at `(z, h)` multiply to the mate of the slices at
the transported index `(σ_h z, π h)`, the carried joint traces of the four factors are `d_B conj(w^S)` at the
transported index, for the left joint traces `d_B conj(w^S)` (`compositeCarried_traces_of_mates`): the
premise `hjC` of `RNatCell.composite_rightMet_of_carried` with `w^C = conj ∘ w^S ∘ T`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open ResolvedChargedData
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.FamN Notation.HAct Notation.PassN

set_option hygiene false in
local notation "FirstC" j:max => pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j

set_option hygiene false in
local notation "RestL" j:max => chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
  (Charged.chargeOf period (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))))

open scoped Notation.JI_2 Notation.PW

/-- **The carried fibre of the head action of an old code at its copied point is the mate of its slice** (Section 15 and
Lemma 15.17): the passage of the pair is the passage through the first letter, then the second, then the unit; the
head slices are a row of the magic array of the first passage; the second passage is its mate at the copied point. -/
theorem headAction_carriedFibre_mate (o : Bool) (j : Fin 2)
    (hmate : ∀ x', passageBlock ((RestL j).pass (Sum.inl o)) x' (copiedPt S o) =
      (passageBlock ((FirstC j).pass (Sum.inl o)) (copiedPt S o) x')ᵀ)
    (x' : ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    carriedFibre ((PassN j) (Sum.inl o)) (fun g => (placeSlice (HAct o j) g)ᴴ) x' =
      pairMate (X := Fin q) (placeSlice (HAct o j) x') := by
  have hA : CheckerboardBlockProjections ((FirstC j).pass (Sum.inl o)) :=
    FrobPassLaws.magic_of_isCopy ((FirstC j).laws (Sum.inl o)) (FrobCode.copy_isCopy _)
  have e : (PassN j) (Sum.inl o) = successiveCarrierPassage ((FirstC j).pass (Sum.inl o))
      (successiveCarrierPassage ((RestL j).pass (Sum.inl o))
        (coordinateCodeExchange (D := ((openedNewCodes Dt L).family.code (Sum.inl o)).H) (X := Unit))) := by
    rw [← FrobCodeFamily.Carrier.unitC_pass]
    rfl
  have hs : ∀ g, placeSlice (HAct o j) g = passageBlock ((FirstC j).pass (Sum.inl o)) (copiedPt S o) g ⊗ₖ
      (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := fun g => placeSlice_copyRowAction _ _ _
  rw [e]
  simp only [hs]
  exact carriedFibre_copyRow_pair_mate _ _ hA (copiedPt S o) hmate x'

end SymPlGH.Evaluation.Odd.Record
