module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActOn
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The parts of the action of the comparison code of the first fused letter from the legs of a chart (Lemma 15.17)

Lemma 15.17.

When the comparison code of the first fused letter acts by the action with the pin moved of the legs of an actual chart
carrying its slot conjugates (`cellPinActOn` of `cellLegR`, `cellLegL`), with every new code realized and bridged, its
slices are natural for the passages of every code through the pair and through the code
(`RNatCell.cellLegsOn_sliceNatural`, from the action squares `cellLegsOn_hAct`), its entries are algebraic and the
coaction of its adjoint slices is actual (`RNatCell.cellLegsOn_algebraic`, `RNatCell.cellLegsOn_actualAdj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.EActY Notation.AlphY

variable {Y} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {H : Detectors.Alpha.AWords (LObjY)}
  {χ : H ⟶ cellW Y ⊗ cellWv Y}

/-- **The slices of the action of the comparison code of the first fused letter by the legs of a chart are natural**
(Lemma 15.17): for the passage of every code through the pair and through the code, from the action squares. -/
theorem cellLegsOn_sliceNatural (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom))
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    (hw : (Dt (RNatSort.comp 0)).word = keptWord Y (H ⊗ H))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 0 = cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ)) (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp 0))) (placeSlice (openedPointAction Dt L Act 0)) :=
  openedPointAction_sliceNatural Act 0 (fun t a c w => by
    rw [hA]
    exact cellLegsOn_hAct (L := L) hχ hχE Xr hbr hw t a c w) t

/-- **The entries of the action of the comparison code of the first fused letter by the legs of a chart are
algebraic** (Lemma 15.17). -/
theorem cellLegsOn_algebraic (hχ : χ.hom ∈ (EActY).actual) (hw : (Dt (RNatSort.comp 0)).word = keptWord Y (H ⊗ H))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 0 = cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ)) : ∀ w u v, IsAlgebraic ℚ (Act 0 w u v) := by
  rw [hA]
  exact cellPinActOn_algebraic (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hw

/-- **The coaction of the adjoint slices of the action of the comparison code of the first fused letter by the legs of
a chart is actual** (Lemma 15.17: a reader and its adjoint are actual). -/
theorem cellLegsOn_actualAdj (hχ : χ.hom ∈ (EActY).actual) (hw : (Dt (RNatSort.comp 0)).word = keptWord Y (H ⊗ H))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 0 = cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ)) :
    (fun (cy : (Dt (RNatSort.comp 0)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period 0)) y => (placeSlice (openedPointAction Dt L Act 0) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period 0)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp 0)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period 0))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period 0)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp 0)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period 0))))
      (pairPinChart D period 0)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp 0)).word * (Dt (RNatSort.comp 0)).emb)
        (pairPinChart D period 0)) :=
  cellPinActOn_actualAdj L (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hw Act hA

end RNatCell

end SymPlGH.Evaluation.Odd.Record
