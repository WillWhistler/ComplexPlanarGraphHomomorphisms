module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionScaled
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRealizedD
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slices of the scaled legs are natural at the codes with whole sub-codes (Lemma 15.17)

Lemma 15.17 (the sub-code on the whole range keeps the realization of the code),
Lemma 15.16.

At the codes of the cell at the sorts with the comparison codes on sub-codes onto the whole range (`sortsLeftD`,
`v vᴴ = 1`), the realizations of the full codes realize all the codes with the same bridges (`sortsRealizedD`,
`sortsRealizedD_bridge`), and the half-passages of the codes are read along the source by definition. So for an
actual chart carrying its slot conjugates, the slices of the action of the comparison codes by any scalar times its
legs are natural for the passage of every code through the pair and through the comparison code
(`RNatCell.scaledLegs_natural_sortsD`, from `scaledLegs_natural`).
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
open scoped Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY

/-- **The slices of the scaled legs of a chart are natural at the codes with whole sub-codes** (Lemmas 15.16 and 15.17):
at the codes of the cell at the sorts with the comparison codes on sub-codes onto the whole range, when the realized
full codes are bridged, the slices of the action of the comparison codes by `c` times the legs of an actual chart
carrying its slot conjugates are natural for the passage of every code through the pair and through the comparison
code. -/
theorem scaledLegs_natural_sortsD (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) (hv : ∀ j, (Dd j).v * (Dd j).vᴴ = 1)
    (hB : ∀ t, RealizedBridge Y (Y.sortsRealized hper sc t))
    (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) {H : Detectors.Alpha.AWords (LObjY)}
    {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hw : ∀ j, (cellCodes Y (Y.sortsLeftD hper sc kc Dd) (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ)
    (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) :
    ∀ j t, PassReaderNatural ((frobPairCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).V'
        (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).W' j).pass t)
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.T t (Sum.inr (RNatSort.comp j)))
      (placeSlice (openedPointAction (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L
        (fun j x => c • Y.cellLegsAct (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) χ hw j x) j)) :=
  scaledLegs_natural L hw c hχ hχE (Y.sortsRealizedD hper sc kc Dd hv) (Y.sortsRealizedD_bridge hper sc kc Dd hv hB)
    (fun _ _ => rfl)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
