module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The inputs of the crossed product of the host at the codes with the comparison codes on their sub-codes
(Lemmas 15.17 and 15.16)

Lemmas 15.17 and 15.16.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), with the bridges of the
realizations of the full codes:

* `RNatCell.cellNatural_vacMul_diag`: the unscaled products of the vacua are natural (B2 at the product,
  `cellNatural_diag_conjLift`);
* `RNatCell.cellHostCrossInputs_diag`: the inputs of the crossed product of the host hold (the passages of the strands
  through the vacua, the unscaled products and the identities of the vacua are natural).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

open scoped Notation.LObjY Notation.EDagY Notation.VacY Notation.LiftsY_2 Notation.mulY Notation.ND_cellJ

include hbr

/-- **The unscaled products of the vacua are natural**, at the codes with the comparison codes on their sub-codes
(Section 15): B2 at the unscaled product of a vacuum and the bridges of the full codes. -/
theorem cellNatural_vacMul_diag (b : Bool) : CellNatural Y (ND) R' X E (mulY b) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (vacMul_actual Y b) (conjLift_vacMul Y b)

/-- **The inputs of the crossed product of the host**, at the codes with the comparison codes on their sub-codes
(Lemmas 15.17 and 15.16): the passages of the strands through the vacua (`cellNatural_strandPass_block_diag`), the
unscaled products of the vacua and the identities of the vacua are natural there. -/
theorem cellHostCrossInputs_diag : CellHostCrossInputs Y (ND) R' X E :=
  cellHostCrossInputs_of Y _ R' X E (fun x b => Y.cellNatural_strandPass_block_diag hper sc kc Dd L R' X E hbr x b)
    (fun b => Y.cellNatural_vacMul_diag hper sc kc Dd L R' X E hbr b)
    (fun _ => Y.cellNatural_id_diag hper sc kc Dd L R' X E hbr _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
