module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftRuleSorted
public import SymPlGH.Paper.Section15CutsTestCopyLaws
public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# Section 15.12, clause (T0) at the cell: the rule of the single-strand cable of the test

Lemmas 15.16 and 15.17. At the codes of the cell with the comparison codes on their pin-summed sub-codes, for
coordinates ranking the comparison codes positively, the single-strand cable of the test of each side, as a cut strand
of the cell (`testCutStrand`), satisfies the rule of Lemma 15.16 at `K′` through the word of every list of letters of
the wire (`testCutStrand_pinRule`): the strand of the test satisfies the laws of the carried strand
(`testCutStrand_copyLaws`), so `strandPinRule_sortsLeftD_of_copyLaws` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (sc : RNatSort → CellSortCode Y) (hper : 2 < period) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.NY_3 Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2
  Notation.cwe_cwd_3 Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY_4 Notation.Xc Notation.Wv
  Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY
  Notation.FFixY Notation.FHutY Notation.FLawY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2

set_option hygiene false in
local notation "Sw" => fun t => (sc t).U

open scoped Notation.eI_emb

set_option hygiene false in
local notation "NpD" => cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

/-- **The rule of the single-strand cable of the test** (Lemmas 15.16 and 15.17): at the codes with the pin-summed
comparison sub-codes, for coordinates ranking the comparison codes positively, `StrandPinRule` at the cut strand of the
test of each side, through the word of every list of letters of the wire. -/
theorem testCutStrand_pinRule (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (b : Bool) (l : List Bool) :
    StrandPinRule Y (NY) R' (NpD) Y.xfer Y.roots Y.conj Y.keep X E (Sw) (eI) (emb) (Y.testCutStrand b) l := by
  kernel_exact kapp% (strandPinRule_sortsLeftD_of_copyLaws Y sc hper kc Dd L R' X E hrank) (Y.testCutStrand b)
    (Y.copyTestCut b) (Y.testCutStrand_copyLaws b) l

end RNatCell

end SymPlGH.Evaluation.Odd.Record
