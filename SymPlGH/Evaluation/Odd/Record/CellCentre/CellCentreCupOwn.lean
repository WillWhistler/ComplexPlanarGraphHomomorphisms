module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCupCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyField
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The cup map of the centre at the cell's own codes (Lemma 15.17)

See Lemma 15.17.

The realized codes of the cell at the sorts are bridged when the grade code, the code of the centre and the comparison
codes are (`sortsRealized_bridge_cell`). So at the cell's own codes, with the record field containing the entries of the
code of the centre and of the slot embeddings and the coordinates of the resolution and of the opening, the realization
of the cup map of the centre is the end cut of the copies (`realNat_cupCut_cell_own`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.YB
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY Notation.EDagY Notation.AWY

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.cw Notation.HostY

/-- **The realized codes of the cell at the sorts are bridged** (Lemma 15.17) when the grade code, the code of the
centre and the comparison codes are. -/
theorem sortsRealized_bridge_cell (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y)
    (hBg : RealizedBridge Y (Y.sortRealized (Y.gradeSortCode Hg) hper))
    (hBz : RealizedBridge Y (Y.sortRealized (Y.centreSortCode Hz) hper))
    (hB : ∀ j, RealizedBridge Y (Y.sortRealized (comp j) hper)) :
    ∀ t, RealizedBridge Y (Y.sortsRealized hper (Y.cellSorts Hg Hz comp) t)
  | .grade => hBg
  | .centre => hBz
  | .comp j => hB j

section Cell

open scoped Notation.NZ Notation.hFZ

end Cell

end SymPlGH.Evaluation.Odd.Record.RNatCell
