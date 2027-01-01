module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceAtomOps
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceRange
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat
public import SymPlGH.Evaluation.Odd.Record.ReaderCopyNonzero
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copy of the range of the cut reader of a live slot piece of the cell is nonzero (Lemma 15.17)

Lemma 15.17.

The source of the cell is unitary, so it is nonzero once its coordinates are (`RNatCell.CellBentData.UL_ne_zero`), and
the factors `A`, `B` of the reading of a piece on the wire word are isometries. At a live piece, cut by a central `c₀`
to a nonzero map, the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` of the range of the cut reader `Θ` is therefore nonzero
(`RNatCell.CellBentData.copies_ne_zero`): the nonvanishing field of `RNatCell.CopyMemberOps`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker
section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "cPA" a:max => (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
  I.cellPieceA a)

set_option hygiene false in
local notation "cPB" a:max => (show Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
  (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ from I.cellPieceB a)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The copy of the range of the cut reader of a live piece is nonzero** (Lemma 15.17): at a central
`c₀` cutting the reader of the piece to a nonzero map, `(L_(c₀) ⊗ (A ⊗ B)) Θ ≠ 0` for the coordinates `Θ` of the
reader (`cellReaderCoords`): the factors `A`, `B` are isometries for the unitary source, and the cut reader
`(L_(c₀) ⊗ 1) Θ` is the reading of the cut. -/
theorem CellBentData.copies_ne_zero (I : CellBentData Y Np R' X E) {c₀ : (Rb).Reg → X.L.K}
    (hcC : (Rb).IsCentral c₀) (a : Fin (Ib).datum.slotMatePieces) (hla : RecordDatum.ocut (Rb) c₀ (rdW a) ≠ 0) :
    ((Rb).leftMulC c₀ ⊗ₖ ((cPA a) ⊗ₖ (cPB a))) * cellReaderCoords (X := X) (E := E) a ≠ 0 := by
  have hA : (cPA a)ᴴ * (cPA a) = 1 := by
    kernel_exact X.wirePieceA_conjTranspose_mul R' (Eb) (X.adjoinWireDatum_laws (Eb) false) I.hU.1 I.hUL
      ((Ib).datum.smBase a)
  have hB : (cPB a)ᴴ * (cPB a) = 1 := by
    kernel_exact X.wirePieceB_conjTranspose_mul R' (Eb) I.hU.1 I.hUL ((Ib).datum.smBase a)
  refine kron_copy_mul_ne_zero _ _ _ hA hB _ ?_
  have hc := RecordDatum.unitValC_ocut_ne_zero (lawsb) hcC
    (RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a) hla
  have e := RecordDatum.unitValC_ocut (lawsb) c₀ (rdW a)
  exact kron_one_mul_submatrix_ne_zero _ (cellPieceG (X := X) (E := E) a) _ (fun h0 => hc (e.trans h0))

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
