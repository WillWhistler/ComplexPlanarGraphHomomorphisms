module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNonzero
public import SymPlGH.Evaluation.Odd.Record.LandColumnReadings
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The column readings of the landings of a live slot piece of the cell (Lemma 15.17)

Lemma 15.17.

The factors `A = cellPieceA a`, `B = cellPieceB a` of the reading of a selected piece on the wire word are isometries
(`RNatCell.CellBentData.cellPieceA_isometry`, `cellPieceB_isometry`). For every left column `M_h` (the turned column
`ξ Q_(h, t_a)` of the centre), right column `M_J h` and slices `σ_h`, the column readings of the left and the right
landing of the piece hold with `σ′_h = Aᴴ M_h A` and `σ_R′ h = (A ⊗ B)ᴴ M_J h (A ⊗ B)`, and `σ - σ′`, `σ ⊗ 1 - σ_R′`
vanish on an old cut `K`, once `A σ_h = M_h A` and `M_h ⊗ 1 = M_J h` on the range of `A ⊗ B` over `K`
(`RNatCell.CellBentData.cellBent_columnReadings`, from `columnReadings_of_agree`).
-/

@[expose] public section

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

set_option hygiene false in
local notation "cPA" a:max => (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
  I.cellPieceA a)

set_option hygiene false in
local notation "cPB" a:max => (show Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
  (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ from I.cellPieceB a)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
