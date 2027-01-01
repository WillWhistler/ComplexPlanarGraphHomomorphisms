module

public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSurvivingBlockScalars
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPartition
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block scalars of a live slot piece at a member (Lemma 15.17)

Lemmas 15.16 and 15.17.

At a member `c₀` of the host of the cell and a live slot piece, let the turned action of the block `k` of the vacuum
read on the piece as `ξ t_k` times its chart, where `z' γ_k = t_k z'` at the member `z'` carried from `c₀` by the
passage (`RNatCell.CellBentData.pieceTurnedTR_atom`). When the family `ξ γ_k` is idempotent, pairwise orthogonal and
complete after multiplication by `z' ≠ 0`, the blocks act on the piece as scalars forming a partition of `1`
(`RNatCell.CellBentData.pieceBlockScalars_of_member`, through `RecordDatum.smul_scalars_partition_of_laws`).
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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2

set_option hygiene false in
local notation "MCP" => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCT" T:max k:max => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))

open scoped SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
