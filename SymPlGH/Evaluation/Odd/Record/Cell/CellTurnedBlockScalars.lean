module

public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceAtomScalars
public import SymPlGH.Evaluation.Odd.Record.Member.MemberBlockScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned block actions on a live slot piece at a member as a partition of 1 (Lemma 15.17)

Lemma 15.17 (the reading of the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`;
on an opened copy the matrix on centre points is a scalar magic matrix), Section 15.

At a central `c₀`, a live slot piece `a` and a vacuum `v`, let the passage of `[dW]` carry the copy `L_(c₀) ⊗ A` of the
range of the piece to the copy of a central `z' ≠ 0`, let the cut unit of every block `k` act on that copy through the
left turned action by `ξ t_k` and through the right one by `ξ R_(γ_k) ⊗ 1`, with `z' γ_k = t_k z'`, and let the family
`ξ γ_k` be idempotent, orthogonal and complete after multiplication by `z'`. Then both turned actions of the blocks act
on the piece as the scalars `ξ t_k`, a partition of `1` (`RNatCell.CellBentData.turnedBlockScalars_of_member`).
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
  Notation.baseW_2 Notation.rdW Notation.hflW

set_option hygiene false in
local notation "PckI" z:max => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (I.fl.pieceφ dW hflW a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) z (rdW a)) ≫ RecordDatum.wordRd (lawsb) (I.fl.pieceφ dW hflW a))

open scoped SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "cPA" a:max => (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
  I.cellPieceA a)

open scoped Notation.PckU_YPa_2

set_option hygiene false in
local notation "MCP" => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCT" T:max k:max => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
