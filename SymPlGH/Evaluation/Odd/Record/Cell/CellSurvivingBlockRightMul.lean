module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceParts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# One surviving block per atom from the right multiplications of the blocks (Lemma 15.17)

Lemmas 13.19 and 15.17.

`RNatCell.CellBentData.pieceSurvivingBlock_of_rightMuls`: at a nonzero central `c₀`, if every block `k` of the vacuum
acts on the live slot piece cut by `c₀` as `R(p_k) ⊗ 1`, the `p_k` are scalars on the component of `c₀` and are
idempotent, pairwise orthogonal and complete after multiplication by `c₀`, then exactly one block survives at `c₀`.
The parts of the piece come from `RNatCell.CellBentData.piece_parts`; the action of the blocks on every part is a
product of right multiplications (`RecordDatum.rightMul_mul_rightMul`).

`RNatCell.CellBentData.survivingBlocks_of_blockRightMuls`: the same at every atom of a family and every live slot
piece, for the left and the right turned actions (`RNatCell.CellBentData.SurvivingBlocks`).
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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "MCP" => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCT" T:max k:max => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))


end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
