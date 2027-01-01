module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelectorLawsAt
public import SymPlGH.Evaluation.Odd.Record.PositionMapCupSum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceOrbitReading
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The selector laws at the slot pieces of the host of the cell from their parts, for given block actions
(Lemma 15.17)

Lemma 15.17 (the Z controls of the comparison code, the readers of the slots, and the reading of the diagonal at the
common reference: `κ(j_i ⊗ x) = x p_i`; "Which cut is lifted").

At the host of the cell a slot piece is read by parts `R(c₀ h_l) ⊗ U ρ_l U†` over the coordinates `l` of the code of
its side (`CellBentData.exists_pieceRho`). Selectors `gL`, `gR` read in `ℂ` as the sums
`∑_x γ_i(e_x) γ_j(∑_z (copairMap M)(z, x) e_z)` at the slot `i` of the piece and the slots `j` of the centre at the
blocks, for maps `M` intertwining the crossings and the passages through the carrier of the pair, are scalars of the
algebra of the atom (`CellBentData.mem_of_positionMapSum_cup`); with their action on the pieces through block actions
`TL`, `TR` and their laws under the atom the selector laws hold for these actions
(`RNatCell.CellBentData.slotSelectorLawsAt_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa Notation.AtI

set_option hygiene false in
local notation "GSc" sJ':max M:max i:max j:max => (∑ x, vecProd (Cd.compMul R'.ι) (R'.copyImage sJ' i x)
  (fun t => ∑ z, copairMap M z x * R'.copyImage sZ j z t))

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
