module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.PinCrossLineWeighted
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The reader laws of the pieces at the host of the cell from pinned charts (Lemma 15.17)

Section 13 and Lemma 15.17.

At every corner and every live piece, if the cut reader is read as `∑ₓ A_x ⊗ σ_x`, the passage of the host word moves
the factors (`∑_z A_z ⊗ B_(z x)`), the whole turned action is read on pins (`∑_s ρ_s ⊗ P_s`), the pins move past the
factors (`ρ_s A_z = ∑ c A_x ρ_(s')`) and the pinned readings carry the slices with the same coefficients, the cut
reader commutes with the whole turned action (`RNatCell.BentCellPremises.wholeReadersLeft_of_pins`,
`wholeReadersRight_of_pins`). At the cell's own codes this gives the reader laws of the pieces from these pinned data
(`rnatBentTurnedReadersLeft_of_pins`, `rnatBentTurnedReadersRight_of_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs Kronecker

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe uA vA

/-! ### The three parts of the turned laws at the premises of the host -/

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.baseW Notation.rdW

variable {cell Np R' X E}

open scoped Notation.tyK Notation.κc Notation.MLk_MRk Notation.Pck Notation.WTR_WTL Notation.vW

end RNatCell

end Bent

/-! ### The three parts at the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC

set_option hygiene false in
local notation "PremC" => (BIC).data.premises rd hδ hsupp
  ((BIC).data.readers rd hδ hsupp hw) ((BIC).data.physVacua rd hδ hav hsupp hc₀)
  ((congrArg (fun d => FusedSlotCountsAt d X (EbC)) (BIC).data_dB).mpr (hcC))

end SymPlGH.Evaluation.Odd.Record
