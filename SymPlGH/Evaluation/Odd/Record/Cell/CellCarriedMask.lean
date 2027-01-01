module

public import SymPlGH.Evaluation.Odd.Record.HeadSupportIdem
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Record.ReadableColumns
public import SymPlGH.Evaluation.Odd.Codes.FrobLinePass
public import SymPlGH.Evaluation.Odd.Record.TripleSlotCentral
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotImageCentral
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairNew
public import SymPlGH.Evaluation.Odd.Record.RelPassLetters
public import SymPlGH.Evaluation.Odd.Codes.WireCarrierMagic
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCarriedParts
public import SymPlGH.Evaluation.Odd.Record.CompositeCountsTraces
public import SymPlGH.Evaluation.Odd.Record.HeadPieceRightMet
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import SymPlGH.Evaluation.Odd.Record.FrobPairMate
public import SymPlGH.Evaluation.Odd.Record.HeadProjectionsOuter
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The carried supports of the cancelled weights at a cell are `0/1` block masks (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

At a cell, with the host action of the centre and the comparison codes acting by the passed partition of an action of
the points, the carried support of the four readers old, old, centre, comparison with the weights `cancelWeight` of
the cancellation of the first passages is a `0/1` block sum (`cellCarriedMask_cancel`, the premise `hmaskC` of
`RNatCell.composite_rightMet_of_cancel`). It commutes with every left multiplication, since the pair carrier is its
own mate and its carried traces are `d_B` times the weights (`carriedSuppW_comm_leftMulM`,
`compositeCarried_traces_cancel_centreHost`). When the adjoint middle actions of the centre are
`(Q^Z_ℓ)ᴴ = Σ_s χ_s(ℓ) c_s`, the weights split as `Σ_s a_s(z) b_s(h)` (`weight₄_split`) with the centre columns
`a_(t s)(z) = Σ_ℓ χ_s(ℓ) conj T^Z_t(ℓ, z)` (`cancelColZ`) and the comparison columns
`b_(t s)(h) = (Σ_k conj T^J_t(k, h) tr(F_t c_s (Q^J_k)ᴴ)) / d_B` (`cancelColJ`), and the mask follows from the column
laws (`ResolvedChargedData.carriedSuppW₄_blockMask_of_cols`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open ComplexRecordData (codeBlock carriedFibre)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

section Columns

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.HJ Notation.HZ Notation.HL_HR Notation.PW Notation.PassJ_Fh

end Columns

section Mask

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.FamN Notation.PassN Notation.HLn_HRn Notation.HJn_HZn_etc Notation.PWn

set_option hygiene false in
local notation "colZ" => FrobCode.m ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre))

/-- **The frame swap of the pair passage at a cell is unitary** (the conjunct `hsw` of the frame
inputs): the pair passage is the passage through the pair carrier (`ResolvedChargedData.pairPass_carrier`), which is
its own mate under the exchange of the two letters (`FrobNewCodes.frobPairCarrier_mateOf`). -/
theorem cellPairPass_frameSwap_unitary {C : FramedCyclicPresentation D period} (finite : C.HasFiniteRawType)
    {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (a : Fin 2) : frameSwap (X.pairPass a) * (frameSwap (X.pairPass a))ᴴ = 1 := by
  rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a]
  exact frameSwap_carrierPass_unitary R' _ _ (FrobNewCodes.frobPairCarrier_mateOf (N := openedNewCodes Dt L) C finite a)

end Mask

end SymPlGH.Evaluation.Odd.Record
