module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePhys
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the vacuum blocks of the host at the bent datum realized physically (Section 15)

Section 13 and Lemmas 15.16, 15.17 and 15.19.

* `RNatCell.ophys_bentPassD`, `RNatCell.ophys_bentPassDv`: **the passages of the block `b` of the host through `W` and
  `Wᵛ` at the bent datum are realized physically with their adjoints** at the physical frame of the bend datum: they
  are realizations of actual maps over the alphabet of the cell, opened bimodule maps when the passages of the strands
  are natural, and their slot twists are realized with their adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Even.Record
open SymPlGH.Even.Record

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (Np : N.Placement)
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2
  Notation.WAY Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY
  Notation.Rb_2 Notation.lawsb_2 Notation.WFPB Notation.PFB Notation.WFP


include rd hδ in
/-- **The passage of the block `b` of every vacuum through `W` at the bent datum is realized physically with its
adjoint.** -/
theorem ophys_bentPassD (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (hN : CellNatural Y N R' X (Eb) (blockPassMap Y b true)) :
    OPhys (lawsb) (PFB) (bentPassD Y N R' X (Eb) hK hO O p b) := by
  have hwire := Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false
  have hf := obimod_bentPassD₀ Y N R' X (Eb) hK hO b hN
  have h := uRealized_realNatAt_adj_bend Y N R' X Np E hK hO (blockPassMap_actual Y b true)
    (List.map_append).symm (List.map_append).symm (appendIdx_wireEquiv Y N R' X (Eb) _ _)
    (appendIdx_wireEquiv Y N R' X (Eb) _ _)
  exact Np.ophys_otwist_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire hf h.1 h.2
    (O.shift p)

include rd hδ in
/-- **The passage of the block `b` of every vacuum through `Wᵛ` at the bent datum is realized physically with its
adjoint.** -/
theorem ophys_bentPassDv (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (hN : CellNatural Y N R' X (Eb) (blockPassMap Y b false)) :
    OPhys (lawsb) (PFB) (bentPassDv Y N R' X (Eb) hK hO O p b) := by
  have hwire := Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false
  have hf := obimod_bentPassDv₀ Y N R' X (Eb) hK hO b hN
  have h := uRealized_realNatAt_adj_bend Y N R' X Np E hK hO (blockPassMap_actual Y b false)
    (List.map_append).symm (List.map_append).symm (appendIdx_wireEquiv Y N R' X (Eb) _ _)
    (appendIdx_wireEquiv Y N R' X (Eb) _ _)
  exact Np.ophys_otwist_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire hf h.1 h.2
    (O.shift p)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
