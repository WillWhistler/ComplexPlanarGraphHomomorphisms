module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The physical frame of the bend datum read at the datum with the wire of the fused inputs

Lemmas 13.19, 13.27, 15.17, 15.19 and 15.23 and Theorem 15.22.

The bend datum of the fused datum with the wire of a shore is the datum with the wire of the bend datum of the fused
inputs, `(Ib).datum.adjoinWire Wb`. Its physical frame (`FrobNewCodes.Placement.bendWirePhysFrame`) is read here as a
physical frame of that datum (`bendAdjoinPhysFrame`), with its member frame placement
(`bendAdjoinFramePlacement`), and the facts about it are stated at the laws
`adjoinWire_laws (Ib).laws hWb` of the datum with the wire: the frame parts (`bendAdjoin_physFrameParts`), the
realized pieces of the record terms (`bendAdjoin_rootPieces`), the realized opened cups, caps and readers
(`bendAdjoin_realized_ocup`, `bendAdjoin_realized_ocap`, `bendAdjoin_realized_wireSmReader`), realized bimodule
maps realized physically
(`ophys_of_oRealized_bendAdjoin`), and the opened cups and caps of the letters and the readers of the slot pieces and
the genuine dual pieces realized physically (`ophys_ocup_bendAdjoin`, `ophys_ocap_bendAdjoin`,
`ophys_wireSmReader_bendAdjoin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable {N} (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (finite : C.HasFiniteRawType)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X E rd)
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
  (hX : X.SupportRecord pair) (s : Bool)
  (hwire : ∀ d : Degree period, d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
      (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj)

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb_hWb RNatCell.Notation.Rb_lawsb

/-- **The member frame placement of the bend datum of the fused datum with the wire of a shore, at the datum with the
wire of the bend datum of the fused inputs** (Lemma 17.24). -/
abbrev bendAdjoinFramePlacement : LinePlacement (Rb) (Sigma.fst : N.family.LineP → _) Cd.frameCode.H
    (Rp := FramedCyclicPresentation.localPalette D period) :=
  Np.bendWireFramePlacement R' xfer roots C conj keep X E s

set_option hygiene false in
local notation "WFPB" => Np.bendAdjoinFramePlacement R' xfer roots C conj keep X E s

/-- **The physical frame of the bend datum of the fused datum with the wire of a shore, at the datum with the wire of
the bend datum of the fused inputs** (Lemmas 13.19, 13.27 and 15.23 and Theorem 15.1). -/
abbrev bendAdjoinPhysFrame : PhysicalFrame (Rb) (Rb).slotWidth :=
  Np.bendWirePhysFrame R' xfer roots C conj keep X E s

set_option hygiene false in
local notation "PFG" => Np.bendAdjoinPhysFrame R' xfer roots C conj keep X E s

set_option maxHeartbeats 450000 in
include finite hav hX hwire rd hδ in
/-- **The frame parts of Lemma 15.19 at the physical frame of the bend datum, at the datum with the
wire** (Lemmas 13.19, 13.27, 15.17 and 15.23 and Theorem 15.1): when the coactions of the support
readers at the two wire letters of
the shore are actual. -/
theorem bendAdjoin_physFrameParts :
    PhysicalClosure (PFG) (lawsb) (RecordCodeLegs.ofSlots (Rb) (le_refl _) (lawsb)) ∧
      TopWiring (PFG) ∧
      ∀ (u v : Shape (Rb).letters) (a : (PFG).Attach u) (b : (PFG).Attach v),
        (projectiveRay ℂ '' Set.range ((PFG).B.read' :
          Diagram (PFG).B.Gen ((PFG).physWord u a) ((PFG).physWord v b) → _)).Finite :=
  Np.bendWire_physFrameParts R' xfer roots C conj keep finite X E rd hδ hav hX s hwire

include hX hwire rd hδ in
/-- **The realized pieces of the record terms at the bend datum, at the laws of the datum with the
wire** (Lemmas 13.19, 13.27, 15.17 and 15.23). -/
theorem bendAdjoin_rootPieces : (WFPB).RootPieces R'.ι (lawsb) :=
  Np.bendWire_rootPieces R' xfer roots C conj keep X E rd hδ hX s hwire

include hX hwire rd hδ in
/-- **The opened cup of every letter of the datum with the wire is realized** at the member frame placement of the
bend datum Lemma 13.25 and Theorem 15.22. -/
theorem bendAdjoin_realized_ocup (b : Fin (Rb).letters) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocup (lawsb) b) :=
  Np.bendWire_realized_ocup R' xfer roots C conj keep X E rd hδ hX s hwire b

include hX hwire rd hδ in
/-- **The opened cap of every letter of the datum with the wire is realized** at the member frame placement of the
bend datum Lemma 13.25 and Theorem 15.22. -/
theorem bendAdjoin_realized_ocap (b : Fin (Rb).letters) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocap (lawsb) b) :=
  Np.bendWire_realized_ocap R' xfer roots C conj keep X E rd hδ hX s hwire b

include hX hwire rd hδ in
/-- **The readers of the slot pieces and the genuine dual pieces of the fused inputs, read in the datum with the wire,
are realized** at the member frame placement of the bend datum (Section 15). -/
theorem bendAdjoin_realized_wireSmReader (p : Fin (Ib).datum.slotMatePieces) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.wireSmReader (Wb) (Ib).laws p) :=
  Np.bendWire_realized_wireSmReader R' xfer roots C conj keep X E rd hδ hX s hwire (Ib).laws p

set_option maxHeartbeats 350000 in
include finite hav hX hwire rd hδ in
/-- **A bimodule map of the datum with the wire realized at the member frame placement of the bend datum is realized
physically with its adjoint** (Lemmas 17.24 and 15.19). -/
theorem ophys_of_oRealized_bendAdjoin {u v : List (Fin (Rb).letters)} {f : (Rb).OMap u v}
    (hf : (Rb).OBimod (lawsb) f) (h : (WFPB).ORealized R'.ι (lawsb) f) : OPhys (lawsb) (PFG) f :=
  Np.ophys_of_oRealized_bendWire R' xfer roots C conj keep finite X E rd hδ hav hX s hwire hf h

include finite hav hX hwire rd hδ in
/-- **The opened cup of every letter is realized physically with its adjoint** at the physical frame of the bend
datum Lemmas 13.25 and 15.17 and Theorem 15.22. -/
theorem ophys_ocup_bendAdjoin (b : Fin (Rb).letters) : OPhys (lawsb) (PFG) (RecordDatum.ocup (lawsb) b) :=
  Np.ophys_ocup_bendWire R' xfer roots C conj keep finite X E rd hδ hav hX s hwire b

set_option maxHeartbeats 350000 in
include finite hav hX hwire rd hδ in
/-- **The opened cap of every letter is realized physically with its adjoint** at the physical frame of the bend
datum Lemma 13.25 and Theorem 15.22. -/
theorem ophys_ocap_bendAdjoin (b : Fin (Rb).letters) : OPhys (lawsb) (PFG) (RecordDatum.ocap (lawsb) b) :=
  Np.ophys_of_oRealized_bendWire R' xfer roots C conj keep finite X E rd hδ hav hX s hwire
    (RecordDatum.obimod_ocap _ b) (Np.bendWire_realized_ocap R' xfer roots C conj keep X E rd hδ hX s hwire b)

include finite hav hX hwire rd hδ in
/-- **The readers of the slot pieces and the genuine dual pieces of the fused inputs, read in the datum with the wire,
are realized physically with their adjoints** at the physical frame of the bend datum
(Lemmas 13.19, 15.17 and 15.23). -/
theorem ophys_wireSmReader_bendAdjoin (p : Fin (Ib).datum.slotMatePieces) :
    OPhys (lawsb) (PFG) (RecordDatum.wireSmReader (Wb) (Ib).laws p) :=
  Np.ophys_wireSmReader_bendWire R' xfer roots C conj keep finite X E rd hδ hav hX s hwire (Ib).laws p

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
