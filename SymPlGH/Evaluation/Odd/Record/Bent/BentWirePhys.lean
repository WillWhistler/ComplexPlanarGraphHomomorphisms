module

public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysFrame
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMemberRealized
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# Maps realized physically at the physical frame of the datum with the wire with other coupons

Section 13 (opened points; the cofree completion; reflection takes the adjoint),
Theorem 15.22 (an actual tensor is a member up to a nonzero scalar), Lemma 15.17 (the readers of the pieces; the mate
on the dual pair by bending through the cup), Theorem 15.20 (the genuine dual readers), Lemma 15.19.

At the member frame placement of the datum with the wire with other coupons (the bent datum at a shore):

* the pieces of the record terms are realized (`CodeRanges.wireCoupons_rootPieces`), from the same members as at the
  datum with the wire and the coupons read on the flat words;
* a bimodule map realized there is physical with no free legs at the physical frame
  (`CodeRanges.phys0_of_oRealized_wireCoupons`), and with its adjoint (`CodeRanges.ophys_of_oRealized_wireCoupons`);
* the cups and caps of the letters are realized (`CodeRanges.wireCoupons_realized_ocup`,
  `CodeRanges.wireCoupons_realized_ocap`).

At any placement, the mate of a realized map on a letter is realized when the cup and the cap of the letter are
(`LinePlacement.ORealized.mateLetter`); so, at a placement of a datum with the wire, the readers of the slot pieces and
of the genuine dual pieces are realized (`LinePlacement.realized_wireSmReader`).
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

section FrobFrameParts

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw Notation.cwi

namespace CodeRanges

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin qP)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k) {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool) (Cp : FramedCyclicPresentation D period) (positive : 0 < qP)
  (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ j, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout j))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin j)) X.L.K)

open scoped Notation.Dc_bent Notation.WFPc

set_option hygiene false in
local notation "PFc" => Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp

set_option hygiene false in
local notation "slotC" => mergedSlotPlace (Dc) R.toMergedFrameFull

set_option hygiene false in
local notation "typedC" => mergedSlotPlace_typed (Dc) R.toMergedFrameFull

set_option hygiene false in
local notation "injC" => mergedSlotPlace_injective (Dc) R.toMergedFrameFull

/-- **The realized pieces of the record terms at the member frame of the datum with the wire with other coupons**
(Section 13 and Lemma 15.17): the frame product, the slot exchanges and the right merges are members, and so
are the passages of the full frame through the words of letters, the coactions of the readers of the charged letters at
the wire letters and of the fused letters at the pairs, and the coupons read on the flat words. -/
theorem wireCoupons_rootPieces (laws : (Dc).Laws) (adj : (Lp).AdjointClosed)
    (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (rdW : ∀ c : Fin (2 * period), R.toMergedFrameFull.ReadAt (letterSort c) (pts c))
    (hδ : Cr.FusedReadersActual Cd R X E rd)
    (hV : Cr.ChargedReaderActual Cd R rdr rdW (Charged.dletter period s (ExpansionTable.pairDegV period s)))
    (hVd : Cr.ChargedReaderActual Cd R rdr rdW (X.base.dual (Charged.dletter period s
        (ExpansionTable.pairDegV period s))))
    (hfr : X.WireCouponsRead E s n cin cout cp) : (WFPc).RootPieces R.ι laws := by
  have hδT : ∀ (a : Fin (Dc).letters) (t : Fin ((Dc).readerSys a).w.length),
      (fun (cy : (F.code (((Dc).readerSys a).w.get t)).H × Fin ((Dc).letterDim a)) y =>
        X.adjoinWireLineReaders R E s rd rdW a (⟨((Dc).readerSys a).w.get t, cy.1⟩ : F.LineP) cy.2 y) ∈
      (Lp).currentCodeMapBank (shores (cw (X.adjoinWirePairOf E s a)))
        (Fin.append (shores (Cr.amb (((Dc).readerSys a).w.get t))) (shores (cw (X.adjoinWirePairOf E s a))))
        (currents (cw (X.adjoinWirePairOf E s a)))
        (Fin.append (currents (Cr.amb (((Dc).readerSys a).w.get t)))
          (currents (cw (X.adjoinWirePairOf E s a))))
        (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) a)
        (orderedProductChart (Cr.codeChart (((Dc).readerSys a).w.get t))
          (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) a)) := by
    intro a t
    cases a using Fin.cases with
    | zero =>
      rcases t with ⟨_ | n, ht⟩
      · exact hV
      · exact absurd (show n + 1 < 1 from ht) (by omega)
    | succ b =>
      cases b using Fin.cases with
      | zero =>
        rcases t with ⟨_ | n, ht⟩
        · exact hVd
        · exact absurd (show n + 1 < 1 from ht) (by omega)
      | succ j => exact hδ j t
  exact Cr.frobRootPieces (Dc) laws full ew Cd
    (fun a => cw (X.adjoinWirePairOf E s a))
    (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (LegsX.groupChart_iso D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (LegsX.groupChart_typed D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
      ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))
    R slotC typedC injC (X.adjoinWireLineReaders R E s rd rdW)
    (fun w => R.carrierPassageFull (X.adjoinWireWordCarrier R E s w)) adj
    (X.wireCouponsMergedTies R E s n cin cout cp rd rdW) (X.wireCouponsMergedActionTie R E s n cin cout cp)
    (X.wireCoupons_wordPassage_tie R E s n cin cout cp laws)
    (Cr.wireCoupons_passF full ew Cd R X E s Cp positive n cin cout cp) hδT
    (Cr.wireCoupons_coupon full ew Cd R X E s Cp positive n cin cout cp hfr)

/-- **A bimodule map realized at the member frame placement of the datum with the wire with other coupons is physical
with no free legs** at its physical frame Lemma 13.19, given the closure of the frame operations there. -/
theorem phys0_of_oRealized_wireCoupons (laws : (Dc).Laws)
    {CL : RecordCodeLegs (Dc) laws (Dc).slotWidth} (Cl : PhysicalClosure (PFc) laws CL)
    {u v : List (Fin (Dc).letters)} {f : (Dc).OMap u v} (hf : (Dc).OBimod laws f)
    (h : (WFPc).ORealized R.ι laws f) : Phys0 (PFc) f := by
  have hU := (WFPc).uRealized_of_realized R.ι laws
    (ResiduePalette.scaledMem_of_mem (Cr.fullUnit_mem ew Cd)) (adjoinWire_unitTie Cd R X E s) h
  have hU' : (WFPc).URealized R.toMergedFrameFull.ι laws f := hU
  unfold wireCouponsPhysFrame at Cl ⊢
  exact LinePlacement.phys0_of_uRealized (D := Dc) R.toMergedFrameFull (slotC) (typedC) (injC)
    (WFPc) laws Cl hf.1 hf.2.1 hU'

/-- **A bimodule map realized at the member frame placement of the datum with the wire with other coupons is realized
physically with its adjoint** (Section 13: reflection takes the adjoint), the local palette being closed under
adjoints. -/
theorem ophys_of_oRealized_wireCoupons (laws : (Dc).Laws)
    {CL : RecordCodeLegs (Dc) laws (Dc).slotWidth} (Cl : PhysicalClosure (PFc) laws CL)
    (adj : (Lp).AdjointClosed) {u v : List (Fin (Dc).letters)} {f : (Dc).OMap u v} (hf : (Dc).OBimod laws f)
    (h : (WFPc).ORealized R.ι laws f) : OPhys laws (PFc) f :=
  ⟨hf, Cr.phys0_of_oRealized_wireCoupons full ew Cd R X E s Cp positive n cin cout cp laws Cl hf h,
    Cr.phys0_of_oRealized_wireCoupons full ew Cd R X E s Cp positive n cin cout cp laws Cl
      (RecordDatum.obimod_oadj _ hf) (LinePlacement.ORealized.oadj R.iso adj h)⟩

/-- **The completion of a map between words read on the flat words by a palette map is realized** at the member frame
of the datum with the wire with other coupons Lemma 13.25 and Theorem 15.22. -/
theorem wireCoupons_realized_ocomplete {laws : (Dc).Laws} (h : (WFPc).RootPieces R.ι laws)
    {U V' : List (Fin (Dc).letters)}
    (Tm : Matrix (WordIdx (Dc).letterDim V') (WordIdx (Dc).letterDim U) X.L.K)
    (hT : LegsX.FlatReadWord D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s)
      (Tm.map X.L.complexEmbedding)) :
    (WFPc).ORealized R.ι laws (RecordDatum.ocomplete laws Tm) :=
  LinePlacement.ORealized.ocomplete h Tm (LegsX.realized_word_of_flatRead D (Dc)
    (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem (WFPc)
    (fun _ => rfl) (fun _ => HEq.rfl) Cp positive hT)

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

include pair in
/-- **The opened cup of a letter is realized** at the member frame of the datum with the wire with other coupons:
it is read on the flat words by a palette map Lemma 13.25 and Theorem 15.22. -/
theorem wireCoupons_realized_ocup {laws : (Dc).Laws} (h : (WFPc).RootPieces R.ι laws) (a : Fin (Dc).letters) :
    (WFPc).ORealized R.ι laws (RecordDatum.ocup laws a) := by
  obtain ⟨M, hPM, hM⟩ := X.adjoinWire_cupRead E s pair Cp a
  exact Cr.wireCoupons_realized_ocomplete full ew Cd R X E s Cp positive n cin cout cp h ((Dc).cup a)
    ⟨M, hPM, fun z _ => hM z⟩

include pair in
/-- **The opened cap of a letter is realized** at the member frame of the datum with the wire with other coupons. -/
theorem wireCoupons_realized_ocap {laws : (Dc).Laws} (h : (WFPc).RootPieces R.ι laws) (a : Fin (Dc).letters) :
    (WFPc).ORealized R.ι laws (RecordDatum.ocap laws a) := by
  obtain ⟨M, hPM, hM⟩ := X.adjoinWire_capRead E s pair Cp a
  exact Cr.wireCoupons_realized_ocomplete full ew Cd R X E s Cp positive n cin cout cp h ((Dc).cap a)
    ⟨M, hPM, fun _ z => hM z⟩

end CodeRanges

end FrobFrameParts

/-! ### Mates and the readers of the slot pieces and the genuine dual pieces -/

namespace LinePlacement

section Mates

variable {L : ExactFieldPresentation} {Dm : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → Dm.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} {Lp : LinePlacement Dm sortP T (Rp := Rp)} {ι : Matrix T Dm.Reg ℂ} {laws : Dm.Laws}

/-- **The mate of a realized map on a letter is realized** (Lemma 15.17: bending through the cup of the pair) when the
cup and the cap of the letter are, the palette being closed under adjoints. -/
theorem ORealized.mateLetter (h : Lp.RootPieces ι laws) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)
    (b : Fin Dm.letters) (hcup : Lp.ORealized ι laws (RecordDatum.ocup laws b))
    (hcap : Lp.ORealized ι laws (RecordDatum.ocap laws b)) {Θ : Dm.OMap [b] [b]} (hΘ : Lp.ORealized ι laws Θ) :
    Lp.ORealized ι laws (RecordDatum.mateLetter laws b Θ) := by
  unfold RecordDatum.mateLetter
  exact ORealized.ocast _ _ (ORealized.ocomp
    (ORealized.ocast _ _ (ORealized.otensor h hι adj hcap (ORealized.oid _)))
    (ORealized.ocomp (ORealized.otensor h hι adj (ORealized.oid _)
      (ORealized.otensor h hι adj hΘ (ORealized.oid _)))
      (ORealized.ocast _ _ (ORealized.otensor h hι adj (ORealized.oid _) hcup))))

end Mates

section SlotMates

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {W : R₀.WireLetters} {P : Type} [Fintype P]
  [DecidableEq P] {sortP : P → (R₀.adjoinWire W).sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lp : LinePlacement (R₀.adjoinWire W) sortP T (Rp := Rp)}
  {ι : Matrix T (R₀.adjoinWire W).Reg ℂ} {lawsW : (R₀.adjoinWire W).Laws}

/-- **The reader of a slot piece or of a genuine dual piece, read in the datum with the wire, is realized**
(Section 15): an opened reader or an identity, or the mate of an opened reader, when the cups and the caps of
the letters are realized. -/
theorem realized_adjoinWire_readerOfSlotMate (h : Lp.RootPieces ι lawsW) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)
    (hcup : ∀ b, Lp.ORealized ι lawsW (RecordDatum.ocup lawsW b))
    (hcap : ∀ b, Lp.ORealized ι lawsW (RecordDatum.ocap lawsW b)) (laws₀ : R₀.Laws) (hW : W.Laws) :
    ∀ x : R₀.SlotMatePiece, Lp.ORealized ι lawsW (RecordDatum.adjoinWireMap W [R₀.smBaseOf x] [R₀.smBaseOf x]
      (RecordDatum.readerOfSlotMate laws₀ x))
  | Sum.inl s => realized_adjoinWire_readerOfSlot h laws₀ hW s
  | Sum.inr m => by
    change Lp.ORealized ι lawsW (RecordDatum.adjoinWireMap W [R₀.dual m.1] [R₀.dual m.1]
      (RecordDatum.mateLetter laws₀ m.1 (RecordDatum.oreader laws₀ m.1 m.2)))
    rw [RecordDatum.adjoinWire_map_mateLetter laws₀ hW, RecordDatum.adjoinWire_map_oreader laws₀ hW]
    exact ORealized.mateLetter h hι adj _ (hcup _) (hcap _) (ORealized.oreader h _ _)

/-- **The readers of the slot pieces and the genuine dual pieces at the wire datum are realized** (Section 15). -/
theorem realized_wireSmReader (h : Lp.RootPieces ι lawsW) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)
    (hcup : ∀ b, Lp.ORealized ι lawsW (RecordDatum.ocup lawsW b))
    (hcap : ∀ b, Lp.ORealized ι lawsW (RecordDatum.ocap lawsW b)) (laws₀ : R₀.Laws) (hW : W.Laws)
    (p : Fin R₀.slotMatePieces) : Lp.ORealized ι lawsW (RecordDatum.wireSmReader W laws₀ p) :=
  realized_adjoinWire_readerOfSlotMate h hι adj hcup hcap laws₀ hW (R₀.slotMateEquiv.symm p)

end SlotMates

end LinePlacement

end SymPlGH.Evaluation.Odd.Record
