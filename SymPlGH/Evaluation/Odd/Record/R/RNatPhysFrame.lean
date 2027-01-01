module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.PhysMemberUnit
public import SymPlGH.Evaluation.Odd.Record.R.RNatUnitHead
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The physical frame at the datum with the wire

Section 13 (the frame realization of the record generators), Lemma 15.19 (the
frame parts), Lemma 15.17 (the wire of a shore and its dual), Lemma 15.17.

The frame parts of Lemma 15.19 at the datum with the wire hold at one named physical frame: the member frame of the
merged frame of the resolution, with the members zero or bank members at the member frame placement
(`CodeRanges.adjoinWirePhysFrame`, `FrobNewCodes.Placement.adjoinWirePhysFrame`). The closure of the frame operations,
the top wiring and the finitely many rays of the readings hold at this frame (`CodeRanges.adjoinWire_physFrameParts`,
`FrobNewCodes.Placement.adjoinWire_physFrameParts`, from `mergedFrameParts_at_placement` at a placement of the member
frame of a merged frame), so that maps realized at the member frame are physical at the same frame. In particular a
map whose value at the unit, as a map of opened words, is realized at the placement is physical with no free legs
there (`CodeRanges.phys0_of_realized_adjoinWire`): the unit of the full frame is a member and opens to the unit of the
datum (`CodeRanges.adjoinWire_unitTie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.CopyPartition PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## The frame parts at a named member frame -/

section Merged

open SymPlGH.Record.Direct (emptyChart)

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws) {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMFz" => mergedMemberFrame D MF slotOf typed hslot Lp.ZeroMem

include laws in
/-- **The frame parts of Lemma 15.19 at the member frame of a merged frame, at a placement** (Section 13): the
closure of the frame operations, the top wiring and the finitely many rays of the readings hold at the member frame
with the members zero or bank members at the placement, from the ties of the datum with the root `ιᴴ w₀`, the
passages through the words, the slot action, the members of the closure, the root state as a member, the counit,
product and crossing of the lines as members and the finite type of the palette. -/
theorem mergedFrameParts_at_placement (w₀ : MF.T → ℂ) (ties : MergedTies D MF slotOf ρ (MF.ιᴴ *ᵥ w₀))
    (hpass : ∀ (u : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) u).c (y'', r) (r', y)) = (Wp u).pass (y'', r) (r', y))
    (hunit : ∀ u, (Wp u).CableUnitary) (hact : MergedActionTie D MF slotOf)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (hmul_sort : ∀ c a b, MF.sortP c ≠ MF.sortP a → MF.lineMul c (a, b) = 0)
    (memState : lineBankMem D MF.sortP MF.T Lp.placement .empty (refEmpty D) (slotStateCol D MF.sortP w₀))
    (mem : MergedStateMembers D MF slotOf ρ typed hslot Lp.ZeroMem Wp)
    (counitL : ∀ s, Lp.lineCounit MF.lineUnit s ∈ Rp.currentCodeMapBank (shores (Lp.lineWord s))
      (shores (.empty : Word (Letter Rp))) (currents (Lp.lineWord s)) (currents (.empty : Word (Letter Rp)))
      (Lp.lineChart s) (emptyChart qP))
    (mulL : ∀ s, Lp.mulAcross MF.lineMul s s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (shores (Lp.lineWord s))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (currents (Lp.lineWord s))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)) (Lp.lineChart s))
    (crossL : ∀ s t, Lp.crossAcross MF.lineCross s t t s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord t)))
      (Fin.append (shores (Lp.lineWord t)) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord t)))
      (Fin.append (currents (Lp.lineWord t)) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart t)) (orderedProductChart (Lp.lineChart t) (Lp.lineChart s)))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays Pr.field.complexEmbedding X Y).Finite) :
    PhysicalClosure (MMFz).toPhysical laws (RecordCodeLegs.ofSlots D (le_refl _) laws) ∧
      TopWiring (MMFz).toPhysical ∧
      ∀ (s t : Shape D.letters) (a : (MMFz).toPhysical.Attach s) (b : (MMFz).toPhysical.Attach t),
        (projectiveRay ℂ '' Set.range ((MMFz).toPhysical.B.read' :
          Diagram (MMFz).toPhysical.B.Gen ((MMFz).toPhysical.physWord s a)
            ((MMFz).toPhysical.physWord t b) → _)).Finite :=
  ⟨mergedMemberFrame_closure_of_state D laws MF slotOf ρ typed hslot Lp.ZeroMem Wp w₀ ties hpass hunit hact onto
      (Or.inr memState) mem,
    topWiring_of_legOps (lineMemberFrame_topLegOpsOf D MF.merges MF.sortP MF.sortQ slotOf MF.ι MF.lineCross MF.iso
      (fun c j h => MF.z_zero c j h) hslot typed Lp.ZeroMem MF.frob_laws' hmul_sort MF.braided'
      (MergedFrame.cross_typed D MF) onto (fun τ i => Or.inr (Lp.placement_cross MF.lineCross crossL τ i))
      (fun τ => Or.inr (Lp.placement_merge MF.lineMul mulL τ))
      (fun τ => Or.inr (Lp.placement_counit MF.lineUnit counitL τ))),
    (MMFz).finite_of_bank_or_zero (lineZeroPlacement D MF Lp slotOf typed hslot)
      (lineZeroMem_bank D MF Lp slotOf typed hslot) typedFT⟩

end Merged

/-! ## The frame parts at the named frame of the datum with the wire -/

section FrobFrameParts

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Record.Direct (emptyChart isometry_submatrix)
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

variable (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ j, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout j))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin j)) X.L.K)

local notation "Dc" => RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp

open scoped Notation.WFP Notation.slotW Notation.typedW Notation.injW Notation.WMMz Notation.WFPc Notation.slotC
  Notation.typedC Notation.injC Notation.WMMc

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

variable (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (rdW : ∀ c : Fin (2 * period), R.toMergedFrameFull.ReadAt (letterSort c) (pts c))

/-- **The physical frame at the datum with the wire with other coupons** (Lemma 15.19 and Section 13): the member
frame of the merged frame of the resolution with its slot images in the full frame, the members zero or bank members at
the member frame placement. -/
abbrev wireCouponsPhysFrame : PhysicalFrame (Dc) (Dc).slotWidth :=
  (WMMc).toPhysical

/-- **The physical frame at the datum with the wire** (Lemma 15.19 and Section 13): the member frame of the merged
frame of the resolution with its slot images in the full frame, the members zero or bank members at the member frame
placement of the datum with the wire. -/
abbrev adjoinWirePhysFrame : PhysicalFrame (X.adjoinWireDatum E s) (X.adjoinWireDatum E s).slotWidth :=
  (WMMz).toPhysical

include full ew Cp positive in
/-- **The frame parts of Lemma 15.19 at the physical frame of the datum with the wire with other coupons** (Section 13):
the closure of the frame operations, the top wiring and the finitely many rays of the readings hold at
`wireCouponsPhysFrame`, from the actual readers of the fused letters and of the two wire letters, the coupons zero or
read on the flat words, the minimal available root and the finite type of the local palette. -/
theorem wireCoupons_physFrameParts (laws : (Dc).Laws) (adj : (Lp).AdjointClosed) (finite : Cp.HasFiniteRawType)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData) (Cr.rangeFrameAct Cd R) X.h)
    (hδ : Cr.FusedReadersActual Cd R X E rd)
    (hV : Cr.ChargedReaderActual Cd R rdr rdW (Charged.dletter period s (ExpansionTable.pairDegV period s)))
    (hVd : Cr.ChargedReaderActual Cd R rdr rdW
      (X.base.dual (Charged.dletter period s (ExpansionTable.pairDegV period s))))
    (hfr : X.WireCouponsRead E s n cin cout cp) :
    PhysicalClosure (Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp) laws
        (RecordCodeLegs.ofSlots (Dc) (le_refl _) laws) ∧
      TopWiring (Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp) ∧
      ∀ (u v : Shape (Dc).letters)
        (a : (Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp).Attach u)
        (b : (Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp).Attach v),
        (projectiveRay ℂ '' Set.range ((Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp).B.read' :
          Diagram (Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp).B.Gen
            ((Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp).physWord u a)
            ((Cr.wireCouponsPhysFrame full ew Cd R X E s Cp positive n cin cout cp).physWord v b) → _)).Finite := by
  obtain ⟨w₀, hw₀, hh₀⟩ := hav.1.2.2.resolve_left hav.2.1
  have ties : MergedTies (Dc) R.toMergedFrameFull slotC (X.adjoinWireLineReaders R E s rd rdW)
      (R.ιᴴ *ᵥ w₀) := hh₀ ▸ X.wireCouponsMergedTies R E s n cin cout cp rd rdW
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
  exact mergedFrameParts_at_placement (Dc) laws R.toMergedFrameFull (WFPc)
    slotC typedC injC (X.adjoinWireLineReaders R E s rd rdW)
    (fun w => R.carrierPassageFull (X.adjoinWireWordCarrier R E s w)) w₀ ties
    (X.wireCoupons_wordPassage_tie R E s n cin cout cp laws)
    (fun w => (R.carrierPassageFull_unitary (X.adjoinWireWordCarrier R E s w)).cableUnitary)
    (X.wireCouponsMergedActionTie R E s n cin cout cp) (mergedSlotPlace_onto (Dc) R.toMergedFrameFull)
    (fun c a b h => F.lineMul_eq_zero c a b fun h' => h h'.1.symm)
    ((WFPc).bankMem_slotStateCol hw₀)
    (Cr.frobStateMembers (Dc) laws full ew Cd
      (fun a => cw (X.adjoinWirePairOf E s a))
      (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_iso D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_typed D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
        ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))
      R slotC typedC injC (X.adjoinWireLineReaders R E s rd rdW)
      (fun w => R.carrierPassageFull (X.adjoinWireWordCarrier R E s w)) adj
      (fun w t => (congrArg (· ∈ _) (Cr.wireCoupons_objPassAt full ew Cd R X E s Cp positive n cin cout cp w t)).mpr
        (Cr.wireCoupons_wordPass_mem full ew Cd R X E s Cp positive n cin cout cp w t))
      (Cr.wireCoupons_passF full ew Cd R X E s Cp positive n cin cout cp) hδT
      (Cr.wireCoupons_coupon full ew Cd R X E s Cp positive n cin cout cp hfr))
    (Cr.lineCounit_frob_mem (Dc) full ew Cd (fun a => cw (X.adjoinWirePairOf E s a))
      (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_iso D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_typed D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
        ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))
      R adj)
    (Cr.mulAcross_frob_mem (Dc) full ew Cd (fun a => cw (X.adjoinWirePairOf E s a))
      (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_iso D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_typed D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
        ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))
      R)
    (Cr.crossAcross_frob_mem (Dc) full ew Cd (fun a => cw (X.adjoinWirePairOf E s a))
      (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_iso D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (LegsX.groupChart_typed D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
      (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
        ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))
      R)
    (fun U U' => typedPaletteFiniteType Cp finite U U')

/-- **The unit of the datum with the wire is the compressed unit of the full frame** (Lemma 13.19), read in `ℂ`. -/
theorem adjoinWire_unitTie (r : Fin (X.adjoinWireDatum E s).rdim) :
    X.L.complexEmbedding ((X.adjoinWireDatum E s).unit r) = (R.ιᴴ *ᵥ fun t => Cd.fullUnit t ()) r := by
  refine (X.unitVecC_eq r).symm.trans ?_
  change Cd.compUnit R.ι r () = _
  rw [Cd.compUnit_eq_fullUnit R]
  rfl

end CodeRanges

end FrobFrameParts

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

/-- **The physical frame at the fused datum with the wire of a shore over the regular frame of the extended family**
(Lemma 15.17 and Section 13): the physical frame of the datum with the wire at the codes of the family placed on
the local palette, with readers `E` of the fused letters. -/
abbrev adjoinWirePhysFrame
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) (s : Bool) :
    PhysicalFrame (X.adjoinWireDatum (E) s)
      (X.adjoinWireDatum (E) s).slotWidth :=
  (Np.familyRanges xfer roots C conj keep).adjoinWirePhysFrame (Np.familyRanges_full xfer roots C conj keep)
    (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (E) s C
    (Exists.elim Y.sLive fun i _ => Fin.pos i)

set_option hygiene false in
local notation "PFN" => Np.adjoinWirePhysFrame R' xfer roots C conj keep X E s

open scoped RNatCell.Notation.Eb Notation.Rwb

/-- **The physical frame at the bend datum of the fused datum with the wire of a shore over the regular frame of the
extended family** (for Lemma 15.17): the physical frame at the codes of the family placed on
the local palette with the coupons of the fused datum and their rotations, with readers `E` of the fused letters. -/
abbrev bendWirePhysFrame
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) (s : Bool) :
    PhysicalFrame (Rwb) (Rwb).slotWidth :=
  (Np.familyRanges xfer roots C conj keep).wireCouponsPhysFrame (Np.familyRanges_full xfer roots C conj keep)
    (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s C (Exists.elim Y.sLive fun i _ => Fin.pos i)
    (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon

open scoped Notation.PFB

/-- **The frame parts of Lemma 15.19 at the physical frame of the bend datum of the fused datum with the wire of a
shore** (Lemmas 15.17 and 15.23 and Section 13): when the coactions of the support readers at the two
wire letters of the shore are actual; the coupons of the fused datum and their rotations are read on the flat words at
a support record (`bendWire_couponsRead`). -/
theorem bendWire_physFrameParts (finite : C.HasFiniteRawType)
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (s : Bool)
    (hwire : ∀ d : Degree period,
      d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
      (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
        (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
        (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj) :
    PhysicalClosure (PFB) (X.bendWireDatum_laws (Eb) s)
        (RecordCodeLegs.ofSlots (Rwb) (le_refl _) (X.bendWireDatum_laws (Eb) s)) ∧
      TopWiring (PFB) ∧
      ∀ (u v : Shape (Rwb).letters) (a : (PFB).Attach u) (b : (PFB).Attach v),
        (projectiveRay ℂ '' Set.range ((PFB).B.read' :
          Diagram (PFB).B.Gen ((PFB).physWord u a) ((PFB).physWord v b) → _)).Finite := by
  have positive : 0 < q := by
    obtain ⟨i, -⟩ := Y.sLive
    exact Fin.pos i
  have hV := Np.chargedReaderActual_of_coaction R' xfer roots C conj keep _
    (hwire (ExpansionTable.pairDegV period s) (Or.inl rfl))
  have hVd := Np.chargedReaderActual_of_coaction R' xfer roots C conj keep _
    (hwire (-(ExpansionTable.pairDegV period s)) (Or.inr rfl))
  have hcr := X.bendWire_couponsRead (Eb) s pair C (X.couponsFlat_of_supportRecord (Eb) hX C)
  have h := (Np.familyRanges xfer roots C conj keep).wireCoupons_physFrameParts
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s C
    positive (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon rd (N.wireReadAt R')
    (X.bendWireDatum_laws (Eb) s) (fun h => local_adjoint C conj keep h) finite hav
    hδ hV
    ((congrArg ((Np.familyRanges xfer roots C conj keep).ChargedReaderActual Cd R' (N.readers R') (N.wireReadAt R'))
      (X.dual_wireLetter s)).mpr hVd) hcr
  exact h

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
