module

public import SymPlGH.Evaluation.Odd.Record.EntryRouteClass
public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysFrame
public import SymPlGH.Evaluation.Odd.Record.Bent.BentAdjoinFrame
public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireMemberCut
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Util.KernelRefl

/-!
# The route to the complete entries at the bend datum of the fused frame

Sections 13 and 15, Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20.

At a record frame of the codes of the verification component the readers of the fused letters are those of the points
of `J` (`RNatFrameFacts.readers`). The record datum of the fused inputs is the fused datum with the rotations of its
coupons, so the datum with the wire of the shore `false` adjoined is the bend datum with the wire
(`ResolvedChargedData.bendWireDatum`). Its physical frame is the member frame of the merged frame of the resolution
(`FrobNewCodes.Placement.bendAdjoinPhysFrame`), with its closure, top wiring and finitely many rays from the actual
coactions of the support readers at the two wire letters (`FrobNewCodes.Placement.wireCoactionActual`,
`FrobNewCodes.Placement.bendAdjoin_physFrameParts`). The code legs are those of the slots; the leg generators are given
at each corner, physical at the frame, with charts of some family of pieces over which the whole lifts are actual (the
uncut charts of the exterior actions: the products, units, crossings and range projections of the whole letters are
the actual maps the route reads).

So the inputs of the route at the fused frame (`RNatCell.BentRouteInputs`: a lawful cell at the bend datum with the
wire, with all slot permutations, and at every corner atom read as `1` the charts of the cut readers with their laws,
the reach and the incidences, leg generators physical at the frame over which the whole lifts are actual, a bound and
the block densities) give the inputs
of the route (`RNatCell.BentRouteInputs.entryRouteInputs`), and so `RNatEntry` (`rnatEntry_bent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

section Realized

open scoped Notation.Ib_Wb_etc_bent Notation.WFPB Notation.Rb_lawsb

namespace FrobNewCodes.Placement

variable {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (cell : RNatCell S C finite)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))

include rd in
/-- **The cut of the empty word by an element with actual image is realized at the datum with the wire** (Section 13 and
Lemma 15.17): `bendWire_realized_ocut_of_act` read at the laws of the datum with the wire. -/
theorem bendAdjoin_realized_ocut_of_act (z : (Rb).Reg → (Ib).L.K)
    (hz : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (z a))) :
    (WFPB).ORealized R'.ι (lawsb) (ocut (Rb) z (oid (lawsb) [])) := by
  kernel_exact Np.bendWire_realized_ocut_of_act R' cell.xfer cell.roots C cell.conj cell.keep X E rd false z hz

end FrobNewCodes.Placement

end Realized

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb Notation.PFB_qB_etc
  RNatCell.Notation.Rb

include cell Np in
/-- **The inputs of the route at a corner of the bend datum with the wire** (Section 15): at an atom
`c₀` of the scalars of the whole lifts of the cell passing the embedded
letters, read as `1`, charts of the cut readers with the laws of the readers and the reach, `c₀` below the incidences
of the types of the pieces, leg generators physical at the physical frame of the bend datum with the wire with charts
of a family of pieces over which the whole lifts are actual, a bound, and for every parity, lawful readings at the
atoms below `c₀` and table of stored blocks over them with that bound (over the code legs of the slots and these
generators), the block densities at the atoms below `c₀`. -/
structure BentCornerInputs (Cw : WireCell (adjoinWire_laws (Ib).laws (hWb))) (hC : Cw.Laws)
    (hmin : ∀ a, ((Ib).datum.adjoinWire (Wb)).IsAtomIdem a →
      ((Ib).datum.adjoinWire (Wb)).MinimalCentral a ∧ ((Ib).datum.adjoinWire (Wb)).star a = a)
    (c₀ : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) : Type 1 where
  Ch : (WireCell.lifts Cw).LocalCharts (wireCornerReaders (Ib) (Wb) (hWb) c₀)
  hCh : Ch.Laws
  hR : (WireCell.lifts Cw).ReaderLaws (wireCornerReaders (Ib) (Wb) (hWb) c₀)
  hreach : ∀ (a : Fin (Ib).datum.slotPieces) (e : (WireCell.lifts Cw).Atom),
    ocut ((Ib).datum.adjoinWire (Wb)) e.1 (wireCornerReaders (Ib) (Wb) (hWb) c₀ a) ≠ 0 →
      (WireCell.lifts Cw).reach (wireCornerReaders (Ib) (Wb) (hWb) c₀) a e ≠ none
  hinc : ∀ a, ((Ib).datum.adjoinWire (Wb)).prod c₀ ((WireCell.lifts Cw).inc (Ch.ty a)) = c₀
  XA : LegGens (Rb) (qB)
  hXA : PhysicalGens (PFB) XA
  pA : ℕ
  baseA : Fin pA → Fin (Rb).letters
  rdA : (Rb).PieceReaders baseA
  ChA : (WireCell.lifts Cw).LocalCharts rdA
  hA : (WireCell.lifts Cw).Actual (CLB) XA ChA
  bound : ℕ
  hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts Cw).Atom,
      (WireCell.lifts Cw).AtomReading Ch.ty ((WireCell.lifts Cw).dim ∘ Ch.ty) par e)
    (hρT : ∀ e : (WireCell.lifts Cw).Atom, ((Ib).datum.adjoinWire (Wb)).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (WireCell.lifts Cw).StoredTable (CLB) XA Ch
      ((WireCell.lifts Cw).dim ∘ Ch.ty) (fun _ => par) ρT bound
      fun e => ((Ib).datum.adjoinWire (Wb)).prod e.1 c₀ = e.1)
    (e : (WireCell.lifts Cw).Atom) (he : ((Ib).datum.adjoinWire (Wb)).prod e.1 c₀ = e.1),
    AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T) Ch c₀
      (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
      (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)

include cell Np in
/-- **The inputs of the route at the bend datum with the wire** (Section 15,
Lemmas 15.16, 15.17 and 15.24, Theorem 15.20): an old
letter, a lawful cell of the bend datum with the wire of the shore `false` whose slot group is the group of all slot
permutations, and the inputs at every atom of the scalars of the whole lifts of the cell passing the embedded letters,
read as `1`, the atoms of the datum being minimal central. -/
structure BentRouteInputs (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a) : Type 1 where
  b₀ : Fin (Ib).datum.letters
  Cw : WireCell (adjoinWire_laws (Ib).laws (hWb))
  hC : Cw.Laws
  hslot : Cw.slotGroup = ⊤
  corner : ∀ c₀ : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, ((Ib).datum.adjoinWire (Wb)).reading i * c₀ i = 1 →
        BentCornerInputs cell Np R' X E Cw hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) c₀

include cell Np in
/-- **The inputs of the route at the bend datum with the wire, at the class corners below the
corners** (Lemmas 15.16, 15.17 and 15.24): as `BentRouteInputs`, the corner `c₀` an atom of the scalars passing the
embedded letters read as `1`, with the inputs of the route given at every class corner `c` below it (`Mb c₀ c`): the
charts of the readers cut by `c` with their laws and reach, the types of the pieces at `c` with `c` below their
incidences, and the block densities at the atoms below `c`. The class corners are central self-adjoint idempotents
below their corner passing every slot reader, the atoms below each closed under the paths of the readers cut by it,
every top label at its translated reading atom and every atom below the root cut of
a corner lie below one of them; distinct class corners are orthogonal (Theorem 15.1: the reach classes
partition the atoms) and are scalars of the whole lifts. -/
structure BentRouteInputsMem (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (Mb : (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) → (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) → Prop) :
    Type 1 where
  b₀ : Fin (Ib).datum.letters
  Cw : WireCell (adjoinWire_laws (Ib).laws (hWb))
  hC : Cw.Laws
  hslot : Cw.slotGroup = ⊤
  cls_central : ∀ {c₀ c}, Mb c₀ c → ((Ib).datum.adjoinWire (Wb)).IsCentral c
  cls_idem : ∀ {c₀ c}, Mb c₀ c → ((Ib).datum.adjoinWire (Wb)).prod c c = c
  cls_star : ∀ {c₀ c}, Mb c₀ c → ((Ib).datum.adjoinWire (Wb)).star c = c
  cls_below : ∀ {c₀ c}, Mb c₀ c → ((Ib).datum.adjoinWire (Wb)).prod c c₀ = c
  cls_readers : ∀ {c₀ c}, Mb c₀ c → ∀ a,
    ocut ((Ib).datum.adjoinWire (Wb)) c (wireSlotReader (Wb) (adjoinWire_laws (Ib).laws (hWb)) a) =
      rcut (adjoinWire_laws (Ib).laws (hWb)) c (wireSlotReader (Wb) (adjoinWire_laws (Ib).laws (hWb)) a)
  cls_closed : ∀ {c₀ c}, Mb c₀ c → ClosedBelow (WireCell.lifts Cw) (wireCornerReaders (Ib) (Wb) (hWb) c) c
  cls_cover : ∀ c₀ : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, ((Ib).datum.adjoinWire (Wb)).reading i * c₀ i = 1 → ∀ e : (WireCell.lifts Cw).Atom,
        ((Ib).datum.adjoinWire (Wb)).prod e.1 c₀ = e.1 → ∀ g : (Ib).datum.Perms,
          ∑ i, ((Ib).datum.adjoinWire (Wb)).reading i * (((Ib).datum.adjoinWire (Wb)).slotAction g⁻¹ *ᵥ e.1) i = 1 →
            ∃ c, Mb c₀ c ∧ ((Ib).datum.adjoinWire (Wb)).prod e.1 c = e.1
  cls_cover_root : ∀ c₀ : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, ((Ib).datum.adjoinWire (Wb)).reading i * c₀ i = 1 → ∀ e : (WireCell.lifts Cw).Atom,
        ((Ib).datum.adjoinWire (Wb)).prod e.1
            (((Ib).datum.adjoinWire (Wb)).prod ((Ib).datum.adjoinWire (Wb)).root c₀) = e.1 →
          ∃ c, Mb c₀ c ∧ ((Ib).datum.adjoinWire (Wb)).prod e.1 c = e.1
  cls_orth : ∀ {c₀ c c'}, Mb c₀ c → Mb c₀ c' → c ≠ c' → ((Ib).datum.adjoinWire (Wb)).prod c c' = 0
  cls_scalar : ∀ {c₀ c}, Mb c₀ c → (WireCell.lifts Cw).Scalar c
  corner : ∀ c₀ : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, ((Ib).datum.adjoinWire (Wb)).reading i * c₀ i = 1 → ∀ c, Mb c₀ c →
        BentCornerInputs cell Np R' X E Cw hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) c
  cls_root : ∀ {c₀ c}, Mb c₀ c → ∃ s : Finset (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K),
    (∀ h ∈ s, ((Ib).datum.adjoinWire (Wb)).IsCentral h ∧ ((Ib).datum.adjoinWire (Wb)).prod h h = h ∧
      (WireCell.lifts Cw).Scalar h ∧
      (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
        (fun a => X.L.complexEmbedding (h a))) ∧
    (∀ h ∈ s, ∀ h' ∈ s, h ≠ h' → ((Ib).datum.adjoinWire (Wb)).prod h h' = 0) ∧
      c = ∑ h ∈ s, ((Ib).datum.adjoinWire (Wb)).prod h c₀

variable {cell Np R' X E}

include rd hδ in
/-- **The inputs of the route from those at the bend datum with the wire** (Section 13, Lemmas 15.19 and 15.24): the
frame parts at the physical frame of the bend datum with the wire, at the minimal available root and the support
record of the frame, with the actual coactions of the support readers at the two wire letters
(`bendAdjoin_physFrameParts`, `wireCoactionActual`); the code legs of the slots; the leg generators of the corner. -/
def BentRouteInputs.entryRouteInputs {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (B : BentRouteInputs cell Np R' X E hatoms) : EntryRouteInputs (Ib) hatoms :=
  have parts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hX false
    (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false)
  ⟨Wb, hWb, B.b₀, B.Cw, B.hC, B.hslot, fun c₀ hc hζ =>
    ⟨(B.corner c₀ hc hζ).Ch, (B.corner c₀ hc hζ).hCh, (B.corner c₀ hc hζ).hR, (B.corner c₀ hc hζ).hreach,
      (B.corner c₀ hc hζ).hinc, qB, CLB, (B.corner c₀ hc hζ).XA, PFB, parts.1, parts.2.1, parts.2.2,
      (B.corner c₀ hc hζ).hXA, (B.corner c₀ hc hζ).pA, (B.corner c₀ hc hζ).baseA, (B.corner c₀ hc hζ).rdA,
      (B.corner c₀ hc hζ).ChA, (B.corner c₀ hc hζ).hA, (B.corner c₀ hc hζ).bound,
      (B.corner c₀ hc hζ).hden⟩⟩


include rd hδ in
/-- **The inputs of the route at a member below a corner** (Section 13, Lemmas 15.19 and 15.24): the frame parts at
the physical frame of the bend datum with the wire (`bendAdjoin_physFrameParts`, `wireCoactionActual`), the code legs
of the slots and the inputs of the corner at the member. -/
def BentRouteInputsMem.entryCorner {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {Mb : (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) → (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) → Prop}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (B : BentRouteInputsMem cell Np R' X E hatoms Mb)
    {c₀ : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, ((Ib).datum.adjoinWire (Wb)).reading i * c₀ i = 1) {e : ((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K}
    (he : Mb c₀ e) : EntryCornerInputs (Ib) (Wb) (hWb) B.Cw B.hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) e :=
  have parts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hX false
    (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false)
  ⟨(B.corner c₀ hc hζ e he).Ch, (B.corner c₀ hc hζ e he).hCh, (B.corner c₀ hc hζ e he).hR,
    (B.corner c₀ hc hζ e he).hreach, (B.corner c₀ hc hζ e he).hinc, qB, CLB, (B.corner c₀ hc hζ e he).XA, PFB, parts.1,
    parts.2.1, parts.2.2, (B.corner c₀ hc hζ e he).hXA, (B.corner c₀ hc hζ e he).pA, (B.corner c₀ hc hζ e he).baseA,
    (B.corner c₀ hc hζ e he).rdA, (B.corner c₀ hc hζ e he).ChA, (B.corner c₀ hc hζ e he).hA,
    (B.corner c₀ hc hζ e he).bound, (B.corner c₀ hc hζ e he).hden⟩

include rd hδ in
/-- **The inputs of the route at the class corners from those at the bend datum** (Section 13, Lemmas 15.19 and 15.24):
the corner inputs at every class corner (`BentRouteInputsMem.entryCorner`), with readings with
one parity at the atoms below it (the parities fixed by the loop scalars below the atom `c₀`,
`exists_atomReadings_readsAlgebraicWithin_le`). -/
def BentRouteInputsMem.entryRouteClassInputs {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {Mb : (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) → (((Ib).datum.adjoinWire (Wb)).Reg → (Ib).L.K) → Prop}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (B : BentRouteInputsMem cell Np R' X E hatoms Mb) :
    EntryRouteClassInputs (Ib) hatoms :=
  ⟨Wb, hWb, B.b₀, B.Cw, B.hC, B.hslot, Mb, B.cls_central, B.cls_idem, B.cls_star, B.cls_below, B.cls_readers,
    B.cls_closed, B.cls_cover, B.cls_cover_root, B.cls_orth, B.cls_scalar,
    fun c₀ hc hζ c h => B.entryCorner rd hδ hav hX hc hζ h, fun c₀ hc hζ c h =>
      let K := B.entryCorner rd hδ hav hX hc hζ h
      exists_atomReadings_readsAlgebraicWithin_le K.hcl K.top K.finite K.hX (WireCell.lifts_laws B.hC)
        ((WireCell.lifts B.Cw).split (WireCell.lifts_laws B.hC)
          fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1) hc (B.cls_below h) K.hinc K.bound,
    fun J => (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
      (adjoinWire_laws (Ib).laws (hWb)) J,
    fun {c₀ c} h => by
      obtain ⟨s, hs, ho, hsum⟩ := B.cls_root h
      exact ⟨s, fun z hz => ⟨(hs z hz).1, (hs z hz).2.1, (hs z hz).2.2.1,
        FrobNewCodes.Placement.bendAdjoin_realized_ocut_of_act Np R' cell X E rd z (hs z hz).2.2.2⟩, ho, hsum⟩⟩

end RNatCell

end Bent

/-- **The route to the complete entries from the inputs at the class corners** (Section 15,
Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20): the inputs of the route at the class corners
(`EntryRouteClassInputs`) at every record frame of the codes of the verification component give `RNatEntry`. -/
def RNatEntryBentMem : Prop :=
  (∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) {q' : ℕ}
            (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
            (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
            ∀ hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
                (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF,
              Nonempty (EntryRouteClassInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws) hF.atoms)) →
    RNatEntry

end SymPlGH.Evaluation.Odd.Record
