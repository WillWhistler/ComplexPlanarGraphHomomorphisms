module

public import SymPlGH.Evaluation.Odd.Record.EntryBentCharts
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom

/-!
# The complete entries from the exterior actions at the corners

Sections 13 and 15, Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20.

At every record frame of the codes of the verification component, a lawful cell of the bend datum with the wire with all
slot permutations, and at every corner atom read as `1` a family of pieces containing the slot pieces with their mates,
vacua of the cell passing its readers, two exterior actions on its readers with their laws and the Grams of the cut
readers, the bound and the block densities (`RNatCell.BentPremises`) give the corner inputs from the exterior actions
(`RNatCell.BentCornerInputs.ofExterior`) and so the inputs of the route (`RNatCell.BentPremises.bentRouteInputs`), and
the complete entries (`rnatEntry_of_bentPremises`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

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
  (EX : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((EX.rs j).w.get t) (EX.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X EX rd)


set_option hygiene false in
local notation "Eb" => EX

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL false)

set_option hygiene false in
local notation "PFB" => Np.bendAdjoinPhysFrame R' cell.xfer cell.roots C cell.conj cell.keep X EX false

set_option hygiene false in
local notation "qB" => ((Ib).datum.adjoinWire (Wb)).slotWidth

set_option hygiene false in
local notation "CLB" => RecordCodeLegs.ofSlots ((Ib).datum.adjoinWire (Wb)) (le_refl _)
  (RecordDatum.adjoinWire_laws (Ib).laws (hWb))

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdS" => wireSlotReader (Wb) (lawsb)

set_option maxHeartbeats 480000 in
include Np in
/-- **The premises of the corner inputs from the exterior actions** (Section 15): the
arguments of `BentCornerInputs.ofExterior` at a corner `c₀` but the frame facts. -/
structure BentCornerPremises (Cw : WireCell (lawsb)) (hC : Cw.Laws)
    (hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a ∧ (Rb).star a = a) (c₀ : (Rb).Reg → (Ib).L.K) where
  p' : ℕ
  baseM : Fin p' → Fin (Rb).letters
  rdM : (Rb).PieceReaders baseM
  hrdb : ∀ a, (Rb).OBimod (lawsb) (rdM a)
  hri : ∀ a, ocomp (lawsb) (rdM a) (rdM a) = rdM a
  hra : ∀ a, oadj (lawsb) (rdM a) = rdM a
  hls : ∀ a, baseM a ∈ Set.range wemb
  ι : Fin (Ib).datum.slotPieces → Fin p'
  hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase
  hrdι : HEq (fun a => rdM (ι a)) (rdS)
  hmate : ∀ k : (WireCell.lifts Cw).Atom, (Rb).prod k.1 c₀ = k.1 → ∀ a, ∃ (a' : Fin p')
      (hb : baseM a' = (Rb).dual (baseM a)),
      ocut (Rb) k.1 (cutReaders (Rb) c₀ rdM a') = ocut (Rb) k.1 (ocast (Rb) (congrArg (fun x => [x]) hb).symm
      (congrArg (fun x => [x]) hb).symm (mateLetter (lawsb) (baseM a) (cutReaders (Rb) c₀ rdM a)))
  Y : Cw.vacua.Vacua
  hY : Y.Laws
  hrdV : Cw.vacua.Readers rdM
  hcV : ∀ v, ocut (Rb) c₀ (Cw.vacua.e v) = rcut (lawsb) c₀ (Cw.vacua.e v)
  hPV : Cw.vacua.PhysVacua (PFB)
  E : Cw.vacua.ExteriorActions rdM
  hl : ∀ a, OPhys (lawsb) (PFB) (E.lact a)
  hr : ∀ a, OPhys (lawsb) (PFB) (E.ract a)
  hrr : ∀ a, ocomp (lawsb) (rdM a) (E.ract a) = E.ract a
  hE : (E.cut c₀).Laws
  hinc : ∀ a, (Rb).prod c₀ ((WireCell.lifts Cw).inc (E.ty a)) = c₀
  hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseM a))
  hrd : ∀ a, OPhys (lawsb) (PFB) (rdM a)
  pa : Fin p' → (Rb).Reg → (Ib).L.K
  qa : Fin p' → (Rb).Reg → (Ib).L.K
  hpc : ∀ a, (Rb).IsCentral (pa a)
  hpp : ∀ a, (Rb).prod (pa a) (pa a) = pa a
  hqq : ∀ a, (Rb).prod (qa a) (qa a) = qa a
  hpb : ∀ a, (Rb).prod c₀ (pa a) = pa a
  hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a)) = (Cw.vacua.b (E.ty a).1 : (Ib).L.K) • pa a
  hq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (oadj (lawsb) (pieceCap (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a))) =
      (Cw.vacua.b (E.ty a).1 : (Ib).L.K) • qa a
  bound : ℕ
  hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts Cw).Atom, (WireCell.lifts Cw).AtomReading
      (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts).ty
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts).ty) par e)
      (hρT : ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
      (T : (WireCell.lifts Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts E.toLocalActions.charts (qB)) (Cw.vacua.VacGen (qB)))
      (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts)
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts).ty) (fun _ => par) ρT bound
      fun e => (Rb).prod e.1 c₀ = e.1)
      (e : (WireCell.lifts Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
      AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T)
      (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts) c₀
      (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
      (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)

set_option maxHeartbeats 480000 in
include Np in
/-- **The premises of the corner inputs at a member from the exterior actions** (Section 15): the
arguments of `BentCornerInputs.ofExteriorAt` at a member `c₀` below a corner (a central
self-adjoint idempotent) but the frame facts: the readers cut by the member pass the vacua. -/
structure BentCornerPremisesAt (Cw : WireCell (lawsb)) (hC : Cw.Laws)
    (hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a ∧ (Rb).star a = a) (c₀ : (Rb).Reg → (Ib).L.K) where
  hcC : (Rb).IsCentral c₀
  hcs : (Rb).star c₀ = c₀
  hcc : (Rb).prod c₀ c₀ = c₀
  p' : ℕ
  baseM : Fin p' → Fin (Rb).letters
  rdM : (Rb).PieceReaders baseM
  hrdb : ∀ a, (Rb).OBimod (lawsb) (rdM a)
  hri : ∀ a, ocomp (lawsb) (rdM a) (rdM a) = rdM a
  hra : ∀ a, oadj (lawsb) (rdM a) = rdM a
  ι : Fin (Ib).datum.slotPieces → Fin p'
  hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase
  hrdι : HEq (fun a => rdM (ι a)) (rdS)
  Y : Cw.vacua.Vacua
  hY : Y.Laws
  hrdc : Cw.vacua.Readers (fun a => ocut (Rb) c₀ (rdM a))
  hPV : Cw.vacua.PhysVacua (PFB)
  E : Cw.vacua.ExteriorActions rdM
  hl : ∀ a, OPhys (lawsb) (PFB) (E.lact a)
  hr : ∀ a, OPhys (lawsb) (PFB) (E.ract a)
  hrr : ∀ a, ocomp (lawsb) (rdM a) (E.ract a) = E.ract a
  hE : (E.cut c₀).Laws
  hinc : ∀ a, (Rb).prod c₀ ((WireCell.lifts Cw).inc (E.ty a)) = c₀
  hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseM a))
  hrd : ∀ a, OPhys (lawsb) (PFB) (rdM a)
  pa : Fin p' → (Rb).Reg → (Ib).L.K
  qa : Fin p' → (Rb).Reg → (Ib).L.K
  hpc : ∀ a, (Rb).IsCentral (pa a)
  hpp : ∀ a, (Rb).prod (pa a) (pa a) = pa a
  hqq : ∀ a, (Rb).prod (qa a) (qa a) = qa a
  hpb : ∀ a, (Rb).prod c₀ (pa a) = pa a
  hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a)) = (Cw.vacua.b (E.ty a).1 : (Ib).L.K) • pa a
  hq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (oadj (lawsb) (pieceCap (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a))) =
      (Cw.vacua.b (E.ty a).1 : (Ib).L.K) • qa a
  bound : ℕ
  hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts Cw).Atom, (WireCell.lifts Cw).AtomReading
      (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts).ty
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts).ty) par e)
      (hρT : ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
      (T : (WireCell.lifts Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts E.toLocalActions.charts (qB)) (Cw.vacua.VacGen (qB)))
      (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts)
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts).ty) (fun _ => par) ρT bound
      fun e => (Rb).prod e.1 c₀ = e.1)
      (e : (WireCell.lifts Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
      AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T)
      (slotCharts Np R' X EX ι hbase hrdι c₀ (E.cut c₀).charts) c₀
      (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
      (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)

/-- **The premises of the route at the bend datum at the class corners below the corners**
(Section 15, Lemmas 15.16, 15.17 and 15.24): as `BentPremises`, with the premises of the corner
inputs at every class corner below each
corner; the class corners are central self-adjoint idempotents below their corner passing every slot reader, the atoms
below each closed under the paths of the readers cut by it, and every atom below a corner whose slot translate reads
as `1`, and every atom below the root cut of a corner, lie below one of them; distinct class corners are orthogonal,
scalars of the whole lifts, each the cut by the corner of a sum of orthogonal available roots. -/
structure BentPremisesMem (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) where
  b₀ : Fin (Ib).datum.letters
  Cw : WireCell (lawsb)
  hC : Cw.Laws
  hslot : Cw.slotGroup = ⊤
  cls_central : ∀ {c₀ c}, Mb c₀ c → (Rb).IsCentral c
  cls_idem : ∀ {c₀ c}, Mb c₀ c → (Rb).prod c c = c
  cls_star : ∀ {c₀ c}, Mb c₀ c → (Rb).star c = c
  cls_below : ∀ {c₀ c}, Mb c₀ c → (Rb).prod c c₀ = c
  cls_readers : ∀ {c₀ c}, Mb c₀ c → ∀ a, ocut (Rb) c (rdS a) = rcut (lawsb) c (rdS a)
  cls_closed : ∀ {c₀ c}, Mb c₀ c → ClosedBelow (WireCell.lifts Cw) (wireCornerReaders (Ib) (Wb) (hWb) c) c
  cls_cover : ∀ c₀ : (Rb).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (Rb).reading i * c₀ i = 1 → ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 →
        ∀ g : (Ib).datum.Perms, ∑ i, (Rb).reading i * ((Rb).slotAction g⁻¹ *ᵥ e.1) i = 1 →
          ∃ c, Mb c₀ c ∧ (Rb).prod e.1 c = e.1
  cls_cover_root : ∀ c₀ : (Rb).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (Rb).reading i * c₀ i = 1 → ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 ((Rb).prod (Rb).root c₀) = e.1 →
        ∃ c, Mb c₀ c ∧ (Rb).prod e.1 c = e.1
  cls_orth : ∀ {c₀ c c'}, Mb c₀ c → Mb c₀ c' → c ≠ c' → (Rb).prod c c' = 0
  cls_scalar : ∀ {c₀ c}, Mb c₀ c → (WireCell.lifts Cw).Scalar c
  corner : ∀ c₀ : (Rb).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (Rb).reading i * c₀ i = 1 → ∀ e, Mb c₀ e →
        BentCornerPremisesAt cell Np R' X EX Cw hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) e
  cls_root : ∀ {c₀ c}, Mb c₀ c → ∃ s : Finset ((Rb).Reg → (Ib).L.K),
    (∀ h ∈ s, (Rb).IsCentral h ∧ (Rb).prod h h = h ∧ (WireCell.lifts Cw).Scalar h ∧
      (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
        (fun a => X.L.complexEmbedding (h a))) ∧
    (∀ h ∈ s, ∀ h' ∈ s, h ≠ h' → (Rb).prod h h' = 0) ∧ c = ∑ h ∈ s, (Rb).prod h c₀

/-- **The premises of the route at the bend datum from the exterior actions** (Section 15,
Lemmas 15.16, 15.17 and 15.24): an
old letter, a lawful cell of the bend datum with the wire of the shore `false` with all slot permutations, and the
premises of the corner inputs at every atom of the scalars of the whole lifts of the cell passing the embedded letters,
read as `1`. -/
structure BentPremises (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a) where
  b₀ : Fin (Ib).datum.letters
  Cw : WireCell (lawsb)
  hC : Cw.Laws
  hslot : Cw.slotGroup = ⊤
  corner : ∀ c₀ : (Rb).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (Rb).reading i * c₀ i = 1 →
        BentCornerPremises cell Np R' X EX Cw hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) c₀

variable {cell Np R' X EX}

/-- **The inputs of the route at the bend datum from the premises** (Section 15): at every corner
the corner inputs from the exterior actions (`BentCornerInputs.ofExterior`) at the minimal available root and the
support record of the frame. -/
def BentPremises.bentRouteInputs {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentPremises cell Np R' X EX hatoms) :
    BentRouteInputs cell Np R' X EX hatoms :=
  ⟨B.b₀, B.Cw, B.hC, B.hslot, fun c₀ hc hζ =>
    let K := B.corner c₀ hc hζ
    BentCornerInputs.ofExterior cell Np R' X EX rd hδ B.hC hc K.rdM K.hrdb K.hri K.hra K.hls K.ι K.hbase K.hrdι K.hmate
      K.Y K.hY K.hrdV K.hcV K.hPV K.E K.hl K.hr K.hrr K.hE K.hinc K.hcup K.hrd K.hpc K.hpp K.hqq K.hpb K.hp K.hq hav
      hsupp K.bound K.hden⟩

/-- **The inputs of the route at the members from the premises** (Section 15): at every member
of every corner the corner inputs from the exterior actions (`BentCornerInputs.ofExteriorAt`) at the minimal
available root and the support record of the frame. -/
def BentPremisesMem.bentRouteInputsMem {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentPremisesMem cell Np R' X EX hatoms Mb) :
    BentRouteInputsMem cell Np R' X EX hatoms Mb :=
  ⟨B.b₀, B.Cw, B.hC, B.hslot, B.cls_central, B.cls_idem, B.cls_star, B.cls_below, B.cls_readers, B.cls_closed,
    B.cls_cover, B.cls_cover_root, B.cls_orth, B.cls_scalar, fun c₀ hc hζ e he =>
    let K := B.corner c₀ hc hζ e he
    BentCornerInputs.ofExteriorAt cell Np R' X EX rd hδ B.hC K.hcC K.hcs K.hcc K.rdM K.hrdb K.hri K.hra K.ι K.hbase
      K.hrdι K.Y K.hY K.hrdc K.hPV K.E K.hl K.hr K.hrr K.hE K.hinc K.hcup K.hrd K.hpc K.hpp K.hqq K.hpb K.hp K.hq
      hav hsupp K.bound K.hden, B.cls_root⟩

end RNatCell

end Bent

/-- **The complete entries from the exterior actions at the corners** (Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24,
Theorem 15.20): the premises of the route at the bend datum with the wire of the shore `false`, at every record
frame of the codes of the verification component with actual readers of the fused letters, those of the action of the
comparison codes `J` of the cell's own codes, at its minimal available root and support record, give `RNatEntry`. -/
theorem rnatEntry_of_bentPremises
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
            (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
            (hown : cell.OwnReadersAt Np R' X E)
            (_hrank : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
            (_ : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
            (_ : MatOverL X.L cell.O.res.ι)
            (_ : MatOverL X.L R'.ι) (_ : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
            (hatoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a),
            ComplexRecordData.MinimalAvailableProj (C := X.complexData)
              ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
            X.SupportRecord pair → Nonempty (RNatCell.BentPremises cell Np R' X E hatoms)) :
    RNatEntry := by
  refine rnatEntry_route ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨rd, hδ⟩ := hF.readers
  exact ⟨((h C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL hF.opening
    hF.resolution hF.centre hF.atoms hF.available hF.support).some.bentRouteInputs rd hδ hF.available
    hF.support).entryRouteInputs rd hδ hF.available hF.support⟩


/-- **The complete entries from the exterior actions at the members below the corners** (Section 15,
Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20): as `rnatEntry_of_bentPremises`, with the premises of the
route at the class corners, through the route entry at the class corners (`RNatEntryBentMem`). -/
theorem rnatEntry_of_bentPremisesMem (hroute : RNatEntryBentMem)
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
            (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
            (hown : cell.OwnReadersAt Np R' X E)
            (_hrank : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
            (_ : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
            (_ : MatOverL X.L cell.O.res.ι)
            (_ : MatOverL X.L R'.ι) (_ : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
            (hatoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a),
            ComplexRecordData.MinimalAvailableProj (C := X.complexData)
              ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
            X.SupportRecord pair → ∃ Mb, Nonempty (RNatCell.BentPremisesMem cell Np R' X E hatoms Mb)) :
    RNatEntry := by
  refine hroute ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨Mb, ⟨B⟩⟩ := h C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
    hF.opening hF.resolution hF.centre hF.atoms hF.available hF.support
  exact ⟨(B.bentRouteInputsMem rd hδ hF.available hF.support).entryRouteClassInputs rd hδ hF.available hF.support⟩

end SymPlGH.Evaluation.Odd.Record
