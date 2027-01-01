module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartTransport
public import SymPlGH.Evaluation.Odd.Record.HostPairCarrier
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMateCases
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The live transport at a corner of the bend datum from one-slot charts at the slot pieces

Lemma 15.17 (the transport `h Y = Y k`, minimal available projections under the two supports correspond
bijectively), Lemma 15.23 (the genuine dual piece of a slot is read by the mate of
the reader of its slot piece), Lemmas 15.17 and 15.24.

At an atom `c₀` of the scalars passing the embedded letters, the chart at a member `d = e c₀` is taken on the single
piece of one slot (`ExteriorActions.single`): the turned pair actions of that piece at its type at `d` are lawful when
the host pair carrier of the piece at that type satisfies its laws (`BentCellPremises.SlotPartsAt`). This chart gives
the right cut `Θ r = d Θ` and the scalar transport `(d Θ) k = h (d Θ)` (`BentCellPremises.slotChart`).

* The transport from the right at a slot piece (`BentCellPremises.slotTransport_right`): for a minimal available `k`
  with `(c₀ Θ) k ≠ 0` a minimal available `e` with `e Θ k = Θ k` and `e (c₀ Θ) = (c₀ Θ) k`, from the chart at the
  candidate `e c₀` and the transport from one live chart.
* The transport from the left at a slot piece (`BentCellPremises.slotTransport_left`): for a minimal available `h` with
  `h (c₀ Θ) ≠ 0`, the mate `Θ^∨ h` of `h Θ` has a minimal available `k` below its left support with the kill law
  (`Placement.bendAdjoin_transport_support` on the dual reader), its passed traces are multiples of `L_h`, and the
  chart at `h c₀` gives the local equation of `global_of_local_right_cut` through the mates; so `k Θ^∨ h = Θ^∨ h`, that
  is `h Θ k = h Θ`. The transport from the right at `k` then gives a minimal available `e` with
  `e (c₀ Θ) = (c₀ Θ) k`, and `h e ≠ 0` forces `e = h`.
* At a genuine dual piece both forms follow from those at its slot piece through the mates
  (`RecordDatum.ocut_eq_rcut_mate_iff`), the reader of the dual piece being the mate of the reader of the slot piece.

So every minimal available projection `h` transports in both directions through every piece cut by the corner
(`BentCellPremises.rootTransports`), given the one-slot data at the candidates `e c₀` of the slot pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The one-sided cut relation through the mate** (Section 15): for a bimodule map `A` on a letter and its mate `A'`
on the dual letter, `e A = A k` exactly when `k A' = A' e`. -/
theorem ocut_eq_rcut_mate_iff (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {A : R.OMap [b] [b]}
    (hA : R.OBimod laws A) {A' : R.OMap [x] [x]}
    (hA' : A' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b A))
    {e k : R.Reg → L.K} (he : R.IsCentral e) (hk : R.IsCentral k) :
    ocut R e A = rcut laws k A ↔ ocut R k A' = rcut laws e A' := by
  subst hb
  subst hA'
  show _ ↔ ocut R k (mateLetter laws b A) = rcut laws e (mateLetter laws b A)
  rw [← mateLetter_ocut he hA, ← mateLetter_rcut hk hA]
  constructor
  · intro h
    rw [h]
  · intro h
    exact eq_of_mateLetter_eq snake (obimod_ocut he hA) (obimod_rcut hk hA) h.symm

/-- **A left cut is nonzero exactly when the right cut of the mate is.** -/
theorem ocut_ne_zero_mate_iff (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {A : R.OMap [b] [b]}
    (hA : R.OBimod laws A) {A' : R.OMap [x] [x]}
    (hA' : A' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b A))
    {e : R.Reg → L.K} (he : R.IsCentral e) :
    ocut R e A ≠ 0 ↔ rcut laws e A' ≠ 0 := by
  subst hb
  subst hA'
  show _ ↔ rcut laws e (mateLetter laws b A) ≠ 0
  rw [← mateLetter_ocut he hA]
  constructor
  · intro h h0
    exact h (eq_zero_of_mateLetter_eq_zero snake (obimod_ocut he hA) h0)
  · intro h h0
    apply h
    rw [h0]
    exact mateLetter_zero b

/-- **A right cut is nonzero exactly when the left cut of the mate is.** -/
theorem rcut_ne_zero_mate_iff (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {A : R.OMap [b] [b]}
    (hA : R.OBimod laws A) {A' : R.OMap [x] [x]}
    (hA' : A' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b A))
    {k : R.Reg → L.K} (hk : R.IsCentral k) :
    rcut laws k A ≠ 0 ↔ ocut R k A' ≠ 0 := by
  subst hb
  subst hA'
  show _ ↔ ocut R k (mateLetter laws b A) ≠ 0
  rw [← mateLetter_rcut hk hA]
  constructor
  · intro h h0
    exact h (eq_zero_of_mateLetter_eq_zero snake (obimod_rcut hk hA) h0)
  · intro h h0
    apply h
    rw [h0]
    exact mateLetter_zero b

/-- **The cut of a mate by a central element passing it is the mate of the cut**, through a cast of the letter. -/
theorem ocut_mate_cast {b x : Fin R.letters} (hb : x = R.dual b) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    {c : R.Reg → L.K} (hc : R.IsCentral c)
    (hpass : ocut R c (mateLetter laws b Θ) = rcut laws c (mateLetter laws b Θ)) :
    ocut R c (ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b Θ)) =
      ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter laws b (ocut R c Θ)) := by
  subst hb
  show ocut R c (mateLetter laws b Θ) = mateLetter laws b (ocut R c Θ)
  rw [hpass, mateLetter_ocut hc hΘ]

/-- **Two minimal available projections with a nonzero product are equal.** -/
theorem MinimalAvail.eq_of_prod_ne_zero (hl : R.Laws) {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
    {h e : R.Reg → L.K} (hh : R.MinimalAvail Av h) (he : R.MinimalAvail Av e) (hne : R.prod h e ≠ 0) : h = e := by
  obtain ⟨hc, hi⟩ := hAv h hh.1
  obtain ⟨hc', hi'⟩ := hAv e he.1
  have hx := hmul h e hh.1 he.1
  have h1 : R.prod (R.prod h e) h = R.prod h e := by
    rw [R.prod_assoc hl, R.prod_comm_of_central hc' h, ← R.prod_assoc hl, hi]
  have h2 : R.prod (R.prod h e) e = R.prod h e := by rw [R.prod_assoc hl, hi']
  have e1 := (hh.2.2 _ hx h1).resolve_left hne
  have e2 := (he.2.2 _ hx h2).resolve_left hne
  exact e1.symm.trans e2

/-- **A right cut fixes a map exactly when the left cut fixes its mate.** -/
theorem rcut_eq_self_mate_iff (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {A : R.OMap [b] [b]}
    (hA : R.OBimod laws A) {A' : R.OMap [x] [x]}
    (hA' : A' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b A))
    {k : R.Reg → L.K} (hk : R.IsCentral k) :
    rcut laws k A = A ↔ ocut R k A' = A' := by
  subst hb
  subst hA'
  show _ ↔ ocut R k (mateLetter laws b A) = mateLetter laws b A
  rw [← mateLetter_rcut hk hA]
  constructor
  · intro h
    rw [h]
  · intro h
    exact eq_of_mateLetter_eq snake (obimod_rcut hk hA) hA h

/-- **The right cut of a mate is the mate of the left cut**, through a cast of the letter. -/
theorem rcut_mate_cast {b x : Fin R.letters} (hb : x = R.dual b) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    {h : R.Reg → L.K} (hh : R.IsCentral h) :
    rcut laws h (ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b Θ)) =
      ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter laws b (ocut R h Θ)) := by
  subst hb
  show rcut laws h (mateLetter laws b Θ) = mateLetter laws b (ocut R h Θ)
  rw [mateLetter_ocut hh hΘ]

/-- Two left cuts by central elements commute. -/
theorem ocut_ocut_comm (hl : R.Laws) {u v : List (Fin R.letters)} {z z' : R.Reg → L.K} (hz : R.IsCentral z)
    (f : R.OMap u v) : ocut R z (ocut R z' f) = ocut R z' (ocut R z f) := by
  rw [ocut_ocut hl, ocut_ocut hl, R.prod_comm_of_central hz]

/-- A product `d g` with `g` central lies below every element above `d`. -/
theorem prod_prod_of_prod_eq (hl : R.Laws) {d g i : R.Reg → L.K} (hg : R.IsCentral g) (h : R.prod d i = d) :
    R.prod (R.prod d g) i = R.prod d g := by
  rw [R.prod_assoc hl, R.prod_comm_of_central hg i, ← R.prod_assoc hl, h]

end RecordDatum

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
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.baseW
  Notation.rdW

variable {cell Np R' X E}

open scoped Notation.AvB Notation.SAB Notation.Pf Notation.κc Notation.MLt_MRt Notation.PckZ

include Np in
/-- **The data of one slot piece at a member below a corner** (Section 15): when the piece
is live at `d`, a whole type below whose incidence `d` lies, at which the turned pair actions of the host, cut by the
two blocks of the type, satisfy the laws of the host pair carrier of the piece cut by `d`. -/
def BentCellPremises.SlotPartsAt (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) (d : (Rb).Reg → (Ib).L.K) (p : Fin (Ib).datum.slotMatePieces) : Prop :=
  RecordDatum.ocut (Rb) d (rdW p) ≠ 0 → ∃ t : B.Cw.vacua.WT, (Rb).prod d (B.Cw.vacua.wholeLifts.inc t) = d ∧
    B.Cw.vacua.HostPairLaws (P := Pf p) (κc) t.1 t.2.1 t.2.2.1 (MLt t p) (MRt t p) (PckZ d p)

set_option hygiene false in
local notation "P1" a:max => (⟨[RecordDatum.fusedX (Rb) dW (B.Fl.side dW (base := fun _ : Fin 1 => baseW p) a),
  RecordDatum.fusedY (Rb) dW (B.Fl.side dW (base := fun _ : Fin 1 => baseW p) a)]⟩ : RecordDatum.WordCat (lawsb))

set_option hygiene false in
local notation "TY" a:max => B.Cw.vacua.cornerTy (fun _ : Fin 1 => rdW p) ((Rb).prod e c₀) (fun _ : Fin 1 => t)
  (B.cornerType hc) a

set_option hygiene false in
local notation "EXs" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ
  (baseM := fun _ : Fin 1 => baseW p) (fun _ : Fin 1 => rdW p) (fun _ : Fin 1 => B.hfl p) ((Rb).prod e c₀)
  (fun _ : Fin 1 => t) (B.cornerType hc)

set_option hygiene false in
local notation "XGs" => LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXs).toLocalActions.charts (qB))
  (B.Cw.vacua.VacGen (qB))

set_option maxHeartbeats 1600000

include Np rd hδ in
/-- **The chart of one slot piece at a candidate member** (Lemma 15.17 on one slot): at
an atom `c₀` and a nonzero available `e`, with the data of the piece at `d = e c₀`, the cut turned pair actions of the
piece are lawful, realized physically, with the powers rule, the uncut cap Grams and the cut cup Grams; the one-sided
chart gives `Θ r = d Θ`, and for an available `k`, `(d Θ) k = h (d Θ)` for a central idempotent `h`. -/
theorem BentCellPremises.slotChart (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces) {e : (Rb).Reg → (Ib).L.K} (heA : AvB e) (he0 : e ≠ 0)
    (hS : B.SlotPartsAt hc ((Rb).prod e c₀) p) {k : (Rb).Reg → (Ib).L.K} (hkA : AvB k) :
    RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p) ≠ 0 →
      (∃ r, (Rb).IsCentral r ∧ (Rb).prod r r = r ∧
        RecordDatum.rcut (lawsb) r (rdW p) = RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p)) ∧
      (∃ h, (Rb).IsCentral h ∧ (Rb).prod h h = h ∧
        RecordDatum.rcut (lawsb) k (RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p)) =
          RecordDatum.ocut (Rb) h (RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p))) := by
  intro hlive0
  obtain ⟨t, htle, hL⟩ := hS hlive0
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  have hc₀c : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  obtain ⟨hec, hee⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heA
  obtain ⟨hkc, hkk⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hkA
  have heAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (e a)) := heA.2.2.resolve_left fun h =>
    he0 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  have hX := WireCell.record_laws B.hC
  have hW := WireCell.lifts_laws B.hC
  have hdI : (Rb).IsCentralIdem ((Rb).prod e c₀) := prod_central_idem (lawsb) ⟨hec, hee⟩ ⟨hc₀C, hc₀c⟩
  have hdC := hdI.1
  have hdd := hdI.2
  have hds : (Rb).star ((Rb).prod e c₀) = (Rb).prod e c₀ := star_eq_of_centralIdem (lawsb) hdC hdd
  have hdc₀ : (Rb).prod ((Rb).prod e c₀) c₀ = (Rb).prod e c₀ := by rw [(Rb).prod_assoc (lawsb), hc₀c]
  -- the candidate passes the vacua
  have heV : ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v) := fun v =>
    RecordVacua.ocut_e_eq_rcut_of_projRule B.Fl hw hec hee
      (LinePlacement.realized_flatConj hP R'.iso (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal
        (FrobNewCodes.Placement.bendAdjoin_realized_ocut_oid R' Np cell.xfer cell.roots C cell.conj cell.keep X E
          rd heAct)) v
  have hdV : ∀ v, ocut (Rb) ((Rb).prod e c₀) (B.Cw.vacua.e v) = rcut (lawsb) ((Rb).prod e c₀) (B.Cw.vacua.e v) :=
    fun v => RecordDatum.ocut_eq_rcut_prod hec hc₀C (heV v) (B.hcV c₀ hc v)
  -- the one-slot family
  have hrdb1 : ∀ a : Fin 1, (Rb).OBimod (lawsb) ((fun _ : Fin 1 => rdW p) a) := fun _ => hrdb p
  have hri1 : ∀ a : Fin 1, ocomp (lawsb) ((fun _ : Fin 1 => rdW p) a) ((fun _ : Fin 1 => rdW p) a) =
      (fun _ : Fin 1 => rdW p) a := fun _ => hri p
  have hra1 : ∀ a : Fin 1, oadj (lawsb) ((fun _ : Fin 1 => rdW p) a) = (fun _ : Fin 1 => rdW p) a := fun _ => hra p
  have hrdV1 : B.Cw.vacua.Readers (base := fun _ : Fin 1 => baseW p) (fun _ : Fin 1 => rdW p) :=
    ⟨fun v _ => B.hrdV.reader v p, fun v _ => B.hrdV.mate v p⟩
  have hlv1 : ∀ a : Fin 1, ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) a) ≠ 0 →
      (Rb).prod ((Rb).prod e c₀) (B.Cw.vacua.wholeLifts.inc ((fun _ : Fin 1 => t) a)) = (Rb).prod e c₀ :=
    fun _ _ => htle
  have hcarL : ∀ a : Fin 1, ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) a) ≠ 0 →
      B.Cw.vacua.HostPairLaws (P := P1 a) (κc) (TY a).1 (TY a).2.1 (TY a).2.2.1
        (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (TY a).1 (TY a).2.1 B.hH
          (B.Fl.side dW (base := fun _ : Fin 1 => baseW p) a)))
        (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (TY a).1 (TY a).2.2.1 B.hH
          (B.Fl.side dW (base := fun _ : Fin 1 => baseW p) a)))
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW (fun _ : Fin 1 => B.hfl p) a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) a)) ≫
            RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW (fun _ : Fin 1 => B.hfl p) a)) := by
    intro a ha
    have htE : TY a = t := RecordDatum.RecordVacua.cornerTy_live ha
    rw [htE]
    kernel_exact hL
  have hE : ((EXs).cut ((Rb).prod e c₀)).Laws :=
    FrobNewCodes.Placement.bentExterior_cut_laws_member B.hC B.hbp B.hbpw hdC hdV hdd hdc₀ hrdb1 hri1 hrdV1 hlv1
      (B.prod_inc_cornerType hc) (ι := Fin 1) (z := fun _ : Fin 1 => B.Cw.vacua.wholeLifts.inc (B.cornerType hc))
      (fun _ => B.cornerInc_letterCentral hc) (fun _ => B.cornerInc_idem hc) (B.cornerInc_letterCentral hc)
      (B.cornerInc_idem hc) (Fin.sum_univ_one _) (fun _ => B.cornerInc_idem hc) (B.cornerInc_prod hc)
      (fun _ a => B.Cw.vacua.hostPairCarrier _ _ _ _ _)
      (fun _ a => B.Cw.vacua.rQ _ _) (fun _ a => B.Cw.vacua.rQ _ _)
      (fun a ha => ⟨fun _ => (hcarL a ha).laws_at, fun _ => (hcarL a ha).reads hX, fun _ => (hcarL a ha).readerMap⟩)
  have hrdc : B.Cw.vacua.Readers (base := fun _ : Fin 1 => baseW p)
      (fun a => ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) a)) :=
    RecordVacua.readers_cutReaders hX hdC hdV hrdV1 hrdb1
  have hrdbc : ∀ a : Fin 1, (Rb).OBimod (lawsb) (ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) a)) :=
    fun a => obimod_ocut hdC (hrdb1 a)
  -- the physical realization and the powers rule
  have hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hFφ : ∀ c, OPhys (lawsb) (PFB) (B.Fl.φ c) := fun c =>
    Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire (B.Fl.obimod_φ c) (B.hreal c)
  have hcup : ∀ a : Fin 1, OPhys (lawsb) (PFB) (ocup (lawsb) ((fun _ : Fin 1 => baseW p) a)) := fun _ =>
    Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hrd : ∀ a : Fin 1, OPhys (lawsb) (PFB) ((fun _ : Fin 1 => rdW p) a) := fun _ =>
    Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire p
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav
    hsupp false hwire
  have hl : ∀ a, OPhys (lawsb) (PFB) ((EXs).lact a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hr : ∀ a, OPhys (lawsb) (PFB) ((EXs).ract a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hrr : ∀ a, ocomp (lawsb) ((fun _ : Fin 1 => rdW p) a) ((EXs).ract a) = (EXs).ract a :=
    FrobNewCodes.Placement.bentExterior_ract_reader hri1
  have hb0 : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
  have hl' : ∀ a, (Rb).OBimod (lawsb) ((EXs).lact a) := fun a => (hl a).1
  have hr' : ∀ a, (Rb).OBimod (lawsb) ((EXs).ract a) := fun a => (hr a).1
  have hXg : PhysicalGens (PFB) (XGs) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb0 hl hr hcup (fun a => (hrd a).2.1)
  have hAg := actual_gens_sup B.Cw.vacua.wholeLifts (EXs).toLocalActions.charts (CLB) (B.Cw.vacua.VacGen (qB))
  have hpow0 := fun a => hpow_ocut (lawsb) hdC hds hdd (RecordVacua.ExteriorActions.obimod_chart_of_actions hl' hr' a)
    (B.Cw.vacua.wholeLifts.hpow_of_chart (EXs).toLocalActions.charts (fun a => hAg.chart a) (fun a => hAg.chart_adj a)
      hparts.1 hparts.2.1 hparts.2.2 hXg a)
  have hΛ := RecordVacua.ExteriorActions.toLocalActions_laws hX B.hC.cupCap hrdc hrdbc hE
  have hpowΛ : ∀ a, ∃ n m, n < m ∧ ∃ c : (Ib).L.K, c ≠ 0 ∧
      atUnit ((Rb).regAlgebra (lawsb)) (ocomp (lawsb)
        (oadj (lawsb) (((EXs).cut ((Rb).prod e c₀)).toLocalActions.chart a))
        (((EXs).cut ((Rb).prod e c₀)).toLocalActions.chart a)) ^ m =
      c • atUnit ((Rb).regAlgebra (lawsb)) (ocomp (lawsb)
        (oadj (lawsb) (((EXs).cut ((Rb).prod e c₀)).toLocalActions.chart a))
        (((EXs).cut ((Rb).prod e c₀)).toLocalActions.chart a)) ^ n := by
    intro a
    have hch : ((EXs).cut ((Rb).prod e c₀)).toLocalActions.chart a =
        ocut (Rb) ((Rb).prod e c₀) ((EXs).charts.chart a) :=
      RecordVacua.ExteriorActions.cut_chart hdC hdd hrdb1 hri1 hl' hr' hrr hE a
    rw [hch]
    exact hpow0 a
  -- the Grams of the reader: the cut cup and the uncut cap
  have hGp : (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) p)) =
      (B.Cw.dB : X.L.K) • B.gramP hk' p := by
    rw [show pieceCup (lawsb) (rdW) p =
        adjoinWireMap (Wb) [] _ (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) p) from
      pieceCup_adjoinWire_map (Ib).laws (Wb) (hWb) ((Ib).datum.smReader (Ib).laws) p]
    exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb)
      (WholeLifts.obimod_pieceCup (fun a => (Ib).datum.obimod_smReader (Ib).laws a) p)).trans
        (B.gram_spec hk' p).2.2.1
  have hGq : (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) p))) =
      (B.Cw.dB : X.L.K) • B.gramQ hk' p := by
    have hκ := WholeLifts.obimod_pieceCap (fun a => (Ib).datum.obimod_smReader (Ib).laws a) p
    rw [show pieceCap (lawsb) (rdW) p =
        adjoinWireMap (Wb) _ [] (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) p) from
      pieceCap_adjoinWire_map (Ib).laws (Wb) (hWb) ((Ib).datum.smReader (Ib).laws) p]
    erw [← adjoinWire_map_oadj (Ib).laws (hWb)]
    exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb) (obimod_oadj (Ib).laws hκ)).trans (B.gram_spec hk' p).2.2.2
  have hpaI : (Rb).IsCentralIdem ((Rb).prod ((Rb).prod e c₀) (B.gramP hk' p)) :=
    prod_central_idem (lawsb) hdI (B.gram_spec hk' p).1
  have hp : ∀ a : Fin 1, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (base := fun _ : Fin 1 => baseW p)
        (fun i => ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) i)) a)) =
      (B.Cw.dB : (Ib).L.K) • (Rb).prod ((Rb).prod e c₀) (B.gramP hk' p) := fun a => by
    have e1 : pieceCup (lawsb) (base := fun _ : Fin 1 => baseW p)
        (fun i => ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) i)) a =
        ocut (Rb) ((Rb).prod e c₀) (pieceCup (lawsb) (rdW) p) := by
      show ocomp (lawsb) (otensor (lawsb) (ocut (Rb) ((Rb).prod e c₀) (rdW p)) (oid (lawsb) [(Rb).dual (baseW p)]))
        (ocup (lawsb) (baseW p)) = _
      erw [otensor_ocut_left (lawsb) hdC, ← ocut_ocomp]
      rfl
    erw [e1, gramValue_ocut hdC hds hdd (WholeLifts.obimod_pieceCup hrdb p), hGp, (Rb).prod_smul_right]
    rfl
  have hq : ∀ a : Fin 1, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (oadj (lawsb) (pieceCap (lawsb) (base := fun _ : Fin 1 => baseW p) (fun _ : Fin 1 => rdW p) a))) =
      (B.Cw.dB : X.L.K) • B.gramQ hk' p := fun _ => hGq
  have hle : ∀ a : Fin 1, (Rb).prod ((Rb).prod ((Rb).prod e c₀) (B.gramP hk' p))
      ((WireCell.lifts B.Cw).inc ((((EXs).cut ((Rb).prod e c₀)).toLocalActions).ty a)) =
      (Rb).prod ((Rb).prod e c₀) (B.gramP hk' p) := fun a => by
    have hinc : (Rb).prod ((Rb).prod e c₀) ((WireCell.lifts B.Cw).inc
        ((((EXs).cut ((Rb).prod e c₀)).toLocalActions).ty a)) = (Rb).prod e c₀ :=
      RecordDatum.RecordVacua.prod_inc_cornerTy hlv1
        (FrobNewCodes.Placement.prod_inc_of_below (B.prod_inc_cornerType hc) hdc₀) a
    exact RecordDatum.prod_prod_of_prod_eq (lawsb) (B.gram_spec hk' p).1.1 hinc
  obtain ⟨hChL, hr2⟩ := RecordDatum.WholeLifts.LocalActions.charts_laws_of_uncut_cap hW hsnake hbends hrdb1 hri1 hra1
    hdC hdd hΛ hpowΛ (fun a => rfl) (fun a => hpaI.2) (fun a => (B.gram_spec hk' p).2.1.1)
    (fun a => (B.gram_spec hk' p).2.1.2) hp hq
    (fun a => WireCell.trace_ocut_proj_of_le B.hC hsnake hbends _ hpaI.1 (hle a))
  have hRd : (WireCell.lifts B.Cw).ReaderLaws (base := fun _ : Fin 1 => baseW p)
      (fun i => ocut (Rb) ((Rb).prod e c₀) ((fun _ : Fin 1 => rdW p) i)) :=
    RecordVacua.wholeLifts_readerLaws B.hY _ hrdbc hrdc
  have hkS : (WireCell.lifts B.Cw).Scalar k :=
    FrobNewCodes.Placement.bendAdjoin_lifts_scalar_of_avail R' Np cell.xfer cell.roots C cell.conj cell.keep X E rd
      hP B.hC B.Fl hw B.hreal hkA
  refine ⟨⟨_, (LocalCharts.capGram_eq hW hrdbc 0).1, hChL.rightSupp_idem 0, hr2 0⟩, ?_⟩
  obtain ⟨h, hh, -, hhh, heq⟩ := LocalCharts.exists_rcut_reader_eq_ocut hChL hW hsnake hRd hrdbc 0 hkS hkk
  exact ⟨h, hh.1, hhh, heq⟩

include Np rd hδ in
/-- **The transport from the right at a slot piece** (Lemma 15.17, steps 1–4): for a minimal
available `k` with `(c₀ Θ) k ≠ 0` there is a minimal available `e` with `e Θ k = Θ k` and `e (c₀ Θ) = (c₀ Θ) k`, given
the data of the piece at the candidates `e c₀` of the minimal available `e`. -/
theorem BentCellPremises.slotTransport_right (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces)
    (hS : ∀ e, RecordDatum.MinimalAvail (Rb) (AvB) e → B.SlotPartsAt hc ((Rb).prod e c₀) p)
    {k : (Rb).Reg → (Ib).L.K} (hk : RecordDatum.MinimalAvail (Rb) (AvB) k)
    (hlive : rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) ≠ 0) :
    ∃ e, RecordDatum.MinimalAvail (Rb) (AvB) e ∧
      ocut (Rb) e (rcut (lawsb) k (rdW p)) = rcut (lawsb) k (rdW p) ∧
      ocut (Rb) e (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) := by
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcup_r := Np.bendAdjoin_realized_ocup R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcapR := Np.bendAdjoin_realized_ocap R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hΘR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false
    hwire p
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  have hc₀c : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hpass : ocut (Rb) c₀ (rdW p) = rcut (lawsb) c₀ (rdW p) :=
    ocut_eq_rcut_of_letterCentralOn hc.1.1 (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨_, rfl⟩) (rdW p)
      (hrdb p)
  obtain ⟨hkc, hkk⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hk.1
  have hkAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (k a)) := hk.1.2.2.resolve_left fun h =>
    hk.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  have hlive' : rcut (lawsb) k (rdW p) ≠ 0 := fun h0 =>
    hlive ((rcut_ocut (lawsb) hc₀C k (rdW p)).trans ((congrArg (ocut (Rb) c₀) h0).trans (ocut_zero _)))
  obtain ⟨e, heM, hsuppE⟩ := FrobNewCodes.Placement.bendAdjoin_transport_support R' Np cell.xfer cell.roots C cell.conj
    cell.keep X E rd hP hcup_r finite hsnake (hrdb p) hΘR hkc hkAct hlive'
  obtain ⟨⟨β, hg⟩, μ, hg'⟩ := FrobNewCodes.Placement.bendAdjoin_transport_scalars R' Np cell.xfer cell.roots C
    cell.conj cell.keep X E rd hP hcapR finite hsnake hbends (hrdb p) (hri p) (hra p) hΘR hk heM.1
  obtain ⟨hec, hee⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
  obtain ⟨h1, h2⟩ := transport_from_one_live_chart hsnake hbends (hrdb p) (hri p) (hra p) hec hee heM.2.1 hkc hkk
    hc₀C hc₀c hpass hlive hsuppE hg hg'
    (B.slotChart rd hδ hav hsupp hc hw p heM.1 heM.2.1 (hS e heM) hk.1)
  exact ⟨e, heM, h1, h2⟩

include Np rd hδ in
/-- **The transport from the left at a slot piece** (Lemma 15.17, the inverse bijection; step 4 through the mate):
for a minimal available `h` with `h (c₀ Θ) ≠ 0` there is a minimal available `k` with `h (c₀ Θ) = (c₀ Θ) k`, given the
data of the piece at the candidates `e c₀`. The mate `Θ^∨ h` of `h Θ` has a minimal available `k` below its left
support with the kill law, and passed traces multiples of `L_h`; the chart at `h c₀` gives through the mates the local
equation, so `k Θ^∨ h = Θ^∨ h` (`global_of_local_right_cut`), i.e. `h Θ k = h Θ`. The transport from the right at `k`
gives `e (c₀ Θ) = (c₀ Θ) k`, and `h e ≠ 0` forces `e = h`. -/
theorem BentCellPremises.slotTransport_left (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces)
    (hS : ∀ e, RecordDatum.MinimalAvail (Rb) (AvB) e → B.SlotPartsAt hc ((Rb).prod e c₀) p)
    {h : (Rb).Reg → (Ib).L.K} (hh : RecordDatum.MinimalAvail (Rb) (AvB) h)
    (hlive : ocut (Rb) h (ocut (Rb) c₀ (rdW p)) ≠ 0) :
    ∃ k, RecordDatum.MinimalAvail (Rb) (AvB) k ∧
      ocut (Rb) h (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcup_r := Np.bendAdjoin_realized_ocup R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcapR := Np.bendAdjoin_realized_ocap R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  have hc₀c : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  obtain ⟨hhc, hhh⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hh.1
  have hhAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (h a)) := hh.1.2.2.resolve_left fun h0 =>
    hh.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h0 i).trans (map_zero _).symm))
  -- the dual piece, read by the mate
  have hpI := X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs (Eb).readerL
  have hposI : ∀ a, 0 < (Ib).datum.readerCount a := (Eb).readerCount_pos hk'
  have hb := RecordDatum.wemb_smBase_smDualPiece (W := Wb) hposI hpI.1 p
  have hq := RecordDatum.wireSmReader_smDualPiece (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
    (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) hpI hposI p
  have hΘqR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp
    false hwire ((Ib).datum.smDualPiece hpI.1 p)
  -- `V = Θ^∨ h` is the mate of `h Θ`
  have hA2 : rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) =
      ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter (lawsb) (baseW p) (ocut (Rb) h (rdW p))) := by
    erw [hq]
    exact RecordDatum.rcut_mate_cast hb (hrdb p) hhc
  have hhΘ : ocut (Rb) h (rdW p) ≠ 0 := fun h0 => hlive (by
    erw [RecordDatum.ocut_ocut_comm (lawsb) hhc, h0, ocut_zero])
  have hV0 : rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) ≠ 0 :=
    (RecordDatum.ocut_ne_zero_mate_iff (laws := lawsb) hsnake hb (hrdb p) hq hhc).mp hhΘ
  obtain ⟨k, hkM, hkill⟩ := FrobNewCodes.Placement.bendAdjoin_transport_support R' Np cell.xfer cell.roots C cell.conj
    cell.keep X E rd hP hcup_r finite hsnake (hrdb _) hΘqR hhc hhAct hV0
  obtain ⟨⟨β, hg⟩, μ, hg'⟩ := FrobNewCodes.Placement.bendAdjoin_transport_scalars R' Np cell.xfer cell.roots C
    cell.conj cell.keep X E rd hP hcapR finite hsnake hbends (hrdb _) (hri _) (hra _) hΘqR hh hkM.1
  obtain ⟨hkc, hkk⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hkM.1
  have hhA : (Rb).OBimod (lawsb) (ocut (Rb) h (rdW p)) := obimod_ocut hhc (hrdb p)
  -- `V c₀` is the mate of `d Θ` with `d = h c₀`
  have hA3 : rcut (lawsb) c₀ (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p))) =
      ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter (lawsb) (baseW p) (ocut (Rb) ((Rb).prod h c₀) (rdW p))) := by
    erw [rcut_rcut hhc hc₀C, hq]
    exact RecordDatum.rcut_mate_cast hb (hrdb p) (prod_central_idem (lawsb) ⟨hhc, hhh⟩ ⟨hc₀C, hc₀c⟩).1
  have hdA : (Rb).OBimod (lawsb) (ocut (Rb) ((Rb).prod h c₀) (rdW p)) :=
    obimod_ocut (prod_central_idem (lawsb) ⟨hhc, hhh⟩ ⟨hc₀C, hc₀c⟩).1 (hrdb p)
  have hVi : ocomp (lawsb) (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)))
      (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p))) =
      rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) := rcut_idem_of_idem (hrdb _) (hri _) hhc hhh
  have hVa : oadj (lawsb) (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p))) =
      rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) := by
    erw [oadj_rcut hhc _ (hrdb _).2.2, star_eq_of_centralIdem (lawsb) hhc hhh, hra]
  have hfix := global_of_local_right_cut hsnake hbends (obimod_rcut hhc (hrdb _)) hVi hVa hkc hkk hc₀C hc₀c
    (fun h0 => hkM.2.1 (hkill k hkc hkk hkk h0))
    ((RecordDatum.ocut_ne_zero_mate_iff (laws := lawsb) hsnake hb hhA hA2 hc₀C).mp (by
      erw [RecordDatum.ocut_ocut_comm (lawsb) hc₀C]
      exact hlive)) hg hg' (by
      intro hn
      have hn' := (RecordDatum.rcut_ne_zero_mate_iff (laws := lawsb) hsnake hb hdA hA3 hkc).mpr hn
      have hd0 : ocut (Rb) ((Rb).prod h c₀) (rdW p) ≠ 0 := fun h0 => hn' (by rw [h0, rcut_zero_right])
      obtain ⟨-, h', hh'c, hh'h, heq⟩ := B.slotChart rd hδ hav hsupp hc hw p hh.1 hh.2.1 (hS h hh) hkM.1 hd0
      exact ⟨h', hh'c, hh'h,
        (RecordDatum.ocut_eq_rcut_mate_iff (laws := lawsb) hsnake hb hdA hA3 hh'c hkc).mp heq.symm⟩)
  -- so `h Θ k = h Θ`
  have hfix' : rcut (lawsb) k (ocut (Rb) h (rdW p)) = ocut (Rb) h (rdW p) :=
    (RecordDatum.rcut_eq_self_mate_iff (laws := lawsb) hsnake hb hhA hA2 hkc).mpr hfix
  have hcomm : rcut (lawsb) k (ocut (Rb) h (ocut (Rb) c₀ (rdW p))) = ocut (Rb) h (ocut (Rb) c₀ (rdW p)) := by
    erw [RecordDatum.ocut_ocut_comm (lawsb) hhc, rcut_ocut (lawsb) hc₀C, hfix']
  have hl2 : rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) ≠ 0 := fun h0 => hlive
    (hcomm.symm.trans ((rcut_ocut (lawsb) hhc k _).trans ((congrArg (ocut (Rb) h) h0).trans (ocut_zero _))))
  obtain ⟨e, heM, -, heq⟩ := B.slotTransport_right rd hδ hav hsupp hc hw p hS hkM hl2
  obtain ⟨hec, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
  have hhe : h = e := RecordDatum.MinimalAvail.eq_of_prod_ne_zero (lawsb)
    (fun z hz => FrobNewCodes.Placement.bendAvail_centralIdem hz)
    (fun x y hx hy => FrobNewCodes.Placement.bendAvail_prod hx hy) hh heM (by
      intro h0
      exact hlive (hcomm.symm.trans ((rcut_ocut (lawsb) hhc k _).trans ((congrArg (ocut (Rb) h) heq.symm).trans
        ((ocut_ocut (lawsb) h e _).trans ((congrArg (fun z => ocut (Rb) z (ocut (Rb) c₀ (rdW p))) h0).trans
          (ocut_zero_left _)))))))
  refine ⟨k, hkM, ?_⟩
  rw [hhe]
  exact heq

include Np rd hδ in
/-- **Every minimal available projection transports in both directions through every piece cut by the corner**
(Lemma 15.17: minimal available projections under the two supports correspond bijectively by `h Y = Y k`;
Lemma 15.23): at an atom `c₀` of the scalars passing the embedded letters, given the data of the slot pieces at the
candidates `e c₀`, for every minimal available `h` and every piece, a live left cut `h (c₀ Θ)` is `(c₀ Θ) k` and a live
right cut `(c₀ Θ) h` is `e (c₀ Θ)` for minimal available `k`, `e`. At a slot piece these are the transports from the
left and the right; a genuine dual piece is read by the mate of the reader of its slot piece, and the mate exchanges
the two forms. -/
theorem BentCellPremises.rootTransports (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hS : ∀ e, RecordDatum.MinimalAvail (Rb) (AvB) e → ∀ (b : Fin (Ib).datum.letters)
      (j : Fin ((Ib).datum.readerCount b)), B.SlotPartsAt hc ((Rb).prod e c₀) ((Ib).datum.smPieceAt b (some j)))
    {h : (Rb).Reg → (Ib).L.K} (hh : RecordDatum.MinimalAvail (Rb) (AvB) h) (p : Fin (Ib).datum.slotMatePieces) :
    (ocut (Rb) h (ocut (Rb) c₀ (rdW p)) ≠ 0 → ∃ k, RecordDatum.MinimalAvail (Rb) (AvB) k ∧
      ocut (Rb) h (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) k (ocut (Rb) c₀ (rdW p))) ∧
    (rcut (lawsb) h (ocut (Rb) c₀ (rdW p)) ≠ 0 → ∃ e, RecordDatum.MinimalAvail (Rb) (AvB) e ∧
      ocut (Rb) e (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) h (ocut (Rb) c₀ (rdW p))) := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hposI : ∀ a, 0 < (Ib).datum.readerCount a := (Eb).readerCount_pos hk'
  rcases (Ib).datum.smPiece_cases hposI p with ⟨b, j, rfl⟩ | ⟨b, j, rfl⟩
  · exact ⟨fun hl => B.slotTransport_left rd hδ hav hsupp hc hw _ (fun e he => hS e he b j) hh hl,
      fun hr => (B.slotTransport_right rd hδ hav hsupp hc hw _ (fun e he => hS e he b j) hh hr).elim
        fun e he => ⟨e, he.1, he.2.2⟩⟩
  · have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
    have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
    have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
    obtain ⟨hhc, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hh.1
    have hpI := X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs (Eb).readerL
    have hdual : (Ib).datum.smDualPiece hpI.1 ((Ib).datum.smPieceAt b (some j)) = (Ib).datum.smMateAt b j :=
      dualOfMates_pieceAt (Ib).datum.smBase_pieceAt (Ib).datum.smPieceAt_injective hpI.1 b j
    have key : ∀ q, (Ib).datum.smDualPiece hpI.1 ((Ib).datum.smPieceAt b (some j)) = q →
        ∃ hb : baseW q = (Rb).dual (baseW ((Ib).datum.smPieceAt b (some j))),
          ocut (Rb) c₀ (rdW q) = ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
            (mateLetter (lawsb) (baseW ((Ib).datum.smPieceAt b (some j)))
              (ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))))) := by
      intro q hq
      subst hq
      have hb := RecordDatum.wemb_smBase_smDualPiece (W := Wb) hposI hpI.1 ((Ib).datum.smPieceAt b (some j))
      have hq := RecordDatum.wireSmReader_smDualPiece (Ib).laws (hWb)
        (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
          (Eb).readerL) hpI hposI ((Ib).datum.smPieceAt b (some j))
      refine ⟨hb, ?_⟩
      erw [hq]
      refine RecordDatum.ocut_mate_cast hb (hrdb _) hc₀C ?_
      exact ocut_eq_rcut_of_letterCentralOn hc.1.1 (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact ⟨_, hb⟩) _ (obimod_mateLetter (hrdb _))
    obtain ⟨hb, hA'⟩ := key _ hdual
    have hA : (Rb).OBimod (lawsb) (ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j)))) :=
      obimod_ocut hc₀C (hrdb _)
    refine ⟨fun hl => ?_, fun hr => ?_⟩
    · have hr0 := (RecordDatum.rcut_ne_zero_mate_iff (laws := lawsb) hsnake hb hA hA' hhc).mpr hl
      obtain ⟨e, heM, -, heq⟩ := B.slotTransport_right rd hδ hav hsupp hc hw _ (fun e he => hS e he b j) hh hr0
      obtain ⟨hec, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
      exact ⟨e, heM, (RecordDatum.ocut_eq_rcut_mate_iff (laws := lawsb) hsnake hb hA hA' hec hhc).mp heq⟩
    · have hl0 := (RecordDatum.ocut_ne_zero_mate_iff (laws := lawsb) hsnake hb hA hA' hhc).mpr hr
      obtain ⟨k, hkM, heq⟩ := B.slotTransport_left rd hδ hav hsupp hc hw _ (fun e he => hS e he b j) hh hl0
      obtain ⟨hkc, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hkM.1
      exact ⟨k, hkM, (RecordDatum.ocut_eq_rcut_mate_iff (laws := lawsb) hsnake hb hA hA' hhc hkc).mp heq⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
