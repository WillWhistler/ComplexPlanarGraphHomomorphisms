module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapFrameBentClass

/-!
# The pairing programs of the cap tests at every atom below a class corner

The programs that decide the pairings of the window densities at a class corner `c`
(`exists_capFramePairing` at `e₀ = c`) are correct at every pair of atoms below `c`, not only below
the cut `h c` by the root (`pairsAtAll_ofTable`). So the tests of the cap tests at every class
corner of the route have pairing programs correct at all atoms below the class corner
(`EntryRouteClassInputs.CapClassCornerTestsAll`, `RNatCell.BentCellPremises.capClassCornerTestsAll`).
This is what the second test of Lemma 15.23 needs at a pair of cuts carried below the corner by a
slot move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open Bend (readAll)
open SymPlGH.Even.Record (pointReaders)
open PhysicalFrame

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

section Parts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The pairing programs of a class part are correct at every pair of atoms below its corner.** -/
def RNatCapClassPart.PairsAtAll {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    {Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)} {hW : Wh.Laws}
    {Q : Fin (I.datum.adjoinWire W).signature.coupons → Prop} (B : RNatCapClassPart I W hWl Wh hW Q) : Prop :=
  ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
    ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (j : ℕ), j < (I.datum.adjoinWire W).capCount c' →
      (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (j + 1) = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ' (j + 1) = 1 → ∀ a a' k : AtomsBelow Wh B.c,
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
        ((I.datum.adjoinWire W).cutStart a.1.1 s) (j + 1)) →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ'
        ((I.datum.adjoinWire W).cutStart a'.1.1 s) (j + 1)) →
      trmBelow B.hL.hclose a (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
        (Expr.comp (readAll t) c') ℓ j) = some k →
      trmBelow B.hL.hclose a' (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
        (Expr.comp (readAll t) c') ℓ' j) = some k →
      B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ.2.1)
          (Expr.comp (readAll t) c') ℓ j =
        B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ'.2.1)
          (Expr.comp (readAll t) c') ℓ' j →
      (((B.qp a a' k).run ((j, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code B.hr _ ℓ)),
          Expr.encode I.code B.hr _ ℓ') = true) ↔
        ∑ s, ∑ s', star (windowDensityC (S := B.V.pieceAlphabet) B.V.blockCoeff
            (B.pairAt a k (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
              (Expr.comp (readAll t) c') ℓ j) (Expr.comp (readAll t) c') ℓ j) (capWindowPos _ ℓ j)
            (B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s') *
          windowDensityC (S := B.V.pieceAlphabet) B.V.blockCoeff
            (B.pairAt a' k (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
              (Expr.comp (readAll t) c') ℓ' j) (Expr.comp (readAll t) c') ℓ' j) (capWindowPos _ ℓ' j)
            (B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s' ≠ 0)

/-- **The pairing programs of the tests from a table are correct at every pair of atoms below the
corner**: they are the programs of `exists_capFramePairing` at `e₀ = c`. -/
theorem pairsAtAll_ofTable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBasePass I W hWl) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends')
    {ρT : ∀ e : B.Wh.Atom, B.Wh.AtomReading B.Ch.ty B.V.spin B.V.parity e}
    (hρT : ∀ e : B.Wh.Atom, (I.datum.adjoinWire W).prod e.1 B.c = e.1 → (ρT e).Laws)
    {q : ℕ} {CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl) q}
    {X : LegGens (I.datum.adjoinWire W) q}
    (T : B.Wh.StoredTable CL X B.Ch B.V.spin (fun _ => B.V.parity) ρT
      (couponArityBound (I.datum.adjoinWire W).signature) (fun e => (I.datum.adjoinWire W).prod e.1 B.c = e.1))
    (hA : B.Wh.CarriesActual CL X B.Ch) (ι : Fin T.fitCount ≃ Fin B.V.blockCount)
    (hsites : ∀ b, B.V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, B.V.blockCoeff (ι b) = T.fitCoeff b)
    (hreachV : ∀ (a : Fin B.V.pieces) (e : B.Wh.Atom), (I.datum.adjoinWire W).prod e.1 B.c = e.1 →
      ocut (I.datum.adjoinWire W) e.1 (B.V.reader a) ≠ 0 → B.Wh.reach B.V.reader a e ≠ none)
    (hneu : ∀ (M : List (Fin B.V.pieces)) (t' : Expr (I.datum.adjoinWire W).signature [] (M.map B.V.base)),
      Bend.IsFlatTreeState t' → ∀ ℓ', B.Wh.NeutralMap (U := []) (B.Wh.bentTree B.Ch M t' ℓ'))
    (b₀ : Fin B.V.blockCount)
    (hslot : ∀ a ∈ Set.range B.V.base, ∀ i, (B.V.slotOf (B.pa a (some i)) : ℕ) = i.val)
    (proj : (I.datum.adjoinWire W).LetterProjections B.V.base) (pass : (I.datum.adjoinWire W).Passages B.V.base)
    (hfin : ∀ (e : B.Wh.Atom) (U U' : List (Fin B.V.pieces)),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := U')))).Finite) :
    (CapFrameTestsPass.ofTable B hs hb hp hρT T hA ι hsites hcoeff hreachV hneu b₀ hslot proj pass hfin).toClassPart.PairsAtAll := by
  unfold RNatCapClassPart.PairsAtAll
  intro w t c' hd ℓ ℓ' j hj h1 h2 h3 h4 a a' k hs₁ hs₂ hk hk' hw
  exact (exists_capFramePairing I.laws hWl (B.hL hs hb) (B.hL hs hb) hρT T hA ι hsites hcoeff (B.hlsupp hs)
    hreachV hneu b₀ B.hcS B.hcC B.hc_rd B.hcc B.hcc B.pieceAt B.pa B.hpa B.hpb hslot (proj := proj) (pass := pass)
    B.ha hp hfin I.code B.hr).choose_spec t c' hd ℓ ℓ' j hj h1 h2 h3 h4 a a' k a.2 a'.2 hs₁ hs₂ hk hk' hw

end Parts

namespace EntryRouteClassInputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
  (A : EntryRouteClassInputs I hatoms)

set_option hygiene false in
local notation "Wc" => WireCell.lifts A.C

set_option hygiene false in
local notation "hWc" => WireCell.lifts_laws A.hC

set_option hygiene false in
local notation "Kc" => A.corner c₀ hc₀ hζc₀ c h

/-- **The tests of the cap tests at the class corners with pairing programs correct below the
class corner.** -/
def CapClassCornerTestsAll (hs : I.datum.Snake) (hb : I.datum.StandardBends) : Prop :=
  ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) (hc₀ : ((Wc).scalarLetterAlgebra (hWc) (Set.range wemb)).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (c : (I.datum.adjoinWire A.W).Reg → I.L.K)
    (h : A.cls c₀ c) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (Wc).Atom, (Wc).AtomReading (Kc).Ch.ty ((Wc).dim ∘ (Kc).Ch.ty) par e)
    (hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c = e.1 → (ρT e).Laws)
    (T : (Wc).StoredTable (Kc).CL (Kc).X (Kc).Ch ((Wc).dim ∘ (Kc).Ch.ty) (fun _ => par) ρT
      (couponArityBound (I.datum.adjoinWire A.W).signature) fun e => (I.datum.adjoinWire A.W).prod e.1 c = e.1)
    (ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic),
    ∃ Tt : CapFrameTestsPass (A.capFrameBasePassAt hc₀ hζc₀ h par hρT T ha) hs hb, Tt.toClassPart.PairsAtAll

end EntryRouteClassInputs

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders} (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

set_option hygiene false in
local notation "Eb" => E

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL false)

set_option hygiene false in
local notation "WFPB" => Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "hsB" => X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL

set_option hygiene false in
local notation "hbB" => X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL

open EntryRouteClassInputs in
set_option maxHeartbeats 1400000 in
include rd hδ in
/-- **The tests of the cap tests at every class corner of the inputs of the route at the bend datum, with
pairing programs correct below the class corner** (Lemma 15.23): at the base data of a class corner (`capFrameBasePassAt`), the tests of
`CapFrameTestsPass.ofTable` with the identity numbering of the fitted blocks: the cut charts are the uncut charts, over
which the whole lifts are actual, cut by the class corner, which passes the slot readers (`carriesActual_of_cutPass`,
the middle cut fixing the lawful cut charts by `middleCut_chart_of_reader`); a live slot reader below the class corner
reaches an atom since its cut does (`WholeLifts.reach_ne_none_of_cutReaders`); the bent trees of the cut charts are
neutral (`BentCornerPartsMem.neutral`); the first fitting block; the pieces of the table at their slots
(`slotOf_wirePieceAt`); the zero projections and passages; and the readings of the stored blocks on finitely many rays
(`StoredTable.rays_finite_genDataAt`); the pairing programs are those of `pairsAtAll_ofTable`. -/
theorem BentCellPremises.capClassCornerTestsAll (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb)
    (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb) (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb)
    (hor : B.ClassOrth Mb)
    (hS : B.ClassScalar Mb) (hP : B.CornerPartsMem Mb)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    CapClassCornerTestsAll (B.capClassInputs rd hδ hav hsupp (hatoms := hatoms) hMb hV hT hcr hcl hcov hcovr hor hS hP hw)
      (hsB) (hbB) := by
  intro c₀ hc hζ c h par ρT hρT T ha
  have hF := (hP c₀ hc hζ).choose_spec.some.charts_facts rd hδ hav hsupp hMb hV h (hT c₀ c h)
  have hch := B.obimod_slotChartsAt rd hδ hav hsupp hc c ((hP c₀ hc hζ).choose c h)
  have hW := WireCell.lifts_laws B.hC
  have hcC : (Rb).IsCentral c := hMb.central c₀ c h
  have hcs : (Rb).star c = c := MemberLaws.star R' X E hMb h
  have hcc : (Rb).prod c c = c := hMb.idem c₀ c h
  have hsnake : (Rb).Snake := adjoinWire_snake (hsB) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hrdi : ∀ a, ocomp (lawsb) (wireSlotReader (Wb) (lawsb) a) (wireSlotReader (Wb) (lawsb) a) =
      wireSlotReader (Wb) (lawsb) a := fun a => RecordDatum.readerOfSlot_idem (lawsb) _
  have hrb : ∀ a, (Rb).OBimod (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c a) := obimod_cutReaders hcC hrdb
  have hri : ∀ a, ocomp (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c a) (wireCornerReaders (Ib) (Wb) (hWb) c a) =
      wireCornerReaders (Ib) (Wb) (hWb) c a := cutReaders_idem hcC hcc hrdb hrdi
  have hM := fun a => middleCut_chart_of_reader hcC (hcr c₀ c h) hcc hrdb a
    (by have h' := reader_chart hF.1 hrb hsnake hri a; rw [hF.2.2.2.2] at h'; exact h')
  have hA := carriesActual_of_cutPass (hc := hcC) (hcR := hcr c₀ c h) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
    (hrdadj := hrdadj) (hS c₀ c h).1 hF.2.2.2.1 hch hM hF.2.2.2.2
  have hneu := ((hP c₀ hc hζ).choose_spec.some.neutral rd hδ hav hsupp hMb hV h (hT c₀ c h) (hcr c₀ c h)
    (hS c₀ c h).1 hw).1
  have hreachV := WholeLifts.reach_ne_none_of_cutReaders (hS c₀ c h).1 hcs hcc (hcr c₀ c h) hF.2.2.1
  have hp : (Rb).PivotalBends' := adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
      (Eb).readerL)
    (X.fusedBendWire_capsSys (Eb).srt (Eb).rs (Eb).readerL false).1 (X.fusedBendWire_capsSys (Eb).srt (Eb).rs
        (Eb).readerL false).2
  have b₀ : Fin T.fitCount := Fin.natAdd T.count ⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩⟩
  let K := (B.capClassInputs rd hδ hav hsupp (hatoms := hatoms) hMb hV hT hcr hcl hcov hcovr hor hS hP hw).corner c₀
    hc hζ c h
  have hfin := T.rays_finite_genDataAt (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) K.hcl K.top K.finite K.hX
    K.hA hW hρT
  exact ⟨_, pairsAtAll_ofTable ((B.capClassInputs rd hδ hav hsupp (hatoms := hatoms) hMb hV hT hcr hcl hcov hcovr
    hor hS hP hw).capFrameBasePassAt hc hζ h par hρT T ha) (hsB) (hbB) hp hρT T hA (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) hreachV hneu b₀ (slotOf_wirePieceAt (Wb) (lawsb) _ _ par _ _ _ _) (fun _ => 0) (fun _ _ => 0) hfin⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
