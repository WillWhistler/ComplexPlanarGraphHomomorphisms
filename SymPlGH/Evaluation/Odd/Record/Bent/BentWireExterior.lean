module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireSource
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCutsAt
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedExterior
public import SymPlGH.Evaluation.Odd.Record.Bent.BentAdjoinFrame
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The exterior actions at a corner of the bend datum with the wire

Section 13 and Lemmas 15.16, 15.17, 15.18 and 15.19.

At the bend datum with the wire of the left shore, a host of four pairs `[V^∨, V]` whose letters are read on words of
wire letters (`RecordVacua.FusedLetters`) acts on the pieces over the embedded letters (the fused letters, read on
`[V^∨, V]` or `[V, V^∨]`) by the turned fused pair actions of its two blocks, each passing the letter and acting on it
(`RecordVacua.turnedFusedLact`, `RecordVacua.turnedFusedRact`), the type of each piece chosen at the corner `c₀`
(`Placement.bentExterior`). The embedded letters are read on fused pair words (`wireFl_fused`). The actions are
realized physically with their adjoints at the bend frame (`Placement.ophys_bentExterior_lact`,
`ophys_bentExterior_ract`, through `Placement.ophys_wireφ_bendWire`), the right action lands in the reader
(`bentExterior_ract_reader`), the corner lies below the incidences of the types (`prod_inc_bentExterior`), and the
cut actions are lawful from carriers at the live pieces (`Placement.bentExterior_cut_laws`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ResolvedChargedData

without_info_trees
variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

end ResolvedChargedData

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame

without_info_trees
variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement


without_info_trees
open scoped RNatCell.Notation.Eb

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rwb" => ResolvedChargedData.bendWireDatum X (E) false

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws (E) false

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws (E) false

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PFB" => Np.bendWirePhysFrame R' xfer roots C conj keep X E false

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "wW" => (RecordDatum.wire (R := X.fusedDatum (E)) : Fin (Rwb).letters)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "dW" => ((Rwb).dual wW : Fin (Rwb).letters)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HW" => [dW, (Rwb).dual dW, dW, (Rwb).dual dW, dW, (Rwb).dual dW, dW, (Rwb).dual dW]

without_info_trees
open scoped RNatCell.Notation.Ib

without_info_trees
open scoped RNatCell.Notation.Wb

without_info_trees
open scoped RNatCell.Notation.hWb

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rg" => (Ib).datum.adjoinWire (Wb)

without_info_trees
open scoped RNatCell.Notation.lawsg

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PFG" => Np.bendAdjoinPhysFrame R' xfer roots C conj keep X E false

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "wWg" => (RecordDatum.wire (R := X.fusedDatum (E)) : Fin (Rg).letters)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "dWg" => ((Rg).dual wWg : Fin (Rg).letters)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HWg" => [dWg, (Rg).dual dWg, dWg, (Rg).dual dWg, dWg, (Rg).dual dWg, dWg, (Rg).dual dWg]

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pf" a:max => (⟨[RecordDatum.fusedX (Rg) dWg (Fl.side dWg (base := baseM) a),
  RecordDatum.fusedY (Rg) dWg (Fl.side dWg (base := baseM) a)]⟩ : RecordDatum.WordCat (lawsg))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "κf" c:max => fun Y : RecordDatum.WordCat (lawsg) =>
  Chains.unitLeft (RecordDatum.wordCentral (lawsg) (hzl c).1) Y

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "tyC" => Cw.vacua.cornerTy rdM c₀ tyN t

without_info_trees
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
  (hX : X.SupportRecord pair)
  (hwire : ∀ d : Degree period,
    d = ExpansionTable.pairDegV period false ∨ d = -ExpansionTable.pairDegV period false →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period false d))) (Charged.dletter period false d)
      (S.rd (Charged.chargeOf period (Charged.dletter period false d))).proj)

/-- **The exterior actions at a corner of the bend datum** (Lemmas 15.17 and 15.18): the turned
fused pair actions of a host of four pairs `[V^∨, V]` on the pieces, its blocks passing and acting on the letters by
`bp`, read on the fused pair words of their letters, the type of each piece the given one when it is live at the
corner `c₀` and `t` when it is dead there; the contractions at the scale `ξ`. -/
def bentExterior {Cw : RecordDatum.WireCell (lawsg)} (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HWg)
    (bp : Cw.vacua.BlockLetterActs dWg) (ξ : X.L.K)
    {p' : ℕ} {baseM : Fin p' → Fin (Rg).letters} (rdM : (Rg).PieceReaders baseM)
    (hfl : ∀ a, Fl.fl (baseM a) = [(Rg).dual dWg, dWg] ∨ Fl.fl (baseM a) = [dWg, (Rg).dual dWg])
    (c₀ : (Rg).Reg → X.L.K) (tyN : Fin p' → Cw.vacua.WT) (t : Cw.vacua.WT) : Cw.vacua.ExteriorActions rdM :=
  RecordDatum.RecordVacua.ExteriorActions.turnedFusedPairs Cw.vacua bp ξ (fun _ => hH) rdM
    (Cw.vacua.cornerTy rdM c₀ tyN t) (Fl.side dWg) (Fl.pieceφ dWg hfl)

without_info_trees
variable {Np R' X E} {Cw : RecordDatum.WireCell (lawsg)} {Fl : Cw.vacua.FusedLetters} {hH : Cw.host = HWg}
  {bp : Cw.vacua.BlockLetterActs dWg} {ξ : X.L.K}
  {p' : ℕ} {baseM : Fin p' → Fin (Rg).letters} {rdM : (Rg).PieceReaders baseM}
  {hfl : ∀ a, Fl.fl (baseM a) = [(Rg).dual dWg, dWg] ∨ Fl.fl (baseM a) = [dWg, (Rg).dual dWg]}
  {c₀ : (Rg).Reg → X.L.K} {tyN : Fin p' → Cw.vacua.WT} {t : Cw.vacua.WT}

/-- **The corner lies below the incidences of the types of the pieces** (Lemma 15.17): those of the given types at the
live pieces and that of `t`. -/
theorem prod_inc_bentExterior
    (hlive : ∀ a, RecordDatum.ocut (Rg) c₀ (rdM a) ≠ 0 → (Rg).prod c₀ (Cw.vacua.wholeLifts.inc (tyN a)) = c₀)
    (ht : (Rg).prod c₀ (Cw.vacua.wholeLifts.inc t) = c₀) (a : Fin p') :
    (Rg).prod c₀ (Cw.vacua.wholeLifts.inc ((bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t).ty a)) = c₀ :=
  RecordDatum.RecordVacua.prod_inc_cornerTy hlive ht a

/-- **The right exterior action lands in the reader** when the readers are idempotent. -/
theorem bentExterior_ract_reader (hri : ∀ a, RecordDatum.ocomp (lawsg) (rdM a) (rdM a) = rdM a) (a : Fin p') :
    RecordDatum.ocomp (lawsg) (rdM a) ((bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t).ract a) =
      (bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t).ract a :=
  RecordDatum.RecordVacua.ExteriorActions.ofPairs_ract_reader hri a

without_info_trees
variable {CL : RecordCodeLegs (Rg) (lawsg) (Rg).slotWidth} (Cl : PhysicalClosure (PFG) (lawsg) CL)
  (hPV : Cw.vacua.PhysVacua (PFG)) (hcap : OPhys (lawsg) (PFG) (RecordDatum.ocap (lawsg) wWg))
  (hcap' : OPhys (lawsg) (PFG) (RecordDatum.ocap (lawsg) ((Rg).dual wWg))) (hrd : ∀ a, OPhys (lawsg) (PFG) (rdM a))
  (hFφ : ∀ c, OPhys (lawsg) (PFG) (Fl.φ c)) (hbp_p : bp.Phys (PFG)) (hξ : ξ ≠ 0)
include Cl hPV hcap hcap' hrd hFφ hbp_p hξ

/-- **The left exterior action is realized physically with its adjoint** at the bend frame Lemma 17.24. -/
theorem ophys_bentExterior_lact (a : Fin p') :
    OPhys (lawsg) (PFG) ((bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t).lact a) :=
  OPhys.ofPairs_lact Cl a (hrd a) (OPhys.pieceφ hfl a (hFφ _))
    (OPhys.turnedFusedLact Cl hPV hbp_p hξ _ _ hH _)

/-- **The right exterior action is realized physically with its adjoint** at the bend frame Lemma 17.24. -/
theorem ophys_bentExterior_ract (a : Fin p') :
    OPhys (lawsg) (PFG) ((bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t).ract a) :=
  OPhys.ofPairs_ract Cl a (hrd a) (OPhys.pieceφ hfl a (hFφ _))
    (OPhys.turnedFusedRact Cl hPV hbp_p hξ _ _ hH _)

omit Cl hPV hcap hcap' hrd hFφ hbp_p hξ

/-- **The cut exterior actions at the corner are lawful** (Lemmas 15.16 and 15.17): at a corner passing the
projections of the vacua and lying below the incidences of the chosen types, with lawful passages of the blocks, when
every piece live at the corner has carriers at positions summing to a central idempotent `w` above the corner and
passing every letter, read by its turned fused pair actions, of which its cut reader carried to the pair is a carrier
map. -/
theorem bentExterior_cut_laws (hC : Cw.Laws) (hbp : bp.Obimod) (hbpw : ∀ w, bp.Passes w) (hc : (Rg).IsCentral c₀)
    (hcV : ∀ v, RecordDatum.ocut (Rg) c₀ (Cw.vacua.e v) = RecordDatum.rcut (lawsg) c₀ (Cw.vacua.e v))
    (hc₀ : (Rg).prod c₀ c₀ = c₀) (hrdb : ∀ a, (Rg).OBimod (lawsg) (rdM a))
    (hri : ∀ a, RecordDatum.ocomp (lawsg) (rdM a) (rdM a) = rdM a) (hrdV : Cw.vacua.Readers rdM)
    (hinc : ∀ a, (Rg).prod c₀ (Cw.vacua.wholeLifts.inc (tyC a)) = c₀)
    {ι : Type} [Fintype ι] {z : ι → (Rg).Reg → X.L.K}
    (hzl : ∀ c, (Rg).LetterCentral (lawsg) (z c)) (hzz : ∀ c, (Rg).prod (z c) (z c) = z c)
    {w : (Rg).Reg → X.L.K} (hw : (Rg).LetterCentral (lawsg) w) (hww : (Rg).prod w w = w)
    (hsum : ∑ c, z c = w) (hzw : ∀ c, (Rg).prod (z c) w = z c) (hcw : (Rg).prod w c₀ = c₀)
    (K : ι → ∀ a, PairCarrier (Pf a)) (ρL : ∀ c a, Cw.vacua.rH (tyC a).1 ⟶ (K c a).BL)
    (ρR : ∀ c a, Cw.vacua.rH (tyC a).1 ⟶ (K c a).BR)
    (hlive : ∀ a, RecordDatum.ocut (Rg) c₀ (rdM a) ≠ 0 →
      (∀ c, (K c a).LawsAt (κf c)) ∧
      (∀ c, (K c a).Reads (κf c)
        (RecordDatum.wordRd (lawsg) (Cw.vacua.turnedFusedLact bp ξ (tyC a).1 (tyC a).2.1 hH
          (Fl.side dWg (base := baseM) a)))
        (RecordDatum.wordRd (lawsg) (Cw.vacua.turnedFusedRact bp ξ (tyC a).1 (tyC a).2.2.1 hH
          (Fl.side dWg (base := baseM) a)))
        (RecordDatum.RecordVacua.ExteriorActions.rMop Cw.vacua (tyC a).1 (tyC a).2.1)
        (RecordDatum.RecordVacua.ExteriorActions.rMop Cw.vacua (tyC a).1 (tyC a).2.2.1)
        (Cw.vacua.rU (tyC a).1 ≫ Cw.vacua.rQ (tyC a).1 (tyC a).2.1)
        (Cw.vacua.rU (tyC a).1 ≫ Cw.vacua.rQ (tyC a).1 (tyC a).2.2.1)
        (Cw.vacua.rQ (tyC a).1 (tyC a).2.1) (Cw.vacua.rQ (tyC a).1 (tyC a).2.2.1) (ρL c a) (ρR c a)) ∧
      ∀ c, (K c a).ReaderMap (κf c)
        (RecordDatum.wordRd (lawsg) (RecordDatum.oadj (lawsg) (Fl.pieceφ dWg hfl a)) ≫
          RecordDatum.wordRd (lawsg) (RecordDatum.ocut (Rg) c₀ (rdM a)) ≫
            RecordDatum.wordRd (lawsg) (Fl.pieceφ dWg hfl a))) :
    ((bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t).cut c₀).Laws :=
  RecordDatum.RecordVacua.ExteriorActions.turnedFused_cut_laws_at (X := Cw.vacua) (d := dWg) (B := bp) (ξ := ξ)
    (hH := fun _ => hH) (ty := tyC)
    (s := Fl.side dWg) (φf := Fl.pieceφ dWg hfl) (RecordDatum.WireCell.record_laws hC) hC.cupCap hbp hbpw rdM hc hcV hc₀
    hrdb hri hrdV hinc (RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ hfl)
    (RecordDatum.RecordVacua.FusedLetters.pieceφ_iso hfl)
    (fun a w => RecordDatum.RecordVacua.FusedLetters.vpasses_pieceφ (RecordDatum.WireCell.record_laws hC) hfl a w)
    hzl hzz hw hww hsum hzw hcw K ρL ρR hlive

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
