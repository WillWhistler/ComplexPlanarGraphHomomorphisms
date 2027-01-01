module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberExterior
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The cut exterior actions at a member below a corner of the bend datum

Lemmas 15.16, 15.17 and 15.24.

The exterior actions at the bend datum are cut at each member `e` below the corner `c₀`, with the types of the pieces
live at `e` (`Placement.bentExterior` at the corner `e`). The cut laws need only that `e` passes the projections of the
vacua, lies below `c₀` and is a central idempotent; the positions are those of the corner
(`Placement.bentExterior_cut_laws_member`). A member `h' c₀` passes the vacua when `c₀` and `h'` do
(`RecordDatum.ocut_eq_rcut_prod`): the left cut by `h'` commutes with the right cut by `c₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A product of two central elements passing a map passes it**: the left cut by the first factor commutes with the
right cut by the second. -/
theorem ocut_eq_rcut_prod {u v : List (Fin R.letters)} {h c : R.Reg → L.K} (hh : R.IsCentral h) (hc : R.IsCentral c)
    {f : R.OMap u v} (h₁ : ocut R h f = rcut laws h f) (h₂ : ocut R c f = rcut laws c f) :
    ocut R (R.prod h c) f = rcut laws (R.prod h c) f := by
  rw [← ocut_ocut laws, h₂, ← rcut_ocut laws hh, h₁, rcut_rcut hh hc]

end RecordDatum

section FrobWirePlacement

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}

namespace Placement

variable {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Ib_Wb_etc_bent Notation.Rwb_lawsb Notation.wW_dW_etc

set_option hygiene false in
local notation "Pf" a:max => (⟨[RecordDatum.fusedX (Rwb) dW (Fl.side dW (base := baseM) a),
  RecordDatum.fusedY (Rwb) dW (Fl.side dW (base := baseM) a)]⟩ : RecordDatum.WordCat (lawsb))

open scoped Notation.κf

set_option hygiene false in
local notation "tyE" => Cw.vacua.cornerTy rdM e tyN t

variable {Cw : RecordDatum.WireCell (lawsb)} {Fl : Cw.vacua.FusedLetters} {hH : Cw.host = HW}
  {bp : Cw.vacua.BlockLetterActs dW} {ξ : X.L.K}
  {p' : ℕ} {baseM : Fin p' → Fin (Rwb).letters} {rdM : (Rwb).PieceReaders baseM}
  {hfl : ∀ a, Fl.fl (baseM a) = [(Rwb).dual dW, dW] ∨ Fl.fl (baseM a) = [dW, (Rwb).dual dW]}
  {tyN : Fin p' → Cw.vacua.WT} {t : Cw.vacua.WT}

/-- **A member below a corner lies below every central element above the corner.** -/
theorem prod_below_of_central {c e w : (Rwb).Reg → X.L.K} (hwc : (Rwb).IsCentral w) (hw : (Rwb).prod w c = c)
    (hec : (Rwb).prod e c = e) : (Rwb).prod w e = e :=
  (RecordDatum.prod_comm_of_central hwc e).trans
    (prod_inc_of_below ((RecordDatum.prod_comm_of_central hwc c).symm.trans hw) hec)

/-- **The cut exterior actions at a member below a corner are lawful** (Lemmas 15.16, 15.17 and 15.24): at a central
idempotent member `e` below the corner `c₀`, passing the projections of the vacua, with the types of the pieces live
at `e` below which `e` lies and the type `t` of the corner for the others, when every piece live at `e` has carriers
at positions summing to a central idempotent `w` above the corner and passing every letter, read by its turned fused
pair actions, of which its reader cut by `e` carried to the pair is a carrier map. -/
theorem bentExterior_cut_laws_member (hC : Cw.Laws) (hbp : bp.Obimod) (hbpw : ∀ w, bp.Passes w)
    {c₀ e : (Rwb).Reg → X.L.K} (he : (Rwb).IsCentral e)
    (hcV : ∀ v, RecordDatum.ocut (Rwb) e (Cw.vacua.e v) = RecordDatum.rcut (lawsb) e (Cw.vacua.e v))
    (hee : (Rwb).prod e e = e) (hec : (Rwb).prod e c₀ = e) (hrdb : ∀ a, (Rwb).OBimod (lawsb) (rdM a))
    (hri : ∀ a, RecordDatum.ocomp (lawsb) (rdM a) (rdM a) = rdM a) (hrdV : Cw.vacua.Readers rdM)
    (hlv : ∀ a, RecordDatum.ocut (Rwb) e (rdM a) ≠ 0 → (Rwb).prod e (Cw.vacua.wholeLifts.inc (tyN a)) = e)
    (ht : (Rwb).prod c₀ (Cw.vacua.wholeLifts.inc t) = c₀)
    {ι : Type} [Fintype ι] {z : ι → (Rwb).Reg → X.L.K}
    (hzl : ∀ c, (Rwb).LetterCentral (lawsb) (z c)) (hzz : ∀ c, (Rwb).prod (z c) (z c) = z c)
    {w : (Rwb).Reg → X.L.K} (hw : (Rwb).LetterCentral (lawsb) w) (hww : (Rwb).prod w w = w)
    (hsum : ∑ c, z c = w) (hzw : ∀ c, (Rwb).prod (z c) w = z c) (hcw : (Rwb).prod w c₀ = c₀)
    (K : ι → ∀ a, PairCarrier (Pf a)) (ρL : ∀ c a, Cw.vacua.rH (tyE a).1 ⟶ (K c a).BL)
    (ρR : ∀ c a, Cw.vacua.rH (tyE a).1 ⟶ (K c a).BR)
    (hlive : ∀ a, RecordDatum.ocut (Rwb) e (rdM a) ≠ 0 →
      (∀ c, (K c a).LawsAt (κf c)) ∧
      (∀ c, (K c a).Reads (κf c)
        (RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedLact bp ξ (tyE a).1 (tyE a).2.1 hH
          (Fl.side dW (base := baseM) a)))
        (RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedRact bp ξ (tyE a).1 (tyE a).2.2.1 hH
          (Fl.side dW (base := baseM) a)))
        (RecordDatum.RecordVacua.ExteriorActions.rMop Cw.vacua (tyE a).1 (tyE a).2.1)
        (RecordDatum.RecordVacua.ExteriorActions.rMop Cw.vacua (tyE a).1 (tyE a).2.2.1)
        (Cw.vacua.rU (tyE a).1 ≫ Cw.vacua.rQ (tyE a).1 (tyE a).2.1)
        (Cw.vacua.rU (tyE a).1 ≫ Cw.vacua.rQ (tyE a).1 (tyE a).2.2.1)
        (Cw.vacua.rQ (tyE a).1 (tyE a).2.1) (Cw.vacua.rQ (tyE a).1 (tyE a).2.2.1) (ρL c a) (ρR c a)) ∧
      ∀ c, (K c a).ReaderMap (κf c)
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (Fl.pieceφ dW hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rwb) e (rdM a)) ≫
            RecordDatum.wordRd (lawsb) (Fl.pieceφ dW hfl a))) :
    ((bentExterior R' X E Fl hH bp ξ rdM hfl e tyN t).cut e).Laws :=
  bentExterior_cut_laws hC hbp hbpw he hcV hee hrdb hri hrdV
    (RecordDatum.RecordVacua.prod_inc_cornerTy hlv (prod_inc_of_below ht hec)) hzl hzz hw hww hsum hzw
    (prod_below_of_central hw.1 hcw hec) K ρL ρR hlive

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
