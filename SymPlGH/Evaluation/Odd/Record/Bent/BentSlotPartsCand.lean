module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotPartsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of a slot piece at a candidate member below a corner

See Section 15.

At an atom `c₀` and a minimal available `e`, the candidate `d = e c₀` passes the projections of the vacua (`e` by the
projection rule on the words of wire letters, `c₀` as an atom) and lies below an incidence above `c₀` (that of the
corner type). So the data of a slot piece at `d` follow from its position law at a vacuum `v`, the module laws of the
whole turned actions at `v`, and the commutation of the reader cut by `d` with the whole turned actions of `v` at a
cut passing the vacuum of `v` (`BentCellPremises.slotPartsAt_candidate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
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
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.baseW
  Notation.rdW

variable {cell Np R' X E}

open scoped Notation.AvB Notation.SAB Notation.Pf Notation.κc Notation.MLt_MRt Notation.PckZ Notation.WTR_WTL

set_option maxHeartbeats 800000 in
include Np rd hδ in
/-- **A candidate member passes the projections of the vacua** (Section 15): at an atom `c₀` and a nonzero
available `e`, `e c₀` passes every vacuum projection. -/
theorem BentCellPremises.candidate_passes_vacua (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    {e : (Rb).Reg → (Ib).L.K} (heA : AvB e) (he0 : e ≠ 0) (v : B.Cw.vacua.V) :
    RecordDatum.ocut (Rb) ((Rb).prod e c₀) (B.Cw.vacua.e v) =
      RecordDatum.rcut (lawsb) ((Rb).prod e c₀) (B.Cw.vacua.e v) := by
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  obtain ⟨hec, hee⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heA
  have heAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (e a)) := heA.2.2.resolve_left fun h =>
    he0 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  have heV : RecordDatum.ocut (Rb) e (B.Cw.vacua.e v) = RecordDatum.rcut (lawsb) e (B.Cw.vacua.e v) :=
    RecordVacua.ocut_e_eq_rcut_of_projRule B.Fl hw hec hee
      (LinePlacement.realized_flatConj hP R'.iso (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal
        (FrobNewCodes.Placement.bendAdjoin_realized_ocut_oid R' Np cell.xfer cell.roots C cell.conj cell.keep X E
          rd heAct)) v
  exact RecordDatum.ocut_eq_rcut_prod hec hc.1.1.1 heV (B.hcV c₀ hc v)

include Np in
/-- **An incidence above an atom**: that of the corner type. -/
theorem BentCellPremises.exists_inc_above (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) : ∃ dI : B.Cw.Inc, (Rb).prod c₀ (B.Cw.z dI) = c₀ :=
  ⟨(B.cornerType hc).2.2.2, (RecordDatum.prod_comm_of_central hc.1.1.1 _).trans
    (RecordDatum.RecordVacua.prod_z_of_inc (B.cornerType hc) (B.prod_inc_cornerType hc))⟩

set_option maxHeartbeats 1600000 in
open Classical in
include Np rd hδ in
/-- **The data of a slot piece at a candidate member** (Section 15): at an
atom `c₀` and a minimal available `e`, the data of the slot piece at `e c₀` from its position law at a vacuum `v`, the
module laws of the whole turned actions at `v` and the commutation of the reader cut by `e c₀` with the whole turned
actions of `v` once `e c₀` passes the vacuum projection of `v`. -/
theorem BentCellPremises.slotPartsAt_candidate (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    {e : (Rb).Reg → (Ib).L.K} (he : RecordDatum.MinimalAvail (Rb) (AvB) e)
    (p : Fin (Ib).datum.slotMatePieces) (v : B.Cw.vacua.V)
    (hW : ((B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v) ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫ WTR v =
          (α_ _ _ _).hom ≫ (B.Cw.vacua.rH v ◁ WTR v) ≫ WTR v ∧
        ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ (B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v)) ≫ WTL v =
          (α_ _ _ _).inv ≫ (WTL v ▷ B.Cw.vacua.rH v) ≫ WTL v)
    (hRL : RecordDatum.ocut (Rb) ((Rb).prod e c₀) (B.Cw.vacua.e v) =
        RecordDatum.rcut (lawsb) ((Rb).prod e c₀) (B.Cw.vacua.e v) →
      RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p) ≠ 0 → (B.Cw.vacua.rH v ◁ PckZ ((Rb).prod e c₀) p) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) =
        RecordVacua.wholeFusedLact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) ≫ PckZ ((Rb).prod e c₀) p)
    (hRR : RecordDatum.ocut (Rb) ((Rb).prod e c₀) (B.Cw.vacua.e v) =
        RecordDatum.rcut (lawsb) ((Rb).prod e c₀) (B.Cw.vacua.e v) →
      RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p) ≠ 0 → (PckZ ((Rb).prod e c₀) p ▷ B.Cw.vacua.rH v) ≫
          RecordVacua.wholeFusedRact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) =
        RecordVacua.wholeFusedRact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) ≫ PckZ ((Rb).prod e c₀) p)
    (hpos : RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p) ≠ 0 → ∃ pL pR : B.Cw.vacua.ι v,
      (∀ k : B.Cw.vacua.ι v,
        PckZ ((Rb).prod e c₀) p ≫ (λ_ _).inv ≫ ((B.Cw.vacua.rU v ≫ B.Cw.vacua.rQ v k) ▷ _) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ v k B.hH
            (B.Fl.side dW (base := baseW) p)) = if k = pL then PckZ ((Rb).prod e c₀) p else 0) ∧
      (∀ k : B.Cw.vacua.ι v,
        PckZ ((Rb).prod e c₀) p ≫ (ρ_ _).inv ≫ (_ ◁ (B.Cw.vacua.rU v ≫ B.Cw.vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ v k B.hH
            (B.Fl.side dW (base := baseW) p)) = if k = pR then PckZ ((Rb).prod e c₀) p else 0)) :
    B.SlotPartsAt hc ((Rb).prod e c₀) p := by
  obtain ⟨hec, hee⟩ := FrobNewCodes.Placement.bendAvail_centralIdem he.1
  have hdC : (Rb).IsCentral ((Rb).prod e c₀) := (prod_central_idem (lawsb) ⟨hec, hee⟩ ⟨hc.1.1.1, hc.2.2.1⟩).1
  have hdc : (Rb).prod ((Rb).prod e c₀) c₀ = (Rb).prod e c₀ := by rw [(Rb).prod_assoc (lawsb), hc.2.2.1]
  have hV := B.candidate_passes_vacua rd hδ hsupp hc hw he.1 he.2.1 v
  obtain ⟨dI, hdI⟩ := B.exists_inc_above hc
  exact B.slotPartsAt_of_posLaw hc hdc hdC dI hdI p v hW (hRL hV) (hRR hV) hpos

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
