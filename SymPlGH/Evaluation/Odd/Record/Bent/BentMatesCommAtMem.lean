module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMatesCommAt
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMatesMem
public import SymPlGH.Evaluation.Odd.Record.Member.MemberMates
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberLaws
public import SymPlGH.Evaluation.Odd.Record.MatesCommTwisted
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole reader laws of the live genuine dual pieces at the members, by the mirror up to the twist and the
transport of the members (Lemmas 15.16, 15.17, 15.23 and 15.24)

Lemmas 15.16, 15.17, 15.23 and 15.24 (the type is fixed along live transport).

A member `e` below a corner need not pass the letters. The mate of the reader of a slot piece carries `e` to a member
`e'` of the same corner (`e Θ^∨ = Θ^∨ e'`), and the vacuum of the genuine dual piece at `e` is that of the slot piece
at `e'` (`BentCellPremises.MateVacuaMem`). A genuine dual piece live at `e` has its slot piece live at `e'`
(`RecordDatum.ocut_wireSmReader_mateAt_eq_zero_of_transport`), so the types of the two pieces have the same vacuum.
When the cut genuine dual piece at `e` is the adjoint of the mate of the cut slot piece at `e'`, the commutation of
the live slot pieces at the members and the mirror of the whole turned actions give the commutation of the live
genuine dual pieces (`RNatCell.BentCellPremises.matesCommLeftMem_of_twistedMirrorsAt`,
`RNatCell.BentCellPremises.matesCommRightMem_of_twistedMirrorsAt`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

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

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_WFPB_etc Notation.Rb Notation.lawsb
  Notation.wW Notation.dW Notation.HW Notation.baseW Notation.rdW Notation.hbW_hιW

variable {cell Np R' X E}

open scoped Notation.Zb_sd Notation.PHv Notation.pj_mj Notation.SAB Notation.MbT_VsT

set_option hygiene false in
local notation "trW" e:max e':max => RecordDatum.ocut (Rb) e (RecordDatum.mateLetter (lawsb) _ (rdW pj)) =
  RecordDatum.rcut (lawsb) e' (RecordDatum.mateLetter (lawsb) _ (rdW pj))

include Np in
/-- **The vacua of the genuine dual pieces are those of their slot pieces at the transported members** (Lemma 15.17: the
transported index is used at the far end, and minimal available projections correspond by
`h Y = Y k`; Lemma 15.24: the type is
fixed along live transport): at every
member `e` of a corner and genuine dual piece live at `e`, a member `e'` of the same corner to which the mate of the
reader of the slot piece carries `e`, with the vacuum of the genuine dual piece at `e` that of the slot piece at
`e'`. -/
def BentCellPremises.MateVacuaMem (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT) : Prop :=
  ∀ (c₀ e : (Rb).Reg → (Ib).L.K), Mb c₀ e → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    ocut (Rb) e (rdW mj) ≠ 0 → ∃ e', Mb c₀ e' ∧ trW e e' ∧ vsel e mj = vsel e' pj

include Np in
/-- **The slot piece of a live genuine dual piece is live at the transported member** (Lemma 15.17, Lemma 15.23). -/
theorem BentCellPremises.ocut_pieceAt_ne_zero_of_transport (B : BentCellPremises cell Np R' X E) (Mb : MbT)
    (hMb : MemberLaws R' X E Mb) {c₀ e e' : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) (he' : Mb c₀ e')
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)) (htr : trW e e')
    (ha : ocut (Rb) e (rdW mj) ≠ 0) : ocut (Rb) e' (rdW pj) ≠ 0 := fun h =>
  ha (RecordDatum.ocut_wireSmReader_mateAt_eq_zero_of_transport (Ib).laws (hWb) (hMb.central c₀ e he)
    (hMb.central c₀ e' he') b j htr h)

include Np in
/-- **The vacua of the genuine dual pieces at the transported members from a vacuum choice independent of the member**
(Section 15): when the chosen vacuum of every live piece at every member is a value `w e a` that does not
depend on the member and is the same for a genuine dual piece and the piece of its slot, the transport of the members
(`RNatCell.MemberLaws`) carries the vacua. -/
theorem BentCellPremises.mateVacuaMem_of_const (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT)
    (hMb : MemberLaws R' X E Mb) (w : VsT) (hw : ∀ c c' a, w c a = w c' a)
    (hwm : ∀ c (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), w c mj = w c pj)
    (hvs : ∀ c₀ e, Mb c₀ e → ∀ a, ocut (Rb) e (rdW a) ≠ 0 → vsel e a = w e a) : B.MateVacuaMem Mb vsel := by
  intro c₀ e he b j ha
  obtain ⟨e', he', htr⟩ := hMb.transport c₀ e he b j ha
  refine ⟨e', he', htr, ?_⟩
  rw [hvs c₀ e he _ ha, hvs c₀ e' he' _ (B.ocut_pieceAt_ne_zero_of_transport Mb hMb he he' b j htr ha), hwm]
  exact hw _ _ _

include Np in
/-- **The vacuum of a live genuine dual piece at a member is that of its slot piece at the transported member.** -/
theorem BentCellPremises.tyKE_mate_eq (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT)
    (hP : B.PieceTypesMem Mb vsel) {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) {e e' : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) (he' : Mb c₀ e')
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)) (ha : ocut (Rb) e (rdW mj) ≠ 0)
    (hpl : ocut (Rb) e' (rdW pj) ≠ 0) (hv : vsel e mj = vsel e' pj) :
    ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1 = ((B.Cw.vacua.cornerTy
        (rdW) e' (B.pieceTyMem Mb vsel hP hc hζ he') (B.cornerType hc) pj)).1 := by
  have e1 : (B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj) = B.pieceTyMem Mb
      vsel hP hc hζ he mj := RecordVacua.cornerTy_live ha
  have e2 : (B.Cw.vacua.cornerTy (rdW) e' (B.pieceTyMem Mb vsel hP hc hζ he') (B.cornerType hc) pj) = B.pieceTyMem Mb
      vsel hP hc hζ he' pj := RecordVacua.cornerTy_live hpl
  rw [e1, e2, (B.pieceTyMem_spec Mb vsel hP hc hζ he ha).1, (B.pieceTyMem_spec Mb vsel hP hc hζ he' hpl).1, hv]

set_option maxHeartbeats 1600000 in
include Np in
/-- **The left law of the live genuine dual pieces at the members from the right law of the live slot pieces, by the
mirror up to the twist and the transport of the members** (Lemmas 15.16, 15.17, 15.23 and 15.24):
every piece on the side `true`; at every vacuum the whole turned actions are mirrors up to a
twist `θ` with a left inverse `θ'` on the projection of the vacuum; at every member `e` and transported member `e'`
the cut genuine dual piece at `e` is the adjoint of the mate of the cut slot piece at `e'`, and their vacua agree. -/
theorem BentCellPremises.matesCommLeftMem_of_twistedMirrorsAt (B : BentCellPremises cell Np R' X E) (Mb : MbT)
    (vsel : VsT) (hP : B.PieceTypesMem Mb vsel) (hMb : MemberLaws R' X E Mb) (hV : B.MateVacuaMem Mb vsel)
    (P₁ : ExactPairing (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩)
    (P₂ : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (θ θ' : ∀ v, B.Cw.vacua.rH v ⟶ B.Cw.vacua.rH v)
    (hθE : ∀ v, θ' v ≫ θ v ≫ B.Cw.vacua.rE v = B.Cw.vacua.rE v) (hside : ∀ a, sd a = true)
    (hmir : ∀ v, B.Cw.vacua.WholeLetterMirrorT B.bp B.ξ P₂ v (PHv v) (θ v) B.hH)
    (hmate : ∀ (c₀ e e' : (Rb).Reg → (Ib).L.K), Mb c₀ e → Mb c₀ e' →
      ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), ocut (Rb) e (rdW mj) ≠ 0 → trW e e' →
      ∃ hs : sd pj = sd mj,
      mateAdjoint (RecordDatum.wordDagger (lawsb))
          (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj)) (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj))
          (eqToHom (congrArg (fun s => Zb s) hs).symm ≫
              (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
              RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
              RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫ eqToHom (congrArg (fun s => Zb s) hs)) =
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl mj)) ≫
            RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW mj)) ≫
            RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl mj)))
    (hR : B.SlotsCommRightOwnMem Mb vsel hP) :
    B.MatesCommLeftMem Mb vsel hP := by
  intro c₀ hc hζ e he a ha hm
  obtain ⟨b, j, rfl⟩ := hm
  obtain ⟨e', he', htr, hve⟩ := hV c₀ e he b j ha
  obtain ⟨hs, hmA⟩ := hmate c₀ e e' he he' b j ha htr
  have hpl := B.ocut_pieceAt_ne_zero_of_transport Mb hMb he he' b j htr ha
  have hmv := B.tyKE_mate_eq Mb vsel hP hc hζ he he' b j ha hpl hve
  have key : ∀ v, v = ((B.Cw.vacua.cornerTy (rdW) e' (B.pieceTyMem Mb vsel hP hc hζ he') (B.cornerType hc) pj)).1 →
      ((RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
      RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
      RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ▷ B.Cw.vacua.rH v) ≫
      RecordVacua.wholeFusedRact B.bp B.ξ v B.hH (sd pj) =
        RecordVacua.wholeFusedRact B.bp B.ξ v B.hH (sd pj) ≫
            (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
            RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
            RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) := by
    intro v ev
    subst ev
    exact hR c₀ hc hζ e' he' pj hpl ⟨⟨b, (Ib).datum.slotOfOption b (some j)⟩, by simp [RecordDatum.smPieceAt]⟩
  have hR' : ∀ (s : Bool) (es : sd pj = s),
      ((eqToHom (congrArg (fun s => Zb s) es).symm ≫
          (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫ eqToHom (congrArg (fun s => Zb s) es)) ▷
          B.Cw.vacua.rH ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) ≫
              RecordVacua.wholeFusedRact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
              (B.cornerType hc) mj)).1 B.hH s =
        RecordVacua.wholeFusedRact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
            (B.cornerType hc) mj)).1 B.hH s ≫
          (eqToHom (congrArg (fun s => Zb s) es).symm ≫
              (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
              RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
              RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫ eqToHom (congrArg (fun s => Zb s) es)) := by
    intro s es
    subst es
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key _ hmv
  have hF : mateAdjoint (RecordDatum.wordDagger (lawsb))
      (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ (B.Cw.vacua.rH ((B.Cw.vacua.cornerTy (rdW) e
          (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) _
        (B.Cw.vacua.rH ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1)
            (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj)) (PHv ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel
            hP hc hζ he) (B.cornerType hc) mj)).1))
      (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj))
      (RecordVacua.wholeFusedRact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
          (B.cornerType hc) mj)).1 B.hH (sd mj)) =
      θ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1 ▷ Zb (sd mj) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
          (B.cornerType hc) mj)).1 B.hH (sd mj) := by
    rw [hside]
    exact RecordVacua.wholeFusedMirrorT_true_of_letter P₁ P₂ _ _ (θ _) B.hH (hmir _)
  have hθ : (θ' ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1 ≫
      θ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) ▷ Zb (sd mj) ≫
      RecordVacua.wholeFusedLact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
          (B.cornerType hc) mj)).1 B.hH (sd mj) =
      RecordVacua.wholeFusedLact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
          (B.cornerType hc) mj)).1 B.hH (sd mj) := by
    rw [hside]
    exact RecordVacua.whiskerRight_wholeFusedLact_true _ B.hH _ (by rw [Category.assoc, hθE])
  exact wholeReaderLeft_of_twistedMirror (RecordDatum.wordDagger (lawsb))
    (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj)) (PHv ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ
        he) (B.cornerType hc) mj)).1) _ _ _ _ (θ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
        (B.cornerType hc) mj)).1)
    (θ' ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) hmA hF hθ (hR' _ hs)

set_option maxHeartbeats 800000 in
include Np in
/-- **The right law of the live genuine dual pieces at the members from the left law of the live slot pieces, by the
mirror up to the twist and the transport of the members** (Lemmas 15.16, 15.17, 15.23 and 15.24): as
for the left law, with the standard letter pairings. -/
theorem BentCellPremises.matesCommRightMem_of_twistedMirrorsAt (B : BentCellPremises cell Np R' X E) (Mb : MbT)
    (vsel : VsT) (hP : B.PieceTypesMem Mb vsel) (hMb : MemberLaws R' X E Mb) (hV : B.MateVacuaMem Mb vsel)
    (P₁ : ExactPairing (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩)
    (P₂ : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hη₁ : (RecordDatum.wordDagger (lawsb)).adjoint P₁.coevaluation' = P₂.evaluation')
    (hη₂ : (RecordDatum.wordDagger (lawsb)).adjoint P₂.coevaluation' = P₁.evaluation')
    (θ : ∀ v, B.Cw.vacua.rH v ⟶ B.Cw.vacua.rH v) (hside : ∀ a, sd a = true)
    (hmir : ∀ v, B.Cw.vacua.WholeLetterMirrorT B.bp B.ξ P₂ v (PHv v) (θ v) B.hH)
    (hmate : ∀ (c₀ e e' : (Rb).Reg → (Ib).L.K), Mb c₀ e → Mb c₀ e' →
      ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), ocut (Rb) e (rdW mj) ≠ 0 → trW e e' →
      ∃ hs : sd pj = sd mj,
      mateAdjoint (RecordDatum.wordDagger (lawsb))
          (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj)) (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj))
          (eqToHom (congrArg (fun s => Zb s) hs).symm ≫
              (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
              RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
              RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫ eqToHom (congrArg (fun s => Zb s) hs)) =
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl mj)) ≫
            RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW mj)) ≫
            RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl mj)))
    (hL : B.SlotsCommLeftOwnMem Mb vsel hP) :
    B.MatesCommRightMem Mb vsel hP := by
  intro c₀ hc hζ e he a ha hm
  obtain ⟨b, j, rfl⟩ := hm
  obtain ⟨e', he', htr, hve⟩ := hV c₀ e he b j ha
  obtain ⟨hs, hmA⟩ := hmate c₀ e e' he he' b j ha htr
  have hpl := B.ocut_pieceAt_ne_zero_of_transport Mb hMb he he' b j htr ha
  have hmv := B.tyKE_mate_eq Mb vsel hP hc hζ he he' b j ha hpl hve
  have key : ∀ v, v = ((B.Cw.vacua.cornerTy (rdW) e' (B.pieceTyMem Mb vsel hP hc hζ he') (B.cornerType hc) pj)).1 →
      (B.Cw.vacua.rH v ◁ (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
      RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
      RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj))) ≫
      RecordVacua.wholeFusedLact B.bp B.ξ v B.hH (sd pj) =
        RecordVacua.wholeFusedLact B.bp B.ξ v B.hH (sd pj) ≫
            (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
            RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
            RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) := by
    intro v ev
    subst ev
    exact hL c₀ hc hζ e' he' pj hpl ⟨⟨b, (Ib).datum.slotOfOption b (some j)⟩, by simp [RecordDatum.smPieceAt]⟩
  have hL' : ∀ (s : Bool) (es : sd pj = s),
      (B.Cw.vacua.rH ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1 ◁
          (eqToHom (congrArg (fun s => Zb s) es).symm ≫
          (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
          eqToHom (congrArg (fun s => Zb s) es))) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
              (B.cornerType hc) mj)).1 B.hH s =
        RecordVacua.wholeFusedLact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
            (B.cornerType hc) mj)).1 B.hH s ≫
          (eqToHom (congrArg (fun s => Zb s) es).symm ≫
              (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
              RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
              RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫ eqToHom (congrArg (fun s => Zb s) es)) := by
    intro s es
    subst es
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key _ hmv
  have hMR : RecordVacua.wholeFusedRact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
      (B.cornerType hc) mj)).1 B.hH (sd mj) = Zb (sd mj) ◁
        mateAdjoint (RecordDatum.wordDagger (lawsb)) (PHv ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ
            he) (B.cornerType hc) mj)).1) (PHv ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
            (B.cornerType hc) mj)).1)
          (θ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) ≫
      mateAdjoint (RecordDatum.wordDagger (lawsb))
        (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ (B.Cw.vacua.rH ((B.Cw.vacua.cornerTy (rdW) e
            (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) _
          (B.Cw.vacua.rH ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1) _
              (PHv ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) mj)).1)
          (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj))) (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj))
        (RecordVacua.wholeFusedLact B.bp B.ξ ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he)
            (B.cornerType hc) mj)).1 B.hH (sd mj)) := by
    rw [hside]
    exact RecordVacua.wholeFusedRact_true_of_twisted P₁ P₂ hη₁ hη₂ _ B.hH (θ _) (hmir _)
  exact wholeReaderRight_of_twistedMirror (RecordDatum.wordDagger (lawsb))
    (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj)) (PHv ((B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ
        he) (B.cornerType hc) mj)).1) _ _ _ _ _ _ hmA rfl hMR (hL' _ hs)

set_option hygiene false in
local notation "HMate" => ∀ (c₀ e e' : (Rb).Reg → (Ib).L.K), Mb c₀ e → Mb c₀ e' →
  ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), ocut (Rb) e (rdW mj) ≠ 0 → trW e e' →
  ∃ hs : sd pj = sd mj,
  mateAdjoint (RecordDatum.wordDagger (lawsb))
      (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj)) (RecordDatum.fusedSelfPairing dW P₁ P₂ (sd mj))
      (eqToHom (congrArg (fun s => Zb s) hs).symm ≫
          (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
          eqToHom (congrArg (fun s => Zb s) hs)) = (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ
          dW B.hfl mj)) ≫ RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW mj)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl mj))

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
