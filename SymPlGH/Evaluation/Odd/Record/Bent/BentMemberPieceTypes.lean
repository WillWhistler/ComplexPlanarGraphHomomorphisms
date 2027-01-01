module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAtoms
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDiagSupport
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The types of the selected pieces at the members from the position law at the members (Section 15)

Lemmas 15.17 and 15.24.

At a member `e` below a corner `c₀` (`e c₀ = e`, `e` central), every support `s_k` of a block, a self-adjoint
idempotent of the scalars passing the embedded letters, is cut by the atom `c₀` to `0` or `c₀`, hence by `e` to `0` or
`e`. So a block whose cut unit fixes the piece cut by `e` has its support above `e`
(`RecordDatum.RecordVacua.prod_s_of_diag_left_of_dichotomy`), and an incidence above the corner lies above `e`. With
the position law at the members (one block fixing the piece through each turned action, the others killing it) the
type `(vsel e a, pvL, pvR, inc)` has `e` below its incidence and its cut units act as the identity on the piece:
`BentCellPremises.pieceTypesMem_of_posLaws`.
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
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.HW
  Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}

open scoped Notation.tyK Notation.Pf Notation.κc Notation.MLk_MRk Notation.Pck Notation.SAB

set_option maxHeartbeats 1200000 in
open Classical in
include Np in
/-- **The types of the selected pieces at the members from the position law there** (Section 15):
for members central and below their corner, an incidence above every corner, and at every member and
live piece one block fixing the piece cut by the member through the left (right) turned action and the others killing
it, every live piece at a member has the type of its vacuum, its two positions and the incidence, with the member below
its incidence and its cut units acting as the identity on the piece. -/
theorem BentCellPremises.pieceTypesMem_of_posLaws (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V)
    (hMb : ∀ c₀ e, Mb c₀ e → (Rb).prod e c₀ = e ∧ (Rb).IsCentral e)
    (hinc : ∀ c₀, (SAB).IsAtom c₀ → ∃ d : B.Cw.Inc, (Rb).prod c₀ (B.Cw.z d) = c₀)
    (hP : ∀ c₀, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 → ∀ e, Mb c₀ e → ∀ a, ocut (Rb) e (rdW a) ≠ 0 →
      (∃ pv : B.Cw.vacua.ι (vsel e a), ∀ k : B.Cw.vacua.ι (vsel e a),
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) ≫ (λ_ _).inv ≫ ((B.Cw.vacua.rU (vsel e a) ≫ B.Cw.vacua.rQ (vsel e a) k) ▷ _) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (vsel e a) k B.hH
            (B.Fl.side dW (base := baseW) a)) =
        if k = pv then (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) else 0) ∧
      (∃ pv : B.Cw.vacua.ι (vsel e a), ∀ k : B.Cw.vacua.ι (vsel e a),
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) ≫ (ρ_ _).inv ≫ (_ ◁ (B.Cw.vacua.rU (vsel e a) ≫ B.Cw.vacua.rQ (vsel e a) k)) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (vsel e a) k B.hH
            (B.Fl.side dW (base := baseW) a)) =
        if k = pv then (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) else 0)) :
    B.PieceTypesMem Mb vsel := by
  intro c₀ hc hζ e he a ha
  obtain ⟨⟨pL, hL⟩, ⟨pR, hR⟩⟩ := hP c₀ hc hζ e he a ha
  obtain ⟨d, hd⟩ := hinc c₀ hc
  obtain ⟨hec, heC⟩ := hMb c₀ e he
  have hφ := RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := B.Fl) (d := dW) B.hfl a
  have hφi := RecordDatum.RecordVacua.FusedLetters.pieceφ_iso (F := B.Fl) (d := dW) B.hfl a
  have hrd := obimod_wireSmReader (Ib).laws (hWb) a
  have hdich : ∀ k : B.Cw.vacua.ι (vsel e a), (Rb).prod e (B.Cw.vacua.s (vsel e a) k) = 0 ∨
      (Rb).prod e (B.Cw.vacua.s (vsel e a) k) = e := fun k => by
    have hsP := RecordDatum.RecordVacua.mem_scalarLetterAlgebra_s (X := B.Cw.vacua) (WireCell.lifts_laws B.hC)
      (Set.range wemb) (vsel e a) k
    have h0 : (Rb).prod e (B.Cw.vacua.s (vsel e a) k) =
        (Rb).prod e ((Rb).prod c₀ (B.Cw.vacua.s (vsel e a) k)) := by
      rw [← (Rb).prod_assoc (lawsb), hec]
    rcases LetterAlgebra.prod_atom_eq_zero_or hc hsP (B.Cw.vacua.s_star _ k) (B.Cw.vacua.s_idem _ k) with h | h
    · left
      rw [h0, h, (Rb).prod_zero_right']
    · right
      rw [h0, h, hec]
  have hdL := hL pL
  rw [ite_eq_left rfl] at hdL
  have hdR := hR pR
  rw [ite_eq_left rfl] at hdR
  have hsL : (Rb).prod e (B.Cw.vacua.s (vsel e a) pL) = e :=
    RecordDatum.RecordVacua.prod_s_of_diag_left_of_dichotomy (X := B.Cw.vacua) heC (vsel e a) pL (hdich pL) hφ hφi
      hrd ha _ hdL
  have hsR : (Rb).prod e (B.Cw.vacua.s (vsel e a) pR) = e :=
    RecordDatum.RecordVacua.prod_s_of_diag_right_of_dichotomy (X := B.Cw.vacua) heC (vsel e a) pR (hdich pR) hφ hφi
      hrd ha _ hdR
  have hd' : (Rb).prod c₀ (B.Cw.vacua.z (vsel e a) d) = c₀ := hd
  have hz : (Rb).prod e (B.Cw.vacua.z (vsel e a) d) = e :=
    calc (Rb).prod e (B.Cw.vacua.z (vsel e a) d) = (Rb).prod ((Rb).prod e c₀) (B.Cw.vacua.z (vsel e a) d) := by
          rw [hec]
      _ = (Rb).prod e ((Rb).prod c₀ (B.Cw.vacua.z (vsel e a) d)) := (Rb).prod_assoc (lawsb) _ _ _
      _ = e := by rw [hd', hec]
  refine ⟨⟨vsel e a, pL, pR, d⟩, rfl, ?_, hdL, hdR⟩
  rw [RecordDatum.RecordVacua.wholeLifts_inc, ← (Rb).prod_assoc (lawsb), hz, ← (Rb).prod_assoc (lawsb), hsL, hsR]

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
