module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberPieceTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# One type per piece on a class of members from the position law at the class corner (Lemmas 15.17 and 15.24)

Lemma 15.17 (a type at all members: one such type works on the whole part reached below the
action corner), Lemma 15.24.

The reader of a piece cut by a member `e` below a central cut `c` is the cut by `e` of the reader cut by `c`
(`BentCellPremises.pck_cut_of_le`), so the position law at `c` passes to `e` with the same blocks
(`posLawL_of_le`, `posLawR_of_le`). The type `(v, pL, pR, d)` of a live piece at a member from its positions has the
member below its incidence and its cut units fixing the piece (`pieceUnit_of_posLaw`). At a class corner, the sum of
finitely many members with one vacuum per piece, the positions of the corner give one type per piece for every member
(`BentCellPremises.ClassSplitTy`, `classSplitTy_of_posLaws`).
-/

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

namespace RecordDatum

end RecordDatum

namespace RecordDatum.RecordVacua.FusedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {W : R.WireLetters} {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)}
  (F : X.FusedLetters) (d : Fin (R.adjoinWire W).letters)

end RecordDatum.RecordVacua.FusedLetters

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
  (E : X.ExtendedReaders)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.HW
  Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}


open scoped Notation.SAB

set_option maxHeartbeats 1200000 in
open Classical in
/-- **The type of a live piece at a member from its two positions** (Lemma 15.17): at a central
member `e` below an atom `c₀` lying below an incidence `d`, if the blocks `pL`, `pR` of the vacuum `v` fix the piece
cut by `e` through the turned actions and the others kill it, the type `(v, pL, pR, d)` has `e` below its incidence
and its cut units act as the identity on the piece. -/
theorem BentCellPremises.pieceUnit_of_posLaw (B : BentCellPremises cell Np R' X E) {c₀ e : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) (hec : (Rb).prod e c₀ = e) (heC : (Rb).IsCentral e) (v : B.Cw.vacua.V) (d : B.Cw.Inc)
    (hd : (Rb).prod c₀ (B.Cw.z d) = c₀) (a : Fin (Ib).datum.slotMatePieces) (ha : ocut (Rb) e (rdW a) ≠ 0)
    (pL pR : B.Cw.vacua.ι v)
    (hL : ∀ k : B.Cw.vacua.ι v,
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) ≫ (λ_ _).inv ≫ ((B.Cw.vacua.rU v ≫ B.Cw.vacua.rQ v k) ▷ _) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ v k B.hH
            (B.Fl.side dW (base := baseW) a)) =
        if k = pL then (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) else 0)
    (hR : ∀ k : B.Cw.vacua.ι v,
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) ≫ (ρ_ _).inv ≫ (_ ◁ (B.Cw.vacua.rU v ≫ B.Cw.vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ v k B.hH
            (B.Fl.side dW (base := baseW) a)) =
        if k = pR then (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
          RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb)
            (B.Fl.pieceφ dW B.hfl a)) else 0) :
    (Rb).prod e (B.Cw.vacua.wholeLifts.inc ⟨v, pL, pR, d⟩) = e ∧
      PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a ⟨v, pL, pR, d⟩ := by
  have hφ := RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := B.Fl) (d := dW) B.hfl a
  have hφi := RecordDatum.RecordVacua.FusedLetters.pieceφ_iso (F := B.Fl) (d := dW) B.hfl a
  have hrd := obimod_wireSmReader (Ib).laws (hWb) a
  have hdich : ∀ k : B.Cw.vacua.ι v, (Rb).prod e (B.Cw.vacua.s v k) = 0 ∨ (Rb).prod e (B.Cw.vacua.s v k) = e :=
    fun k => by
    have hsP := RecordDatum.RecordVacua.mem_scalarLetterAlgebra_s (X := B.Cw.vacua) (WireCell.lifts_laws B.hC)
      (Set.range wemb) v k
    have h0 : (Rb).prod e (B.Cw.vacua.s v k) = (Rb).prod e ((Rb).prod c₀ (B.Cw.vacua.s v k)) := by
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
  have hsL : (Rb).prod e (B.Cw.vacua.s v pL) = e :=
    RecordDatum.RecordVacua.prod_s_of_diag_left_of_dichotomy (X := B.Cw.vacua) heC v pL (hdich pL) hφ hφi
      hrd ha _ hdL
  have hsR : (Rb).prod e (B.Cw.vacua.s v pR) = e :=
    RecordDatum.RecordVacua.prod_s_of_diag_right_of_dichotomy (X := B.Cw.vacua) heC v pR (hdich pR) hφ hφi
      hrd ha _ hdR
  have hd' : (Rb).prod c₀ (B.Cw.vacua.z v d) = c₀ := hd
  have hz : (Rb).prod e (B.Cw.vacua.z v d) = e :=
    calc (Rb).prod e (B.Cw.vacua.z v d) = (Rb).prod ((Rb).prod e c₀) (B.Cw.vacua.z v d) := by rw [hec]
      _ = (Rb).prod e ((Rb).prod c₀ (B.Cw.vacua.z v d)) := (Rb).prod_assoc (lawsb) _ _ _
      _ = e := by rw [hd', hec]
  refine ⟨?_, hdL, hdR⟩
  rw [RecordDatum.RecordVacua.wholeLifts_inc, ← (Rb).prod_assoc (lawsb), hz, ← (Rb).prod_assoc (lawsb), hsL, hsR]

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
