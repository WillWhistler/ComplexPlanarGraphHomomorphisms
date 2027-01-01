module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The laws of the turned pair actions at a given type (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

The host pair laws of a type on a piece cut by a central element follow from the whole turned laws at the vacuum of
the type, the commutation of the cut reader with the whole turned actions of that vacuum and the unit laws of the type
on the piece (`BentCellPremises.turnedLawsAt_of_whole`). Nothing depends on how the type was chosen, so one type list
serves all members of a class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts


/-! ### The turned laws at the members below a corner -/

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

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.baseW Notation.rdW

variable {cell Np R' X E}

open scoped Notation.κc Notation.PckZ Notation.WTR_WTL Notation.SAB

include Np in
/-- **The laws of the turned pair actions at a given type from the whole turned laws and the reader laws**
(Lemmas 15.17 and 15.24): at a corner `c₀`, a cut `e` and a type `t`
whose cut units fix the piece cut by `e`, the uncut module laws of the whole turned actions at the vacuum of `t` and
the commutation of the reader cut by `e` with the whole turned actions of that vacuum give the host pair laws of `t`
on the piece. Only the vacuum of `t` enters the whole laws, so one type serves every cut with that vacuum. -/
theorem BentCellPremises.turnedLawsAt_of_whole (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) (e : (Rb).Reg → (Ib).L.K) (a : Fin (Ib).datum.slotMatePieces) (t : B.Cw.vacua.WT)
    (hW : ((B.Cw.vacua.rX t.1 t.1 ≫ B.Cw.vacua.rM t.1) ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫ WTR t.1 =
          (α_ _ _ _).hom ≫ (B.Cw.vacua.rH t.1 ◁ WTR t.1) ≫ WTR t.1 ∧
        ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ (B.Cw.vacua.rX t.1 t.1 ≫ B.Cw.vacua.rM t.1)) ≫ WTL t.1 =
          (α_ _ _ _).inv ≫ (WTL t.1 ▷ B.Cw.vacua.rH t.1) ≫ WTL t.1)
    (hWL : (B.Cw.vacua.rH t.1 ◁ PckZ e a) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ t.1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedLact B.bp B.ξ t.1 B.hH (B.Fl.side dW (base := baseW) a) ≫ PckZ e a)
    (hWR : (PckZ e a ▷ B.Cw.vacua.rH t.1) ≫
          RecordVacua.wholeFusedRact B.bp B.ξ t.1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedRact B.bp B.ξ t.1 B.hH (B.Fl.side dW (base := baseW) a) ≫ PckZ e a)
    (hu : PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a t) :
    B.Cw.vacua.HostPairLaws (P := (⟨[RecordDatum.fusedX (Rb) dW (B.Fl.side dW (base := baseW) a),
        RecordDatum.fusedY (Rb) dW (B.Fl.side dW (base := baseW) a)]⟩ : RecordDatum.WordCat (lawsb)))
      (κc) t.1 t.2.1 t.2.2.1
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ t.1 t.2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ t.1 t.2.2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (PckZ e a) := by
  have h1 := RecordDatum.RecordVacua.turnedContractLaws_of_whole (WireCell.record_laws B.hC) B.hbp
    (RecordDatum.centralCutFamily_wordCentral (B.cornerInc_letterCentral hc) (B.cornerInc_idem hc))
    t.1 B.hH t.2.1 t.2.2.1 (congrArg ((κc) _ ≫ ·) hW.1) (congrArg ((κc) _ ≫ ·) hW.2)
  obtain ⟨h4, h5⟩ := hu
  exact RecordDatum.RecordVacua.turned_fused_hostPairLaws (WireCell.record_laws B.hC) B.hbp
    (RecordDatum.centralCutFamily_wordCentral (B.cornerInc_letterCentral hc) (B.cornerInc_idem hc)) B.hC.cupCap
    t.1 (B.hbpw _) B.hH t.2.1 t.2.2.1 (B.Fl.side dW (base := baseW) a) h1
    (congrArg ((κc) _ ≫ ·) (RecordVacua.turnedLact_law_of_whole (WireCell.record_laws B.hC) B.hbp _ _ B.hH _ hWL))
    (congrArg ((κc) _ ≫ ·) (RecordVacua.turnedRact_law_of_whole (WireCell.record_laws B.hC) B.hbp _ _ B.hH _ hWR))
    (congrArg ((κc) _ ≫ ·) h4) (congrArg ((κc) _ ≫ ·) h5)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
