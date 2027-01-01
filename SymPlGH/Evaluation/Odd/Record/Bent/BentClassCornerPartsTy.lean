module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCornerParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachAtStart
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedUnitSum
public import SymPlGH.Evaluation.Odd.Record.ClassCornerSums
public import SymPlGH.Evaluation.Odd.Record.Bent.BentClassTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsAt
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The types and the corner data at the class corners with one explicit type list (Lemmas 15.17 and 15.24)

Lemma 15.24 (the type is fixed along live transport while the support moves per
reader), Lemma 15.17 (a type at an atom with the atom below its incidence; a type at all members).

The incidence of every whole type is a scalar passing every letter, so an atom `c₀` of the scalars passing the
letters lies below it or is orthogonal to it (`WholeLifts.prod_inc_of_atom`). Hence a nonzero cut below `c₀` lying
below the incidence of a type puts `c₀`, and every cut below `c₀`, below that incidence
(`WholeLifts.prod_inc_of_atom_live`). At a class corner `c`, a finite sum of members below `c₀` with one type list
(`BentCellPremises.ClassSplitTy`), a piece live at `c` is live at some member, which lies below the incidence of the
type of the piece; so `c` lies below that incidence although the piece may be dead at other members of the class
(`BentCellPremises.classTyTy_facts`). The unit laws and the laws of the turned pair actions, linear in the cut piece,
pass from the live members to `c` at the common type. This gives the types at the class corners
(`BentCellPremises.pieceTypesMem_of_classSplitTy`) and the positions and carriers there
(`BentCellPremises.cornerPartsMem_of_classSplitTy`), from the laws of the turned pair actions at the members at any
type at the vacuum of the member (`BentCellPremises.TurnedLawsTy`, from the whole turned laws by
`BentCellPremises.turnedLawsTy_of_whole`).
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

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {ls : Set (Fin R.letters)}

end RecordDatum.WholeLifts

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

open scoped Notation.SAB Notation.tyKm Notation.Pf Notation.κc Notation.MLt_MRt Notation.tyC Notation.PckZ
  Notation.WTR_WTL

include Np in
/-- **The laws of the turned pair actions at the members at any type at the vacuum of the member**
(Lemmas 15.17 and 15.24): at every member below a corner read as `1` and every piece live there, every whole type at
the vacuum of the member whose cut units fix the piece cut by the member has the host pair laws on that piece. -/
def BentCellPremises.TurnedLawsTy (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (_ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K), Mb c₀ e →
    ∀ (a : Fin (Ib).datum.slotMatePieces) (t : B.Cw.vacua.WT), ocut (Rb) e (rdW a) ≠ 0 → t.1 = vsel e a →
      PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a t →
      B.Cw.vacua.HostPairLaws (P := Pf a) (κc) t.1 t.2.1 t.2.2.1 (MLt t a) (MRt t a) (PckZ e a)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
