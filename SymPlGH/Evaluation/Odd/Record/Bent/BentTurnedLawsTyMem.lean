module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentClassCornerPartsTy
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsMem
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The laws of the turned pair actions at the members at any type from the member reader laws (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

The commutation of the reader cut by a member with the whole turned actions at the vacuum of the type chosen at the
member (`BentCellPremises.WholeReadersLeftMem`, `WholeReadersRightMem`) is a statement at the vacuum `vsel e a` of the
member, since that type has the vacuum of the member. With the module laws of the whole turned actions at every vacuum
(`BentCellPremises.WholeTurnedLaws`) it gives the host pair laws at every type at that vacuum whose cut units fix the
piece (`BentCellPremises.turnedLawsTy_of_wholeMem`), the input of the class corners with one explicit type list.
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

open scoped Notation.SAB Notation.tyKm Notation.Pf Notation.κc Notation.MLt_MRt Notation.tyC Notation.PckZ
  Notation.WTR_WTL

set_option maxHeartbeats 300000 in
include Np in
/-- **The laws of the turned pair actions at the members at any type from the whole turned laws and the member reader
laws** (Lemmas 15.17 and 15.24): the commutation of the readers cut by the members with the whole
turned actions at the vacuum of the type chosen at each member is the commutation at the vacuum of the member, so
the laws at the given type follow from `BentCellPremises.turnedLawsAt_of_whole`. -/
theorem BentCellPremises.turnedLawsTy_of_wholeMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    (hW : ∀ v : B.Cw.vacua.V,
      ((B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v) ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫ WTR v =
          (α_ _ _ _).hom ≫ (B.Cw.vacua.rH v ◁ WTR v) ≫ WTR v ∧
        ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ (B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v)) ≫ WTL v =
          (α_ _ _ _).inv ≫ (WTL v ▷ B.Cw.vacua.rH v) ≫ WTL v)
    (hL : B.WholeReadersLeftMem Mb vsel hP) (hR : B.WholeReadersRightMem Mb vsel hP) :
    B.TurnedLawsTy Mb vsel := by
  intro c₀ hc hζ e he a t ha ht hu
  have e1 : B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) a =
      B.pieceTyMem Mb vsel hP hc hζ he a := RecordDatum.RecordVacua.cornerTy_live ha
  have hv : (B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) a).1 = vsel e a :=
    (congrArg Sigma.fst e1).trans (B.pieceTyMem_spec Mb vsel hP hc hζ he ha).1
  have hL' := hL c₀ hc hζ e he a ha
  have hR' := hR c₀ hc hζ e he a ha
  obtain ⟨v, i, j, d⟩ := t
  have h2 := hv.trans (show v = vsel e a from ht).symm
  subst h2
  exact B.turnedLawsAt_of_whole hc e a ⟨_, i, j, d⟩ (hW _) hL' hR' hu

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
