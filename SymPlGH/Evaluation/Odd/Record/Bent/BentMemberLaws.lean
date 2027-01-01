module

public import SymPlGH.Evaluation.Odd.Record.EntryBentHostParts
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The members below a corner (Lemmas 15.17 and 15.24)

Lemma 15.17 (`h Y = Y k`, and the mate satisfies `kΘ^∨e = Θ^∨e`; a transported index is used at the far end of
a passage), Lemma 15.24 (the type is fixed along live transport, while the support moves with each reader).

A member relation `Mb c₀ e` (`e` a member below the corner `c₀`) is lawful (`RNatCell.MemberLaws`) when every member
lies below its corner, is a central idempotent, and every member at which a genuine dual piece is live is carried to a
member of the same corner through the reader of the slot piece, read through the mate. The members are self-adjoint
(`RNatCell.MemberLaws.star`).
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



/-- **The laws of the members below the corners** (Lemmas 15.17 and 15.24): every member `e` of a corner `c₀` lies
below it and is a central idempotent, and at every member and live genuine dual piece there is a member `e'` of the
same corner with `e (Θ^∨) = (Θ^∨) e'` for the mate `Θ^∨` of the reader of the slot piece. -/
structure MemberLaws (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop where
  below : ∀ c₀ e, Mb c₀ e → (Rb).prod e c₀ = e
  central : ∀ c₀ e, Mb c₀ e → (Rb).IsCentral e
  idem : ∀ c₀ e, Mb c₀ e → (Rb).prod e e = e
  transport : ∀ c₀ e, Mb c₀ e → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    ocut (Rb) e (rdW ((Ib).datum.smMateAt b j)) ≠ 0 → ∃ e', Mb c₀ e' ∧
      ocut (Rb) e (mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) =
        rcut (lawsb) e' (mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j))))

/-- **The members are self-adjoint** (Lemma 15.17: a central idempotent is self-adjoint). -/
theorem MemberLaws.star {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop} (h : MemberLaws R' X E Mb)
    {c₀ e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) : (Rb).star e = e :=
  RecordDatum.star_eq_of_centralIdem (lawsb) (h.central c₀ e he) (h.idem c₀ e he)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
