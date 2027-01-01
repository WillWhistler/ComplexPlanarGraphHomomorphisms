module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberLaws
public import SymPlGH.Evaluation.Odd.Record.ClassCornerSums
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The member laws, the passage of the readers and of the vacua at the class corners (Section 15)

Lemma 15.17 (central cuts; a class closed under the live transport of the readers and its
reverse passes them), Lemmas 15.23 and 15.24.

On the route the member relation of the bent corner is a relation `Mc` of class corners: central idempotents below
the corner, each the sum of finitely many members (`Mb`). Here:

* a class corner closed under the live transport of the readers of the slot pieces and the genuine dual pieces and its
  reverse passes them (`RNatCell.classMates_of_liveTransport`); passing the readers of the slot pieces is
  enough (`classMates_of_slotReaders`): the reader of a genuine dual piece is the mate of the reader of its slot;
* class corners passing the readers satisfy the member laws, each class corner its own transported member
  (`memberLaws_of_classMates`);
* a sum of members passing the vacua passes them (`BentCellPremises.classVacua_of_members`).

The conclusions are stated as the bodies of the laws `ClassMates` and `MemberVacua` of the route at the members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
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


variable {cell Np}

open scoped Notation.SAB

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The member laws at class corners passing the readers** (Lemmas 15.17 and 15.24): class corners below their
corner, central idempotents passing the readers of the pieces, satisfy the member laws, each class corner the member
transported from itself. -/
theorem memberLaws_of_classMates (Mc : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (hbelow : ∀ c₀ c, Mc c₀ c → (Rb).prod c c₀ = c) (hcen : ∀ c₀ c, Mc c₀ c → (Rb).IsCentral c)
    (hidem : ∀ c₀ c, Mc c₀ c → (Rb).prod c c = c)
    (hmates : ∀ c₀ c, Mc c₀ c → ∀ a : Fin (Ib).datum.slotMatePieces, ocut (Rb) c (rdW a) = rcut (lawsb) c (rdW a)) :
    MemberLaws R' X E Mc where
  below := hbelow
  central := hcen
  idem := hidem
  transport := fun c₀ c hc _ _ _ => ⟨c, hc, ocut_eq_rcut_mateLetter (hcen c₀ c hc)
    (obimod_wireSmReader (Ib).laws (hWb) _) (hmates c₀ c hc _)⟩

variable {R' X E} in
/-- **Sums of members passing the vacua pass them** (Section 15): when every class corner is the sum of
finitely many members of its corner and every member passes the projection of every vacuum, so does every class
corner. -/
theorem BentCellPremises.classVacua_of_members (B : BentCellPremises cell Np R' X E)
    (Mb Mc : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (hV : ∀ c₀ e, Mb c₀ e → ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v))
    (hsum : ∀ c₀ c, Mc c₀ c → ∃ (ι : Type) (_ : Fintype ι) (m : ι → (Rb).Reg → (Ib).L.K),
      (∀ i, Mb c₀ (m i)) ∧ c = ∑ i, m i) :
    ∀ c₀ c, Mc c₀ c → ∀ v, ocut (Rb) c (B.Cw.vacua.e v) = rcut (lawsb) c (B.Cw.vacua.e v) := by
  intro c₀ c hc v
  obtain ⟨ι, _, m, hm, rfl⟩ := hsum c₀ c hc
  exact ocut_eq_rcut_of_finsum m fun i => hV c₀ _ (hm i) v

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
