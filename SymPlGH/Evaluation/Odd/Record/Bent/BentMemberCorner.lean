module

public import SymPlGH.Evaluation.Odd.Record.EntryBentInstance
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The types of the selected pieces and the laws of the turned pair actions at the members below a corner
(Section 15)

Lemma 15.17 (the copies `E_w` and the trace summed over them), Lemma 15.24.

The surviving block of a piece is unique on each copy, not on the corner: the corner `c₀` (an atom of the scalars
passing the embedded letters, read as `1`) keeps its outer role, and the pieces are typed at the members `e` below it
(`Mb c₀ e`). `BentCellPremises.PieceTypesMem` asks at every member and live piece a type at the vacuum `vsel e a` with
`e` below its incidence whose cut units act as the identity on the piece cut by `e`; `BentCellPremises.pieceTyMem`
chooses it. `BentCellPremises.TurnedLawsMem` states the laws of the turned pair actions of the host of that type, with
the reader cut by the member, after the cut by the incidence of the corner type, and
`BentCellPremises.turnedLawsMem_of_parts` gives them from the contraction identities and the reader laws.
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

open scoped Notation.tyK_MLk_etc Notation.Pf Notation.κc Notation.Pck_2 Notation.SAB

include Np in
/-- **The types of the selected pieces at the members below every corner** (Lemmas 15.17 and 15.24):
at every atom `c₀` of
the scalars passing the embedded letters read as `1`, every member `e` below it (`Mb c₀ e`) and every piece live at
`e`, a whole type at the vacuum `vsel e a` with `e` below its incidence whose cut units act as the identity on the
piece cut by `e`. -/
def BentCellPremises.PieceTypesMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) : Prop :=
  ∀ {c₀ : (Rb).Reg → (Ib).L.K}, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 → ∀ e, Mb c₀ e →
    ∀ a, ocut (Rb) e (rdW a) ≠ 0 → ∃ t : B.Cw.vacua.WT, t.1 = vsel e a ∧
      (Rb).prod e (B.Cw.vacua.wholeLifts.inc t) = e ∧ PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a t

include Np in
/-- **A type of every piece at a member, at the vacuum of the piece.** -/
theorem BentCellPremises.exists_pieceTyMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) (a : Fin (Ib).datum.slotMatePieces) :
    ∃ t : B.Cw.vacua.WT, ocut (Rb) e (rdW a) ≠ 0 → t.1 = vsel e a ∧
      (Rb).prod e (B.Cw.vacua.wholeLifts.inc t) = e ∧
        PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a t := by
  by_cases ha : ocut (Rb) e (rdW a) = 0
  · exact ⟨B.cornerType hc, fun h => absurd ha h⟩
  · obtain ⟨t, ht⟩ := hP hc hζ e he a ha
    exact ⟨t, fun _ => ht⟩

include Np in
/-- **The type of a piece at a member** (Section 15), at the vacuum of the piece. -/
def BentCellPremises.pieceTyMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) (a : Fin (Ib).datum.slotMatePieces) : B.Cw.vacua.WT :=
  Classical.choose (B.exists_pieceTyMem Mb vsel hP hc hζ he a)

include Np in
/-- The specification of the selected piece types at the members below a corner. -/
theorem BentCellPremises.pieceTyMem_spec (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) {a : Fin (Ib).datum.slotMatePieces} (ha : ocut (Rb) e (rdW a) ≠ 0) :
    (B.pieceTyMem Mb vsel hP hc hζ he a).1 = vsel e a ∧
      (Rb).prod e (B.Cw.vacua.wholeLifts.inc (B.pieceTyMem Mb vsel hP hc hζ he a)) = e ∧
        PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a (B.pieceTyMem Mb vsel hP hc hζ he a) :=
  Classical.choose_spec (B.exists_pieceTyMem Mb vsel hP hc hζ he a) ha

include Np in
/-- **The laws of the turned pair actions at the members below every corner** (Lemmas 15.17 and 15.24): at every corner
read as `1`, every member below it and every piece live at the member, the turned pair actions of the host of the type
of the piece at the member, the left one cut by its block `i` and the right one by its block `j`, satisfy the laws of
the host carrier with the reader cut by the member carried to the pair, after the cut by the incidence of the corner
type. -/
def BentCellPremises.TurnedLawsMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      B.Cw.vacua.HostPairLaws (P := Pf a) (κc) (tyK a).1 (tyK a).2.1 (tyK a).2.2.1 (MLk a) (MRk a) (Pck a)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
