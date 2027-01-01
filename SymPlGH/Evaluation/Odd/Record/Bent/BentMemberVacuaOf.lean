module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberVacua
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireMemberCut
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The members cut by available projections pass the vacua (Section 15)

See Section 15.

A member below a corner `c₀` is a cut `h c₀` by a central idempotent `h` whose cut of the empty word is realized at
the member frame placement of the bend datum. Carrying that cut to the words of wire letters keeps it realized
(`LinePlacement.realized_flatConj`), so the member passes every vacuum of the cell
(`BentCellPremises.member_passes_vacua`): `BentCellPremises.memberVacua_of_cutsRealized`. At the datum with the wire
the cut of the empty word by an element with actual image is realized
(`FrobNewCodes.Placement.bendAdjoin_realized_ocut_of_act`, from `bendWire_realized_ocut_of_act`), so the members cut
by nonzero available projections pass the vacua (`BentCellPremises.memberVacua_of_available`). The conclusions are
`B.MemberVacua Mb` unfolded.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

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

open scoped Notation.Ib_Wb_etc_bent Notation.WFPB Notation.Rb_lawsb Notation.SAB

namespace RNatCell

variable {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

/-- **The members cut by central idempotents with realized cuts pass the vacua** (Section 15): for a
member relation whose members are cuts `h c₀` of atoms `c₀` by central idempotents `h` whose cut of the empty word is
realized at the bend frame, every member passes every vacuum of the cell. -/
theorem BentCellPremises.memberVacua_of_cutsRealized (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb))
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (hMb : ∀ c₀ e, Mb c₀ e → (SAB).IsAtom c₀ ∧ ∃ h : (Rb).Reg → (Ib).L.K, (Rb).IsCentral h ∧
      (Rb).prod h h = h ∧ (WFPB).ORealized R'.ι (lawsb) (ocut (Rb) h (oid (lawsb) [])) ∧ (Rb).prod h c₀ = e) :
    ∀ c₀ e, Mb c₀ e → ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v) := by
  intro c₀ e he v
  obtain ⟨hc, h, hh, hhh, hA, rfl⟩ := hMb c₀ e he
  exact B.member_passes_vacua hw hc hh hhh
    (LinePlacement.realized_flatConj hRP R'.iso (fun g => local_adjoint C cell.conj cell.keep g) B.Fl B.hreal hA) v

/-- **The members cut by nonzero available projections pass the vacua** (Section 15): for a member relation
whose members are cuts `h c₀` of atoms `c₀` by nonzero central idempotents `h` with available image, every member
passes every vacuum of the cell. -/
theorem BentCellPremises.memberVacua_of_available (B : BentCellPremises cell Np R' X E)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb))
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (hMb : ∀ c₀ e, Mb c₀ e → (SAB).IsAtom c₀ ∧ ∃ h : (Rb).Reg → (Ib).L.K, (Rb).IsCentral h ∧
      (Rb).prod h h = h ∧ h ≠ 0 ∧ ComplexRecordData.AvailableProj (C := X.complexData)
        ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R')
        (fun a => X.L.complexEmbedding (h a)) ∧ (Rb).prod h c₀ = e) :
    ∀ c₀ e, Mb c₀ e → ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v) := by
  refine B.memberVacua_of_cutsRealized hw hRP Mb fun c₀ e he => ?_
  obtain ⟨hc, h, hh, hhh, h0, hav, he'⟩ := hMb c₀ e he
  have hne : (fun a => X.L.complexEmbedding (h a)) ≠ 0 := by
    intro hz
    apply h0
    funext a
    exact X.L.complexEmbedding.injective ((congrFun hz a).trans (map_zero _).symm)
  exact ⟨hc, h, hh, hhh,
    FrobNewCodes.Placement.bendAdjoin_realized_ocut_of_act Np R' cell X E rd h (hav.2.2.resolve_left hne), he'⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
