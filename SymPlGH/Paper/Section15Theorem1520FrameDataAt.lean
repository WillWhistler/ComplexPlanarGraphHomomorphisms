module

public import SymPlGH.Paper.Section15Theorem1520FrameData
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms

/-!
# The laws of a tree state at the class corners of the inputs at a record frame (Theorem 15.20, Steps 3–6)

At every class corner `c` below an atom `c₀` of the inputs `A` of the route at a record frame (`frameClassInputs`),
with the charts, code legs and generators of the inputs at `c`, the laws of a tree state of any shape hold for the
shared data of the slot pieces with the fitted blocks of any table of stored blocks over lawful readings at the atoms
below `c`, at any bound (`frameClassInputs_cornerTreeLaws`); a table exists at every bound
(`EntryCornerInputs.exists_storedTable_at`), and the class corner passes the readers of these shared data
(`EntryCornerInputs.passingCornerAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hW : W.Laws} {C : WireCell (adjoinWire_laws I.laws hW)}
  {hC : C.Laws} {hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
    (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a}
  {c : (I.datum.adjoinWire W).Reg → I.L.K}

/-- **A table of stored blocks at every bound** (Theorem 15.20, Step 6) at the inputs of the route at a corner, over
lawful readings at the atoms below it: finite type at the boundaries of the physical frame of the inputs
(`exists_storedTable`). -/
theorem EntryCornerInputs.exists_storedTable_at (K : EntryCornerInputs I W hW C hC hmin c)
    (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts C).Atom, (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par e)
    (hρT : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 → (ρT e).Laws) (bound : ℕ) :
    Nonempty ((WireCell.lifts C).StoredTable K.CL K.X K.Ch ((WireCell.lifts C).dim ∘ K.Ch.ty) (fun _ => par) ρT bound
      fun e => (I.datum.adjoinWire W).prod e.1 c = e.1) :=
  exists_storedTable K.hcl K.top K.finite K.hX (WireCell.lifts_laws hC) _ hρT bound

/-- **The corner of the inputs of the route as a corner passing the readers** of the shared data of the slot pieces
with the fitted blocks of a table: the corner `c`, the readers cut by `c` with the charts of the inputs. -/
def EntryCornerInputs.passingCornerAt (K : EntryCornerInputs I W hW C hC hmin c)
    (hc : (I.datum.adjoinWire W).IsCentral c) (hci : (I.datum.adjoinWire W).prod c c = c)
    (hcs : (I.datum.adjoinWire W).star c = c)
    (hpass : ∀ a, ocut (I.datum.adjoinWire W) c (wireSlotReader W (adjoinWire_laws I.laws hW) a) =
      rcut (adjoinWire_laws I.laws hW) c (wireSlotReader W (adjoinWire_laws I.laws hW) a))
    (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    {ρT : ∀ e : (WireCell.lifts C).Atom, (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par e}
    (hρT : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 → (ρT e).Laws) {bound : ℕ}
    (T : (WireCell.lifts C).StoredTable K.CL K.X K.Ch ((WireCell.lifts C).dim ∘ K.Ch.ty) (fun _ => par) ρT bound
      fun e => (I.datum.adjoinWire W).prod e.1 c = e.1) :
    (WireCell.lifts C).PassingCorner (wireTableShared I W hW (WireCell.lifts_laws hC) par hρT T) :=
  ⟨c, wireCornerReaders I W hW c, K.Ch, K.hCh, fun _ => rfl, K.hR, hc, hci, hcs, hpass, K.hreach⟩

theorem EntryCornerInputs.passingCornerAt_c (K : EntryCornerInputs I W hW C hC hmin c) hc hci hcs hpass par {ρT} hρT
    {bound} T : (K.passingCornerAt hc hci hcs hpass par (ρT := ρT) hρT (bound := bound) T).c = c := rfl

theorem EntryCornerInputs.passingCornerAt_Ch (K : EntryCornerInputs I W hW C hC hmin c) hc hci hcs hpass par {ρT} hρT
    {bound} T : HEq (K.passingCornerAt hc hci hcs hpass par (ρT := ρT) hρT (bound := bound) T).Ch K.Ch := HEq.rfl

end Inputs

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

set_option maxHeartbeats 4000000 in
/-- **The laws of a tree state at every class corner of the inputs at a record frame** (Theorem 15.20, Steps 3–6):
at a class corner `c` below an atom `c₀` read as `1` of the inputs `A` of the route at the record frame, with the
charts, code legs and generators of the inputs `K` at `c`, for every parity, lawful readings at the atoms below `c`
and table of stored blocks over them at any bound, the laws of a tree state of any shape at `c` for the shared data
of the slot pieces with the fitted blocks of the table (`RNatCell.BentCornerPartsMem.cornerTreeLaws`, at the
positions and carriers of the inputs). -/
theorem frameClassInputs_cornerTreeLaws {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} {cell : RNatCell S C finite}
    {N : FrobNewCodes S} {Np : N.Placement}
    {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
    {X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
    {E : X.ExtendedReaders}
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hatoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a)
    (B : RNatCell.BentCellPremises cell Np R' X E) {Mb : _ → _ → Prop} (hMb : RNatCell.MemberLaws R' X E Mb)
    (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb) (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb)
    (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb) (hor : B.ClassOrth Mb) (hS : B.ClassScalar Mb)
    (hP : B.CornerPartsMem Mb)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
      (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
        (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
          (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
            (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f)) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    let A := frameClassInputs (Mb := Mb) rd hδ hav hsupp hatoms B hMb hV hT hcr hcl hcov hcovr hor hS hP hw
    ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K)
      (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (c : (I.datum.adjoinWire A.W).Reg → I.L.K)
      (hcls : A.cls c₀ c),
    let K := A.corner c₀ hc₀ hζ c hcls
    ∀ (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts A.C).Atom,
        (WireCell.lifts A.C).AtomReading K.Ch.ty ((WireCell.lifts A.C).dim ∘ K.Ch.ty) par e)
      (hρT : ∀ e : (WireCell.lifts A.C).Atom, (I.datum.adjoinWire A.W).prod e.1 c = e.1 → (ρT e).Laws) {bound : ℕ}
      (T : (WireCell.lifts A.C).StoredTable K.CL K.X K.Ch ((WireCell.lifts A.C).dim ∘ K.Ch.ty) (fun _ => par) ρT
        bound fun e => (I.datum.adjoinWire A.W).prod e.1 c = e.1),
      CornerTreeLaws (WireCell.lifts A.C) (wireTableShared I A.W A.hW (WireCell.lifts_laws A.hC) par hρT T) c K.Ch
        K.CL K.X := by
  intro I A c₀ hc₀ hζ c hcls K par ρT hρT bound T
  kernel_exact crossApp% (@RNatCell.BentCornerPartsMem.cornerTreeLaws) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite ‹Nonempty pair.rightSupport› ‹Nonempty pair.leftSupport› cell N
    Np Cd k' R' X E rd hδ hav hsupp B c₀ hc₀ Mb (Exists.choose (crossApp% hP c₀ hc₀ hζ))
    (Classical.choice (Exists.choose_spec (crossApp% hP c₀ hc₀ hζ))) hMb hV c hcls (crossApp% hT c₀ c hcls)
    (crossApp% hcr c₀ c hcls) (crossApp% hcl c₀ c hcls) (And.left (crossApp% hS c₀ c hcls)) hw par ρT hρT bound T

end SymPlGH.Paper.EntryForm
