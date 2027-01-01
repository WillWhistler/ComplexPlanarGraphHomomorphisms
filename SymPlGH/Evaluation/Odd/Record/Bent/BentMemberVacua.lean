module

public import SymPlGH.Evaluation.Odd.Record.EntryBentInstance
public import SymPlGH.Evaluation.Odd.Record.VacuaCentralCut
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberExteriorCut
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The members below a corner of the bend datum pass the vacua of the cell

Lemmas 15.16 and 15.17 (an available
projection is an actual bimodule projection), Lemmas 15.16 and 15.17 at the empty word.

A member below a corner `c₀` of the bend datum is a cut `h c₀` of the corner by a central idempotent `h`. The corner
passes the vacua of the cell (the field `hcV` of the cell premises). When the cut of the empty word by `h`, carried
to the words of wire letters, is realized at the bend frame, the projection rule on the words of wire letters gives
the equality of the two actions of `h` on every vacuum (`RecordVacua.availableCuts_of_projRule`), and so the member
passes the vacua (`RNatCell.BentCellPremises.member_passes_vacua`). This is the vacuum passage that the cut exterior
actions at the member use (`FrobNewCodes.Placement.bentExterior_cut_laws_member`).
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

namespace RNatCell

variable {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Ib_Wb_etc_bent SymPlGH.Evaluation.Odd.Record.Notation.WFPB
  SymPlGH.Evaluation.Odd.Record.Notation.Rb_lawsb

/-- **A member below a corner passes the vacua of the cell** (Section 15): for an atom `c₀` of the
scalars of the whole lifts passing the embedded letters and a central idempotent `h` whose cut of the empty word,
carried to the words of wire letters, is realized at the bend frame, the projection rule on the words of wire letters
gives that `h` passes every vacuum, and so does `h c₀`. -/
theorem BentCellPremises.member_passes_vacua (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    {c₀ h : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hh : (Rb).IsCentral h) (hhh : (Rb).prod h h = h)
    (hA : (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocut (Rb) h (oid (lawsb) [])))) (v : B.Cw.vacua.V) :
    ocut (Rb) ((Rb).prod h c₀) (B.Cw.vacua.e v) = rcut (lawsb) ((Rb).prod h c₀) (B.Cw.vacua.e v) :=
  RecordDatum.ocut_eq_rcut_prod hh hc.1.1.1
    (RecordVacua.availableCuts_of_projRule B.Fl hw hh hhh hA v h rfl) (B.hcV c₀ hc v)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
