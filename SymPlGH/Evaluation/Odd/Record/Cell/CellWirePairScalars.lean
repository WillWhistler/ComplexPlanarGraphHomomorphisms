module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.WordPassScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The scalars of the host of the cell passing the embedded letters from the wire pair (Section 15)

Lemma 15.17 (the position conditions use the copied uniform control of `Z` on the two sides
of each letter), Lemma 15.17 (the scalars of the whole lifts passing the letters).

Every letter of the datum with the wire other than the wire letters is read on the wire pair `[wireDual, wire]`
(`ResolvedChargedData.wireFl_eq_of_not_wire`), and the host of the cell is that pair four times. So a central element
passing the wire pair passes every embedded letter and every doubled host word, hence lies in the algebra of the
scalars of the whole lifts of the host passing the embedded letters (`RNatCell.CellBentData.mem_of_passWirePair`).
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

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **Every letter of the wire datum other than the wire letters is read on `[wireDual, wire]`.** -/
theorem wireFl_eq_of_not_wire (c : Fin (X.adjoinWireDatum E false).letters) (hc : ¬ X.WireLetter R E c) :
    X.wireFl R E c = [RecordDatum.wireDual, RecordDatum.wire] := by
  revert hc
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact fun hc => absurd (Or.inl rfl) hc
  · exact fun hc => absurd (Or.inr rfl) hc
  · exact fun _ => rfl
  · exact fun _ => rfl

end ResolvedChargedData

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A central element passing a word passes the word four times.** -/
theorem cut_oid_four {z : R.Reg → L.K} (hz : R.IsCentral z) {w : List (Fin R.letters)}
    (hw : ocut R z (oid laws w) = rcut laws z (oid laws w)) :
    ocut R z (oid laws (List.replicate 4 w).flatten) = rcut laws z (oid laws (List.replicate 4 w).flatten) := by
  have e : (List.replicate 4 w).flatten = w ++ (w ++ (w ++ w)) := by
    simp only [List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [e]
  exact cut_oid_append hz hw (cut_oid_append hz hw (cut_oid_append hz hw hw))

end RecordDatum

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 Notation.lawsb_3

include Np in
/-- **A central element passing the wire pair is a scalar of the host of the cell passing the embedded letters**
(Section 15): the embedded letters are read on the wire pair, and the host is the wire pair four
times. -/
theorem CellBentData.mem_of_passWirePair (I : CellBentData Y Np R' X E) {g : (Rb).Reg → X.L.K}
    (hg : (Rb).IsCentral g)
    (hp : RecordDatum.ocut (Rb) g (RecordDatum.oid (lawsb) [RecordDatum.wireDual, RecordDatum.wire]) =
      RecordDatum.rcut (lawsb) g (RecordDatum.oid (lawsb) [RecordDatum.wireDual, RecordDatum.wire])) :
    ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).mem g := by
  refine RecordDatum.RecordVacua.FusedLetters.mem_scalarLetterAlgebra_of_fl I.fl
    (RecordDatum.WireCell.lifts_laws I.laws) hg (fun c hc => ?_) (fun v => ?_)
  · obtain ⟨x, rfl⟩ := hc
    have e : I.fl.fl (RecordDatum.wemb x) = [RecordDatum.wireDual, RecordDatum.wire] :=
      X.wireFl_eq_of_not_wire R' E _ (RecordDatum.not_wire_wemb x)
    rw [e]
    exact hp
  · have e : I.cw.vacua.host v = (List.replicate 4 [RecordDatum.wireDual, RecordDatum.wire]).flatten := I.hH
    rw [e]
    exact RecordDatum.cut_oid_four hg hp

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
