module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# The letters of the wire datum read on words of wire letters (Lemma 15.17)

Lemma 15.17 (the bundles have actual half-passages through V and V^v, with the source
identification; the coordinates of the fused letter of a shore and of the wire word are one
type, and its passage is that of the wire word letter by letter; the fused letters are identified with the wire
words by unitaries; the passage of the host through a letter is the tensor product of the two strand passages).

In the wire datum the wire letters `wire` and `wireDual` are read on themselves, the fused letter of the left shore on
the wire word `[wireDual, wire]` by the matching of coordinates (`fusedWireIso`), and the fused letter of the right
shore on `[wireDual, wire]` through the source (`fusedSourceIso`) (`wireFl`, `wireφ`). For realized vacua passing each
fused letter by the cable of their passages through its wire word, transported along its identification, these are
letters read on words of wire letters (`wireFusedLetters`), so the projection rule for their resolved densities
reduces to the words of wire letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The word of wire letters of a letter of the wire datum**: each wire letter itself, the fused letter of the left
shore the wire word `[wireDual, wire]`, the fused letter of the right shore `[wireDual, wire]` too. -/
def wireFl (c : Fin (X.adjoinWireDatum E false).letters) : List (Fin (X.adjoinWireDatum E false).letters) :=
  Fin.cases (motive := fun _ => List (Fin (X.adjoinWireDatum E false).letters)) [RecordDatum.wire]
    (fun i => Fin.cases (motive := fun _ => List (Fin (X.adjoinWireDatum E false).letters)) [RecordDatum.wireDual]
      (fun b => Fin.cases (motive := fun _ => List (Fin (X.adjoinWireDatum E false).letters))
        [RecordDatum.wireDual, RecordDatum.wire]
        (fun j => Fin.cases (motive := fun _ => List (Fin (X.adjoinWireDatum E false).letters))
          [RecordDatum.wireDual, RecordDatum.wire] (fun l => l.elim0) j) b) i) c

variable (laws : (X.adjoinWireDatum E false).Laws)

/-- **The reading of a letter of the wire datum on its word of wire letters**: the identity on a wire letter, the
matching of coordinates on the fused letter of the left shore, the identification through the source on the fused
letter of the right shore. -/
def wireφ (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin (X.adjoinWireDatum E false).letters) :
    (X.adjoinWireDatum E false).OMap [c] (X.wireFl R E c) :=
  Fin.cases (motive := fun c => (X.adjoinWireDatum E false).OMap [c] (X.wireFl R E c))
    (RecordDatum.oid laws [RecordDatum.wire])
    (fun i => Fin.cases (motive := fun i => (X.adjoinWireDatum E false).OMap [i.succ] (X.wireFl R E i.succ))
      (RecordDatum.oid laws [RecordDatum.wireDual])
      (fun b => Fin.cases
        (motive := fun b => (X.adjoinWireDatum E false).OMap [b.succ.succ] (X.wireFl R E b.succ.succ))
        (X.fusedWireIso E laws)
        (fun j => Fin.cases
          (motive := fun j => (X.adjoinWireDatum E false).OMap [j.succ.succ.succ] (X.wireFl R E j.succ.succ.succ))
          (X.fusedSourceIso R E laws UL) (fun l => l.elim0) j) b) i) c

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
