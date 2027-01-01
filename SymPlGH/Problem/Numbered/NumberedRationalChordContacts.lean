module

public import SymPlGH.Problem.Numbered.NumberedRationalChordCell
public import SymPlGH.Problem.RoundChordCellLabels
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# The cell labels of the two sides of each original chord

The fixed stencil evaluates all signs at that chord's exact
midpoint. The selected coordinate is then written once for each
side. The other coordinates are shared.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev Q_numberedRationalChordContacts := ratBitEncoding
abbrev NumberedRationalChordContacts.P := prodBitEncoding Q_numberedRationalChordContacts Q_numberedRationalChordContacts
open NumberedRationalChordContacts
abbrev NumberedRationalChordContacts.N := natBitEncoding
abbrev NumberedRationalChordContacts.Chord := rationalSweptSegmentEncoding
abbrev NumberedRationalChordContacts.Chords := listBitEncoding Chord
abbrev B_numberedRationalChordContacts := boolBitEncoding
abbrev NumberedRationalChordContacts.Label := listBitEncoding B_numberedRationalChordContacts
abbrev NumberedRationalChordContacts.Flanks := prodBitEncoding Label Label
abbrev NumberedRationalChordContacts.Input := prodBitEncoding Chords (prodBitEncoding N Chord)

/-- The midpoint of a rational chord. -/
def rationalChordMidpoint (c : RationalSweptSegment) : RationalPlanePoint :=
  ((c.1.1+c.2.1)/2,(c.1.2+c.2.2)/2)

/-- The polynomial-time program sending `c` to `rationalChordMidpoint c`. -/
def rationalChordMidpointProgram : Program RationalSweptSegment RationalPlanePoint Chord P := by
  let a := projectFirst P P
  let b := projectSecond P P
  let midpoint (x : Program RationalPlanePoint ℚ P Q_numberedRationalChordContacts) :=
    rationalMultiplication.comp ((rationalAddition.comp ((x.comp a).fanout (x.comp b))).fanout (constant Chord Q_numberedRationalChordContacts (1/2)))
  exact (midpoint (projectFirst Q_numberedRationalChordContacts Q_numberedRationalChordContacts)).fanout (midpoint (projectSecond Q_numberedRationalChordContacts Q_numberedRationalChordContacts))

/-- Running `rationalChordMidpointProgram` on `c` returns `rationalChordMidpoint c`. -/
@[simp] theorem rationalChordMidpointProgram_run (c : RationalSweptSegment) :
    rationalChordMidpointProgram.run c = rationalChordMidpoint c := by
  simp [rationalChordMidpointProgram,rationalChordMidpoint,div_eq_mul_inv]

def rationalChordContactClient : Program (List RationalSweptSegment × (ℕ × RationalSweptSegment))
    (List Bool × List Bool) Input Flanks := by
  let chords := projectFirst Chords (prodBitEncoding N Chord)
  let entry := projectSecond Chords (prodBitEncoding N Chord)
  let index := (projectFirst N Chord).comp entry
  let midpoint := rationalChordMidpointProgram.comp ((projectSecond N Chord).comp entry)
  let bits := rationalChordCellLabelProgram.comp (midpoint.fanout chords)
  let put (upper : Bool) := (setFramedList B_numberedRationalChordContacts).comp ((index.fanout (constant Input B_numberedRationalChordContacts upper)).fanout bits)
  exact (put false).fanout (put true)

/-- Emit the negative and positive cell labels in original chord
order. -/
def rationalChordContactLabelsProgram :
    Program (List RationalSweptSegment) (List (List Bool × List Bool)) Chords (listBitEncoding Flanks) :=
  (indexedRetainedWordRow rationalChordContactClient).comp ((Program.identity Chords).fanout (Program.identity Chords))

/-- The contact labels of chord `i` are the cell label of its midpoint with bit `i` set to false
    and to true. -/
@[simp] theorem rationalChordContactLabelsProgram_run (chords : List RationalSweptSegment) :
    rationalChordContactLabelsProgram.run chords = chords.mapIdx (fun i c =>
      let label := rationalChordCellLabelProgram.run (rationalChordMidpoint c,chords)
      (label.set i false,label.set i true)) := by
  simp [rationalChordContactLabelsProgram,rationalChordContactClient]

end SymPlGH.Source

namespace PlanarHom.MultiGraph

open SymPlGH.Source SymPlGH.Complexity.Structured Set unitInterval PlaneDrawing

variable {n : ℕ} (H : Plane ≃ₜ Plane) (chords : Fin n → RationalSweptSegment)

variable (pOn : ∀ i : Fin n, rationalRoundChordStart H chords i ∈ frontier (homeomorphicClosedDisk H))
  (qOn : ∀ i : Fin n, rationalRoundChordEnd H chords i ∈ frontier (homeomorphicClosedDisk H)) (different : ∀ i : Fin n, rationalRoundChordStart H chords i ≠ rationalRoundChordEnd H chords i)
  (apart : Pairwise fun i j : Fin n => Disjoint (range (roundDiskChord H (rationalRoundChordStart H chords i) (rationalRoundChordEnd H chords i)))
    (range (roundDiskChord H (rationalRoundChordStart H chords j) (rationalRoundChordEnd H chords j))))

end PlanarHom.MultiGraph
