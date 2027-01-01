module

public import SymPlGH.Problem.Numbered.NumberedRationalChordContacts
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Assign finite cell numbers to an original chord window

The census uses two label slots per chord and one slot for an
empty chord roster. The first occurrence is the cell's canonical
number even when several distinct chords meet the same cell.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev Q_numberedRationalChordCensus := ratBitEncoding
abbrev NumberedRationalChordCensus.P := prodBitEncoding Q_numberedRationalChordCensus Q_numberedRationalChordCensus
open NumberedRationalChordCensus
abbrev NumberedRationalChordCensus.Chord := rationalSweptSegmentEncoding
abbrev NumberedRationalChordCensus.Chords := listBitEncoding Chord
abbrev B_numberedRationalChordCensus := boolBitEncoding
abbrev NumberedRationalChordCensus.Label := listBitEncoding B_numberedRationalChordCensus
abbrev NumberedRationalChordCensus.Census := listBitEncoding Label
abbrev NumberedRationalChordCensus.Flanks := prodBitEncoding Label Label

/-- Keep the original side slots. An empty window has one cell. -/
def rationalChordCellCensusProgram : Program (List RationalSweptSegment) (List (List Bool)) Chords Census := by
  let empty := (equalFramedLists Chord).comp ((Program.identity Chords).fanout (constant Chords Chords []))
  let lists := mapFramedList (listFixedPrograms Flanks Label [projectFirst Label Label,projectSecond Label Label])
  let catalogue := (flattenFramedList Label).comp (lists.comp rationalChordContactLabelsProgram)
  exact (selectByBool Census).comp (empty.fanout ((constant Chords Census [[]]).fanout catalogue))

/-- Find the canonical cell number in the computed side census. -/
def rationalChordCellNumberProgram : Program (RationalPlanePoint × List RationalSweptSegment) ℕ
    (prodBitEncoding P Chords) natBitEncoding :=
  (firstIndexFramedList Label).comp
    (rationalChordCellLabelProgram.fanout (rationalChordCellCensusProgram.comp (projectSecond P Chords)))

/-- The chord cell number of a point is the position of its cell label in the census. -/
@[simp] theorem rationalChordCellNumberProgram_run (x : RationalPlanePoint) (chords : List RationalSweptSegment) :
    rationalChordCellNumberProgram.run (x,chords) =
      (rationalChordCellCensusProgram.run chords).idxOf (rationalChordCellLabelProgram.run (x,chords)) := by
  simp [rationalChordCellNumberProgram]

end SymPlGH.Source

namespace PlanarHom.MultiGraph

open SymPlGH.Source SymPlGH.Complexity.Structured Set unitInterval

variable {n : ℕ} (H : Plane ≃ₜ Plane) (chords : Fin n → RationalSweptSegment)
  (pOn : ∀ i : Fin n, rationalRoundChordStart H chords i ∈ frontier (homeomorphicClosedDisk H))
  (qOn : ∀ i : Fin n, rationalRoundChordEnd H chords i ∈ frontier (homeomorphicClosedDisk H))
  (different : ∀ i : Fin n, rationalRoundChordStart H chords i ≠ rationalRoundChordEnd H chords i)
  (apart : Pairwise fun i j : Fin n => Disjoint
    (range (roundDiskChord H (rationalRoundChordStart H chords i) (rationalRoundChordEnd H chords i)))
    (range (roundDiskChord H (rationalRoundChordStart H chords j) (rationalRoundChordEnd H chords j))))

end PlanarHom.MultiGraph
