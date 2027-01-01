module

public import SymPlGH.Problem.RoundChordCellLabels
public import SymPlGH.Problem.Rational.RationalSweptSegmentRead
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# Read the numbered cells from a rational chord window

The original endpoint row supplies the orientation of each side
test. One bounded list scan computes the label of an open site.
Equal labels are exactly equality of measured cells.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev Q_numberedRationalChordCell := ratBitEncoding
abbrev NumberedRationalChordCell.P := prodBitEncoding Q_numberedRationalChordCell Q_numberedRationalChordCell
open NumberedRationalChordCell
abbrev NumberedRationalChordCell.Chord := rationalSweptSegmentEncoding
abbrev NumberedRationalChordCell.Chords := listBitEncoding Chord
abbrev B_numberedRationalChordCell := boolBitEncoding
abbrev NumberedRationalChordCell.Label := listBitEncoding B_numberedRationalChordCell
abbrev NumberedRationalChordCell.Input := prodBitEncoding P Chord

/-- The fixed arithmetic stencil for a strict side of one original
directed chord. -/
def rationalChordSideProgram : Program (RationalPlanePoint × RationalSweptSegment) Bool Input B_numberedRationalChordCell := by
  let point := projectFirst P Chord
  let chord := projectSecond P Chord
  let first := (projectFirst P P).comp chord
  let last := (projectSecond P P).comp chord
  let axis := rationalPlaneDifferenceProgram.comp (last.fanout first)
  let offset := rationalPlaneDifferenceProgram.comp (point.fanout first)
  let determinant := rationalPlaneCrossProgram.comp (axis.fanout offset)
  let negative := rationalSubtraction.comp ((constant Input Q_numberedRationalChordCell 0).fanout determinant)
  exact (ofFiniteDomain B_numberedRationalChordCell B_numberedRationalChordCell Bool.not).comp (rationalNonnegativeProgram.comp negative)

/-- The chord side program decides whether a point lies strictly to the left of a chord, by the
    sign of the cross product. -/
@[simp] theorem rationalChordSideProgram_run (x : RationalPlanePoint) (c : RationalSweptSegment) :
    rationalChordSideProgram.run (x,c) =
      decide (0 < rationalPlaneCross (rationalPlaneDifference c.2 c.1) (rationalPlaneDifference x c.1)) := by
  simp only [rationalChordSideProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    rationalPlaneCrossProgram_run,rationalPlaneDifferenceProgram_run,constant_run,rationalSubtraction_run,
    rationalNonnegativeProgram_run,ofFiniteDomain_run]
  apply Bool.eq_iff_iff.mpr
  simp

/-- Preserve the original chord order in the label. -/
def rationalChordCellLabelProgram :
    Program (RationalPlanePoint × List RationalSweptSegment) (List Bool) (prodBitEncoding P Chords) Label :=
  retainedWordRow rationalChordSideProgram

/-- Running `rationalChordCellLabelProgram` on `(x,chords)` returns `chords.map (fun c =>
    rationalChordSideProgram.run (x,c))`. -/
@[simp] theorem rationalChordCellLabelProgram_run (x : RationalPlanePoint) (chords : List RationalSweptSegment) :
    rationalChordCellLabelProgram.run (x,chords) = chords.map (fun c => rationalChordSideProgram.run (x,c)) :=
  retainedWordRow_run ..

/-- Compare the two exact labels using the common chord roster. -/
def rationalChordSameCellProgram :
    Program ((RationalPlanePoint × RationalPlanePoint) × List RationalSweptSegment) Bool
      (prodBitEncoding (prodBitEncoding P P) Chords) B_numberedRationalChordCell := by
  let points := projectFirst (prodBitEncoding P P) Chords
  let chords := projectSecond (prodBitEncoding P P) Chords
  let first := rationalChordCellLabelProgram.comp (((projectFirst P P).comp points).fanout chords)
  let last := rationalChordCellLabelProgram.comp (((projectSecond P P).comp points).fanout chords)
  exact (equalFramedLists B_numberedRationalChordCell).comp (first.fanout last)

/-- The same cell program decides whether two points have the same chord cell label. -/
@[simp] theorem rationalChordSameCellProgram_run (x y : RationalPlanePoint) (chords : List RationalSweptSegment) :
    rationalChordSameCellProgram.run ((x,y),chords) =
      decide (rationalChordCellLabelProgram.run (x,chords) = rationalChordCellLabelProgram.run (y,chords)) := by
  simp only [rationalChordSameCellProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    equalFramedLists_run]
  apply Bool.eq_iff_iff.mpr
  simp

end SymPlGH.Source

namespace PlanarHom.MultiGraph

open SymPlGH.Source SymPlGH.Complexity.Structured Set Polygonal

variable {n : ℕ} (H : Plane ≃ₜ Plane) (chords : Fin n → RationalSweptSegment)

/-- Place exact rational coordinates in the round chart of the original disk. -/
abbrev rationalRoundPoint (disk : Plane ≃ₜ Plane) (x : RationalPlanePoint) : Plane :=
  roundDiskChart disk (rationalPointInPlane x)

/-- The start point of the `i`-th chord of the roster, rounded into the disk. -/
abbrev rationalRoundChordStart (disk : Plane ≃ₜ Plane) (roster : Fin n → RationalSweptSegment) (i : Fin n) : Plane :=
  rationalRoundPoint disk (roster i).1

/-- The end point of the `i`-th chord of the roster, rounded into the disk. -/
abbrev rationalRoundChordEnd (disk : Plane ≃ₜ Plane) (roster : Fin n → RationalSweptSegment) (i : Fin n) : Plane :=
  rationalRoundPoint disk (roster i).2

end PlanarHom.MultiGraph
