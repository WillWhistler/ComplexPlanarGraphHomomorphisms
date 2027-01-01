module

public import SymPlGH.Problem.Rational.RationalProbeDrawing
public import SymPlGH.Problem.Rational.RationalRimProbe
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.RationalListMaximum

/-!
# Compute the side of a target in a rational rim chart

The numbered rim gives both endpoints of each of its segments.
A chosen affine probe starts on the exterior line and avoids all
these corners. Its exact contact parity reads the target side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured
open PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision (rationalMeasuredProbeProgram)

private abbrev N := natBitEncoding
abbrev Q_rationalRimPointSide := ratBitEncoding
abbrev RationalRimPointSide.P := prodBitEncoding Q_rationalRimPointSide Q_rationalRimPointSide
open RationalRimPointSide
abbrev PointRow := listBitEncoding P
abbrev RationalRimPointSide.Base := prodBitEncoding P Q_rationalRimPointSide
abbrev RationalRimPointSide.Named := rationalNamedSweepSegmentEncoding
abbrev RationalRimPointSide.NamedRow := listBitEncoding Named
abbrev Input_rationalRimPointSide := prodBitEncoding Base NamedRow

/-- Keep both endpoints of every named original rim segment. -/
def rationalRimCorners (rim : List RationalNamedSweepSegment) : List RationalPlanePoint :=
  rim.flatMap (fun piece => [piece.2.1,piece.2.2])

def rationalRimCornersProgram : Program (List RationalNamedSweepSegment) (List RationalPlanePoint)
    NamedRow PointRow := by
  let seg := projectSecond sweepSegmentAddressEncoding rationalSweptSegmentEncoding
  let start := (projectFirst P P).comp seg
  let finish := (projectSecond P P).comp seg
  let pairs := mapFramedList (listFixedPrograms Named P [start,finish])
  exact (flattenFramedList P).comp pairs

@[simp] theorem rationalRimCornersProgram_run (rim : List RationalNamedSweepSegment) :
    rationalRimCornersProgram.run rim = rationalRimCorners rim := by
  simp only [rationalRimCornersProgram,rationalRimCorners,List.flatMap_def,Program.comp_run,flattenFramedList_run,
    mapFramedList_run]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro piece _
  simp [listFixedPrograms_run]

/-- Read the physical side using the supplied exterior coordinate and
the literal finite rational description of the rim. -/
def rationalRimPointSideProgram : Program ((RationalPlanePoint × ℚ) × List RationalNamedSweepSegment) Bool
    Input_rationalRimPointSide boolBitEncoding := by
  let target := projectFirst Base NamedRow
  let rim := projectSecond Base NamedRow
  let probe := rationalProbeChooserProgram.comp (target.fanout (rationalRimCornersProgram.comp rim))
  let named := (constant Input_rationalRimPointSide sweepSegmentAddressEncoding (0,0)).fanout probe
  exact rationalMeasuredProbeProgram.comp (((singletonFramedList Named).comp named).fanout rim)

/-- The rim side program measures a single probe toward the target. -/
@[simp] theorem rationalRimPointSideProgram_run (target : RationalPlanePoint) (right : ℚ)
    (rim : List RationalNamedSweepSegment) :
    rationalRimPointSideProgram.run ((target,right),rim) =
      rationalMeasuredProbeProgram.run ([((0,0),rationalProbeChooserProgram.run ((target,right),rationalRimCorners rim))],rim) := by
  simp only [rationalRimPointSideProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    rationalRimCornersProgram_run,singletonFramedList_run,constant_run]

def computedRimRight (target : RationalPlanePoint) (rim : List RationalNamedSweepSegment) : ℚ :=
  ((rationalRimCorners rim).map Prod.fst).foldl max target.1+1

def computedRimRightProgram :
    Program (RationalPlanePoint × List RationalNamedSweepSegment) ℚ (prodBitEncoding P NamedRow) Q_rationalRimPointSide := by
  let target := projectFirst P NamedRow
  let rim := projectSecond P NamedRow
  let first := projectFirst Q_rationalRimPointSide Q_rationalRimPointSide
  let corners := rationalRimCornersProgram.comp rim
  let bound := rationalMaximumFoldProgram.comp ((first.comp target).fanout ((mapFramedList first).comp corners))
  exact rationalAddition.comp (bound.fanout (constant (prodBitEncoding P NamedRow) Q_rationalRimPointSide 1))

@[simp] theorem computedRimRightProgram_run (target : RationalPlanePoint) (rim : List RationalNamedSweepSegment) :
    computedRimRightProgram.run (target,rim) = computedRimRight target rim := by
  simp [computedRimRightProgram,computedRimRight]
  rfl

/-- Choose the exterior line and the transverse probe from the exact
target and rim rows. -/
def rationalRimPointLocatedProgram :
    Program (RationalPlanePoint × List RationalNamedSweepSegment) Bool (prodBitEncoding P NamedRow) boolBitEncoding := by
  let target := projectFirst P NamedRow
  let rim := projectSecond P NamedRow
  exact rationalRimPointSideProgram.comp ((target.fanout computedRimRightProgram).fanout rim)

end SymPlGH.Source

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set unitInterval SymPlGH.Source
open scoped Classical

variable {B : Type} {C W : Plane ≃ₜ Plane} {boundary : B → Set Plane}
  (gates : SweptSegmentChart C boundary) (q : gates.RationalRows)
  {n : ℕ} (name : B ↪ ℕ) (order : Fin n ≃ gates.Address)
  (rimRead : frontier (homeomorphicClosedDisk W) = ⋃ b, boundary b)

variable [Fintype B]

end PlanarHom.MultiGraph.SweptSegmentChart
