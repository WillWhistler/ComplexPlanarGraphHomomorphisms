module

public import SymPlGH.Problem.Rational.RationalRimPointSide
public import SymPlGH.Problem.Swept.SweptBodyAtNumberedRim

/-!
# Read an original body from one exact rational rim chart

Original sites, cuts and piece midpoints retain their numbered positions.
The site column and both endpoints of every original half-edge use the
same chart. A frontier site has false interior bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source

/-- A rim site: its side and its rational point. -/
abbrev RationalRimSite := Bool × RationalPlanePoint

/-- The input of the rim body read: the named sweep segments, the rim sites and the incidence
    pairs. -/
abbrev RationalRimBodyInput :=
  List RationalNamedSweepSegment × (List RationalRimSite × List (ℕ × ℕ))

abbrev Q_rationalRimBodySiteSides := ratBitEncoding
abbrev P_rationalRimBodySiteSides := prodBitEncoding Q_rationalRimBodySiteSides Q_rationalRimBodySiteSides
abbrev B_rationalRimBodySiteSides := boolBitEncoding
abbrev Bits_rationalRimBodySiteSides := listBitEncoding B_rationalRimBodySiteSides
abbrev RationalRimBodySiteSides.Site := prodBitEncoding B_rationalRimBodySiteSides P_rationalRimBodySiteSides
open RationalRimBodySiteSides
abbrev RationalRimBodySiteSides.Sites := listBitEncoding Site
abbrev RationalRimBodySiteSides.Rim := listBitEncoding rationalNamedSweepSegmentEncoding
abbrev RationalRimBodySiteSides.Ends := listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
abbrev RationalRimBodySiteSides.sourceEnds := (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).list

/-- The bit encoding of `RationalRimBodyInput`. -/
abbrev rationalRimBodyInputEncoding : BitEncoding RationalRimBodyInput :=
  prodBitEncoding Rim (prodBitEncoding Sites Ends)

def rationalRimSiteSideProgram : Program (List RationalNamedSweepSegment × RationalRimSite) Bool
    (prodBitEncoding Rim Site) B_rationalRimBodySiteSides := by
  let rim := projectFirst Rim Site
  let site := projectSecond Rim Site
  let onRim := (projectFirst B_rationalRimBodySiteSides P_rationalRimBodySiteSides).comp site
  let point := (projectSecond B_rationalRimBodySiteSides P_rationalRimBodySiteSides).comp site
  let locate := rationalRimPointLocatedProgram.comp (point.fanout rim)
  exact (selectByBool B_rationalRimBodySiteSides).comp (onRim.fanout ((constant (prodBitEncoding Rim Site) B_rationalRimBodySiteSides false).fanout locate))

@[simp] theorem rationalRimSiteSideProgram_run (rim : List RationalNamedSweepSegment)
    (site : RationalRimSite) : rationalRimSiteSideProgram.run (rim,site) =
      if site.1 then false else rationalRimPointLocatedProgram.run (site.2,rim) := by
  simp [rationalRimSiteSideProgram]

/-- Locate every original site, including sites with no dart. -/
def rationalRimBodySiteSidesProgram : Program RationalRimBodyInput (List Bool) rationalRimBodyInputEncoding Bits_rationalRimBodySiteSides := by
  let rim := projectFirst Rim (prodBitEncoding Sites Ends)
  let sites := (projectFirst Sites Ends).comp (projectSecond Rim (prodBitEncoding Sites Ends))
  exact (retainedWordRow rationalRimSiteSideProgram).comp (rim.fanout sites)

/-- Mark the literal half-edge rows using both computed endpoint bits. -/
def rationalRimBodyIncidenceProgram : Program RationalRimBodyInput MarkedBodyIncidence
    rationalRimBodyInputEncoding markedBodyIncidenceCode.toFinEncoding := by
  let ends := (projectSecond Sites Ends).comp (projectSecond Rim (prodBitEncoding Sites Ends))
  exact markedBodyIncidenceFromSiteBitsProgram.comp (rationalRimBodySiteSidesProgram.fanout ends)

/-- Compute the original cap insertions from the same chart and inward flags. -/
def rationalRimBodyScheduleProgram :
    Program (RationalRimBodyInput × List (ℕ × ℕ)) (List BodyEdit)
      (prodBitEncoding rationalRimBodyInputEncoding sourceEnds.toFinEncoding)
      (PlanarHom.Complexity.BitEncoding.nat.prod
        (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat.list)).list.toFinEncoding := by
  let body := rationalRimBodyIncidenceProgram.comp
    (projectFirst rationalRimBodyInputEncoding sourceEnds.toFinEncoding)
  let flags := projectSecond rationalRimBodyInputEncoding sourceEnds.toFinEncoding
  exact markedBodyScheduleProgram.comp (body.fanout flags)

/-- The rim body schedule is the numbered marked body schedule of the rim body incidence. -/
@[simp] theorem rationalRimBodyScheduleProgram_run (input : RationalRimBodyInput) (tails : List (ℕ × ℕ)) :
    rationalRimBodyScheduleProgram.run (input,tails) =
      numberedMarkedBodySchedule (rationalRimBodyIncidenceProgram.run input,tails) := rfl

end SymPlGH

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set SymPlGH SymPlGH.Source
open scoped Classical

end PlanarHom.MultiGraph.SweptSegmentChart

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set SymPlGH PlaneDrawing SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian Kasteleyn
open scoped Classical

variable {V E B_rationalRimBodySiteSides : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B_rationalRimBodySiteSides → Set Plane} [Fintype E] [Fintype B_rationalRimBodySiteSides]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n m : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  (q : gates.RationalRows) (gatesName : B_rationalRimBodySiteSides ↪ ℕ) (order : Fin m ≃ gates.Address)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "cutDrawing" => M.cuts.drawing D
local notation "oldDrawing" => PlaneDrawing.subdivide cutDrawing
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

variable {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
