module

public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import SymPlGH.Problem.NamedSweptGateExit
public import SymPlGH.Problem.SingleRimContactSubdivision
public import SymPlGH.Problem.RadialExteriorAccessBand
public import SymPlGH.Problem.Rational.RationalRibbonDirection
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.ExactDrawingVertexDisk

/-!
# A straight terminal piece of the original decoder input

The original backward germ supplies a shorter terminal interval.
Clipping it leaves the original decoder as the target and provides
a rational horizontal axis with the same forward affine parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Set unitInterval Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Source RibbonDrawing

variable {V E : Type} {G : MultiGraph V E}

/-- Use one strict subdivision mark on the specified original edge. -/
def cutOne [DecidableEq E] (e : E) (t : {t : I // Inside t}) : OrderedEdgeCuts E :=
  ofOptionalContact fun f => if f = e then some t else none

/-- The terminal piece keeps the original terminal vertex. -/
def terminalPiece (C : OrderedEdgeCuts E) (e : E) : C.Piece := ⟨e,Fin.last (C.count e)⟩

/-- The comparison axis of the terminal chart is read in the old
forward direction, with coordinates zero and one at its two ends. -/
def terminalRibbonAxis : RationalSweptSegment := ((0,0),(1,0))

end PlanarHom.MultiGraph.OrderedEdgeCuts
