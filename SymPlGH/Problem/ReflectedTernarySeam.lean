module

public import SymPlGH.Problem.Mixed.MixedCofacialNetwork
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import PlanarHom.PlaneDrawingSelectiveReverse
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip

/-!
# A cofacial seam of two ordered ternary occurrences

Expose slot zero of the left occurrence and slot one of its
reflected mate. The two shared roots have separate colours.
The incidence drawing has two disjoint paths between the
ternary centres and one terminal lead at each end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical Matrix BigOperators

private abbrev PathPrivate := (PUnit : Type) ⊕ (Empty ⊕ Empty)
private abbrev LeftPrivate := (PUnit : Type) ⊕ (Empty ⊕ (PathPrivate ⊕ PathPrivate))
private abbrev SeamPrivate := (PUnit : Type) ⊕ (LeftPrivate ⊕ Empty)
private abbrev PathEdge := (PUnit : Type) ⊕ (PUnit : Type)
private abbrev SeamEdge := ((PUnit : Type) ⊕ (PathEdge ⊕ PathEdge)) ⊕ (PUnit : Type)

private def seamGraph : TwoTerminal SeamPrivate SeamEdge :=
  (singleEdge.series ((singleEdge.series singleEdge).parallel (singleEdge.series singleEdge))).series singleEdge

variable {C K : Type} [Fintype C] [Field K]

end SymPlGH.MixedTriangles
