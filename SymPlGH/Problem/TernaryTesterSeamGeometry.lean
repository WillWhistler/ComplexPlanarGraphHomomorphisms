module

public import SymPlGH.Problem.ReflectedTernarySeam
public import PlanarHom.RootedSinglePendant
public import PlanarHom.RootedPlanarity

/-!
# The cofacial seam for a reflected ternary tester

The tester uses a new first variable, one edge between its
first two variables, and one coordinate edge at each port.
The original first variable ends in a private spoke.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical

private abbrev PathVertex := (PUnit : Type) ⊕ (Empty ⊕ Empty)
private abbrev LongVertex := (PUnit : Type) ⊕ (PathVertex ⊕ PathVertex)
private abbrev ForkVertex := PathVertex ⊕ LongVertex
private abbrev LeftVertex := (PUnit : Type) ⊕ (Empty ⊕ ForkVertex)
private abbrev PathEdge := (PUnit : Type) ⊕ (PUnit : Type)
private abbrev ForkEdge := PathEdge ⊕ (PathEdge ⊕ PathEdge)
private abbrev BaseEdge := ((PUnit : Type) ⊕ ForkEdge) ⊕ PathEdge

end SymPlGH.MixedTriangles
