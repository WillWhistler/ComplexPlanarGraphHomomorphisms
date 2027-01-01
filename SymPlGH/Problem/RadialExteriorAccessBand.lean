module

public import PlanarHom.PlanarRibbons
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import SymPlGH.Problem.ClosedDiskCollarArcs
public import SymPlGH.Problem.DisjointBoundaryLegs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# A band on a literal first-contact collar occurrence

The original radial path keeps its exact parameterization before
the exterior tree contact. Only its transverse room is chosen anew.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

private abbrev coords := Complex.equivRealProdCLM

end PlanarHom.MultiGraph
