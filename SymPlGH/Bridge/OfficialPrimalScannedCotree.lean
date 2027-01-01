module

public import SymPlGH.Bridge.Numeric.NumericRawPrimalSelectedDartTable
public import SymPlGH.Bridge.Map.MapNumericVertexOrbitIndicator
public import SymPlGH.Core.Finite.FiniteRootedTreeIncidence
public import SymPlGH.Source.Map.MapPhysicalEdgeRelation
public import SymPlGH.Bridge.Map.MapTreeCotreeCertificate
public import SymPlGH.Bridge.Map.MapNumericVertexCrossingTree
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
/-!
# Dual complement of the scanned primal tree

The selected primal tree is source paid. The dual-complement
theorem supplies a disjoint face tree for this concrete primal choice.
On a plane map, Euler coverage turns the pair into a physical
tree-cotree certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

end SymPlGH.Bridge
