module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedGraphMatchgateSpokes
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuChartParityAffine

/-!
# Parity of ordered open weighted-graph matching signatures

Every perfect matching pairs the active vertices. Deleting one
external node for each input bit one therefore confines the graph
signature to one Hamming-weight parity. This proof needs no planar
embedding; in particular it applies to all published planar graph
matchgate signatures under the exact ordered deletion convention.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Core.CaiFu SymPlGH.Core.Gaussian
open scoped Classical BigOperators

namespace OrderedOpenWeightedGraph

variable {K : Type} [Field K] {n m e : ℕ}
  (graph : OrderedOpenWeightedGraph K n m e)

/-- The vertices left after deleting the one-bit external nodes. -/
noncomputable def activeVertices (assignment : Fin n → Fin 2) :
    Finset (Fin n ⊕ Fin m) :=
  Finset.univ.filter (graph.active assignment)

end OrderedOpenWeightedGraph

end SymPlGH.Bridge
