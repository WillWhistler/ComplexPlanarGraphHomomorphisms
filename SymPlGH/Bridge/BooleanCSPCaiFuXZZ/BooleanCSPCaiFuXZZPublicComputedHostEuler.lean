module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPublicComputedRotation
public import PlanarHom.ParallelSourceEuler
public import PlanarHom.FisherGlobalEuler
public import PlanarHom.PlanarityLRGlobalEulerIsolates
public import PlanarHom.GraphDegreeSemantics
public import PlanarHom.PlanarityRowGlobalEuler

/-! The computed public LR rotation satisfies the exact source Euler
equation. This combinatorial certificate does not itself construct a
geometric drawing of the doubled polygon. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles
open PlanarHom.ParallelSource
open PlanarHom.Fisher

noncomputable section

private theorem selectedDegree_univ_eq_degree
    {V E : Type} [Fintype E] (G : PlanarHom.MultiGraph V E) (v : V) :
    G.selectedDegree Finset.univ v = G.degree v := by
  classical
  simp [PlanarHom.MultiGraph.selectedDegree, PlanarHom.MultiGraph.degree,
    Finset.sum_add_distrib]

end
end SymPlGH.Bridge
