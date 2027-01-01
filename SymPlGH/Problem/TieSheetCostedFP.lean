module

public import Mathlib
public import SymPlGH.Problem.IsolateWeightTransfer
public import SymPlGH.Problem.Ising.IsingLayerFactorization
public import SymPlGH.Problem.TensorValue
public import SymPlGH.Problem.Ising.IsingPlainSiteQuery
public import SymPlGH.Problem.Ising.IsingLayerFPClosure
public import PlanarHom.ListMapMachines
public import PlanarHom.PairProjectionMachines

/-!
# Costed evaluation of a binary-sheet GH factor

The number of sheet coordinates and their Ising weights are fixed.
Given a unary-degree polynomial-time program for each coordinate
moment, exact field comparison prints every insertion bit. The
planar spin-site evaluator then computes the sheet factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open scoped BigOperators

/-- The incidence degree over all edges is the degree. -/
theorem siteIncidenceDegree_univ_eq_degree
    {V E : Type} [Fintype E] [DecidableEq V]
    (graph : MultiGraph V E) (vertex : V) :
    siteIncidenceDegree graph Finset.univ vertex =
      graph.degree vertex := by
  classical
  simp only [siteIncidenceDegree, MultiGraph.degree,
    Finset.sum_add_distrib]
  simp only [Finset.sum_boole]
  apply congrArg₂ Nat.add
  · apply congrArg Finset.card
    ext edge
    simp
  · apply congrArg Finset.card
    ext edge
    simp

/-- Public graph degrees in canonical vertex order, with loops paid
twice. -/
def tieSheetDegreeList (input : PlaneGraphInput) : List ℕ :=
  (isingTwinPlainRecords input).map Prod.fst

/-- The tie sheet degree list lists the vertex degrees of the input graph. -/
theorem tieSheetDegreeList_eq_ofFn
    (input : PlaneGraphInput) :
    tieSheetDegreeList input =
      List.ofFn (fun vertex : Fin input.val.vertices =>
        (input.val.toGraph
          (Classical.choose input.property)).degree vertex) := by
  classical
  unfold tieSheetDegreeList
  rw [isingTwinPlainRecords_eq_ofFn, List.map_ofFn]
  congr 1
  funext vertex
  exact siteIncidenceDegree_univ_eq_degree
    (input.val.toGraph (Classical.choose input.property)) vertex

/-- Computing the tie sheet degree list is in polynomial time. -/
theorem fp_tieSheetDegreeList :
    FP publicInputBits BitEncoding.unaryNat.list
      tieSheetDegreeList := by
  have hfirst : FP (isingTwinMomentEncoding 0)
      BitEncoding.unaryNat Prod.fst :=
    PlanarHom.Complexity.PairProjectionMachines.fp_fst
      BitEncoding.unaryNat (BitEncoding.unaryNat.vector 0)
  exact fp_isingTwinPlainRecords.comp
    (PlanarHom.ListMapMachines.fp_map
      (isingTwinMomentEncoding 0) BitEncoding.unaryNat
      Prod.fst hfirst)

end SymPlGH.GHStatement
