module

public import SymPlGH.Problem.TwoSorted.TwoSortedTensorValue
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicAlgorithmIff
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import Mathlib.Tactic

/-! Native signed tensor comparison with arbitrary fixed shore coordinates. -/

@[expose] public section

namespace SymPlGH.TwoSorted
open scoped Classical BigOperators

noncomputable section

/-- Reindex a signed or unsigned weighted graph sum on both shores.
Vertex weights, including isolated-vertex factors, move with the same
colour coordinates as the incident edges. -/
theorem weightedEdgeTableValue_reindex
    {L R L' R' K : Type} [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] [CommSemiring K]
    (g : GraphCode) (h : g.Valid)
    (eL : L' ≃ L) (eR : R' ≃ R)
    (A : Fin g.edges.length → L → R → K)
    (leftWeight : Fin g.leftVertices → L → K)
    (rightWeight : Fin g.rightVertices → R → K) :
    weightedEdgeTableValue g h
      (fun e x y => A e (eL x) (eR y))
      (fun v x => leftWeight v (eL x))
      (fun v y => rightWeight v (eR y)) =
      weightedEdgeTableValue g h A leftWeight rightWeight := by
  classical
  unfold weightedEdgeTableValue
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => eL))
  intro left
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => eR))
  intro right
  rfl

end
end SymPlGH.TwoSorted
