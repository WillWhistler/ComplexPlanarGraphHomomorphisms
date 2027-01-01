module

public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedOrdinaryValue
public import SymPlGH.Problem.SplitGridEvaluator

/-!
# Character weights on a grid block

The scalar and spin marks at each of the two shores become the vertex
weights of the same ordinary plane graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.IsingGrid

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators Classical

private theorem layeredIsingSum_eq_weightedKernel
    {layers : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (F : ExactFieldPresentation) (graph : MultiGraph V E) (weights : Fin layers → F.K)
    (scalar : V → F.K) (sites : Fin layers → V → Bool) :
    layeredIsingSum F graph weights scalar sites =
      vertexWeightedGraphSum graph (fun _ => kernel weights)
        (fun v colour => scalar v * isingCubeCharacter F (fun j => sites j v) colour) := by
  unfold layeredIsingSum vertexWeightedGraphSum
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro colour _
  congr 1

/-- The weighted value with the layered kernel and Ising cube character weights is the layered
    Ising sum with the joined scalars and sites. -/
theorem weightedKernelValue_eq_layered {layers : ℕ} (F : ExactFieldPresentation)
    (input : PlaneInput) (weights : Fin layers → F.K)
    (leftScalar : Fin input.val.leftVertices → F.K)
    (rightScalar : Fin input.val.rightVertices → F.K)
    (leftSites : Fin input.val.leftVertices → Fin layers → Bool)
    (rightSites : Fin input.val.rightVertices → Fin layers → Bool) :
    weightedEdgeTableValue input.val (Classical.choose input.property) (fun _ => kernel weights)
        (fun v x => leftScalar v * isingCubeCharacter F (leftSites v) x)
        (fun v x => rightScalar v * isingCubeCharacter F (rightSites v) x) =
      layeredIsingSum F
        (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
        weights (input.joinVertexFunction leftScalar rightScalar)
        (fun layer v => input.joinVertexFunction
          (fun x => leftSites x layer) (fun y => rightSites y layer) v) := by
  rw [weightedEdgeTableValue_eq_ordinary, layeredIsingSum_eq_weightedKernel]
  congr 1
  funext v colour
  let e : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices ≃
      Fin input.toOrdinaryInput.val.vertices := finSumFinEquiv
  obtain ⟨w, rfl⟩ := e.surjective v
  change Sum.elim (fun v x => leftScalar v * isingCubeCharacter F (leftSites v) x)
      (fun v x => rightScalar v * isingCubeCharacter F (rightSites v) x) (e.symm (e w)) colour =
    Sum.elim leftScalar rightScalar (e.symm (e w)) *
      isingCubeCharacter F
        (fun i => Sum.elim (fun v => leftSites v i) (fun v => rightSites v i) (e.symm (e w))) colour
  rw [e.symm_apply_apply]
  cases w <;> rfl

end SymPlGH.TwoSorted.IsingGrid
