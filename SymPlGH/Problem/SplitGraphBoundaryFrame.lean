module

public import SymPlGH.Problem.VertexPathBlockValue
public import SymPlGH.Problem.PinnedGraphPhaseMoments
public import SymPlGH.Problem.ClosedBoundaryPairValue

/-!
# Pinned values in the ordered boundary frame

An ordered renumbering turns a pinned sum into the ordinary
ordered boundary tensor. The split-path construction can be used
with any occurrence palette containing its literal labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open scoped Classical Matrix

variable {n : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C]

/-- The pinned plane graph value equals the boundary graph value of the graph reindexed with its
    ports first. -/
theorem pinnedPlaneGraphValue_eq_orderedBoundaryValue [CommSemiring K] [DecidableEq V]
    (G : MultiGraph V E) (W : E → Matrix C C K) (ports : Fin n ↪ V)
    (pins : Fin n → C) :
    pinnedPlaneGraphValue G W ports pins =
      boundaryGraphValue (reindexOrderedPorts G ports) W (fun _ => 1) pins := by
  let order := orderedPortVertexEquiv ports
  have pinned : order.symm ∘ ports = (Sum.inl : Fin n → Fin n ⊕ _) := by
    funext i
    exact order.symm_apply_apply (.inl i)
  have comparison := pinnedPlaneGraphValue_reindex G W ports pins order.symm
  rw [pinned] at comparison
  refine comparison.trans ?_
  change pinnedPlaneGraphValue (reindexOrderedPorts G ports) W Sum.inl pins = _
  unfold pinnedPlaneGraphValue
  let H := reindexOrderedPorts G ports
  let weight (f : (Fin n ⊕ {v : V // v ∉ Set.range ports}) → C) : K :=
    ∏ e, W e (f (H.src e)) (f (H.dst e))
  have value := sum_pinnedBoundary (pins := pins) weight
  refine Eq.trans ?_ (value.trans ?_)
  · refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) ?_
    intro f _
    by_cases good : ∀ i, f (.inl i) = pins i
    · simp only [ite_eq_left good,weight,H]
    · simp only [ite_eq_right good]
  · simp only [weight,H,boundaryGraphValue,Finset.prod_const_one,one_mul]

namespace OrderedVertexPathRefinement.Blocks

variable {G : MultiGraph (Fin n ⊕ V) E} {D : PlaneDrawing G}
    {radius : ℝ} (T : D.Trimming radius) {order : G.IncidenceOrdering}
    (B : Blocks order)

omit [Fintype V] [Fintype E] [Fintype C] in
/-- If the edge tables, test tables and identity lie in a palette, so do all labels of the split
    boundary graph. -/
theorem labels_mem {K : Type} [CommSemiring K] (palette : Set (Matrix C C K))
    (W : E → Matrix C C K) (test : V → Matrix C C K)
    (edges : ∀ e, W e ∈ palette) (tests : ∀ v, test v ∈ palette) (equality : 1 ∈ palette) :
    ∀ e, B.labels T W test e ∈ palette := by
  rintro (e | ⟨i | v,edge⟩)
  · exact edges e
  · exact equality
  · rcases edge with (j | j)
    · exact equality
    · by_cases same : B.sameBlock v j
      · simpa only [labels,ite_eq_left same] using equality
      · simpa only [labels,ite_eq_right same] using tests v

end OrderedVertexPathRefinement.Blocks
end SymPlGH
