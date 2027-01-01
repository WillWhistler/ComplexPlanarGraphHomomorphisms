module

public import SymPlGH.Problem.Marked.MarkedOrderedReindex
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate

/-!
# Move the cut between two marked intervals

Changing the cut puts the final interval first, with the inherited
order inside both intervals. The numbered graph and literal mark
lists are the same.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {a b l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

set_option backward.isDefEq.respectTransparency false in
/-- Rotating the two boundary blocks keeps the boundary ordered. -/
theorem PlaneInput.HasOrderedBoundary.rotateBlocks {input : PlaneInput}
    {ports : Fin (a+b) ↪ ShoreVertices input.val} (ordered : input.HasOrderedBoundary ports) :
    input.HasOrderedBoundary ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm.toEmbedding.trans ports) := by
  obtain ⟨D⟩ := exists_graphWithOrderedPorts_drawing input ports ordered
  let old := toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))
  let G := graphWithOrderedPorts input ports
  let order := D.rotateBlocks
  let swap : Fin (a+b) ≃ Fin (b+a) := finAddFlip
  let initial := old.reindexEquiv (orderedPortVertexEquiv ports).symm (Equiv.refl _)
  let moved := G.reindexEquiv (swap.sumCongr (Equiv.refl _)) (Equiv.refl _)
  let rename : IncidenceEquiv (cyclicBlockBoundaryGraph G) old := moved.symm.trans initial.symm
  let drawing := order.drawing.transport rename
  have reindexed (i : Fin (b+a)) : drawing.point (ports (swap.symm i)) = order.drawing.point (.inl i) := by
    have atPort : rename.vertex (.inl i) = ports (swap.symm i) := rfl
    change order.drawing.point (rename.vertex.symm (ports (swap.symm i))) = _
    rw [← atPort,Equiv.symm_apply_apply]
  refine ⟨drawing,?_,fun e t ht => order.privateCurves (rename.edge.symm e) t ht,?_,?_⟩
  · intro v
    change 0 ≤ (order.drawing.point (rename.vertex.symm v)).2
    cases rename.vertex.symm v with
    | inl i => exact (order.boundaryAxis i).ge
    | inr v => exact (order.privateVertices v).le
  · intro i
    change (drawing.point (ports (swap.symm i))).2 = 0
    rw [reindexed]
    exact order.boundaryAxis i
  · intro i j lt
    change (drawing.point (ports (swap.symm i))).1 < (drawing.point (ports (swap.symm j))).1
    rw [reindexed,reindexed]
    exact order.boundaryOrder lt

namespace ResidueBoundaryGadget

variable {word : Fin (a+b) → Bool} (G : ResidueBoundaryGadget R word)

/-- The gadget with the cut moved between its two marked intervals. -/
def rotateMarkedBoundary :
    ResidueBoundaryGadget R (word ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm) :=
  G.reindexMarkedPorts _ G.ordered.rotateBlocks

/-- The tensor of the rotated marked boundary is the original tensor with the blocks swapped. -/
theorem rotateMarkedBoundary_tensor (pins : Fin (b+a) → Fin l ⊕ Fin r) :
    G.rotateMarkedBoundary.tensor pins = G.tensor (pins ∘ finAddFlip) :=
  G.reindexMarkedPorts_tensor _ _ _

/-- The port currents of the rotated marked boundary are the swapped currents. -/
theorem rotateMarkedBoundary_current (i : Fin (b+a)) :
    G.rotateMarkedBoundary.portCurrent i = G.portCurrent ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i) := rfl

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
