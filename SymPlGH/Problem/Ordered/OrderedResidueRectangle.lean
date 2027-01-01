module

public import SymPlGH.Problem.Ordered.OrderedChannelRectangle
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary

/-!
# Ordered drawings of official residue inputs
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
variable {n : ℕ}


/-- The official sorted graph has a strict drawing with the same
port order, without changing any vertex or edge occurrence. -/
theorem PlaneInput.orderedDrawing_of_hasOrderedBoundary (input : PlaneInput)
    (ports : Fin n ↪ Fin input.val.leftVertices ⊕ Fin input.val.rightVertices)
    (h : input.HasOrderedBoundary ports) :
    Nonempty (OrderedBoundaryDrawing
      (reindexOrderedPorts (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))) ports)) := by
  obtain ⟨D,nneg,curve,axis,order⟩ := h
  exact ⟨OrderedBoundaryDrawing.ofPorts D ports nneg curve axis order⟩

/-- The official sorted input retains its ordered ports in the
rectangular drawing. -/
theorem PlaneInput.rectangle_of_hasOrderedBoundary (input : PlaneInput)
    (ports : Fin 4 ↪ Fin input.val.leftVertices ⊕ Fin input.val.rightVertices)
    (h : input.HasOrderedBoundary ports) :
    Nonempty (ChannelRectangle
      (reindexOrderedPorts (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))) ports)) := by
  obtain ⟨D⟩ := input.orderedDrawing_of_hasOrderedBoundary ports h
  exact ⟨OrderedFourTerminalDrawing.rectangle D⟩

end SymPlGH.TwoSorted
