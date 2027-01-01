module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamPieces
public import SymPlGH.Problem.Marked.MarkedOrderedReindex
public import SymPlGH.Problem.Marked.MarkedReflectionDrawing

/-!
# Change an actual rail piece's boundary traversal

Changing the indexing of a witnessed boundary keeps its original
marked graph, physical sockets, and currents. The tensor on
named sockets is invariant under this change of traversal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {Socket : Type} {side : Socket → Bool} (G : NativeOrderedRailPiece R Socket side)

/-- Reindex the same sockets with an actual ordered drawing. -/
def reindex (e : Fin n ≃ Fin G.width)
    (ordered : G.gadget.input.graph.HasOrderedBoundary (e.toEmbedding.trans G.gadget.ports)) :
    NativeOrderedRailPiece R Socket side where
  width := n
  order := e.trans G.order
  gadget := G.gadget.reindexMarkedPorts e ordered

/-- Follow the same boundary in the opposite direction. -/
def reverse : NativeOrderedRailPiece R Socket side :=
  G.reindex Fin.revPerm G.gadget.ordered.reverse_order

/-- Read the literal current at a named socket. -/
def socketCurrent (s : Socket) : R.PortCurrent :=
  G.gadget.portCurrent (G.order.symm s)

/-- Evaluate with pins given by named sockets. -/
def socketTensor (pins : Socket → Fin l ⊕ Fin r) : P.field.K :=
  G.gadget.tensor (pins ∘ G.order)

variable (e : Fin n ≃ Fin G.width)
    (ordered : G.gadget.input.graph.HasOrderedBoundary (e.toEmbedding.trans G.gadget.ports))

/-- Reindexing a piece keeps its input. -/
@[simp] theorem reindex_input : (G.reindex e ordered).gadget.input = G.gadget.input := rfl

/-- Reindexing a seam piece keeps its ports. -/
@[simp] theorem reindex_ports : (G.reindex e ordered).ports = G.ports := by
  ext s
  change G.gadget.ports (e (e.symm (G.order.symm s))) = G.gadget.ports (G.order.symm s)
  rw [Equiv.apply_symm_apply]

/-- Reindexing a piece keeps its socket currents. -/
@[simp] theorem reindex_socketCurrent (s : Socket) :
    (G.reindex e ordered).socketCurrent s = G.socketCurrent s := by
  change (G.gadget.reindexMarkedPorts e ordered).portCurrent (e.symm (G.order.symm s)) = _
  rw [ResidueBoundaryGadget.reindexMarkedPorts_current,Equiv.apply_symm_apply]
  rfl

/-- Reindexing a piece keeps its socket tensor. -/
@[simp] theorem reindex_socketTensor (pins : Socket → Fin l ⊕ Fin r) :
    (G.reindex e ordered).socketTensor pins = G.socketTensor pins := by
  change (G.gadget.reindexMarkedPorts e ordered).tensor (pins ∘ (e.trans G.order)) = _
  rw [ResidueBoundaryGadget.reindexMarkedPorts_tensor]
  apply congrArg G.gadget.tensor
  funext i
  change pins (G.order (e (e.symm i))) = pins (G.order i)
  rw [Equiv.apply_symm_apply]

/-- Reversing a seam piece keeps its gadget input. -/
@[simp] theorem reverse_input : G.reverse.gadget.input = G.gadget.input := rfl

/-- Reversing a piece keeps its ports. -/
@[simp] theorem reverse_ports : G.reverse.ports = G.ports :=
  G.reindex_ports Fin.revPerm G.gadget.ordered.reverse_order

/-- Reversing a seam piece keeps the current of every socket. -/
@[simp] theorem reverse_socketCurrent (s : Socket) : G.reverse.socketCurrent s = G.socketCurrent s :=
  G.reindex_socketCurrent Fin.revPerm G.gadget.ordered.reverse_order s

/-- Reversing a seam piece keeps its socket tensor. -/
@[simp] theorem reverse_socketTensor (pins : Socket → Fin l ⊕ Fin r) :
    G.reverse.socketTensor pins = G.socketTensor pins :=
  G.reindex_socketTensor Fin.revPerm G.gadget.ordered.reverse_order pins

end SymPlGH.TwoSorted.NativeOrderedRailPiece
