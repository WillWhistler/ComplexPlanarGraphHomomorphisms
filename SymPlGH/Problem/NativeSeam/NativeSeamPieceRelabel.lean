module

public import SymPlGH.Problem.NativeSeam.NativeSeamPieceReindex

/-!
# Rename typed rail sockets without changing the internal circuit

A shore-preserving permutation of socket names keeps the marked
input, the geometric contour, and its actual boundary vertices.
It translates the current and pin assignment with each name.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {Socket : Type} {side : Socket → Bool} (G : NativeOrderedRailPiece R Socket side)
    (name : Equiv.Perm Socket) (typed : ∀ p, side (name p) = side p)

/-- The boundary traversal stays fixed while every socket receives
its new label. -/
def relabelSockets : NativeOrderedRailPiece R Socket side where
  width := G.width
  order := G.order.trans name
  gadget :=
    { input := G.gadget.input
      ports := G.gadget.ports
      typed := fun i => (G.gadget.typed i).trans (typed (G.order i)).symm
      ordered := G.gadget.ordered
      legal := G.gadget.legal }

/-- Relabelling sockets keeps the input. -/
@[simp] theorem relabelSockets_input : (G.relabelSockets name typed).gadget.input = G.gadget.input := rfl

/-- A renamed socket keeps its exact underlying port vertex. -/
theorem relabelSockets_port (p : Socket) :
    (G.relabelSockets name typed).ports (name p) = G.ports p := by
  change G.gadget.ports (G.order.symm (name.symm (name p))) = G.gadget.ports (G.order.symm p)
  rw [Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.NativeOrderedRailPiece
