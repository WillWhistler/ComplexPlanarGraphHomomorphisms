module

public import SymPlGH.Problem.NativeSeam.NativeSeamPieceReindex

/-!
# Change the type of an ordered piece's socket names

The seam assembler may use different labels for the same
physical ports. A shore-preserving equivalence keeps their
ordered boundary and their marked graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {S T : Type} {side : S → Bool} {target : T → Bool}
  (G : NativeOrderedRailPiece R S side) (name : S ≃ T)
  (typed : ∀ p, target (name p) = side p)

/-- Pass every local port to the corresponding shared seam
name while preserving the marked graph. -/
def renameSocketType : NativeOrderedRailPiece R T target where
  width := G.width
  order := G.order.trans name
  gadget := { input := G.gadget.input
              ports := G.gadget.ports
              typed := fun i => (G.gadget.typed i).trans (typed (G.order i)).symm
              ordered := G.gadget.ordered
              legal := G.gadget.legal }

/-- Renaming the socket type keeps the input. -/
@[simp] theorem renameSocketType_input :
    (G.renameSocketType name typed).gadget.input = G.gadget.input := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Renaming the socket type reindexes the socket tensor. -/
theorem renameSocketType_tensor (pins : T → Fin l ⊕ Fin r) :
    (G.renameSocketType name typed).socketTensor pins = G.socketTensor (pins ∘ name) := by
  let moved := G.renameSocketType name typed
  let value := (pins ∘ name) ∘ G.order
  change moved.gadget.tensor value = G.gadget.tensor value
  unfold ResidueBoundaryGadget.tensor
  refine if_congr ?_ rfl rfl
  constructor
  · intro good i
    exact (good i).trans (typed (G.order i))
  · intro good i
    exact (good i).trans (typed (G.order i)).symm

end SymPlGH.TwoSorted.NativeOrderedRailPiece
