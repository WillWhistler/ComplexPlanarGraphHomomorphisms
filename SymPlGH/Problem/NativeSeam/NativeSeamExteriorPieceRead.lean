module

public import SymPlGH.Problem.NativeSeam.NativeSeamExteriorWireRead
public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes

/-!
# An untouched exterior piece keeps its complete paid tensor
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype V]
  {XPort : X → Type} {YPort : Y → Type}
  (oldSeam : ∀ c, XPort c → W) (newSeam : ∀ c, YPort c → V)
  (oldShore : W → Bool) (newShore : V → Bool)
  (oldPieces : ∀ c, NativeOrderedRailPiece R (XPort c) (oldShore ∘ oldSeam c))
  (newPieces : ∀ c, NativeOrderedRailPiece R (YPort c) (newShore ∘ newSeam c))

local notation "Before" => NativeSeamGraph.ofOrderedPieces oldSeam oldShore oldPieces
local notation "After" => NativeSeamGraph.ofOrderedPieces newSeam newShore newPieces

variable (insideBefore : Set W) (insideAfter : Set V)
  (named : {w : W // w ∉ insideBefore} ≃ {v : V // v ∉ insideAfter})
  (sameShore : ∀ w, newShore (named w).val = oldShore w.val)

local notation "Colours" => cutExteriorOfWireNames (Before) (After) insideBefore insideAfter named sameShore

/-- Keeping an actual marked piece and its original wire names
gives the same exact exterior factor on every shared assignment.
A socket type may be relabelled without changing its paid table. -/
theorem entranceLocalTensor_atUnchangedExteriorPiece
    (old : X) (new : Y) (socket : XPort old ≃ YPort new)
    (outside : ∀ p, oldSeam old p ∉ insideBefore)
    (seams : ∀ p, newSeam new (socket p) = (named ⟨oldSeam old p,outside p⟩).val)
    (a : (Before).CutExterior insideBefore)
    (old_pins : (Before).CutInterior insideBefore) (newPins : (After).CutInterior insideAfter) :
    let typed : ∀ p, (newShore ∘ newSeam new) (socket p) = (oldShore ∘ oldSeam old) p := fun p =>
      (congrArg newShore (seams p)).trans (sameShore ⟨oldSeam old p,outside p⟩)
    newPieces new = (oldPieces old).renameSocketType socket typed →
    entranceLocalTensor (Before) (((Before).cutColourChart insideBefore).symm (a,old_pins)) old =
      entranceLocalTensor (After) (((After).cutColourChart insideAfter).symm ((Colours) a,newPins)) new := by
  intro typed kept
  rw [entranceLocalTensor_ofOrderedPieces oldSeam oldShore,entranceLocalTensor_ofOrderedPieces newSeam newShore]
  let aOld := ((Before).cutColourChart insideBefore).symm (a,old_pins)
  let aNew := ((After).cutColourChart insideAfter).symm ((Colours) a,newPins)
  let old_read := (Before).sharedColour aOld ∘ oldSeam old
  let newRead := (After).sharedColour aNew ∘ newSeam new
  have compatible : old_read = newRead ∘ socket := by
    funext p
    change (Before).sharedColour aOld (oldSeam old p) = (After).sharedColour aNew (newSeam new (socket p))
    rw [seams p]
    exact cutExteriorOfWireNames_sharedColour (Before) (After) insideBefore insideAfter named sameShore a old_pins newPins
      ⟨oldSeam old p,outside p⟩
  change (oldPieces old).socketTensor old_read = (newPieces new).socketTensor newRead
  calc
    _ = (oldPieces old).socketTensor (newRead ∘ socket) := congrArg (oldPieces old).socketTensor compatible
    _ = ((oldPieces old).renameSocketType socket typed).socketTensor newRead :=
      ((oldPieces old).renameSocketType_tensor socket typed newRead).symm
    _ = _ := congrArg (fun piece : NativeOrderedRailPiece R (YPort new) (newShore ∘ newSeam new) =>
      piece.socketTensor newRead) kept.symm

end SymPlGH.TwoSorted.NativeSeamGraph
