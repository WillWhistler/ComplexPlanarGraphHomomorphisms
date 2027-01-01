module

public import SymPlGH.Problem.DirectRailSeamControls
public import SymPlGH.Problem.Numbered.NumberedDirectRailSeam

/-!
# Read the emitted seam columns in the original typed join
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeRailPiece

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))

abbrev DirectRailSeamTypedControls.A := directRailSeam G H matched
open DirectRailSeamTypedControls
abbrev DirectRailSeamTypedControls.Wire := Fin (a+c) ⊕ Fin b
/-- Helper `order` of this file. -/
abbrev directRailSeamTypedControlsOrder : Fin ((a+c)+b) ≃ Wire (a := a) (b := b) (c := c) := finSumFinEquiv.symm

private theorem ofFn_castNatAdd {m n : ℕ} {X : Type} (f : Fin (m+n) → X) :
    List.ofFn f = (List.ofFn fun i : Fin m => f (Fin.castAdd n i)) ++
      List.ofFn (fun j : Fin n => f (Fin.natAdd m j)) := by
  rw [List.ofFn_add]
  rfl

private theorem ofFn_rev {m : ℕ} {X : Type} (f : Fin m → X) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  simp only [List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,List.map_map]

private theorem take_ofFn_add {m n : ℕ} {X : Type} (f : Fin (m+n) → X) :
    (List.ofFn f).take m = List.ofFn (fun i : Fin m => f (Fin.castAdd n i)) := by
  rw [ofFn_castNatAdd]
  let left := List.ofFn (fun i : Fin m => f (Fin.castAdd n i))
  let right := List.ofFn (fun j : Fin n => f (Fin.natAdd m j))
  have read : (left ++ right).take left.length = left := List.take_left
  simpa only [left,List.length_ofFn] using read

private theorem drop_ofFn_add {m n : ℕ} {X : Type} (f : Fin (m+n) → X) :
    (List.ofFn f).drop m = List.ofFn (fun i : Fin n => f (Fin.natAdd m i)) := by
  rw [ofFn_castNatAdd]
  let left := List.ofFn (fun i : Fin m => f (Fin.castAdd n i))
  let right := List.ofFn (fun j : Fin n => f (Fin.natAdd m j))
  have read : (left ++ right).drop left.length = right := List.drop_left
  simpa only [left,List.length_ofFn] using read

local notation "shoreWord" => ((A G H matched).side ∘ (directRailSeamTypedControlsOrder))
local notation "wire" => ((directRailSeamTypedControlsOrder).symm.trans (compactShoreNumbers (shoreWord)))

/-- Fix the exact stable shore numbering used by the seam writer. -/
abbrev directRailSeamWireNumber :
    Wire (a := a) (b := b) (c := c) ≃
      Fin (compactShorePositions (shoreWord) false).length ⊕ Fin (compactShorePositions (shoreWord) true).length :=
  (wire)

/-- The shore side of the rail seam wire number of `w` is the side of `w`. -/
theorem directRailSeamWireNumber_side (w : Wire (a := a) (b := b) (c := c)) :
    shoreSide (directRailSeamWireNumber G H matched w) = (A G H matched).side w := by
  unfold directRailSeamWireNumber
  rw [Equiv.trans_apply,compactShoreNumbers_side]
  simp only [Function.comp_apply,Equiv.apply_symm_apply]

local notation "input" => (((a,c),(List.ofFn (localSocketNumber ∘ G.ports),
  List.ofFn (localSocketNumber ∘ H.ports))) : DirectRailSeamControlInput)
local notation "addr" => fun w => ((wire) w).elim (fun j => (false,j.val)) (fun j => (true,j.val))

end SymPlGH.TwoSorted.NativeSeamGraph
