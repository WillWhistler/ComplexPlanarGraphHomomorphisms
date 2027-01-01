module

public import SymPlGH.Problem.Native.NativeNeutralReturnNumbering
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Selected.SelectedIsingHostCompression
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

attribute [local simp] Function.swap

/-!
# Read the selected host in its literal marked return
-/

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open Matrix PlanarHom.Boolean
open scoped Classical Matrix

set_option backward.isDefEq.respectTransparency false

/-- `Colours a b s` is finite. -/
local instance nativeShoreFinite (a b : ℕ) (s : Bool) : Fintype (Colours a b s) := by
  cases s <;> infer_instance

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

theorem return_word :
    (fun _ : Fin 2 => !side) = orderedReturnWord (fun _ : Fin 1 => !side) := by
  funext i
  fin_cases i <;> rfl

variable (g : NativeNeutralReturn P R side)

/-- Split the actual ordered boundary between its two original
terminals. The false terminal is the input and the true terminal
is the output. Both have neutral current. -/
def asMarkedReturn : MarkedTwoSidedReturn R (fun _ : Fin 1 => !side) (fun _ => 0) where
  gadget := return_word ▸ g.asOrderedBoundary
  entry i := by
    rw [add_zero, ResidueBoundaryGadget.castMarkedWord_current]
    exact g.asOrderedBoundary_neutral (Fin.castAdd 1 i.rev)
  exit i := by
    rw [sub_zero, ResidueBoundaryGadget.castMarkedWord_current]
    exact g.asOrderedBoundary_neutral (Fin.natAdd 1 i)

/-- Put the physical shore first in the one-port assignment indices.
A colour on the other shore remains a separate zero block. -/
def markedReturnShoreOrder (side : Bool) :
    Colours r l side ⊕ Colours l r side ≃ (Fin 1 → Fin l ⊕ Fin r) :=
  (show Colours r l side ⊕ Colours l r side ≃ Fin l ⊕ Fin r by
    cases side
    · exact Equiv.sumComm _ _
    · exact Equiv.refl _).trans (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)).symm

private theorem markedReturnShoreOrder_inl (x : Colours r l side) (i : Fin 1) :
    markedReturnShoreOrder side (.inl x) i = (colour side x).swap := by
  cases side <;> rfl
theorem markedReturnShoreOrder_inr (x : Colours l r side) (i : Fin 1) :
    shoreSide (markedReturnShoreOrder side (.inr x) i) = side := by
  cases side <;> rfl


set_option maxHeartbeats 850000 in
private theorem asMarkedReturn_table_boundary (x y : Fin 1 → Fin l ⊕ Fin r) :
    g.asMarkedReturn.asRectangular.table y x =
      g.asOrderedBoundary.tensor (Fin.append (x ∘ Fin.rev) y) := by
  change (return_word ▸ g.asOrderedBoundary : ResidueBoundaryGadget R _).tensor _ = _
  exact ResidueBoundaryGadget.castMarkedWord_tensor return_word _ _

/-- Both original pins keep their fields. The transposed table
accounts for the rectangular convention that outputs index rows. -/
theorem asMarkedReturn_table (x y : Colours r l side) :
    g.asMarkedReturn.asRectangular.table
      (markedReturnShoreOrder side (.inl y)) (markedReturnShoreOrder side (.inl x)) = g.table x y := by
  rw [asMarkedReturn_table_boundary]
  have order :
      Fin.append (markedReturnShoreOrder side (.inl x) ∘ Fin.rev)
        (markedReturnShoreOrder side (.inl y)) = ![(colour side x).swap, (colour side y).swap] := by
    funext i
    fin_cases i
    · exact markedReturnShoreOrder_inl x _
    · exact markedReturnShoreOrder_inl y _
  rw [order, g.asOrderedBoundary_tensor]

/-- The native return on its live shore and the zero block forced
by the original marked boundary. -/
theorem asMarkedReturn_blocks :
    (g.asMarkedReturn.asRectangular.table.map P.field.complexEmbedding).submatrix
      (markedReturnShoreOrder side) (markedReturnShoreOrder side) =
      Matrix.fromBlocks (g.tableᵀ.map P.field.complexEmbedding) 0 0 0 := by
  ext (y | y) (x | x)
  · change P.field.complexEmbedding (g.asMarkedReturn.asRectangular.table
      (markedReturnShoreOrder side (.inl y)) (markedReturnShoreOrder side (.inl x))) =
      P.field.complexEmbedding (g.table x y)
    rw [g.asMarkedReturn_table]
  all_goals
    change P.field.complexEmbedding (g.asMarkedReturn.asRectangular.table
      (markedReturnShoreOrder side _) (markedReturnShoreOrder side _)) = 0
    first | rw [g.asMarkedReturn_table_boundary, ResidueBoundaryGadget.tensor, ite_eq_right, map_zero] | (rw [g.asMarkedReturn_table_boundary, ResidueBoundaryGadget.tensor]; dsimp only; rw [ite_eq_right, map_zero])
    intro good
    first
    | have wrong := good (Fin.castAdd 1 0)
      rw [Fin.append_left, Function.comp_apply, markedReturnShoreOrder_inr] at wrong
      cases side <;> contradiction
    | have wrong := good (Fin.natAdd 1 (0 : Fin 1))
      rw [Fin.append_right, markedReturnShoreOrder_inr] at wrong
      cases side <;> contradiction

variable {Parent Hidden : Type} [Fintype Parent] [Fintype Hidden] [Nonempty Hidden] {e : ℕ}

end SymPlGH.TwoSorted.NativeNeutralReturn
