module

public import SymPlGH.Problem.TwoSorted.TwoSortedSwap

/-!
# Shore exchange with freely placed unary fields

Swapping both graph shores and the two field palettes preserves the exact
two-sorted value. Every field occurrence remains attached to its original
vertex, including repeated marks on isolated vertices.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical

/-- Exchange the two graph shores and their vertex marks. -/
noncomputable def FieldedInput.swapShores
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : FieldedInput P.transpose where
  graph := input.graph.swapShores
  leftMarks := input.rightMarks
  rightMarks := input.leftMarks

/-- Exchanging the marked shores twice restores the original input. -/
theorem FieldedInput.swapShores_swapShores
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.swapShores.swapShores = input := by
  cases input with
  | mk graph leftMarks rightMarks =>
      change FieldedInput.mk graph.swapShores.swapShores
        leftMarks rightMarks =
        FieldedInput.mk graph leftMarks rightMarks
      exact Eq.mp (FieldedInput.mk.injEq
        graph.swapShores.swapShores leftMarks rightMarks
        graph leftMarks rightMarks).symm
        ⟨graph.swapShores_swapShores, HEq.rfl, HEq.rfl⟩

end SymPlGH.TwoSorted
