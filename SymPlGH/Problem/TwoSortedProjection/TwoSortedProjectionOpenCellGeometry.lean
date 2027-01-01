module

public import PlanarHom.TwoTerminalSeriesStrip
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.PlanarFaces

/-!
# Sorted planar incidence shape for the selected-row projection cell

A two-terminal graph carries an explicit shore assignment: `false`
means the column shore and `true` the row shore. Parallel placement
preserves matching terminal shores; series gluing requires the joined
terminals to have the same shore. The selected-row projection cell is
assembled from two oppositely bundled row-centre paths. Its terminals
are both on the column shore, every edge alternates shores, and its
strip drawing is built by the PlanarHom series and parallel operations.

This module certifies incidence and geometry. Edge weights, actual
unary marks, and the public oracle compiler are separate data.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom

/-- A two-terminal incidence graph with opposite shores on every
edge. The two Boolean parameters give its ordered terminal shores. -/
structure ShoreTyped {I E : Type*} (G : TwoTerminal I E)
    (leftSide rightSide : Bool) where
  side : Bool ⊕ I → Bool
  left_side : side (.inl false) = leftSide
  right_side : side (.inl true) = rightSide
  edge_alternating : ∀ e, side (G.src e) ≠ side (G.dst e)

namespace ShoreTyped

variable {I J E F : Type*} {G : TwoTerminal I E} {H : TwoTerminal J F}
  {a b c : Bool}

/-- The shores of the vertices of the parallel composition of two shore-typed gadgets. -/
def parallelSide (first : ShoreTyped G a b) (second : ShoreTyped H a b) :
    Bool ⊕ (I ⊕ J) → Bool
  | .inl false => a
  | .inl true => b
  | .inr (.inl i) => first.side (.inr i)
  | .inr (.inr j) => second.side (.inr j)

/-- The parallel composition keeps the shore of a vertex of the first gadget. -/
theorem parallelSide_left (first : ShoreTyped G a b)
    (second : ShoreTyped H a b) (v : Bool ⊕ I) :
    parallelSide first second (TwoTerminal.parallelLeft v) = first.side v := by
  cases v with
  | inl t => cases t <;> simp [parallelSide, TwoTerminal.parallelLeft,
      first.left_side, first.right_side]
  | inr i => rfl

/-- The parallel composition keeps the shore of a vertex of the second gadget. -/
theorem parallelSide_right (first : ShoreTyped G a b)
    (second : ShoreTyped H a b) (v : Bool ⊕ J) :
    parallelSide first second (TwoTerminal.parallelRight v) = second.side v := by
  cases v with
  | inl t => cases t <;> simp [parallelSide, TwoTerminal.parallelRight,
      second.left_side, second.right_side]
  | inr i => rfl

/-- Parallel placement of matching sorted terminals. -/
def parallel (first : ShoreTyped G a b) (second : ShoreTyped H a b) :
    ShoreTyped (G.parallel H) a b where
  side := parallelSide first second
  left_side := rfl
  right_side := rfl
  edge_alternating := by
    intro e
    cases e with
    | inl e =>
      change parallelSide first second (TwoTerminal.parallelLeft (G.src e)) ≠
        parallelSide first second (TwoTerminal.parallelLeft (G.dst e))
      simpa only [parallelSide_left] using first.edge_alternating e
    | inr e =>
      change parallelSide first second (TwoTerminal.parallelRight (H.src e)) ≠
        parallelSide first second (TwoTerminal.parallelRight (H.dst e))
      simpa only [parallelSide_right] using second.edge_alternating e

/-- The shores of the vertices of the series composition of two shore-typed gadgets. -/
def seriesSide (first : ShoreTyped G a b) (second : ShoreTyped H b c) :
    Bool ⊕ (PUnit ⊕ (I ⊕ J)) → Bool
  | .inl false => a
  | .inl true => c
  | .inr (.inl _) => b
  | .inr (.inr (.inl i)) => first.side (.inr i)
  | .inr (.inr (.inr j)) => second.side (.inr j)

/-- The series composition keeps the shore of a vertex of the first gadget. -/
theorem seriesSide_left (first : ShoreTyped G a b)
    (second : ShoreTyped H b c) (v : Bool ⊕ I) :
    seriesSide first second (TwoTerminal.seriesLeft v) = first.side v := by
  cases v with
  | inl t => cases t <;> simp [seriesSide, TwoTerminal.seriesLeft,
      first.left_side, first.right_side]
  | inr i => rfl

/-- The series composition keeps the shore of a vertex of the second gadget. -/
theorem seriesSide_right (first : ShoreTyped G a b)
    (second : ShoreTyped H b c) (v : Bool ⊕ J) :
    seriesSide first second (TwoTerminal.seriesRight v) = second.side v := by
  cases v with
  | inl t => cases t <;> simp [seriesSide, TwoTerminal.seriesRight,
      second.left_side, second.right_side]
  | inr i => rfl

/-- Series gluing at terminals of the same shore. -/
def series (first : ShoreTyped G a b) (second : ShoreTyped H b c) :
    ShoreTyped (G.series H) a c where
  side := seriesSide first second
  left_side := rfl
  right_side := rfl
  edge_alternating := by
    intro e
    cases e with
    | inl e =>
      change seriesSide first second (TwoTerminal.seriesLeft (G.src e)) ≠
        seriesSide first second (TwoTerminal.seriesLeft (G.dst e))
      simpa only [seriesSide_left] using first.edge_alternating e
    | inr e =>
      change seriesSide first second (TwoTerminal.seriesRight (H.src e)) ≠
        seriesSide first second (TwoTerminal.seriesRight (H.dst e))
      simpa only [seriesSide_right] using second.edge_alternating e

end ShoreTyped

namespace ShoreTyped

/-- Parallel edge occurrences run between opposite shore types. -/
def parallelEdges (n : ℕ) (leftSide : Bool) :
    ShoreTyped (TwoTerminal.parallelEdges n) leftSide (!leftSide) where
  side
    | .inl false => leftSide
    | .inl true => !leftSide
    | .inr i => i.elim
  left_side := rfl
  right_side := rfl
  edge_alternating := by
    intro e
    cases leftSide <;> simp [TwoTerminal.parallelEdges]

end ShoreTyped

end SymPlGH.TwoSorted
