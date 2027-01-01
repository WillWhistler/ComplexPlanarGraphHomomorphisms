module

public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwap
public import SymPlGH.Problem.Native.NativePumpSelection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Transposed native neutral returns

Swapping the types and the palette leaves the physical graph,
its vertex words, and its coefficients unchanged. The two original
shores can have unrelated degree orders and field rosters.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open scoped BigOperators Classical Matrix

namespace NativeNeutralReturn

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

def transposedTyping (g : NativeNeutralReturn P R side) : ShoreTyped g.graph (!side) (!side) where
  side := fun v => !g.typed.side v
  left_side := congrArg Bool.not g.typed.left_side
  right_side := congrArg Bool.not g.typed.right_side
  edge_alternating := fun e equal => g.typed.edge_alternating e
    (by simpa only [Bool.not_not] using congrArg Bool.not equal)

set_option backward.isDefEq.respectTransparency false in
/-- The same neutral return, with types and coefficients read in the
transposed palette. -/
def transpose (g : NativeNeutralReturn P R side) : NativeNeutralReturn P.transpose R.transpose (!side) where
  Private := g.Private
  Edges := g.Edges
  privateFinite := g.privateFinite
  edgeFinite := g.edgeFinite
  graph := g.graph
  typed := transposedTyping g
  planar := g.planar
  left := g.right
  right := g.left
  neutral := by
    intro b
    cases side <;> exact g.neutral b
  legal := by
    intro i
    cases place : g.typed.side (.inr i) <;>
      simpa only [ShoreTyped.PrivateResidueLaw,transposedTyping,ResiduePalette.transpose,place,
        Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] using g.legal i

/-- Transposing the palette preserves the old colour number. -/
def transposeColour (side : Bool) (x : Colours r l side) : Colours l r (!side) := by
  cases side <;> exact x

/-- The table follows the actual two boundary colours through the
transposition. Isolated private vertices retain their mark words. -/
theorem table_transpose (g : NativeNeutralReturn P R side) (x y : Colours r l side) :
    g.transpose.table (transposeColour side x) (transposeColour side y) = g.table x y := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  have swapPoint (a : Colours r l side) : colour (!side) (transposeColour side a) = (colour side a).swap := by
    cases side <;> rfl
  have blockSwap (a b : Fin r ⊕ Fin l) :
      symmetricShoreTable P.transpose.columnBlock a.swap b.swap = symmetricShoreTable P.columnBlock a b := by
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · change 0 + P.block b a = P.block b a + 0
      rw [zero_add,add_zero]
    · change P.block a b + 0 = 0 + P.block a b
      rw [add_zero,zero_add]
    · rfl
  have wordSwap (v : g.Private) (a : Fin r ⊕ Fin l) :
      ShoreTyped.privateMarkWeight P.transpose g.right g.left v a.swap =
        ShoreTyped.privateMarkWeight P g.left g.right v a := by
    cases a <;> rfl
  change (transposedTyping g).privateMarkedPhysicalSum P.transpose.columnBlock
    (ShoreTyped.privateMarkWeight P.transpose g.right g.left) _ _ =
      g.typed.privateMarkedPhysicalSum P.columnBlock (ShoreTyped.privateMarkWeight P g.left g.right)
        (colour side x) (colour side y)
  rw [swapPoint,swapPoint]
  unfold ShoreTyped.privateMarkedPhysicalSum
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : g.Private => Equiv.sumComm (Fin r) (Fin l))) _ _ ?_
  intro η
  have extendSwap (v : Bool ⊕ g.Private) :
      TwoTerminal.extend (colour side x).swap (colour side y).swap (fun z => (η z).swap) v =
        (TwoTerminal.extend (colour side x) (colour side y) η v).swap := by
    rcases v with (b | v)
    · cases b <;> rfl
    · rfl
  change _ * _ =
    (∏ v, if sumColourShore (η v).swap = (!g.typed.side (.inr v)) then
      ShoreTyped.privateMarkWeight P.transpose g.right g.left v (η v).swap else 0) *
    ∏ e, symmetricShoreTable P.transpose.columnBlock
      (TwoTerminal.extend (colour side x).swap (colour side y).swap (fun z => (η z).swap) (g.graph.src e))
      (TwoTerminal.extend (colour side x).swap (colour side y).swap (fun z => (η z).swap) (g.graph.dst e))
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    rw [wordSwap]
    have shore : sumColourShore (η v).swap = !sumColourShore (η v) := by cases η v <;> rfl
    rw [shore]
    cases sumColourShore (η v) <;> cases g.typed.side (.inr v) <;> rfl
  · apply Finset.prod_congr rfl
    intro e _
    rw [extendSwap,extendSwap,blockSwap]

/-- The transposed neutral return on the opposite side has the same square colour table as the
    original return. -/
theorem table_transpose_square {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (g : NativeNeutralReturn P R side) (i j : Fin q) :
    g.transpose.table (squareColour (!side) i) (squareColour (!side) j) =
      g.table (squareColour side i) (squareColour side j) := by
  cases side <;> exact g.table_transpose i j

end NativeNeutralReturn

namespace NativeFullRowPump

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- Transposition keeps the full-diagonal pump table and rank. -/
def transpose (X : NativeFullRowPump P R) : NativeFullRowPump P.transpose R.transpose where
  side := !X.side
  gadget := X.gadget.transpose
  real_table := X.real_table
  read i j := (congrArg P.field.complexEmbedding (X.gadget.table_transpose_square i j)).trans (X.read i j)
  positive := X.positive
  nonnegative := X.nonnegative
  positiveDiagonal := X.positiveDiagonal
  spectral := X.spectral

end NativeFullRowPump

end SymPlGH.TwoSorted
