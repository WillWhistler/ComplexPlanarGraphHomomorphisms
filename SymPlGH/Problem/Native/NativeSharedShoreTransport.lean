module

public import SymPlGH.Problem.Native.NativePumpSelection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exchanging the two copies of a shared palette

A symmetric square interaction and matching graded mark rosters
permit the same actual return on the other shore. The transport
keeps every edge and vertex and changes only the shore assignment
and the mark indices at the private vertices.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open scoped BigOperators Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- Data for exchanging colours and marks between the two copies of
the same numbered palette. Each replacement preserves its grade
and table in the original number field. -/
structure NativeShoreExchange (P : Presentation q q) (R : ResiduePalette P) where
  leftOfRight : Fin P.rightFields.length → Fin P.leftFields.length
  rightOfLeft : Fin P.leftFields.length → Fin P.rightFields.length
  leftValue : ∀ m x, P.leftFields.get (leftOfRight m) x = P.rightFields.get m x
  rightValue : ∀ m x, P.rightFields.get (rightOfLeft m) x = P.leftFields.get m x
  left_grade : ∀ m, R.left_grade (leftOfRight m) = R.right_grade m
  right_grade : ∀ m, R.right_grade (rightOfLeft m) = R.left_grade m
  orders : R.leftOrder = R.rightOrder
  symmetric : ∀ i j, P.block i j = P.block j i

namespace NativeNeutralReturn

variable {side : Bool}

def flippedType (g : NativeNeutralReturn P R side) : ShoreTyped g.graph (!side) (!side) where
  side := fun v => !g.typed.side v
  left_side := congrArg Bool.not g.typed.left_side
  right_side := congrArg Bool.not g.typed.right_side
  edge_alternating := fun e h => g.typed.edge_alternating e
    (by simpa only [Bool.not_not] using congrArg Bool.not h)

/-- The opposite-shore placement of the same neutral return, with
its original occurrences and its transported native marks. -/
def exchangeShores (g : NativeNeutralReturn P R side) (exchange : NativeShoreExchange P R) :
    NativeNeutralReturn P R (!side) where
  Private := g.Private
  Edges := g.Edges
  privateFinite := g.privateFinite
  edgeFinite := g.edgeFinite
  graph := g.graph
  typed := flippedType g
  planar := g.planar
  left := fun i => (g.right i).map exchange.leftOfRight
  right := fun i => (g.left i).map exchange.rightOfLeft
  neutral := by
    intro b
    have old := g.neutral b
    cases side <;> simpa only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true, exchange.orders] using old
  legal := by
    intro i
    have old := g.legal i
    cases place : g.typed.side (.inr i) <;>
      simpa only [ShoreTyped.PrivateResidueLaw, flippedType, place, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.map_map,
        Function.comp_def, exchange.left_grade, exchange.right_grade, exchange.orders] using old

/-- The physical exchange preserves the entire table on the same
numbering of the two shores. -/
theorem table_exchangeShores (g : NativeNeutralReturn P R side) (exchange : NativeShoreExchange P R)
    (i j : Fin q) :
    (g.exchangeShores exchange).table (squareColour (!side) i) (squareColour (!side) j) =
      g.table (squareColour side i) (squareColour side j) := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  let points (x : Fin q) : Fin q ⊕ Fin q := colour side (squareColour side x)
  have swapPoints (x : Fin q) : colour (!side) (squareColour (!side) x) = (points x).swap := by
    cases side <;> rfl
  have blockSwap (x y : Fin q ⊕ Fin q) :
      symmetricShoreTable P.columnBlock x.swap y.swap = symmetricShoreTable P.columnBlock x y := by
    cases x <;> cases y <;> simp [symmetricShoreTable, forwardShoreTable, Matrix.transpose_apply]
    all_goals exact exchange.symmetric _ _
  let newLeft (v : g.Private) := (g.right v).map exchange.leftOfRight
  let newRight (v : g.Private) := (g.left v).map exchange.rightOfLeft
  have wordSwap (v : g.Private) (x : Fin q ⊕ Fin q) :
      ShoreTyped.privateMarkWeight P newLeft newRight v x.swap =
        ShoreTyped.privateMarkWeight P g.left g.right v x := by
    cases x <;> simp only [newLeft, newRight, Sum.swap_inl, Sum.swap_inr,
      ShoreTyped.privateMarkWeight, List.map_map, Function.comp_def, exchange.leftValue, exchange.rightValue]
  change (flippedType g).privateMarkedPhysicalSum P.columnBlock
    (ShoreTyped.privateMarkWeight P newLeft newRight) _ _ =
      g.typed.privateMarkedPhysicalSum P.columnBlock
        (ShoreTyped.privateMarkWeight P g.left g.right) (points i) (points j)
  rw [swapPoints, swapPoints]
  unfold ShoreTyped.privateMarkedPhysicalSum
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : g.Private => Equiv.sumComm (Fin q) (Fin q))) _ _ ?_
  intro η
  have extendSwap (v : Bool ⊕ g.Private) :
      TwoTerminal.extend (points i).swap (points j).swap (fun z => (η z).swap) v =
        (TwoTerminal.extend (points i) (points j) η v).swap := by
    rcases v with (b | v)
    · cases b <;> rfl
    · rfl
  change _ * _ =
    (∏ v, if sumColourShore (η v).swap = (!g.typed.side (.inr v)) then
      ShoreTyped.privateMarkWeight P newLeft newRight v (η v).swap else 0) *
    ∏ e, symmetricShoreTable P.columnBlock
      (TwoTerminal.extend (points i).swap (points j).swap (fun z => (η z).swap) (g.graph.src e))
      (TwoTerminal.extend (points i).swap (points j).swap (fun z => (η z).swap) (g.graph.dst e))
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    rw [wordSwap]
    have shore : sumColourShore (η v).swap = !sumColourShore (η v) := by cases η v <;> rfl
    rw [shore]
    cases sumColourShore (η v) <;> cases g.typed.side (.inr v) <;> rfl
  · apply Finset.prod_congr rfl
    intro e _
    rw [extendSwap, extendSwap, blockSwap]

end NativeNeutralReturn
end SymPlGH.TwoSorted
