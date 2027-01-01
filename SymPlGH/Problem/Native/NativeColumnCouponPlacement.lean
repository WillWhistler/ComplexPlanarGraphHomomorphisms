module

public import SymPlGH.Problem.PoweredColumnNativeCoupon
public import PlanarHom.TwoTerminalFamilyInsertDegree

/-!
# Incidences and field words of native column coupons

The old cross edges and the neutral column coupons are kept in separate
occurrence sets. Every new private vertex retains its own literal field
word and degree. At old vertices a coupon contributes zero grade,
including both incidences of a logical loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {V E D : Type} {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P}

/-- The graph with the cross edges and the coupons. -/
def labelledGraph (cross : MultiGraph V E) (coupons : MultiGraph V D) :
    MultiGraph V (E ⊕ D) :=
  ⟨Sum.elim cross.src coupons.src, Sum.elim cross.dst coupons.dst⟩

/-- The private vertices of an edge or coupon. -/
abbrev Private (cell : NativeNeutralReturn P R true) : E ⊕ D → Type
  | .inl _ => Empty
  | .inr _ => cell.Private

/-- The edges of an edge or coupon. -/
abbrev Edges (cell : NativeNeutralReturn P R true) : E ⊕ D → Type
  | .inl _ => Fin 1
  | .inr _ => cell.Edges

/-- `Private cell e` is finite. -/
instance privateFinite (cell : NativeNeutralReturn P R true) (e : E ⊕ D) :
    Fintype (Private cell e) := by
  cases e
  · change Fintype Empty
    infer_instance
  · exact cell.privateFinite

/-- `Edges cell e` is finite. -/
instance edgesFinite (cell : NativeNeutralReturn P R true) (e : E ⊕ D) :
    Fintype (Edges cell e) := by
  cases e
  · change Fintype (Fin 1)
    infer_instance
  · exact cell.edgeFinite

/-- The two-terminal family of the edges and coupons. -/
def edgeFamily (cell : NativeNeutralReturn P R true) :
    (e : E ⊕ D) → TwoTerminal (Private cell e) (Edges cell e)
  | .inl _ => TwoTerminal.parallelEdges 1
  | .inr _ => cell.graph

/-- The original cross edge occurrences each keep one edge. -/
def expand (cell : NativeNeutralReturn P R true) (cross : MultiGraph V E)
    (coupons : MultiGraph V D) :
    MultiGraph (V ⊕ (Σ e : E ⊕ D, Private cell e)) (Σ e : E ⊕ D, Edges cell e) :=
  (labelledGraph cross coupons).insertFamily (edgeFamily cell)

/-- The shore of a vertex. -/
def vertexShore (cell : NativeNeutralReturn P R true) (shore : V → Bool) :
    V ⊕ (Σ e : E ⊕ D, Private cell e) → Bool
  | .inl v => shore v
  | .inr ⟨.inl _, f⟩ => Empty.elim f
  | .inr ⟨.inr _, f⟩ => cell.typed.side (.inr f)

variable [Fintype E] [Fintype D]

/-- The residue order of a shore. -/
def shoreOrder (R : ResiduePalette P) (side : Bool) : ℕ :=
  if side then R.leftOrder else R.rightOrder

/-- The grade of the marks. -/
def markGrade (R : ResiduePalette P) (side : Bool)
    (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length)) : ℕ :=
  if side then (left.map R.left_grade).sum else (right.map R.right_grade).sum

end SymPlGH.TwoSorted.NativeColumnCoupon
