module

public import PlanarHom.PlanarFaces
public import PlanarHom.ColoredSeriesGadget

/-!
# Identifying consecutive pairs of ordered graph terminals

At a cut between the pairs, four ordered terminals lie on the
horizontal axis. A continuous compression on the boundary
identifies each pair while the map stays injective in the open
upper half-plane. Both retained vertices remain outer-cofacial.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval
open scoped Classical

variable {V E : Type}

private def pairVertex : Fin 4 ⊕ V → Bool ⊕ V :=
  Sum.elim (fun i => Sum.inl (decide (2 ≤ i.val))) Sum.inr

/-- All exposed vertices lie on the horizontal axis in the given order.
Every other vertex and every edge interior is in the open upper half-plane. -/
structure OrderedBoundaryDrawing {n : ℕ} (G : MultiGraph (Fin n ⊕ V) E) where
  drawing : PlaneDrawing G
  boundaryAxis : ∀ p : Fin n, (drawing.point (.inl p)).2 = 0
  boundaryOrder : StrictMono (fun p : Fin n => (drawing.point (.inl p)).1)
  privateVertices : ∀ v : V, 0 < (drawing.point (.inr v)).2
  privateCurves : ∀ e t, Inside t → 0 < (drawing.curve e t).2

/-- An ordered boundary drawing of a graph with four terminals. -/
abbrev OrderedFourTerminalDrawing (G : MultiGraph (Fin 4 ⊕ V) E) :=
  OrderedBoundaryDrawing G

private def clamped (a b x : ℝ) : ℝ :=
  max 0 (min (b - a) (x - a))

private def clampPlane (a b : ℝ) : C(Plane, Plane) where
  toFun p := (p.2 * p.1 + clamped a b p.1, p.2)
  continuous_toFun := by
    unfold clamped
    fun_prop

namespace OrderedFourTerminalDrawing

variable {G : MultiGraph (Fin 4 ⊕ V) E} (D : OrderedFourTerminalDrawing G)

private def splitLeft : ℝ := (D.drawing.point (.inl 1)).1

private def splitRight : ℝ := (D.drawing.point (.inl 2)).1

private def pairPoint : Bool ⊕ V → Plane
  | .inl false => 0
  | .inl true => (D.splitRight - D.splitLeft, 0)
  | .inr v => clampPlane D.splitLeft D.splitRight (D.drawing.point (.inr v))

end OrderedFourTerminalDrawing

end SymPlGH
