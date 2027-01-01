module

public import SymPlGH.Problem.NaturalRibbonBody
public import SymPlGH.Problem.Swept.SweptCellNamedPorts
public import Mathlib.Data.List.Permutation

/-!
# Read either direction of an original identity midpoint

The first lead of a swept cap starts at the midpoint of its own
old edge. Its two directed names are the two halves of that
edge, and the reversed root state is its opposite cup.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

/-- A directed half-edge leaving the original artificial midpoint. -/
def midpointOutgoing (e : E) (side : Bool) : Dart (E × Bool) := ((e,side),side)

/-- The outgoing midpoint darts start at the midpoint. -/
@[simp] theorem midpointOutgoing_tail (e : E) (side : Bool) :
    (G.subdivide.dartPair (midpointOutgoing e side)).1 = .inr e := by
  cases side <;> rfl

/-- A dart starts at the midpoint of `e` exactly when it is one of its two outgoing midpoint darts. -/
theorem midpointOutgoing_iff (e : E) (a : Dart (E × Bool)) :
    (G.subdivide.dartPair a).1 = .inr e ↔ ∃ s, a = midpointOutgoing e s := by
  constructor
  · obtain ⟨⟨d,b⟩,s⟩ := a
    cases b <;> cases s <;> simp [MultiGraph.dartPair,MultiGraph.subdivide,midpointOutgoing]
  · rintro ⟨s,rfl⟩
    exact midpointOutgoing_tail _ _

variable {U : (V ⊕ E) → Set Plane} {R : (E × Bool) → Set Plane}
  (plates : ∀ v, ExactDrawingVertexDisk D.subdivide v (U v))
  (bands : ∀ e, ExactDrawingEdgeStrip plates e (R e))

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}

end PlanarHom.MultiGraph.PlaneDrawing
