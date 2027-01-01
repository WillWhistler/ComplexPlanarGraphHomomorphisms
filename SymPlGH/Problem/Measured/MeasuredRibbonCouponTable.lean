module

public import SymPlGH.Problem.AlignMeasuredCapRows
public import SymPlGH.Problem.FirstRetainedCap
public import SymPlGH.Problem.NaturalRibbonBody
public import SymPlGH.Problem.Measured.MeasuredCouponBranchRows
public import PlanarHom.GraphComponentMachines
public import PlanarHom.ListDecompositionMachines

/-!
# Read a fixed old coupon at its measured original ports

A row is indexed by the original site, its direction, and its cut
in that directed row. A measured root reads the same cyclic row at
its actual gap. A branch keeps its incoming mate at the head.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open CategoryTheory MonoidalCategory
open Set Kasteleyn PlanarityLRRealization BodyContour SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart E → C} {pass : ∀ a, Passages host (kind a)}

/-- The original cyclic coupon word in the specified direction. -/
def directedCouponWord (rotation : RotationRows G) (v : V) (reverse : Bool) : List (Dart E) :=
  if reverse then (rotation.row v).reverse else rotation.row v

/-- The actual table entries at the two directed rotations of each
old site. A site with no port uses the cut index zero. -/
structure NumberedRibbonCouponTable (rotation : RotationRows G)
    (kind : Dart E → C) (pass : ∀ a, Passages host (kind a)) where
  entry : ∀ v (reverse : Bool) (cut : Fin ((rotation.row v).length+1)),
    NaturalRibbonState kind pass ((directedCouponWord rotation v reverse).rotate cut.val)

namespace NumberedRibbonCouponTable

variable {rotation : RotationRows G} (table : NumberedRibbonCouponTable rotation kind pass)

variable {D : PlaneDrawing G} {U : V → Set Plane} {T : E → Set Plane}
  (plate : ∀ v, ExactDrawingVertexDisk D v (U v))
  (strip : ∀ e, ExactDrawingEdgeStrip plate e (T e))

end NumberedRibbonCouponTable

end PlanarHom.MultiGraph.PlaneDrawing
