module

public import SymPlGH.Problem.Swept.SweptForwardCouponBody
public import SymPlGH.Problem.Measured.MeasuredRibbonCouponTable
public import SymPlGH.Problem.GeneratedMeasuredForest
public import SymPlGH.Problem.Rooted.RootedBodyRosterProgram
public import SymPlGH.Problem.Measured.MeasuredForestContour
/-!
# The numbered forest sews the signed cap at its original first lead

The original rotations determine the sequence of measured grafts.
Each graft carries the same based winding and reads its own old
coupon. The residual pairs and first lead retain their original names.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.NumberedRibbonCouponTable

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn PlanarityLRRealization BodyContour PlaneOrientation
open SymPlGH SymPlGH.PhysicalPassage SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  {rotation : RotationRows G.subdivide} (table : NumberedRibbonCouponTable rotation kind pass)
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))

local notation "Site" => V ⊕ E
local notation "Edge" => E × Bool
local notation "Graph" => G.subdivide

variable {U : (V ⊕ E) → Set Plane} {R : (E × Bool) → Set Plane}
  (plates : ∀ v, ExactDrawingVertexDisk D.subdivide v (U v))
  (bands : ∀ e, ExactDrawingEdgeStrip plates e (R e))

end PlanarHom.MultiGraph.PlaneDrawing.NumberedRibbonCouponTable
