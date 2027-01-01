module

public import SymPlGH.Problem.Measured.MeasuredRedexBand
public import SymPlGH.Problem.CompactCollarWindow

/-!
# Choose the filled bands together in the original drawing

Open occurrence corridors control the rims. Enclosing
rectangular charts keep the fills clear of nonincident round
vertex disks and the prescribed closed obstacle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization RadialPottsAssemblyGeometry CirclePoleChart
open SymPlGH.Bridge.RotationWheel Set Metric unitInterval

variable {V E : Type} {G : MultiGraph V E} [Finite V] [Finite E]
variable [DecidableEq (Dart E)] {rows : RotationRows G}

/-- One radius and pairwise compatible closed patches for all
literal original vertices and edge occurrences. -/
structure MeasuredRedexBandFamily (D : MeasuredPlaneDrawing rows) (ρ : ℝ) (obstacle : Set Plane) where
  positive : 0 < ρ
  corridor : E → Set Plane
  bands : ∀ e : E, MeasuredRedexBand D e ρ (corridor e) (fun _ => corridor e)
  circleCut : ∀ a : Dart E, let p := D.drawing.point (G.dartPair a).1
    range (D.drawing.curve a.1) ∩ {x : Plane | rayLength (x-p) = ρ} = {p+ρ • D.ray a}
  verticesApart : Pairwise (fun v w => Disjoint
    {x : Plane | rayLength (x-D.drawing.point v) ≤ ρ} {x : Plane | rayLength (x-D.drawing.point w) ≤ ρ})
  bandsApart : Pairwise (fun e f => Disjoint (homeomorphicClosedDisk (bands e).chart) (homeomorphicClosedDisk (bands f).chart))
  missesVertex : ∀ e v, v ≠ G.src e → v ≠ G.dst e →
    Disjoint (homeomorphicClosedDisk (bands e).chart) {x : Plane | rayLength (x-D.drawing.point v) ≤ ρ}
  axisMissesVertex : ∀ e v, v ≠ G.src e → v ≠ G.dst e →
    Disjoint (range (D.drawing.curve e)) {x : Plane | rayLength (x-D.drawing.point v) ≤ ρ}
  missesSite : ∀ e v, D.drawing.point v ∉ homeomorphicClosedDisk (bands e).chart
  missesOtherTrace : ∀ e f, e ≠ f →
    Disjoint (homeomorphicClosedDisk (bands e).chart) (range (D.drawing.curve f))
  vertexObstacle : ∀ v, Disjoint {x : Plane | rayLength (x-D.drawing.point v) ≤ ρ} obstacle
  bandObstacle : ∀ e, Disjoint (homeomorphicClosedDisk (bands e).chart) obstacle

end PlanarHom.MultiGraph.PlaneDrawing
