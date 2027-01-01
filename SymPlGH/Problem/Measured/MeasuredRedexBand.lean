module

public import SymPlGH.Problem.ClippedRedexBandDisk
public import SymPlGH.Problem.RoundRedexVertexDisk
public import SymPlGH.Problem.Measured.MeasuredRedexPorts
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Source.CircleOrderedReturnRails
public import SymPlGH.Problem.Local.LocalDiskSides
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.AttachedArcComplement
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import PlanarHom.PlanarRibbons
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import SymPlGH.Problem.Measured.MeasuredSidePathCircleClip
/-!
# Actual capped bands along the original measured occurrences

Both displaced sides use the same straightening of the
original occurrence. Each cap uses its given vertex circle and
can occupy an arbitrarily small open window at the centre cut.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization RadialPottsAssemblyGeometry CirclePoleChart
open SymPlGH.Bridge.RotationWheel Set Metric unitInterval

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] {rows : RotationRows G}

/-- A band disk whose rim has both literal side clips and the
two short measured seams. At each centre cut the seam contains
a full relative circle neighbourhood. -/
structure MeasuredRedexBand (D : MeasuredPlaneDrawing rows) (e : E)
    (ρ : ℝ) (corridor : Set Plane) (windows : Bool → Set Plane) where
  side : Bool → Path (D.drawing.point (G.src e)) (D.drawing.point (G.dst e))
  clip : ∀ b, SidePathCircleClip (side b) ρ
  left : Path (side true (clip true).left) (side false (clip false).left)
  right : Path (side false (clip false).right) (side true (clip true).right)
  sideSimple : ∀ b, Function.Injective (clip b).clipped
  leftSimple : Function.Injective left
  rightSimple : Function.Injective right
  sidesApart : Disjoint (range (clip true).clipped) (range (clip false).clipped)
  inCorridor : ∀ b, range (clip b).clipped ⊆ corridor \ range (D.drawing.curve e)
  chart : Plane ≃ₜ Plane
  boundary : frontier (homeomorphicClosedDisk chart) =
    range (clip true).clipped ∪ ((range left ∪ range (clip false).clipped) ∪ range right)
  leftWindow : range left ⊆ windows true
  rightWindow : range right ⊆ windows false
  leftCircle : range left ⊆ {x : Plane | rayLength (x-D.drawing.point (G.src e)) = ρ}
  rightCircle : range right ⊆ {x : Plane | rayLength (x-D.drawing.point (G.dst e)) = ρ}
  leftContact : homeomorphicClosedDisk chart ∩ {x : Plane | rayLength (x-D.drawing.point (G.src e)) ≤ ρ} =
    range left
  rightContact : homeomorphicClosedDisk chart ∩ {x : Plane | rayLength (x-D.drawing.point (G.dst e)) ≤ ρ} =
    range right
  leftCentre : ∃ t : I, Inside t ∧ left t = D.drawing.point (G.src e)+ρ • D.ray (e,true)
  rightCentre : ∃ t : I, Inside t ∧ right t = D.drawing.point (G.dst e)+ρ • D.ray (e,false)
  leftLocal : ∃ N : Set Plane, IsOpen N ∧ D.drawing.point (G.src e)+ρ • D.ray (e,true) ∈ N ∧
    N ∩ {x : Plane | rayLength (x-D.drawing.point (G.src e)) = ρ} ⊆ range left
  rightLocal : ∃ N : Set Plane, IsOpen N ∧ D.drawing.point (G.dst e)+ρ • D.ray (e,false) ∈ N ∧
    N ∩ {x : Plane | rayLength (x-D.drawing.point (G.dst e)) = ρ} ⊆ range right

end PlanarHom.MultiGraph.PlaneDrawing
