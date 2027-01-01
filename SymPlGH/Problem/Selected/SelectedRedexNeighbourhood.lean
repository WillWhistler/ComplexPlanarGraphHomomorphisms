module

public import SymPlGH.Problem.Measured.MeasuredRedexBandFamily
public import SymPlGH.Problem.Measured.MeasuredRedexBand
public import SymPlGH.Problem.RedexAttachmentPortRoster

/-!
# The boundary of a selected union of disks and bands

The selected original drawing is in the interior. The
boundary meets the shared tracks at exactly the measured
cuts of their departing original darts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.MeasuredRedexBandFamily

open Kasteleyn PlanarityLRRealization RadialPottsAssemblyGeometry CirclePoleChart
open SymPlGH.Bridge.RotationWheel Set Metric unitInterval

variable {V E : Type} {G : MultiGraph V E}
variable [DecidableEq (Dart E)] {rows : RotationRows G}
variable {D : MeasuredPlaneDrawing rows} {ρ : ℝ} {obstacle : Set Plane}
variable (F : MeasuredRedexBandFamily D ρ obstacle)

/-- The round disk with its literal original vertex centre. -/
def vertexDisk (_F : MeasuredRedexBandFamily D ρ obstacle) (v : V) : Set Plane := {x : Plane | rayLength (x-D.drawing.point v) ≤ ρ}

/-- The filled band of the literal original edge. -/
def edgeBand (e : E) : Set Plane := homeomorphicClosedDisk (F.bands e).chart

/-- The common physical cut at the given original dart. -/
def port (_F : MeasuredRedexBandFamily D ρ obstacle) (a : Dart E) : Plane := D.drawing.point (G.dartPair a).1+ρ • D.ray a

/-- The declared selection's thickened track support. -/
def neighbourhood (S : SelectedSubgraph G) : Set Plane :=
  (⋃ v : S.vertices, F.vertexDisk v.val) ∪ ⋃ e : S.edges, F.edgeBand e.val

end PlanarHom.MultiGraph.PlaneDrawing.MeasuredRedexBandFamily
