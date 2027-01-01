module

public import SymPlGH.Problem.NativeSeam.NativeSeamMeasuredTreeCut
public import SymPlGH.Core.GaussianFiniteSigmaWord
public import SymPlGH.Problem.Native.NativeLiveCornerIncidence
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement
public import SymPlGH.Problem.ExactRibbonChartExtension

/-!
# An ordered exterior cut on the original connectors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing RibbonDrawing Set unitInterval Kasteleyn SymPlGH.Source PlaneOrientation
open SymPlGH.Source.Permutation
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} (A : NativeSeamPlacement R Port Wire)

/-- A plane drawing can expose the original connector occurrences with
other edges inside the placed tile regions. Its vertices read their original
tile owners. For a macro tile one may use spokes in its measured disk. -/
structure DrawingWithConnectors (Vertex LocalEdge : Type) where
  graph : MultiGraph Vertex (LocalEdge ⊕ Wire)
  drawing : PlaneDrawing graph
  port : Wire × Bool → Vertex
  wireSource : ∀ w, graph.src (.inr w) = port (w,false)
  wireTarget : ∀ w, graph.dst (.inr w) = port (w,true)
  wireCurve : ∀ w, drawing.curve (.inr w) = A.placement.connector w
  site : Vertex → Site
  portSite : ∀ e, site (port e) = (A.ends.symm e).1
  pointRegion : ∀ v, drawing.point v ∈ A.placement.region (site v)
  curveRegion : ∀ e t, Inside t → ∀ c, drawing.curve e t ∈ A.placement.region c →
    site (graph.src e) = c ∨ site (graph.dst e) = c

/-- A single lane for a connector exposed on the selected side. -/
def connectorBoundaryWidth {LocalEdge : Type} (chosen : Set Site) : LocalEdge ⊕ Wire → ℕ
  | .inl _ => 0
  | .inr w => if w ∉ A.internalWires chosen then 1 else 0

namespace DrawingWithConnectors

variable {A} {Vertex LocalEdge : Type} (D : A.DrawingWithConnectors Vertex LocalEdge)

local notation "Graph" => D.graph
local notation "Edge" => LocalEdge ⊕ Wire

section DirectedLanes

variable (chosen : Set Site) (T : SelectedSubgraph D.graph)
  (localSites : ∀ v ∈ T.vertices, D.site v ∈ chosen)
  (contains : ∀ b : A.CutSocket chosen, D.port (b.val.1.val,b.val.2) ∈ T.vertices)

local notation "Exposed" => {a : Dart (LocalEdge ⊕ Wire) // (D.graph.dartPair a).1 ∈ T.vertices ∧ a.1 ∉ T.edges}

local notation "Fine" => (Σ a : Exposed, Fin (A.connectorBoundaryWidth chosen a.val.1))

end DirectedLanes

section Clip

local notation "Plates[" atlas "]" => fun v => ((atlas).vertex v).rayAligned
local notation "Exposed[" T "]" =>
  {a : Dart (Edge) // ((Graph).dartPair a).1 ∈ (T).vertices ∧ a.1 ∉ (T).edges}

end Clip



end DrawingWithConnectors

section LaterCut

variable {Y E : Type} {NewPort : Y → Type} {chosen : Set Site} {clip : Option (A.ExteriorClip chosen)}

end LaterCut

end SymPlGH.TwoSorted.NativeSeamPlacement
