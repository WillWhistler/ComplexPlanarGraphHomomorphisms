module

public import SymPlGH.Problem.Selected.SelectedRibbonWinding
public import SymPlGH.Problem.ReadExposedBodyCap
public import SymPlGH.Problem.Original.OriginalRibbonFineSockets
public import SymPlGH.Problem.BasedRimChart
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.Measured.MeasuredForestContour
public import SymPlGH.Problem.Measured.MeasuredRibbonContourReturn

/-!
# Read the whole fine boundary of the selected factor tree
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlaneOrientation RibbonDrawing SymPlGH.Source
open SymPlGH.Source.Permutation PlanarityLRRealization
open scoped BigOperators Classical

section FineRow

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {R : E → Set Plane}
  (C : ∀ v, ExactDrawingVertexDisk D v (U v)) (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

variable [Finite V] [Finite E] (T : SelectedSubgraph G)
  (H : Plane ≃ₜ Plane) {base : Plane} {word : List (Dart E)}
  (W : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk H)) base word)
  (rows : ∀ v, NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))
  (width : E → ℕ)

local notation "dart" => word.get
local notation "arity" => (fun i : Fin word.length => width (word.get i).1)
local notation "bank" => (fun i : Fin word.length => (S (word.get i).1).capArc (word.get i).2)

end FineRow

section SelectedForest

variable {V E : Type} [Finite V] [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {R : E → Set Plane}
  (C : ∀ v, ExactDrawingVertexDisk D v (U v)) (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
  (T : SelectedSubgraph G)

local notation "Exposed" => {a : Dart E // (G.dartPair a).1 ∈ T.vertices ∧ a.1 ∉ T.edges}

end SelectedForest

end PlanarHom.MultiGraph.PlaneDrawing
