module

public import SymPlGH.Problem.NativeSeam.NativeSeamTreeExterior
public import SymPlGH.Problem.ExposedBodyFineContour
public import SymPlGH.Problem.ExactRibbonChartExtension

/-!
# Clip the actual exterior in the fine contour order of a selected tree
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing RibbonDrawing Set unitInterval Kasteleyn SymPlGH.Source
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} [Finite Wire] {Port : C → Type}
  (A : NativeSeamPlacement R Port Wire) (selected : Set C)
  {V E : Type} [Finite V] [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G}
  (atlas : ExactRibbonAtlas D) (T : SelectedSubgraph G)

local notation "plate" => fun v => (atlas.vertex v).rayAligned
local notation "Socket" => A.CutSocket selected
local notation "Exterior" => A.ExteriorWire selected
local notation "Exposed" => {a : Dart E // (G.dartPair a).1 ∈ T.vertices ∧ a.1 ∉ T.edges}
local notation "room" => selectedRibbon (plate) atlas.strip T

variable (clock : A.CutSocket selected → I)
local notation "contact" => fun b : Socket => A.placement.connector b.val.1.val (clock b)

end SymPlGH.TwoSorted.NativeSeamPlacement
