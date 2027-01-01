module

public import SymPlGH.Problem.RoundRimReverse
public import SymPlGH.Problem.Swept.SweptTrimmedBodyComponents
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import SymPlGH.Problem.Body.BodyComponentInsertion

/-!
# The shared order of the original swept components

The separated contour visits each original cut port once. Its
component labels come from the original selected half-edges.
Different components do not alternate in this shared contour.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn BodyContour
open scoped Classical
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W))
  (rimOrder : D.SweptWindowRimRow W)

local notation "augmented" => D.sweptWindowAugmentedDrawing W clear rimOrder
local notation "rim" => SelectedSubgraph.edges (D.sweptWindowRim W clear rimOrder)
local notation "oldBody" => D.sweptRegionBody W

/-- The component name of an actual original cut port. -/
def sweptCutComponent (p : D.SweptCutPort W) : D.SweptRegionLabel W :=
  D.sweptRegionLabel W (G.subdivide.dartPair p.val).1

/-- Keep the exact names and points from the measured trimmed drawing. -/
structure SweptSharedComponentRim where
  plates : ∀ v, ExactDrawingVertexDisk augmented v univ
  chart : Plane ≃ₜ Plane
  lead : D.SweptCutPort W ≃ (augmented).SweptRimLead W rim
  leadReads : ∀ p : D.SweptCutPort W,
    (lead p).val = (.inl ⟨p.val.1.1,(SweptCutPort.read D W clear p).2.1⟩,!p.val.1.2)
  originalEnd : ∀ p : D.SweptCutPort W,
    (augmented).point ((D.sweptWindowAugmentedGraph W clear rimOrder).dartPair (lead p).val).1 =
      D.point (sweptOldEnd G p.val.1.1 p.val.1.2)
  fits : homeomorphicClosedDisk chart ⊆ homeomorphicClosedDisk W
  support : (sweptTrimmedDrawing W rim plates).support ⊆ homeomorphicClosedDisk chart
  onRim : frontier (homeomorphicClosedDisk chart) ∩ (sweptTrimmedDrawing W rim plates).support =
    range (fun p : D.SweptCutPort W => (sweptTrimmedDrawing W rim plates).point (.inr (lead p)))
  pole : Plane
  unitPole : rayLength pole = 1
  offPole : ∀ p, (roundDiskChart chart).symm ((sweptTrimmedDrawing W rim plates).point (.inr (lead p))) ≠ pole
  word : List (D.SweptCutPort W)
  distinct : word.Nodup
  complete : ∀ p, p ∈ word
  order : word.Pairwise (fun a b =>
    height pole ((roundDiskChart chart).symm ((sweptTrimmedDrawing W rim plates).point (.inr (lead a)))) <
      height pole ((roundDiskChart chart).symm ((sweptTrimmedDrawing W rim plates).point (.inr (lead b)))))
  components : RimComponentsNoncrossing word (D.sweptCutComponent W)

variable {D W clear rimOrder}

end PlanarHom.MultiGraph.PlaneDrawing

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval PlaneDrawing Kasteleyn

variable {V E B : Type} [Finite V] [Fintype E] [Fintype B]
  {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane}
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
