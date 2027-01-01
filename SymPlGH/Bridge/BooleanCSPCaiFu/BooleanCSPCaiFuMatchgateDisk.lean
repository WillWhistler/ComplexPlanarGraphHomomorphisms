module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateHalfPlane
public import PlanarHom.PlaneDrawingCircleCutToHalfPlane

/-!
# Ordered disk graph matchgates

The cut avoids the full drawing. The order of the external ports is
the increasing boundary order starting at that cut.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open PlanarHom PlanarHom.MultiGraph PlanarHom.PlanarityCircleCrossing PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.GHStatement

noncomputable section

variable {K : Type} {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

structure OrderedDiskDrawing where
  disk : CircleCutDiskDrawing graph.toMultiGraph
  portCircle : ∀ port : Fin n, rayLength (disk.drawing.point (Sum.inl port)) = 1
  portOrder : StrictMono (fun port : Fin n =>
    CirclePoleChart.height disk.pole (disk.drawing.point (Sum.inl port)))

theorem OrderedDiskDrawing.boundaryPoint (D : graph.OrderedDiskDrawing) (port : Fin n) :
    D.disk.toUpperHalfPlane.point (Sum.inl port) =
      (CirclePoleChart.height D.disk.pole (D.disk.drawing.point (Sum.inl port)), 0) := by
  have avoids : D.disk.drawing.point (Sum.inl port) ≠ D.disk.pole := fun h =>
    D.disk.pole_avoids (Or.inl ⟨Sum.inl port, h⟩)
  rw [D.disk.toUpperHalfPlane_point]
  exact D.disk.upperChart_boundary (D.portCircle port) avoids

/-- The ordered disk drawing becomes the ordered half-plane drawing
on the same labelled graph and at the same external port indices. -/
def OrderedDiskDrawing.toHalfPlane (D : graph.OrderedDiskDrawing) : graph.OrderedHalfPlaneDrawing where
  drawing := D.disk.toUpperHalfPlane
  portOnAxis port := congrArg Prod.snd (OrderedDiskDrawing.boundaryPoint graph D port)
  portOrder := by
    intro first second ordered
    change (D.disk.toUpperHalfPlane.point (Sum.inl first)).1 <
      (D.disk.toUpperHalfPlane.point (Sum.inl second)).1
    rw [OrderedDiskDrawing.boundaryPoint graph D first, OrderedDiskDrawing.boundaryPoint graph D second]
    exact D.portOrder ordered
  vertexUpper := D.disk.toUpperHalfPlane_point_upper
  curveUpper := D.disk.toUpperHalfPlane_curve_upper

theorem OrderedDiskDrawing.retainedBoundary_hasBinaryMatchgateIdentities [Field K]
    (D : graph.OrderedDiskDrawing) :
    HasBinaryMatchgateIdentities graph.retainedBoundarySignature :=
  OrderedHalfPlaneDrawing.retainedBoundary_hasBinaryMatchgateIdentities graph (OrderedDiskDrawing.toHalfPlane graph D)

end

end SymPlGH.Bridge.OrderedOpenWeightedGraph

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- The checked fixed-language easy-side evaluator accepts ordered
disk matchgate realizations of the common Hadamard-transformed symbols. -/
theorem fixedLanguageCaiFuH2MChartClass_of_diskGraphMatchgates
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {F : Type} [Field F] (map : P.K →+* F)
    (internalCount edgeCount : Fin language.signatureCount → ℕ)
    (scale : Fin language.signatureCount → F)
    (graphs : ∀ label : Fin language.signatureCount,
      OrderedOpenWeightedGraph F (language.arity label) (internalCount label) (edgeCount label))
    (drawings : ∀ label, (graphs label).OrderedDiskDrawing)
    (realizes : ∀ label : Fin language.signatureCount,
      ∀ word : Fin (language.arity label) → Fin 2,
      map ((Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
        (fixedLanguageSymbolSignature P language label)).table word) =
        scale label * (graphs label).signature word) :
    FixedLanguageCaiFuH2MChartClass P language :=
  fixedLanguageCaiFuH2MChartClass_of_halfPlaneGraphMatchgates P language map
    internalCount edgeCount scale graphs
    (fun label => OrderedOpenWeightedGraph.OrderedDiskDrawing.toHalfPlane (graphs label) (drawings label)) realizes

end SymPlGH.Bridge
