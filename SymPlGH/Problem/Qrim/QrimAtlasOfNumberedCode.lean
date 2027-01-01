module

public import SymPlGH.Problem.ComputedRotationPlane
public import SymPlGH.Problem.Public.PublicForwardPolygonalDrawing
public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.ExactRibbonChartExtension

/-!
# The original atlas on the computed mixed rotation

A legal connected input uses its actual deterministic LR
rotation, with the same named occurrences, and produces the
positive atlas for the return-forest scan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRConstraints PlanarHom.PlanarityLRDirect
open PlanarHom.RadialPotts.Assembly PlanarHom.PlaneOrientation
open SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel
open scoped Classical

set_option maxHeartbeats 900000 in
/-- The same LR rotation driving the numeric contour is realized
in a positive ribbon atlas of the actual mixed input graph. -/
theorem exists_qrimAtlas_of_numberedMixedCode (g : MixedCode) {bt ut : ℕ} (plane : g.PlanarValid bt ut)
    (connected : (GraphComponentCode.support g).Connected) (edgeful : 0 < g.edges.length) :
    let rows := directRotationRows g plane.1 (decideAligned g).2
    ∃ D : PlaneDrawing (g.toMultiGraph plane.1), ∃ A : ExactRibbonAtlas D,
      ∀ v, rows.row v ~r List.ofFn (fun i => ((A.row v).label i).val) := by
  let graph := g.toMultiGraph plane.1
  let rows := directRotationRows g plane.1 (decideAligned g).2
  let map := SymPlGH.Medial.computedRotationMap g plane.1
  let well := SymPlGH.Medial.computedRotationMap_wellFormed g plane.1
  have mapPlane := SymPlGH.Medial.computedRotationMap_isPlane g plane connected edgeful
  have planar := (map.isPlanar_iff_isPlane_of_connected mapPlane.2.2.1 mapPlane.2.1).2 mapPlane
  let transport : (rotationSystem rows).Isomorphism (map.componentPermutationSystem well) :=
    { pointEquiv := dartIndexEquiv g.edges.length
      left_commutes := fun d => (SymPlGH.Medial.computedRotationMap_rotation_apply g plane.1 d).symm
      right_commutes := fun d => (SymPlGH.Medial.computedRotationMap_pairing_apply g plane.1 d).symm }
  have euler : (rotationSystem rows).planarEulerMeasure = 0 :=
    transport.planarEulerMeasure_eq.trans (map.componentPermutationSystem_planarEulerMeasure_zero well planar)
  have across (u v : Fin g.vertices) : graph.componentSetoid Finset.univ u v :=
    (GraphComponentCode.componentSetoid_univ_iff_reach g plane.1 u v).2
      ((GraphComponentCode.support_reachable_iff g plane.1 u v).1 (connected u v))
  let _ : Nonempty (Fin g.edges.length) := ⟨⟨0,edgeful⟩⟩
  obtain ⟨_,M,_,forward⟩ := exists_forwardPolygonalDrawing_of_connected_rotation rows euler across
  obtain ⟨initial,apart⟩ := M.drawing.exists_disjoint_exactDrawingVertexDisks
    (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  choose disks unchanged _ coordinates chart using fun v => (initial v).exists_positiveRadialCharts
  have separate : Pairwise fun v w => Disjoint (disks v).disk (disks w).disk := by
    intro v w distinct
    rw [unchanged,unchanged]
    exact apart distinct
  obtain ⟨A,rfl⟩ := exists_ribbonAtlas_of_disjointDisks disks chart separate
  exact ⟨M.drawing,A,fun v =>
    measuredCapRow_isRotated_of_forward M A.vertex A.strip v (A.row v) (forward v) (coordinates v)⟩

end SymPlGH.TwoSorted
