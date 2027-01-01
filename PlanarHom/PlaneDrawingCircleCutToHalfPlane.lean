module

public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import PlanarHom.FiniteCirclePointOrder

/-!
# Cutting a disk drawing into an ordered upper-half-plane drawing

The cut is an actual omitted point of the unit circle, not merely a gap
between the listed terminals. The Cayley chart preserves the complete
drawing, sends the disk interior to the closed upper half-plane, and sends
every non-pole boundary terminal to its real height. The finite ordering
below is the linear order after that chosen cut.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.PlanarityCircleCrossing

namespace PlanarHom.MultiGraph

variable {V E : Type*} {G : MultiGraph V E}

/-- A plane drawing contained in the closed unit disk with an omitted
boundary pole. The pole may be chosen in any actual gap of the image. -/
structure CircleCutDiskDrawing (G : MultiGraph V E) where
  drawing : PlaneDrawing G
  pole : Plane
  pole_circle : rayLength pole = 1
  point_disk : ∀ v, (drawing.point v).1 ^ 2 + (drawing.point v).2 ^ 2 ≤ 1
  curve_disk : ∀ e t, (drawing.curve e t).1 ^ 2 + (drawing.curve e t).2 ^ 2 ≤ 1
  pole_avoids : pole ∉ drawing.support

namespace CircleCutDiskDrawing

/-- A convenient constructor for the usual disk realization: all vertex
points lie in the closed disk, every open edge interior lies strictly inside,
and the chosen boundary cut misses the vertices. Endpoint equations then
show that the cut misses every edge as well. -/
def ofStrictEdgeInterior (d : PlaneDrawing G) (pole : Plane)
    (hpole : rayLength pole = 1)
    (hpointDisk : ∀ v, (d.point v).1 ^ 2 + (d.point v).2 ^ 2 ≤ 1)
    (hpointAvoid : ∀ v, d.point v ≠ pole)
    (hcurveInterior : ∀ e t, Inside t →
      (d.curve e t).1 ^ 2 + (d.curve e t).2 ^ 2 < 1) :
    CircleCutDiskDrawing G where
  drawing := d
  pole := pole
  pole_circle := hpole
  point_disk := hpointDisk
  curve_disk := by
    intro e t
    by_cases hzero : t = 0
    · simpa [hzero, d.curve_zero] using hpointDisk (G.src e)
    by_cases hone : t = 1
    · simpa [hone, d.curve_one] using hpointDisk (G.dst e)
    exact (hcurveInterior e t
      (PlaneDrawing.inside_of_ne_endpoints hzero hone)).le
  pole_avoids := by
    intro h
    rcases h with ⟨v, hv⟩ | h
    · exact hpointAvoid v hv
    · simp only [Set.mem_iUnion] at h
      rcases h with ⟨e, t, he⟩
      by_cases hzero : t = 0
      · have hp : d.point (G.src e) = pole := by
          simpa [hzero, d.curve_zero] using he
        exact hpointAvoid (G.src e) hp
      by_cases hone : t = 1
      · have hp : d.point (G.dst e) = pole := by
          simpa [hone, d.curve_one] using he
        exact hpointAvoid (G.dst e) hp
      have hlt := hcurveInterior e t
        (PlaneDrawing.inside_of_ne_endpoints hzero hone)
      rw [he] at hlt
      linarith [CirclePoleChart.unit_sq hpole]

theorem point_ne_pole (D : CircleCutDiskDrawing G) (v : V) :
    D.drawing.point v ≠ D.pole := by
  intro h
  exact D.pole_avoids (Or.inl ⟨v, h⟩)

theorem curve_ne_pole (D : CircleCutDiskDrawing G) (e : E) (t : I) :
    D.drawing.curve e t ≠ D.pole := by
  intro h
  exact D.pole_avoids (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e, t, h⟩))

/-- The interior-disk Cayley chart, with its boundary line oriented by the
selected pole. -/
def upperChart (D : CircleCutDiskDrawing G) (q : Plane) : Plane :=
  let r := CirclePoleChart.rotate D.pole q
  ((halfPlaneMap r).2, (halfPlaneMap r).1)

theorem rotated_ne_north (D : CircleCutDiskDrawing G)
    {q : Plane} (hq : q ≠ D.pole) :
    CirclePoleChart.rotate D.pole q ≠ (0, 1) :=
  CirclePoleChart.rotate_ne_pole D.pole_circle hq

theorem upperChart_injective_on_image (D : CircleCutDiskDrawing G)
    {q r : Plane} (hq : q ≠ D.pole) (hr : r ≠ D.pole)
    (h : D.upperChart q = D.upperChart r) : q = r := by
  apply CirclePoleChart.rotate_injective D.pole_circle
  apply halfPlaneMap_injOn (D.rotated_ne_north hq) (D.rotated_ne_north hr)
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem upperChart_nonneg (D : CircleCutDiskDrawing G)
    {q : Plane} (hq : q ≠ D.pole)
    (hunit : q.1 ^ 2 + q.2 ^ 2 ≤ 1) :
    0 ≤ (D.upperChart q).2 := by
  have hrot : (CirclePoleChart.rotate D.pole q).1 ^ 2 +
      (CirclePoleChart.rotate D.pole q).2 ^ 2 ≤ 1 := by
    rw [CirclePoleChart.rotate_norm_sq, CirclePoleChart.unit_sq D.pole_circle,
      one_mul]
    exact hunit
  change 0 ≤ (1 - (CirclePoleChart.rotate D.pole q).1 ^ 2 -
      (CirclePoleChart.rotate D.pole q).2 ^ 2) /
      inverseDen (CirclePoleChart.rotate D.pole q)
  exact div_nonneg (by linarith) (inverseDen_pos (D.rotated_ne_north hq)).le

/-- Boundary points become literal x-axis points, with the x coordinate
equal to the height of the selected circle cut. -/
theorem upperChart_boundary (D : CircleCutDiskDrawing G)
    {q : Plane} (hq : rayLength q = 1) (hne : q ≠ D.pole) :
    D.upperChart q = (CirclePoleChart.height D.pole q, 0) := by
  have hreal := CirclePoleChart.height_realizes D.pole_circle hq hne
  have hhalf := congrArg halfPlaneMap hreal
  rw [halfPlaneMap_diskMap (0, CirclePoleChart.height D.pole q) (by simp)] at hhalf
  simpa [upperChart] using congrArg (fun p : Plane => (p.2, p.1)) hhalf.symm

/-- Rotate an edge curve and apply the pole-avoiding Cayley chart. -/
def chartCurve (D : CircleCutDiskDrawing G) (e : E) : C(I, Plane) := by
  let rotated : C(I, Plane) := ⟨fun t => CirclePoleChart.rotate D.pole (D.drawing.curve e t),
    by unfold CirclePoleChart.rotate; fun_prop⟩
  have havoids : ∀ t, rotated t ≠ (0, 1) := fun t =>
    D.rotated_ne_north (D.curve_ne_pole e t)
  let exterior := outsidePath rotated havoids
  exact ⟨fun t => ((exterior t).1, -(exterior t).2), by fun_prop⟩

theorem chartCurve_apply (D : CircleCutDiskDrawing G) (e : E) (t : I) :
    D.chartCurve e t = D.upperChart (D.drawing.curve e t) := by
  simp [chartCurve, upperChart, outsidePath, outsideTransform]

/-- The complete pole-cut disk drawing, mapped to an ordinary upper-half-plane
plane drawing. This construction retains the source graph and edge occurrences. -/
def toUpperHalfPlane (D : CircleCutDiskDrawing G) : PlaneDrawing G where
  point v := D.upperChart (D.drawing.point v)
  point_injective := by
    intro v w h
    exact D.drawing.point_injective
      (D.upperChart_injective_on_image (D.point_ne_pole v) (D.point_ne_pole w) h)
  curve e := D.chartCurve e
  curve_zero e := by
    rw [D.chartCurve_apply, D.drawing.curve_zero]
  curve_one e := by
    rw [D.chartCurve_apply, D.drawing.curve_one]
  interior_injective := by
    intro e f s t hs ht h
    have horiginal := D.upperChart_injective_on_image
      (D.curve_ne_pole e s) (D.curve_ne_pole f t)
      (by simpa only [D.chartCurve_apply] using h)
    exact D.drawing.interior_injective e f s t hs ht horiginal
  interior_avoids := by
    intro e t ht v h
    have horiginal := D.upperChart_injective_on_image
      (D.curve_ne_pole e t) (D.point_ne_pole v)
      (by simpa only [D.chartCurve_apply] using h)
    exact D.drawing.interior_avoids e t ht v horiginal

theorem toUpperHalfPlane_point (D : CircleCutDiskDrawing G) (v : V) :
    D.toUpperHalfPlane.point v = D.upperChart (D.drawing.point v) := rfl

theorem toUpperHalfPlane_curve (D : CircleCutDiskDrawing G) (e : E) (t : I) :
    D.toUpperHalfPlane.curve e t = D.upperChart (D.drawing.curve e t) :=
  D.chartCurve_apply e t

theorem toUpperHalfPlane_point_upper (D : CircleCutDiskDrawing G) (v : V) :
    0 ≤ (D.toUpperHalfPlane.point v).2 :=
  D.upperChart_nonneg (D.point_ne_pole v) (D.point_disk v)

theorem toUpperHalfPlane_curve_upper (D : CircleCutDiskDrawing G)
    (e : E) (t : I) :
    0 ≤ (D.toUpperHalfPlane.curve e t).2 := by
  rw [D.toUpperHalfPlane_curve]
  exact D.upperChart_nonneg (D.curve_ne_pole e t) (D.curve_disk e t)

theorem selectedImage_upper (D : CircleCutDiskDrawing G)
    (S : SelectedSubgraph G) :
    ∀ p ∈ D.toUpperHalfPlane.selectedImage S, 0 ≤ p.2 := by
  intro p hp
  rcases (D.toUpperHalfPlane.mem_selectedImage_iff S p).mp hp with
    ⟨v, _, hv⟩ | ⟨e, _, t, he⟩
  · rw [← hv]
    exact D.toUpperHalfPlane_point_upper v
  · rw [← he]
    exact D.toUpperHalfPlane_curve_upper e t

/-- A fixed boundary index with a certified pole-cut Cayley coordinate
retains that same index on the upper-half-plane x-axis. -/
theorem orderedTerminal_point (D : CircleCutDiskDrawing G)
    {ι : Type*} (terminal : ι → V) (height : ι → ℝ)
    (hcoordinate : ∀ i,
      CirclePoleChart.rotate D.pole (D.drawing.point (terminal i)) =
        diskMap (0, height i)) (i : ι) :
    D.toUpperHalfPlane.point (terminal i) = (height i, 0) := by
  rw [D.toUpperHalfPlane_point]
  change ((halfPlaneMap (CirclePoleChart.rotate D.pole
    (D.drawing.point (terminal i)))).2,
    (halfPlaneMap (CirclePoleChart.rotate D.pole
    (D.drawing.point (terminal i)))).1) = _
  rw [hcoordinate i, halfPlaneMap_diskMap (0, height i) (by simp)]

/-- A source indexed by its already chosen circle cut needs no sorting or
renumbering. Strictly increasing certified heights retain precisely the
original ordered terminal indices. -/
theorem no_interleaved_orderedTerminals (D : CircleCutDiskDrawing G)
    {ι : Type*} [Preorder ι]
    (terminal : ι → V) (height : ι → ℝ)
    (hcoordinate : ∀ i,
      CirclePoleChart.rotate D.pole (D.drawing.point (terminal i)) =
        diskMap (0, height i))
    (hmono : StrictMono height)
    (S T : SelectedSubgraph G) (hdis : Disjoint S.vertices T.vertices)
    (i j k l : ι) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hS : S.Reachable (terminal i) (terminal k))
    (hT : T.Reachable (terminal j) (terminal l)) : False := by
  exact D.toUpperHalfPlane.no_interleaved_selected_components S T hdis
    (D.selectedImage_upper S) (D.selectedImage_upper T)
    (hmono hij) (hmono hjk) (hmono hkl) hS hT
    (D.orderedTerminal_point terminal height hcoordinate i)
    (D.orderedTerminal_point terminal height hcoordinate k)
    (D.orderedTerminal_point terminal height hcoordinate j)
    (D.orderedTerminal_point terminal height hcoordinate l)

section Terminals

variable {ι : Type*} [Fintype ι]

/-- Actual drawing positions of a finite named boundary-terminal family. -/
def terminalDirections (D : CircleCutDiskDrawing G) (terminal : ι → V) :
    ι → Plane := fun i => D.drawing.point (terminal i)

/-- The ordered terminal list after cutting the circle at `D.pole`.
The order is supplied by the actual Cayley coordinates; it is not an
arbitrary relabelling of the original cyclic boundary. -/
def cutOrder (D : CircleCutDiskDrawing G) (terminal : ι → V) :
    Fin (CirclePoleChart.sortedCirclePorts
      (D.terminalDirections terminal) D.pole).length ≃ ι :=
  CirclePoleChart.sortedCirclePortEquiv (D.terminalDirections terminal) D.pole

theorem cutOrder_terminal_point (D : CircleCutDiskDrawing G)
    (terminal : ι → V)
    (hboundary : ∀ i, rayLength (D.terminalDirections terminal i) = 1)
    (i : Fin (CirclePoleChart.sortedCirclePorts
      (D.terminalDirections terminal) D.pole).length) :
    D.toUpperHalfPlane.point (terminal (D.cutOrder terminal i)) =
      (CirclePoleChart.height D.pole
        (D.terminalDirections terminal (D.cutOrder terminal i)), 0) := by
  rw [D.toUpperHalfPlane_point]
  exact D.upperChart_boundary (hboundary _) (D.point_ne_pole _)

theorem cutOrder_terminal_height_strictMono (D : CircleCutDiskDrawing G)
    (terminal : ι → V) (hterminal : Function.Injective terminal)
    (hboundary : ∀ i, rayLength (D.terminalDirections terminal i) = 1) :
    StrictMono (fun i : Fin (CirclePoleChart.sortedCirclePorts
      (D.terminalDirections terminal) D.pole).length =>
      CirclePoleChart.height D.pole
        (D.terminalDirections terminal (D.cutOrder terminal i))) := by
  have hinj : Function.Injective (D.terminalDirections terminal) :=
    D.drawing.point_injective.comp hterminal
  have hne : ∀ i, D.terminalDirections terminal i ≠ D.pole :=
    fun i => D.point_ne_pole (terminal i)
  exact CirclePoleChart.sortedCirclePortEquiv_strictMono
    (D.terminalDirections terminal) D.pole D.pole_circle hboundary hne hinj

/-- The cut ordered terminal version of the component noninterleaving
obstruction. The same selected graph/edge sets are used before and after
the Cayley transform, including repeated edge labels or parallel edges. -/
theorem no_interleaved_cutOrder_terminals (D : CircleCutDiskDrawing G)
    (terminal : ι → V) (hterminal : Function.Injective terminal)
    (hboundary : ∀ i, rayLength (D.terminalDirections terminal i) = 1)
    (S T : SelectedSubgraph G) (hdis : Disjoint S.vertices T.vertices)
    (i j k l : Fin (CirclePoleChart.sortedCirclePorts
      (D.terminalDirections terminal) D.pole).length)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hS : S.Reachable (terminal (D.cutOrder terminal i))
      (terminal (D.cutOrder terminal k)))
    (hT : T.Reachable (terminal (D.cutOrder terminal j))
      (terminal (D.cutOrder terminal l))) : False := by
  have hmono := D.cutOrder_terminal_height_strictMono terminal hterminal hboundary
  exact D.toUpperHalfPlane.no_interleaved_selected_components S T hdis
    (D.selectedImage_upper S) (D.selectedImage_upper T)
    (hmono hij) (hmono hjk) (hmono hkl) hS hT
    (D.cutOrder_terminal_point terminal hboundary i)
    (D.cutOrder_terminal_point terminal hboundary k)
    (D.cutOrder_terminal_point terminal hboundary j)
    (D.cutOrder_terminal_point terminal hboundary l)

end Terminals

end CircleCutDiskDrawing
end PlanarHom.MultiGraph
