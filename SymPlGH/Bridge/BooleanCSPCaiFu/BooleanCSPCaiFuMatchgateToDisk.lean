module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateDisk
public import PlanarHom.FiniteCirclePointGap

/-!
# Disk realizations of ordered half-plane matchgates

The inverse Cayley map sends the upper half-plane to the closed disk
with the north pole omitted. It keeps labels and transfers the boundary
order to the chosen cut without changing any edge or weight.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open PlanarHom PlanarHom.MultiGraph PlanarHom.RadialPottsAssemblyGeometry
open unitInterval

noncomputable section

def upperToDisk (p : Plane) : Plane := diskMap (p.2, p.1)

theorem upperToDisk_norm_sq_le (p : Plane) (upper : 0 ≤ p.2) :
    (upperToDisk p).1 ^ 2 + (upperToDisk p).2 ^ 2 ≤ 1 := by
  unfold upperToDisk
  have positive := cayleyDen_pos (p.2, p.1) upper
  rw [diskMap_norm_sq _ positive.ne']
  exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) upper) positive.le)

theorem upperToDisk_ne_pole (p : Plane) (upper : 0 ≤ p.2) :
    upperToDisk p ≠ (0, 1) := by
  intro same
  have nz := (div_pos (by norm_num : (0 : ℝ) < 4)
    (cayleyDen_pos (p.2, p.1) upper)).ne'
  have denominator := inverseDen_diskMap (p.2, p.1) (cayleyDen_pos (p.2, p.1) upper).ne'
  change inverseDen (upperToDisk p) = _ at denominator
  rw [same] at denominator
  exact nz (by simpa [inverseDen] using denominator.symm)

theorem upperToDisk_injective {p q : Plane} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2)
    (same : upperToDisk p = upperToDisk q) : p = q := by
  have coords := diskMap_injOn (x₁ := (p.2, p.1)) (x₂ := (q.2, q.1)) hp hq same
  exact Prod.ext (congrArg Prod.snd coords) (congrArg Prod.fst coords)

def upperToDiskCurve (curve : C(I, Plane)) (upper : ∀ t, 0 ≤ (curve t).2) :
    C(I, Plane) where
  toFun t := upperToDisk (curve t)
  continuous_toFun := by
    have hDen : Continuous (fun t => cayleyDen ((curve t).2, (curve t).1)) := by
      unfold cayleyDen
      fun_prop
    have hNonzero t : cayleyDen ((curve t).2, (curve t).1) ≠ 0 :=
      (cayleyDen_pos _ (upper t)).ne'
    have hX : Continuous (fun t => 2 * (curve t).1) := continuous_const.mul curve.continuous.fst
    have hY : Continuous (fun t => (curve t).2 ^ 2 + (curve t).1 ^ 2 - 1) :=
      ((curve.continuous.snd.pow 2).add (curve.continuous.fst.pow 2)).sub continuous_const
    exact (hX.div hDen hNonzero).prodMk (hY.div hDen hNonzero)

variable {K : Type} {n m e : ℕ} {graph : OrderedOpenWeightedGraph K n m e}

def OrderedHalfPlaneDrawing.diskPlaneDrawing (D : graph.OrderedHalfPlaneDrawing) :
    PlaneDrawing graph.toMultiGraph where
  point vertex := upperToDisk (D.drawing.point vertex)
  point_injective := fun _ _ same =>
    D.drawing.point_injective (upperToDisk_injective (D.vertexUpper _) (D.vertexUpper _) same)
  curve edge := upperToDiskCurve (D.drawing.curve edge) (D.curveUpper edge)
  curve_zero edge := congrArg upperToDisk (D.drawing.curve_zero edge)
  curve_one edge := congrArg upperToDisk (D.drawing.curve_one edge)
  interior_injective edge other s t hs ht same :=
    D.drawing.interior_injective edge other s t hs ht
      (upperToDisk_injective (D.curveUpper edge s) (D.curveUpper other t) same)
  interior_avoids edge t ht vertex same :=
    D.drawing.interior_avoids edge t ht vertex
      (upperToDisk_injective (D.curveUpper edge t) (D.vertexUpper vertex) same)

theorem upperToDisk_axis (p : Plane) (axis : p.2 = 0) :
    upperToDisk p = diskMap (0, p.1) := by
  unfold upperToDisk
  rw [axis]

theorem northHeight_diskMap (a : ℝ) :
    CirclePoleChart.height (0, 1) (diskMap (0, a)) = a := by
  have rotate (p : Plane) : CirclePoleChart.rotate (0, 1) p = p := by
    apply Prod.ext <;> simp [CirclePoleChart.rotate]
  rw [CirclePoleChart.height, rotate, halfPlaneMap_diskMap _ le_rfl]

/-- Transport an ordered half-plane drawing to the closed unit disk,
with the omitted north pole as its boundary cut. -/
def OrderedHalfPlaneDrawing.toDisk (D : graph.OrderedHalfPlaneDrawing) :
    graph.OrderedDiskDrawing where
  disk :=
    { drawing := D.diskPlaneDrawing
      pole := (0, 1)
      pole_circle := by norm_num [rayLength]
      point_disk := fun vertex => upperToDisk_norm_sq_le _ (D.vertexUpper vertex)
      curve_disk := fun edge time => upperToDisk_norm_sq_le _ (D.curveUpper edge time)
      pole_avoids := by
        intro inSupport
        rcases inSupport with ⟨vertex, pointEq⟩ | inEdge
        · exact upperToDisk_ne_pole _ (D.vertexUpper vertex) pointEq
        · simp only [Set.mem_iUnion] at inEdge
          obtain ⟨edge, time, pointEq⟩ := inEdge
          exact upperToDisk_ne_pole _ (D.curveUpper edge time) pointEq }
  portCircle port := by
    change rayLength (upperToDisk (D.drawing.point (.inl port))) = 1
    rw [upperToDisk_axis _ (D.portOnAxis port)]
    exact CirclePoleChart.diskMap_boundary_rayLength _
  portOrder := by
    intro first second ordered
    change CirclePoleChart.height (0, 1) (upperToDisk (D.drawing.point (.inl first))) <
      CirclePoleChart.height (0, 1) (upperToDisk (D.drawing.point (.inl second)))
    rw [upperToDisk_axis _ (D.portOnAxis first), upperToDisk_axis _ (D.portOnAxis second),
      northHeight_diskMap, northHeight_diskMap]
    exact D.portOrder ordered

end
end SymPlGH.Bridge.OrderedOpenWeightedGraph
