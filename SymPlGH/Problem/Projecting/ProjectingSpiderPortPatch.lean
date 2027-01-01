module

public import SymPlGH.Problem.Projecting.ProjectingSpiderSquareDisk
public import SymPlGH.Problem.Projecting.ProjectingSpiderPlacedDisk
public import PlanarHom.PlanarTrimmedSquarePort
public import PlanarHom.PlanarVertexPatchAssembly
public import PlanarHom.PlanarRadialStarPatch

/-!
# Ordered projecting-spider patch at actual trimmed ports

An equivalence names each ordered spider leg by a host half-edge port.
The disk is radially converted to the product-norm ball, and the local
multigraph is relabeled along that equivalence. Its port positions agree
exactly with the host's trimming, including loops and repeated edges.
The construction takes a pole whose heights increase in the supplied
leg order.
-/

@[expose] public section

noncomputable section
open Set
open PlanarHom
open PlanarHom.DiskSquareMap
open PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart
open unitInterval
namespace SymPlGH.ProjectingSpider

variable {V E : Type*} {G : MultiGraph V E}
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r) (v : V)
variable (k : ℕ) (order : Fin k ≃ T.PortAt v)

/-- The local spider graph with actual host-port labels. -/
def spiderPortPatchGraph : MultiGraph (T.PortAt v ⊕ Fin (k - 1)) (LocalStripEdge k) :=
  (PlanarCounting.Statement.toPlanarHomGraph (localStripGraph k)).reindex
    (Equiv.sumCongr order (Equiv.refl _)) (Equiv.refl _)

variable (directions : Fin k → Plane)
  (hdirections : ∀ i, rayLength (directions i) = 1)
  (pole : Plane) (hpole : rayLength pole = 1)
  (hne : ∀ i, directions i ≠ pole)
  (horder : StrictMono (hostPortHeight k pole directions))
  (hr0 : 0 < r)

/-- Relabeled geometric spider patch at the host vertex. -/
def spiderPortPatchDrawing : PlaneDrawing (spiderPortPatchGraph T v k order) :=
  (placedSquareFlexibleDiskDrawing k (hostPortHeight k pole directions)
      horder pole hpole (d.point v) hr0).transport
    ((PlanarCounting.Statement.toPlanarHomGraph (localStripGraph k)).reindexEquiv
      (Equiv.sumCongr order (Equiv.refl _)) (Equiv.refl _))

/-- The ports of the spider patch are the trimmed host ports. -/
theorem spiderPortPatch_port
    (hdirections : ∀ i, rayLength (directions i) = 1)
    (hne : ∀ i, directions i ≠ pole)
    (hposition : ∀ i, T.port (order i).val =
      placeInBall (d.point v) r (squareMap (directions i)))
    (p : T.PortAt v) :
    (spiderPortPatchDrawing T v k order directions pole hpole horder hr0).point (.inl p) =
      T.port p.val := by
  let i := order.symm p
  have h := placedSquareFlexibleDiskDrawing_port k (hostPortHeight k pole directions)
    horder pole hpole (d.point v) hr0 i
  rw [show hostPortHeight k pole directions i = height pole (directions i) from rfl,
    unrotate_height_realizes hpole (hdirections i) (hne i)] at h
  have hp := hposition i
  have hh : (spiderPortPatchDrawing T v k order directions pole hpole horder hr0).point
      (.inl (order i)) = T.port (order i).val := by
    rw [hp]
    simpa [spiderPortPatchDrawing, PlaneDrawing.transport,
      MultiGraph.reindexEquiv] using h
  simpa [i] using hh

/-- Private vertices of the spider port patch lie within distance `r` of the vertex. -/
theorem spiderPortPatch_private_inside (w : Fin (k - 1)) :
    dist ((spiderPortPatchDrawing T v k order directions pole hpole horder hr0).point (.inr w))
      (d.point v) < r := by
  simpa [spiderPortPatchDrawing, PlaneDrawing.transport,
    MultiGraph.reindexEquiv] using
    placedSquareFlexibleDiskDrawing_private_inside k (hostPortHeight k pole directions)
      horder pole hpole (d.point v) hr0 w

/-- Edge interiors of the spider port patch lie within distance `r` of the vertex. -/
theorem spiderPortPatch_curve_inside (e : LocalStripEdge k) (t : I) (ht : Inside t) :
    dist ((spiderPortPatchDrawing T v k order directions pole hpole horder hr0).curve e t)
      (d.point v) < r := by
  simpa [spiderPortPatchDrawing, PlaneDrawing.transport,
    MultiGraph.reindexEquiv] using
    placedSquareFlexibleDiskDrawing_curve_inside k (hostPortHeight k pole directions)
      horder pole hpole (d.point v) hr0 e t ht

/-- The normalization hypotheses for a real trimmed port are automatic. -/
theorem spiderPortPatch_actual_port
    (pole : Plane) (hpole : rayLength pole = 1)
    (hne : ∀ i : Fin k, T.squarePortDirection v (order i) ≠ pole)
    (horder : StrictMono
      (hostPortHeight k pole (fun i => T.squarePortDirection v (order i))))
    (hr0 : 0 < r) (p : T.PortAt v) :
    (spiderPortPatchDrawing T v k order
      (fun i => T.squarePortDirection v (order i)) pole hpole horder hr0).point (.inl p) =
        T.port p.val := by
  exact spiderPortPatch_port T v k order _ pole hpole horder hr0
    (fun i => T.squarePortDirection_circle v hr0 (order i)) hne
    (fun i => (T.squarePortDirection_position v hr0 (order i)).symm) p

end SymPlGH.ProjectingSpider
