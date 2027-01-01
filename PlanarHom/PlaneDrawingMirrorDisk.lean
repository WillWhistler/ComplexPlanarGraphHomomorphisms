module

public import PlanarHom.RadialPottsAssemblyCircleMap
public import Mathlib.Tactic

/-!
# Mapping a left-half-plane drawing into the disk

Reflection followed by the Cayley map is continuous and injective on the
closed left half-plane. It takes its boundary to the unit circle and its
open half-plane to the open unit disk.
-/

@[expose] public section

noncomputable section
open Set
namespace PlanarHom.RadialPottsAssemblyGeometry

open MultiGraph

def mirrorDisk (p : Plane) : Plane := diskMap (-p.1, p.2)

theorem mirrorDisk_injOn : Set.InjOn mirrorDisk {p : Plane | p.1 ≤ 0} := by
  intro p hp q hq he
  change p.1 ≤ 0 at hp
  change q.1 ≤ 0 at hq
  change diskMap (-p.1, p.2) = diskMap (-q.1, q.2) at he
  have hh := diskMap_injOn (show (0 : ℝ) ≤ -p.1 by linarith)
    (show (0 : ℝ) ≤ -q.1 by linarith) he
  apply Prod.ext
  · have hx := congrArg Prod.fst hh
    dsimp at hx
    linarith
  · have hy : (-p.1, p.2).2 = (-q.1, q.2).2 := congrArg Prod.snd hh
    exact hy

theorem mirrorDisk_continuousAt (p : Plane) (hp : p.1 ≤ 0) :
    ContinuousAt mirrorDisk p := by
  have hden : cayleyDen (-p.1, p.2) ≠ 0 :=
    ne_of_gt (cayleyDen_pos _ (by dsimp; linarith))
  unfold mirrorDisk diskMap cayleyDen
  fun_prop (disch := exact hden)

theorem mirrorDisk_continuousOn :
    ContinuousOn mirrorDisk {p : Plane | p.1 ≤ 0} := by
  intro p hp
  exact (mirrorDisk_continuousAt p hp).continuousWithinAt

theorem mirrorDisk_boundary (y : ℝ) :
    (mirrorDisk (0, y)).1 ^ 2 + (mirrorDisk (0, y)).2 ^ 2 = 1 := by
  simpa [mirrorDisk] using diskMap_boundary y

theorem mirrorDisk_interior (p : Plane) (hp : p.1 < 0) :
    (mirrorDisk p).1 ^ 2 + (mirrorDisk p).2 ^ 2 < 1 := by
  apply diskMap_interior
  dsimp
  linarith

end PlanarHom.RadialPottsAssemblyGeometry

namespace PlanarHom.MultiGraph

open RadialPottsAssemblyGeometry
variable {V E : Type*} {G : MultiGraph V E}

/-- Apply the reflected Cayley chart to a drawing contained in the closed
left half-plane. Its graph, vertices and edge occurrences are unchanged. -/
def PlaneDrawing.mapMirrorDisk
    (D : PlaneDrawing G)
    (hpoint : ∀ v, (D.point v).1 ≤ 0)
    (hcurve : ∀ e t, (D.curve e t).1 ≤ 0) : PlaneDrawing G where
  point v := mirrorDisk (D.point v)
  point_injective := by
    intro v w h
    exact D.point_injective (mirrorDisk_injOn (hpoint v) (hpoint w) h)
  curve e := {
    toFun := fun t => mirrorDisk (D.curve e t)
    continuous_toFun :=
      mirrorDisk_continuousOn.comp_continuous (D.curve e).continuous
        (by intro t; exact hcurve e t)
  }
  curve_zero := by
    intro e
    exact congrArg mirrorDisk (D.curve_zero e)
  curve_one := by
    intro e
    exact congrArg mirrorDisk (D.curve_one e)
  interior_injective := by
    intro e f s t hs ht heq
    exact D.interior_injective e f s t hs ht
      (mirrorDisk_injOn (hcurve e s) (hcurve f t) heq)
  interior_avoids := by
    intro e t ht v heq
    exact D.interior_avoids e t ht v
      (mirrorDisk_injOn (hcurve e t) (hpoint v) heq)

end PlanarHom.MultiGraph
