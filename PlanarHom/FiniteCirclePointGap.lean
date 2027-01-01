module

public import PlanarHom.CircleBoundaryArcs
public import Mathlib.Tactic

/-!
# A pole outside finitely many circle points

The Cayley boundary map embeds the real line into the unit circle. Its
infinite image leaves a unit-circle point outside every finite list of
directions.
-/

@[expose] public section

noncomputable section
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CircleBoundaryArcs

namespace PlanarHom.CirclePoleChart

theorem diskMap_boundary_rayLength (t : ℝ) : rayLength (diskMap (0,t)) = 1 := by
  have h := diskMap_boundary t
  have hs := rayLength_sq (diskMap (0,t))
  have hn := rayLength_nonneg (diskMap (0,t))
  nlinarith

theorem exists_pole_avoiding_finite {ι : Type*} [Finite ι]
    (directions : ι → Plane) :
    ∃ pole : Plane, rayLength pole = 1 ∧ ∀ i, directions i ≠ pole := by
  classical
  by_contra h
  push Not at h
  have hall : ∀ t : ℝ, ∃ i : ι, directions i = diskMap (0,t) := by
    intro t
    obtain ⟨i,hi⟩ := h (diskMap (0,t)) (diskMap_boundary_rayLength t)
    exact ⟨i,hi⟩
  choose pick hpick using hall
  have hinj : Function.Injective pick := by
    intro s t hst
    apply diskMap_boundary_injective
    calc
      diskMap (0,s) = directions (pick s) := (hpick s).symm
      _ = directions (pick t) := by rw [hst]
      _ = diskMap (0,t) := hpick t
  haveI : Finite ℝ := Finite.of_injective pick hinj
  exact not_finite ℝ

end PlanarHom.CirclePoleChart
