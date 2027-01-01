module

public import SymPlGH.Problem.ClosedDiskFamilies

/-!
# An axis crossing approaches the cap frontier on both sides

An open rectangle on either side of the same axis has points
inside the cap and outside the cap. Its connectedness forces
a frontier point strictly on that side.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric

def ArcSweepCapFrontierSides.heights (upper : Bool) (h : ℝ) : Set ℝ :=
  if upper then Ioo 0 h else Ioo (-h) 0
open ArcSweepCapFrontierSides

private theorem exists_height_in_openSet (H : Plane ≃ₜ Plane) (x : ℝ) (U : Set Plane)
    (openU : IsOpen U) (atAxis : H (x,0) ∈ U) (upper : Bool) {h : ℝ} (positive : 0 < h) :
    ∃ y ∈ heights upper h, H (x,y) ∈ U := by
  let line (y : ℝ) := H (x,y)
  have cont : Continuous line := H.continuous.comp (by fun_prop)
  have openLine : IsOpen (line ⁻¹' U) := openU.preimage cont
  obtain ⟨δ,live,inside⟩ := Metric.isOpen_iff.mp openLine 0 atAxis
  let w := min δ h/2
  have strict : 0 < w := half_pos (lt_min live positive)
  have narrow : w < h := (half_lt_self (lt_min live positive)).trans_le (min_le_right _ _)
  have close : w < δ := (half_lt_self (lt_min live positive)).trans_le (min_le_left _ _)
  let y := if upper then w else -w
  have distance : |y| = w := by cases upper <;> simp [y,abs_of_pos strict]
  have side : y ∈ heights upper h := by
    cases upper
    · exact ⟨neg_lt_neg narrow,neg_lt_zero.mpr strict⟩
    · exact ⟨strict,narrow⟩
  have room : y ∈ ball (0 : ℝ) δ := by rw [mem_ball,Real.dist_eq,sub_zero,distance]; exact close
  exact ⟨y,side,inside room⟩

/-- Every sufficiently small open rectangular window whose
axis crosses the cap has a frontier point strictly above it
and one strictly below it. The two points use the same chart. -/
theorem exists_capFrontier_in_axisSide (H K : Plane ≃ₜ Plane) {a b x y h : ℝ}
    (xWithin : x ∈ Ioo a b) (yWithin : y ∈ Ioo a b)
    (inside : H (x,0) ∈ interior (homeomorphicClosedDisk K))
    (outside : H (y,0) ∉ homeomorphicClosedDisk K)
    (hPositive : 0 < h) (upper : Bool) :
    ∃ u ∈ Ioo a b, ∃ v ∈ heights upper h, H (u,v) ∈ frontier (homeomorphicClosedDisk K) := by
  let D := homeomorphicClosedDisk K
  let U : Set Plane := Ioo a b ×ˢ heights upper h
  let image := H '' U
  have closedD : IsClosed D := (homeomorphicClosedDisk_isCompact K).isClosed
  have convexY : Convex ℝ (heights upper h) := by
    cases upper <;> unfold heights <;> exact convex_Ioo _ _
  have connected : IsPreconnected image := ((convex_Ioo a b).prod convexY).isPreconnected.image _ H.continuous.continuousOn
  obtain ⟨u,uIn,goInside⟩ := exists_height_in_openSet H x (interior D) isOpen_interior inside upper hPositive
  obtain ⟨v,vIn,goOutside⟩ := exists_height_in_openSet H y Dᶜ closedD.isOpen_compl outside upper hPositive
  by_contra! missing
  have clear : ∀ z ∈ image, z ∉ frontier D := by
    rintro z ⟨⟨s,t⟩,on,rfl⟩
    exact missing s on.1 t on.2
  have separated : Disjoint (interior D) Dᶜ := Set.disjoint_left.mpr (fun _ here off => off (interior_subset here))
  have cover : image ⊆ interior D ∪ Dᶜ := by
    intro z here
    by_cases inD : z ∈ D
    · left
      by_contra exterior
      exact clear z here ⟨subset_closure inD,exterior⟩
    · exact Or.inr inD
  rcases connected.subset_or_subset isOpen_interior closedD.isOpen_compl separated cover with allInside | allOutside
  · exact goOutside (interior_subset (allInside ⟨(y,v),⟨yWithin,vIn⟩,rfl⟩))
  · exact allOutside ⟨(x,u),⟨xWithin,uIn⟩,rfl⟩ (interior_subset goInside)

end PlanarHom.MultiGraph.ArcSweepFinger
