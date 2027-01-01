module

public import SymPlGH.Problem.Arc.ArcSweepCapFrontierSides

/-!
# Read the side of a locally straight cap frontier

The open half-boxes are connected. The position of the
axis relative to the cap determines which whole half-box
belongs to its interior.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric

/-- A vertical rim germ separates the exact closed cap side
in the common chart, including the points of the rim itself. -/
theorem mem_cap_iff_of_verticalRim (H K : Plane ≃ₜ Plane) {r s : ℝ}
    (positive : 0 < r) (sPos : 0 < s)
    (rim : ∀ z : Plane, ‖z‖ < r → (H z ∈ frontier (homeomorphicClosedDisk K) ↔ z.1 = 0))
    (left : ∀ x ∈ Ioo (-s) 0, H (x,0) ∈ interior (homeomorphicClosedDisk K))
    (right : ∀ x ∈ Ioo 0 s, H (x,0) ∉ homeomorphicClosedDisk K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      (H (x,y) ∈ homeomorphicClosedDisk K ↔ x ≤ 0) := by
  let R := min r s
  have live : 0 < R := lt_min positive sPos
  let D := homeomorphicClosedDisk K
  have closed : IsClosed D := (homeomorphicClosedDisk_isCompact K).isClosed
  have separate : Disjoint (interior D) Dᶜ := Set.disjoint_left.mpr (fun _ here off => off (interior_subset here))
  have bound {x y : ℝ} (hx : x ∈ Ioo (-R) R) (hy : y ∈ Ioo (-R) R) : ‖((x,y) : Plane)‖ < r := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
    exact ⟨(abs_lt.mpr hx).trans_le (min_le_left _ _),(abs_lt.mpr hy).trans_le (min_le_left _ _)⟩
  have sides {a b : ℝ} (cross : Ioo a b ⊆ Ioo (-R) R \ {0}) :
      H '' (Ioo a b ×ˢ Ioo (-R) R) ⊆ interior D ∨
      H '' (Ioo a b ×ˢ Ioo (-R) R) ⊆ Dᶜ := by
    have connected : IsPreconnected (H '' (Ioo a b ×ˢ Ioo (-R) R)) :=
      ((convex_Ioo a b).prod (convex_Ioo _ _)).isPreconnected.image _ H.continuous.continuousOn
    apply connected.subset_or_subset isOpen_interior closed.isOpen_compl separate
    rintro _ ⟨⟨x,y⟩,within,rfl⟩
    by_cases inD : H (x,y) ∈ D
    · left
      by_contra off
      have on : H (x,y) ∈ frontier D := ⟨subset_closure inD,off⟩
      have zero : x = 0 := (rim _ (bound (cross within.1).1 within.2)).mp on
      exact (cross within.1).2 (mem_singleton_iff.mpr zero)
    · exact Or.inr inD
  have leftAll : H '' (Ioo (-R) 0 ×ˢ Ioo (-R) R) ⊆ interior D := by
    rcases sides (a := -R) (b := 0) (fun x hx => ⟨⟨hx.1,hx.2.trans live⟩,fun eq => hx.2.ne (mem_singleton_iff.mp eq)⟩) with all | off
    · exact all
    · have witness : H (-R/2,0) ∈ interior D :=
        left _ ⟨by have := min_le_right r s; linarith,by linarith⟩
      exact (off ⟨(-R/2,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,live⟩⟩,rfl⟩
        (interior_subset witness)).elim
  have rightAll : H '' (Ioo 0 R ×ˢ Ioo (-R) R) ⊆ Dᶜ := by
    rcases sides (a := 0) (b := R) (fun x hx => ⟨⟨(neg_lt_zero.mpr live).trans hx.1,hx.2⟩,
      fun eq => hx.1.ne' (mem_singleton_iff.mp eq)⟩) with all | off
    · have witness : H (R/2,0) ∉ D :=
        right _ ⟨half_pos live,(half_lt_self live).trans_le (min_le_right _ _)⟩
      exact (witness (interior_subset (all ⟨(R/2,0),⟨⟨half_pos live,half_lt_self live⟩,⟨by linarith,live⟩⟩,rfl⟩))).elim
    · exact off
  refine ⟨R/2,half_pos live,fun x y hx hy => ?_⟩
  have smallX : x ∈ Ioo (-R) R := abs_lt.mp (hx.trans_lt (half_lt_self live))
  have smallY : y ∈ Ioo (-R) R := abs_lt.mp (hy.trans_lt (half_lt_self live))
  rcases lt_trichotomy x 0 with neg | zero | pos
  · have on := leftAll ⟨(x,y),⟨⟨smallX.1,neg⟩,smallY⟩,rfl⟩
    exact ⟨fun _ => neg.le,fun _ => interior_subset on⟩
  · have on : H (x,y) ∈ frontier D := (rim _ (bound smallX smallY)).mpr zero
    exact ⟨fun _ => zero.le,fun _ => closed.closure_subset on.1⟩
  · have off := rightAll ⟨(x,y),⟨⟨pos,smallX.2⟩,smallY⟩,rfl⟩
    exact ⟨fun hit => (off hit).elim,fun nonpos => (pos.not_ge nonpos).elim⟩

end PlanarHom.MultiGraph.ArcSweepFinger
