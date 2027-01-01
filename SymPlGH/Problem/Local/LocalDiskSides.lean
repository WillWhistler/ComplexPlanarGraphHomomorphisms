module

public import SymPlGH.Problem.OrientedCycleDisk

/-!
# Connected local sides of a Jordan disk chart

Inside a small square centred on a standard disk boundary point,
at most one exterior strip of each coordinate is present. The
strips meet whenever both are nonempty.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Metric Set

private theorem real_ball_exterior_convex (x r : ℝ) (radius : r ≤ 1) :
    Convex ℝ (ball x r ∩ (closedBall (0 : ℝ) 1)ᶜ) := by
  rw [Real.ball_eq_Ioo,Real.closedBall_eq_Icc,zero_sub,zero_add]
  rcases le_or_gt x 0 with neg | pos
  · have cut : Ioo (x-r) (x+r) ∩ (Icc (-1) 1)ᶜ = Ioo (x-r) (x+r) ∩ Iio (-1) := by
      ext p
      have upper : p ∈ Ioo (x-r) (x+r) → p ≤ 1 := fun hp => le_of_lt (lt_of_lt_of_le hp.2 (by linarith))
      constructor
      · rintro ⟨inside,outside⟩
        exact ⟨inside,lt_of_not_ge (fun large => outside ⟨large,upper inside⟩)⟩
      · rintro ⟨inside,lower⟩
        exact ⟨inside,fun hx => not_le_of_gt lower hx.1⟩
    rw [cut]
    exact (convex_Ioo _ _).inter (convex_Iio _)
  · have cut : Ioo (x-r) (x+r) ∩ (Icc (-1) 1)ᶜ = Ioo (x-r) (x+r) ∩ Ioi 1 := by
      ext p
      have lower : p ∈ Ioo (x-r) (x+r) → -1 ≤ p := fun hp => le_of_lt (lt_of_le_of_lt (by linarith) hp.1)
      constructor
      · rintro ⟨inside,outside⟩
        exact ⟨inside,lt_of_not_ge (fun small => outside ⟨lower inside,small⟩)⟩
      · rintro ⟨inside,upper⟩
        exact ⟨inside,fun hx => not_le_of_gt upper hx.2⟩
    rw [cut]
    exact (convex_Ioo _ _).inter (convex_Ioi _)

private theorem square_ball_exterior_connected (p : Plane) (r : ℝ) (radius : r ≤ 1) :
    IsPreconnected (ball p r ∩ (closedBall (0 : Plane) 1)ᶜ) := by
  let X := ball p.1 r ∩ (closedBall (0 : ℝ) 1)ᶜ
  let Y := ball p.2 r ∩ (closedBall (0 : ℝ) 1)ᶜ
  have read : ball p r ∩ (closedBall (0 : Plane) 1)ᶜ =
      (X ×ˢ ball p.2 r) ∪ (ball p.1 r ×ˢ Y) := by
    rw [← ball_prod_same p.1 p.2 r,← show closedBall (0 : ℝ) 1 ×ˢ closedBall (0 : ℝ) 1 =
      closedBall (0 : Plane) 1 from closedBall_prod_same (0 : ℝ) 0 1]
    ext x
    simp only [X,Y,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_union,Set.mem_prod]
    tauto
  rw [read]
  have left : IsPreconnected (X ×ˢ ball p.2 r) :=
    ((real_ball_exterior_convex p.1 r radius).prod (convex_ball _ _)).isPreconnected
  have right : IsPreconnected (ball p.1 r ×ˢ Y) :=
    ((convex_ball _ _).prod (real_ball_exterior_convex p.2 r radius)).isPreconnected
  by_cases one : X.Nonempty
  · by_cases two : Y.Nonempty
    · obtain ⟨x,inX⟩ := one
      obtain ⟨y,inY⟩ := two
      exact left.union (x,y) ⟨inX,inY.1⟩ ⟨inX.1,inY⟩ right
    · rw [not_nonempty_iff_eq_empty.mp two,prod_empty,union_empty]
      exact left
  · rw [not_nonempty_iff_eq_empty.mp one,empty_prod,empty_union]
    exact right

/-- Every neighbourhood of a chart point contains an open
neighbourhood with connected portions in both open disk sides. -/
theorem exists_homeomorphicDiskLocalSides (H : Plane ≃ₜ Plane) {N : Set Plane} {p : Plane}
    (openN : IsOpen N) (inside : p ∈ N) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ N ∧
      IsPreconnected (V ∩ (H '' ball (0 : Plane) 1)) ∧
      IsPreconnected (V ∩ (homeomorphicClosedDisk H)ᶜ) := by
  have preOpen := openN.preimage H.continuous
  have preInside : H.symm p ∈ H ⁻¹' N := by simpa only [Set.mem_preimage,H.apply_symm_apply] using inside
  obtain ⟨r,positive,within⟩ := Metric.isOpen_iff.mp preOpen _ preInside
  let radius := min r 1
  have small : radius ≤ r := min_le_left _ _
  have pos : 0 < radius := lt_min positive zero_lt_one
  let B := ball (H.symm p) radius
  let V := H '' B
  have book : V ⊆ N := by
    rintro x ⟨y,yNear,rfl⟩
    exact within (ball_subset_ball small yNear)
  have preOne : IsPreconnected (B ∩ ball (0 : Plane) 1) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have preTwo : IsPreconnected (B ∩ (closedBall (0 : Plane) 1)ᶜ) :=
    square_ball_exterior_connected _ _ (min_le_right _ _)
  have disk : homeomorphicClosedDisk H = H '' closedBall (0 : Plane) 1 := rfl
  refine ⟨V,H.isOpenMap _ isOpen_ball,⟨H.symm p,mem_ball_self pos,H.apply_symm_apply p⟩,book,?_,?_⟩
  · change IsPreconnected ((H '' B) ∩ (H '' ball (0 : Plane) 1))
    rw [← Set.image_inter H.injective]
    exact preOne.image _ H.continuous.continuousOn
  · change IsPreconnected ((H '' B) ∩ (homeomorphicClosedDisk H)ᶜ)
    rw [disk,← H.image_compl,← Set.image_inter H.injective]
    exact preTwo.image _ H.continuous.continuousOn

end PlanarHom.MultiGraph
