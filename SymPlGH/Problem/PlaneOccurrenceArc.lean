module

public import SymPlGH.Problem.JordanModelCoordinates
public import PlanarHom.PlanarNeighborhoods

/-!
# The actual directed or reversed arc of a nonloop occurrence
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)

/-- Read equal parameters on a nonloop occurrence. -/
theorem curve_injective_of_distinct_ends (e : E) (distinct : G.src e ≠ G.dst e) :
    Function.Injective (D.curve e) := by
  intro s t equal
  by_cases s0 : s = 0
  · rw [s0,D.curve_zero] at equal
    rcases (D.curve_eq_point_iff e t (G.src e)).mp equal.symm with start | finish
    · exact s0.trans start.1.symm
    · exact (distinct finish.2.symm).elim
  by_cases s1 : s = 1
  · rw [s1,D.curve_one] at equal
    rcases (D.curve_eq_point_iff e t (G.dst e)).mp equal.symm with start | finish
    · exact (distinct start.2).elim
    · exact s1.trans finish.1.symm
  have insideS := inside_of_ne_endpoints s0 s1
  by_cases t0 : t = 0
  · rw [t0,D.curve_zero] at equal
    exact (D.interior_avoids e s insideS _ equal).elim
  by_cases t1 : t = 1
  · rw [t1,D.curve_one] at equal
    exact (D.interior_avoids e s insideS _ equal).elim
  exact (D.interior_injective e e s t insideS (inside_of_ne_endpoints t0 t1) equal).2

end PlanarHom.MultiGraph.PlaneDrawing

namespace Schoenflies

open Set unitInterval

/-- Traverse the exact same arc from its other literal endpoint. -/
theorem IsArcBetween.reverse_ends {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    IsArcBetween A q p := by
  obtain ⟨f,continuous,injective,image,first,last⟩ := h
  let flip (t : ℝ) := 1-t
  have maps : MapsTo flip I I := fun t ht =>
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have twice (t : ℝ) : flip (flip t) = t := by dsimp [flip]; ring
  have flipImage : flip '' I = I := by
    refine Set.Subset.antisymm maps.image_subset ?_
    intro t ht
    exact ⟨flip t,maps ht,twice t⟩
  have continuousFlip : Continuous flip := by dsimp [flip]; fun_prop
  have injectiveFlip : Function.Injective flip := Function.LeftInverse.injective twice
  refine ⟨f ∘ flip,continuous.comp continuousFlip.continuousOn maps,?_,?_,?_,?_⟩
  · intro x hx y hy equal
    exact injectiveFlip (injective (maps hx) (maps hy) equal)
  · change (fun x => f (flip x)) '' unitInterval = A
    rw [← Set.image_image f flip unitInterval,flipImage,image]
  · simpa only [Function.comp_apply,flip,sub_zero] using last
  · simpa only [Function.comp_apply,flip,sub_self] using first

end Schoenflies
