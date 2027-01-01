module

public import SymPlGH.Problem.Mixed.MixedEntranceHostClearance

/-!
# Interior of a direct host connector on the original atlas

The splice joins the two original singleton strips in the empty
midpoint disc. The two old outer sockets occur only at the endpoints.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

variable {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D) (width : E × Bool → ℕ) (h : H)

local notation "W" => mixedEntranceWidth (H := H) width
local notation "outside" => fineRibbonDrawing A.strip A.strips W
local notation "host" => mixedHostRibbonPath A width h
local notation "midpoint" => (A.vertex (.inr (.inr h))).rayAligned.disk

private theorem innerHostCap_in_midpoint (b : Bool) : (outside).point (mixedHostLane width h b,b) ∈ midpoint := by
  apply (fineRibbonDrawing_point_mem_disk_iff A.strip A.strips W _ _).mpr
  cases b <;> rfl

/-- Every live point belongs to an interior of an original singleton
strip or to the original midpoint disc, including its two inner caps. -/
theorem mixedHostRibbonPath_interior_cases (t : unitInterval) (active : Inside t) :
    host t ∈ midpoint ∨ ∃ b s, Inside s ∧ host t = (outside).curve (mixedHostLane width h b) s := by
  have onHalf (b : Bool) (s : unitInterval) (along : host t = (outside).curve (mixedHostLane width h b) s) :
      host t ∈ midpoint ∨ ∃ b s, Inside s ∧ host t = (outside).curve (mixedHostLane width h b) s := by
    by_cases zero : s = 0
    · rw [zero,(outside).curve_zero] at along
      cases b
      · exact (ne_of_gt active.1 (congrArg Subtype.val (mixedHostRibbonPath_simple A width h (along.trans (host).source.symm)))).elim
      · exact Or.inl (along.symm ▸ innerHostCap_in_midpoint A width h true)
    by_cases one : s = 1
    · rw [one,(outside).curve_one] at along
      cases b
      · exact Or.inl (along.symm ▸ innerHostCap_in_midpoint A width h false)
      · exact (ne_of_lt active.2 (congrArg Subtype.val (mixedHostRibbonPath_simple A width h (along.trans (host).target.symm)))).elim
    exact Or.inr ⟨b,s,inside_of_ne_endpoints zero one,along⟩
  rcases mixedHostRibbonPath_within A width h (mem_range_self t) with (first | middle) | last
  · obtain ⟨s,along⟩ := first
    exact onHalf false s along.symm
  · exact Or.inl middle
  · obtain ⟨s,along⟩ := last
    exact onHalf true s along.symm

end SymPlGH.TwoSorted.NativeSourceOneRoster
