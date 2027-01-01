module

public import SymPlGH.Problem.Mixed.MixedEntranceHostConnector

/-!
# Physical host connectors keep their original disjoint strip regions

A host connector only visits its two original strip axes and its empty
midpoint disc. It misses all unrelated fine ribbons and other hosts.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

variable {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D) (width : E × Bool → ℕ)

local notation "W" => mixedEntranceWidth (H := H) width
local notation "D₀" => fineRibbonDrawing A.strip A.strips W
local notation "mid[" h "]" => (A.vertex (.inr (.inr h))).rayAligned.disk

private theorem fine_inside_strip (a : EntranceFineLane W) : range ((D₀).curve a) ⊆ (A.strip a.1).closedStrip := by
  rintro _ ⟨t,rfl⟩
  exact ExactDrawingEdgeStrip.fineLane_within
    (C := fun v => (A.vertex v).rayAligned) (R := fun _ => Set.univ) (A.strip a.1)
    (ExactDrawingEdgeStrip.fineCapParameter a.2) t

private theorem other_fine_misses_midpoint (h : H) (a : EntranceFineLane W) (other : a.1.1 ≠ .inr h) :
    Disjoint (range ((D₀).curve a)) mid[h] := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ hit
  rcases eq_or_ne t 0 with rfl | zero
  · rw [(D₀).curve_zero] at hit
    have attached := (fineRibbonDrawing_point_mem_disk_iff A.strip A.strips W (a,true) (.inr (.inr h))).mp hit
    rcases a with ⟨⟨e,b⟩,j⟩
    cases b
    · exact Sum.inl_ne_inr attached
    · exact other (Sum.inr.inj attached)
  rcases eq_or_ne t 1 with rfl | one
  · rw [(D₀).curve_one] at hit
    have attached := (fineRibbonDrawing_point_mem_disk_iff A.strip A.strips W (a,false) (.inr (.inr h))).mp hit
    rcases a with ⟨⟨e,b⟩,j⟩
    cases b
    · exact other (Sum.inr.inj attached)
    · exact Sum.inl_ne_inr attached
  exact fineRibbonDrawing_off_disks A.strip A.strips W a t (inside_of_ne_endpoints zero one) _ hit

/-- The actual host connector avoids every unrelated original fine
lane, even if the old broad endpoints are incident at the same site. -/
theorem mixedHostRibbonPath_disjoint_fine (h : H) (a : EntranceFineLane W) (other : a.1.1 ≠ .inr h) :
    Disjoint (range (mixedHostRibbonPath A width h)) (range ((D₀).curve a)) := by
  have half (b : Bool) : Disjoint (range ((D₀).curve (mixedHostLane width h b))) (range ((D₀).curve a)) := by
    have distinct : ((.inr h,b) : (E ⊕ H) × Bool) ≠ a.1 := fun eq => other (congrArg Prod.fst eq).symm
    exact (A.strips distinct).mono (fine_inside_strip A width _) (fine_inside_strip A width a)
  apply Disjoint.mono_left (mixedHostRibbonPath_within A width h)
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨half false,(other_fine_misses_midpoint A width h a other).symm⟩,
    half true⟩

private theorem hostPath_misses_other_midpoint (h k : H) (other : h ≠ k) :
    Disjoint (range (mixedHostRibbonPath A width h)) mid[k] := by
  have half (b : Bool) : Disjoint (range ((D₀).curve (mixedHostLane width h b))) mid[k] :=
    other_fine_misses_midpoint A width k (mixedHostLane width h b) (fun equal => other (Sum.inr.inj equal))
  have namedDistinct : (Sum.inr (Sum.inr h) : V ⊕ (E ⊕ H)) ≠ Sum.inr (Sum.inr k) :=
    fun equal => other (Sum.inr.inj (Sum.inr.inj equal))
  have disc : Disjoint mid[h] mid[k] := by
    simpa only [ExactDrawingVertexDisk.rayAligned_disk] using A.disks namedDistinct
  apply Disjoint.mono_left (mixedHostRibbonPath_within A width h)
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨half false,disc⟩,half true⟩

/-- The complete physical host family is separated at its
original occurrences, with unrelated host strips never spliced. -/
theorem mixedHostRibbonPaths_disjoint : Pairwise fun h k : H =>
    Disjoint (range (mixedHostRibbonPath A width h)) (range (mixedHostRibbonPath A width k)) := by
  intro h k other
  have half (b : Bool) := mixedHostRibbonPath_disjoint_fine A width h (mixedHostLane width k b)
    (fun equal => other (Sum.inr.inj equal).symm)
  apply Disjoint.mono_right (mixedHostRibbonPath_within A width k)
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨half false, hostPath_misses_other_midpoint A width h k other⟩,
    half true⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster
