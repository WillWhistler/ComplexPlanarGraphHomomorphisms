module

public import SymPlGH.Problem.Mixed.MixedEntranceSeams
public import SymPlGH.Problem.ExactRibbonChartExtension
public import SymPlGH.Problem.Original.OriginalRibbonFineLanes
public import SymPlGH.Problem.RoundDiskChord
public import SymPlGH.Problem.Arc.ArcSweepFaceAccess
public import SymPlGH.Problem.PlaneOccurrenceArc

/-!
# Join the original singleton host half-ribbons through their empty plate

The connector follows the original two strip axes outside the host's
midpoint disc. Its only new segment is the chord joining their two
exact measured cap points on that same disc.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval RibbonDrawing

variable {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D) (width : E × Bool → ℕ) (h : H)

/-- The unique transverse lane of the specified original host half. -/
def mixedHostLane (b : Bool) : EntranceFineLane (mixedEntranceWidth (H := H) width) :=
  ⟨(.inr h,b),(0 : Fin 1)⟩

local notation "outside" => fineRibbonDrawing A.strip A.strips (mixedEntranceWidth (H := H) width)
local notation "point[" b ";" c "]" => (outside).point (mixedHostLane width h b,c)
local notation "middle" => (Sum.inr (Sum.inr h))
local notation "midChart" => (A.vertex middle).rayAligned.chart
local notation "midDisk" => (A.vertex middle).rayAligned.disk

def hostHalfPath (b : Bool) : Path point[b;true] point[b;false] where
  toContinuousMap := (outside).curve (mixedHostLane width h b)
  source' := (outside).curve_zero _
  target' := (outside).curve_one _

private theorem hostHalfPath_simple (b : Bool) : Function.Injective (hostHalfPath A width h b) :=
  (outside).curve_injective_of_distinct_ends _ (fun equal => Bool.false_ne_true (congrArg Prod.snd equal).symm)

private theorem at_mid_rim :
    point[false;false] ∈ frontier midDisk ∧ point[true;true] ∈ frontier midDisk := by
  constructor
  · rw [fineRibbonDrawing_point]
    exact (A.strip (.inr h,false)).capArc_on_frontier false _
  · rw [fineRibbonDrawing_point]
    exact (A.strip (.inr h,true)).capArc_on_frontier true _

private theorem mid_distinct : point[false;false] ≠ point[true;true] := by
  intro equal
  have ends := (outside).point_injective equal
  exact Bool.false_ne_true (congrArg Prod.snd ends)

def hostMidChord : Path point[false;false] point[true;true] :=
  roundDiskChord midChart _ _

/-- The single physical connector has the original outer source and
outer target, with their original midpoint cap points unchanged. -/
def mixedHostRibbonPath : Path point[false;true] point[true;false] :=
  (hostHalfPath A width h false).trans ((hostMidChord A width h).trans (hostHalfPath A width h true))

private theorem hostHalf_doesNotCrossMidDisk (b : Bool) {p : Plane}
    (part : p ∈ range (hostHalfPath A width h b)) (inDisk : p ∈ midDisk) : p = point[b;b] := by
  obtain ⟨t,rfl⟩ := part
  rcases eq_or_ne t 0 with rfl | start
  · rw [(hostHalfPath A width h b).source] at inDisk ⊢
    cases b
    · have ends := (fineRibbonDrawing_point_mem_disk_iff A.strip A.strips (mixedEntranceWidth width) _ middle).mp inDisk
      exact (Sum.inl_ne_inr ends).elim
    · rfl
  rcases eq_or_ne t 1 with rfl | finish
  · rw [(hostHalfPath A width h b).target] at inDisk ⊢
    cases b
    · rfl
    · have ends := (fineRibbonDrawing_point_mem_disk_iff A.strip A.strips (mixedEntranceWidth width) _ middle).mp inDisk
      exact (Sum.inl_ne_inr ends).elim
  exact (fineRibbonDrawing_off_disks A.strip A.strips (mixedEntranceWidth width) (mixedHostLane width h b)
    t (inside_of_ne_endpoints start finish) middle inDisk).elim

private theorem hostHalves_disjoint : Disjoint (range (hostHalfPath A width h false))
    (range (hostHalfPath A width h true)) := by
  have different : ((.inr h,false) : (E ⊕ H) × Bool) ≠ (.inr h,true) :=
    fun equal => Bool.false_ne_true (congrArg Prod.snd equal)
  have contained (b : Bool) : range (hostHalfPath A width h b) ⊆ (A.strip (.inr h,b)).closedStrip := by
    rintro _ ⟨t,rfl⟩
    change (outside).curve (mixedHostLane width h b) t ∈ (A.strip (.inr h,b)).closedStrip
    have live : 0 < mixedEntranceWidth width (.inr h,b) := Nat.zero_lt_one
    have stays : edgeCorePath (fun v => (A.vertex v).rayAligned) (.inr h,b) t ∈ D.support ∩
        (A.strip (.inr h,b)).closedStrip := by
      rw [A.exactCore]
      exact mem_range_self t
    exact (fineRibbonDrawing_axis A.strip A.strips (mixedEntranceWidth width) (.inr h,b) live t).symm ▸ stays.2
  exact (A.strips different).mono (contained false) (contained true)

private theorem hostMidChord_within : range (hostMidChord A width h) ⊆ midDisk := by
  have rim := at_mid_rim A width h
  exact range_subset_iff.mpr (arcPoint_mem_closedDisk midChart (hostMidChord A width h) rim.1 rim.2
    (roundDiskChord_inside midChart rim.1 rim.2 (mid_distinct A width h)))

/-- The full host connector is embedded. The two old strips
meet its midpoint segment only at their original cap contacts. -/
theorem mixedHostRibbonPath_simple : Function.Injective (mixedHostRibbonPath A width h) := by
  let p := hostHalfPath A width h false
  let m := hostMidChord A width h
  let q := hostHalfPath A width h true
  have tail : Function.Injective (m.trans q) := by
    apply Polygonal.path_trans_injective m q (roundDiskChord_simple midChart (mid_distinct A width h))
        (hostHalfPath_simple A width h true)
    intro x onChord onHalf
    exact hostHalf_doesNotCrossMidDisk A width h true onHalf (hostMidChord_within A width h onChord)
  apply Polygonal.path_trans_injective p (m.trans q) (hostHalfPath_simple A width h false) tail
  intro x onFirst onTail
  rw [Path.trans_range] at onTail
  rcases onTail with onChord | onLast
  · exact hostHalf_doesNotCrossMidDisk A width h false onFirst (hostMidChord_within A width h onChord)
  · exact (Set.disjoint_left.mp (hostHalves_disjoint A width h) onFirst onLast).elim

/-- The family reader may reason with the two original half-strip
images and the exact original midpoint disc. -/
theorem mixedHostRibbonPath_within : range (mixedHostRibbonPath A width h) ⊆
    range ((outside).curve (mixedHostLane width h false)) ∪ midDisk ∪
      range ((outside).curve (mixedHostLane width h true)) := by
  unfold mixedHostRibbonPath
  rw [Path.trans_range,Path.trans_range,union_assoc]
  exact union_subset_union Subset.rfl (union_subset_union (hostMidChord_within A width h) Subset.rfl)

end SymPlGH.TwoSorted.NativeSourceOneRoster
