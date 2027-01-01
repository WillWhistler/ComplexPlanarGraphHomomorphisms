module

public import SymPlGH.Source.CircleClippedDiskTurn
public import PlanarHom.OccurrenceKasteleynBandLanes

/-!
# A path through three clipped bands

Between consecutive bands the path turns in the disk of the
common host. Its support uses just the three edge bands and the
two intermediate disks. The endpoint disks are left open.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.RadialPottsAssemblyGeometry
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
variable {drawing : PolygonalDrawing G} {D : drawing.TwoSidedStripData} {positive : Bool}
variable {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))

abbrev CircleClippedThreeBandPath.arrived (a : Dart E) : Dart E := (a.1,!a.2)
open CircleClippedThreeBandPath
abbrev CircleClippedThreeBandPath.host (a : Dart E) := (G.dartPair a).1

def turn (a b : Dart E) (same : host (G := G) (arrived a) = host (G := G) b) :
    Path (C.port (arrived a) 0) (C.port b 0) :=
  C.diskTurnPath ⟨arrived a,same⟩ ⟨b,rfl⟩

/-- Follow three literal band occurrences through two vertex disks. -/
def threeBandPath (a b c : Dart E)
    (first : host (G := G) (arrived a) = host (G := G) b) (second : host (G := G) (arrived b) = host (G := G) c) :
    Path (C.port a 0) (C.port (arrived c) 0) :=
  (C.bandLanePath a 0).trans ((C.turn a b first).trans
    ((C.bandLanePath b 0).trans ((C.turn b c second).trans (C.bandLanePath c 0))))

/-- Every point is in a visited band or an intermediate disk.
Distinct turn ports are enough for the asserted support. -/
theorem threeBandPath_subset_clippedRegion (a b c : Dart E)
    (first : host (G := G) (arrived a) = host (G := G) b) (second : host (G := G) (arrived b) = host (G := G) c)
    (firstDistinct : arrived a ≠ b) (secondDistinct : arrived b ≠ c) :
    Set.range (C.threeBandPath a b c first second) ⊆
      C.clippedRegion ({host (G := G) b,host (G := G) c} : Set V) ({a.1,b.1,c.1} : Set E) := by
  intro p present
  simp only [threeBandPath,Path.trans_range,Set.mem_union] at present
  rcases present with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact Or.inr ⟨a.1,by simp,C.bandLane_mem_band a 0 t⟩
  · exact Or.inl ⟨host (G := G) b,by simp,C.diskTurnPath_mem_disk
      ⟨arrived a,first⟩ ⟨b,rfl⟩ (fun equality => firstDistinct (congrArg Subtype.val equality)) t⟩
  · exact Or.inr ⟨b.1,by simp,C.bandLane_mem_band b 0 t⟩
  · exact Or.inl ⟨host (G := G) c,by simp,C.diskTurnPath_mem_disk
      ⟨arrived b,second⟩ ⟨c,rfl⟩ (fun equality => secondDistinct (congrArg Subtype.val equality)) t⟩
  · exact Or.inr ⟨c.1,by simp,C.bandLane_mem_band c 0 t⟩

private theorem append_away_except_last {x y z : Plane} (p : Path x y) (q : Path y z)
    (ok : Plane → Prop) (left : ∀ t, ok (p t)) (right : ∀ t, t ≠ 1 → ok (q t))
    (t : unitInterval) (before : t ≠ 1) : ok ((p.trans q) t) := by
  rw [Path.trans_apply]
  split
  · exact left _
  · apply right
    intro atEnd
    have parameter := congrArg Subtype.val atEnd
    change 2*(t : ℝ)-1 = 1 at parameter
    exact before (Subtype.ext (by change (t : ℝ) = 1; linarith))

private theorem append_away_inside {x y z : Plane} (p : Path x y) (q : Path y z)
    (ok : Plane → Prop) (left : ∀ t, t ≠ 0 → ok (p t)) (right : ∀ t, t ≠ 1 → ok (q t))
    (t : unitInterval) (inside : Inside t) : ok ((p.trans q) t) := by
  rw [Path.trans_apply]
  split
  · apply left
    intro atStart
    have parameter := congrArg Subtype.val atStart
    change 2*(t : ℝ) = 0 at parameter
    linarith [inside.1]
  · apply right
    intro atEnd
    have parameter := congrArg Subtype.val atEnd
    change 2*(t : ℝ)-1 = 1 at parameter
    linarith [inside.2]

private theorem port_incidentDisk (a : Dart E) :
    C.port a 0 ∈ C.hostDisk (host (G := G) a) := by
  change rayLength (C.port a 0-drawing.drawing.point (host (G := G) a)) ≤ C.radius
  rw [C.port_formula,add_sub_cancel_left,rayLength_smul,abs_of_pos C.radius_pos,
    normalizedFan_circle,mul_one]

private theorem port_away (a : Dart E) (v : V) (away : host (G := G) a ≠ v) :
    C.radius < rayLength (C.port a 0-drawing.drawing.point v) :=
  lt_of_not_ge (fun conflict => Set.disjoint_left.mp (C.disks_disjoint _ _ away)
    (C.port_incidentDisk a) conflict)

private theorem turn_away (a b : Dart E) (same : host (G := G) (arrived a) = host (G := G) b)
    (distinct : arrived a ≠ b) (v : V) (away : host (G := G) b ≠ v) (t : unitInterval) :
    C.radius < rayLength (C.turn a b same t-drawing.drawing.point v) := by
  apply lt_of_not_ge
  intro overlap
  exact Set.disjoint_left.mp (C.disks_disjoint _ _ away)
    (C.diskTurnPath_mem_disk ⟨arrived a,same⟩ ⟨b,rfl⟩ (fun e => distinct (congrArg Subtype.val e)) t) overlap

/-- When the intermediate disks avoid a host, the route's
interior stays strictly outside that host circle. -/
theorem threeBandPath_outside (a b c : Dart E) (v : V)
    (first : host (G := G) (arrived a) = host (G := G) b)
    (second : host (G := G) (arrived b) = host (G := G) c)
    (firstDistinct : arrived a ≠ b) (secondDistinct : arrived b ≠ c)
    (firstAway : host (G := G) b ≠ v) (secondAway : host (G := G) c ≠ v)
    (t : unitInterval) (inside : Inside t) :
    C.radius < rayLength (C.threeBandPath a b c first second t-drawing.drawing.point v) := by
  let ok (p : Plane) := C.radius < rayLength (p-drawing.drawing.point v)
  have start (t : unitInterval) (active : t ≠ 0) : ok (C.bandLanePath a 0 t) := by
    by_cases last : t = 1
    · subst t
      rw [Path.target]
      exact C.port_away (arrived a) v (first.trans_ne firstAway)
    · exact C.bandLane_outside a 0 t (PlaneDrawing.inside_of_ne_endpoints active last) v
  have finish (t : unitInterval) (active : t ≠ 1) : ok (C.bandLanePath c 0 t) := by
    by_cases first : t = 0
    · subst t
      rw [Path.source]
      exact C.port_away c v secondAway
    · exact C.bandLane_outside c 0 t (PlaneDrawing.inside_of_ne_endpoints first active) v
  have middle (t : unitInterval) : ok (C.bandLanePath b 0 t) := by
    rcases eq_or_ne t 0 with rfl | first
    · rw [Path.source]
      exact C.port_away b v firstAway
    rcases eq_or_ne t 1 with rfl | last
    · rw [Path.target]
      exact C.port_away (arrived b) v (second.trans_ne secondAway)
    · exact C.bandLane_outside b 0 t (PlaneDrawing.inside_of_ne_endpoints first last) v
  exact append_away_inside _ _ ok start (append_away_except_last _ _ ok
    (C.turn_away a b first firstDistinct v firstAway) (append_away_except_last _ _ ok middle
      (append_away_except_last _ _ ok (C.turn_away b c second secondDistinct v secondAway) finish))) t inside

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
