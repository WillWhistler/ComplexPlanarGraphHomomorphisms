module

public import SymPlGH.Problem.Qrim.QrimMeasuredForest
public import SymPlGH.Problem.Original.OriginalStripRailGeometry
public import SymPlGH.Problem.Swept.SweptOriginalTerminalAccess
public import PlanarHom.PolygonalSegmentIncidence

/-!
# The two rim lanes on an original spoke

Each lane leaves one named tip of the original row cap. Its
longitudinal part is on the same strip as the old cross edge.
In the opposite disk it becomes the proper radial arm to the old
column, meeting the old drawing only at that column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn RadialPottsAssemblyGeometry
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

/-- Both flanks of one original spoke in the same issued ribbon atlas.
The two exits retain the source cap's transverse names. -/
structure QrimSpokeLanes (A : ExactRibbonAtlas D) (d : Dart E) where
  headArm : ∀ b : Bool, Path (D.point (G.dartPair d).2) ((A.strip d.1).stripTip (!d.2) b)
  direction : Bool → UnitRay
  armSimple : ∀ b, Function.Injective (headArm b)
  armFits : ∀ b, range (headArm b) ⊆ (A.vertex (G.dartPair d).2).disk
  armInside : ∀ b t, t ≠ 1 → headArm b t ∈ interior (A.vertex (G.dartPair d).2).disk
  armCoordinates : ∀ b t, (A.vertex (G.dartPair d).2).coordinates (headArm b t) =
    ((A.vertex (G.dartPair d).2).radius * (t : ℝ)) • (direction b).val
  armOldSupport : ∀ b, range (headArm b) ∩ D.support = {D.point (G.dartPair d).2}

namespace QrimSpokeLanes

variable {A : ExactRibbonAtlas D} {d : Dart E} (L : QrimSpokeLanes A d)

/-- The same longitudinal lane, continued to the literal old column. -/
def path (b : Bool) : Path ((A.strip d.1).stripTip d.2 b) (D.point (G.dartPair d).2) :=
  ((A.strip d.1).originalRail d.2 b).trans (L.headArm b).symm

/-- The image of the spoke path on side `b` is the side arc of the strip on side `b` together with
    the head arm. -/
theorem path_range (b : Bool) :
    range (L.path b) = range ((A.strip d.1).sideArc b) ∪ range (L.headArm b) := by
  rw [path,Path.trans_range,Path.symm_range,ExactDrawingEdgeStrip.originalRail_range]

/-- A spoke path meets the original drawing only at the dart's head. -/
theorem path_oldSupport (b : Bool) : range (L.path b) ∩ D.support = {D.point (G.dartPair d).2} := by
  rw [L.path_range,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp ((A.strip d.1).range_sideArc_off_support b (A.exactCore d.1)),
    empty_union,L.armOldSupport]

private theorem rail_mem_strip (A : ExactRibbonAtlas D) (e : E) (b : Bool) :
    range ((A.strip e).sideArc b) ⊆ (A.strip e).closedStrip := by
  rintro _ ⟨t,rfl⟩
  exact ExactDrawingEdgeStrip.sideArc_mem_closedStrip (C := fun v => (A.vertex v).rayAligned)
    (R := fun _ => univ) (A.strip e) b t

private theorem tip_on_rail (A : ExactRibbonAtlas D) (e : E) (endSide b : Bool) :
    (A.strip e).stripTip endSide b ∈ range ((A.strip e).sideArc b) :=
  ⟨_,(A.strip e).sideArc_end endSide b⟩

private theorem arm_at_strip (b : Bool) {p : Plane}
    (arm : p ∈ range (L.headArm b)) (strip : p ∈ (A.strip d.1).closedStrip) :
    p = (A.strip d.1).stripTip (!d.2) b := by
  obtain ⟨t,rfl⟩ := arm
  have atRim : t = 1 := by
    by_contra live
    exact disjoint_left.mp ((A.strip d.1).closedStrip_avoids_disk_interior (G.dartPair d).2)
      strip (by simpa only [ExactDrawingVertexDisk.rayAligned_disk] using L.armInside b t live)
  rw [atRim,(L.headArm b).target]

/-- A spoke path is injective. -/
theorem path_simple (b : Bool) : Function.Injective (L.path b) := by
  apply Polygonal.path_trans_injective
  · exact (A.strip d.1).originalRail_simple d.2 b
  · exact (L.armSimple b).comp unitInterval.symm_involutive.injective
  · intro p rail radial
    rw [ExactDrawingEdgeStrip.originalRail_range] at rail
    rw [Path.symm_range] at radial
    exact L.arm_at_strip b radial (rail_mem_strip A d.1 b rail)

/-- Flanks of distinct original strips, and the two different
flanks of one strip, can meet only at a common old column vertex. -/
theorem paths_meet {e : Dart E} (M : QrimSpokeLanes A e) (b c : Bool)
    (different : (d.1,b) ≠ (e.1,c)) :
    range (L.path b) ∩ range (M.path c) ⊆
      {D.point (G.dartPair d).2} ∩ {D.point (G.dartPair e).2} := by
  let railD := range ((A.strip d.1).sideArc b)
  let railE := range ((A.strip e.1).sideArc c)
  have distinctRails : Disjoint railD railE := by
    rcases eq_or_ne d.1 e.1 with same | others
    · have flip : c = !b := Bool.eq_not_of_ne (fun h => different (Prod.ext same h.symm))
      dsimp only [railD,railE]
      rw [← same,flip]
      exact (A.strip d.1).range_sideArc_apart b
    · exact (A.strips others).mono (rail_mem_strip A d.1 b) (rail_mem_strip A e.1 c)
  have miss (u : Dart E) (S : QrimSpokeLanes A u) (h : Bool) (other : E) (k : Bool)
      (clear : Disjoint (range ((A.strip u.1).sideArc h)) (range ((A.strip other).sideArc k)))
      (p : Plane) (onArm : p ∈ range (S.headArm h))
      (onRail : p ∈ range ((A.strip other).sideArc k)) : False := by
    obtain ⟨t,rfl⟩ := onArm
    have ending : t = 1 := by
      by_contra earlier
      exact disjoint_left.mp ((A.strip other).closedStrip_avoids_disk_interior (G.dartPair u).2)
        (rail_mem_strip A other k onRail)
        (by simpa only [ExactDrawingVertexDisk.rayAligned_disk] using S.armInside h t earlier)
    rw [ending,(S.headArm h).target] at onRail
    exact disjoint_left.mp clear (tip_on_rail A u.1 (!u.2) h) onRail
  rw [L.path_range,M.path_range]
  intro p seen
  rcases seen with ⟨onD | radialD,onE | radialE⟩
  · exact (disjoint_left.mp distinctRails onD onE).elim
  · exact (miss e M c d.1 b distinctRails.symm p radialE onD).elim
  · exact (miss d L b e.1 c distinctRails p radialD onE).elim
  · rcases eq_or_ne (G.dartPair d).2 (G.dartPair e).2 with sameHead | distinctHeads
    · obtain ⟨s,rfl⟩ := radialD
      obtain ⟨t,atSame⟩ := radialE
      by_cases start : s = 0
      · rw [start,(L.headArm b).source,← sameHead]
        exact ⟨mem_singleton _,mem_singleton _⟩
      · have positive : 0 < (s : ℝ) := lt_of_le_of_ne s.prop.1
          (fun h => start (Subtype.ext h.symm))
        let disk := A.vertex (G.dartPair d).2
        have coordD := L.armCoordinates b s
        have coordE := M.armCoordinates c t
        rw [atSame,← sameHead] at coordE
        have agree : (disk.radius * (s : ℝ)) • (L.direction b).val =
            (disk.radius * (t : ℝ)) • (M.direction c).val := coordD.symm.trans coordE
        have sameLength := congrArg rayLength agree
        rw [rayLength_smul,rayLength_smul, (L.direction b).prop,(M.direction c).prop,
          abs_of_nonneg (mul_nonneg disk.radius_pos.le s.prop.1),
          abs_of_nonneg (mul_nonneg disk.radius_pos.le t.prop.1),mul_one,mul_one] at sameLength
        have times : s = t := Subtype.ext (mul_left_cancel₀ disk.radius_pos.ne' sameLength)
        rw [← times] at agree
        have direction : (L.direction b).val = (M.direction c).val := by
          apply_fun (fun z : Plane => (disk.radius * (s : ℝ))⁻¹ • z) at agree
          simpa only [inv_smul_smul₀ (mul_pos disk.radius_pos positive).ne'] using agree
        have tipD := L.armCoordinates b 1
        have tipE := M.armCoordinates c 1
        rw [(L.headArm b).target] at tipD
        rw [(M.headArm c).target,← sameHead] at tipE
        have tips : (A.strip d.1).stripTip (!d.2) b = (A.strip e.1).stripTip (!e.2) c :=
          disk.coordinates.injective (tipD.trans
            ((congrArg (fun z : Plane => (disk.radius * ((1 : I) : ℝ)) • z) direction).trans tipE.symm))
        exact (disjoint_left.mp distinctRails (tip_on_rail A d.1 (!d.2) b)
          (tips.symm ▸ tip_on_rail A e.1 (!e.2) c)).elim
    · exact (disjoint_left.mp (A.disks distinctHeads) (L.armFits b radialD) (M.armFits c radialE)).elim

end QrimSpokeLanes

/-- Use the two off-support strip tips as prescribed radial access
points of the same opposite disk. Both stems attach at the old vertex. -/
theorem exists_qrimSpokeLanes (A : ExactRibbonAtlas D) (d : Dart E) :
    Nonempty (QrimSpokeLanes A d) := by
  let S := A.strip d.1
  have target : (G.dartPair (d.1,!d.2)).1 = (G.dartPair d).2 := by
    rcases d with ⟨e,b⟩
    cases b <;> rfl
  have tipOn (b : Bool) : S.stripTip (!d.2) b ∈ frontier (A.vertex (G.dartPair d).2).disk := by
    rw [← target]
    simpa only [ExactDrawingEdgeStrip.stripTip,ExactDrawingVertexDisk.rayAligned_disk] using
      S.capArc_on_frontier (!d.2) (if b then 1 else 0)
  have fresh (b : Bool) : S.stripTip (!d.2) b ∉ D.support := by
    intro old
    have onRail : S.stripTip (!d.2) b ∈ range (S.sideArc b) := ⟨_,S.sideArc_end (!d.2) b⟩
    exact disjoint_left.mp (S.range_sideArc_off_support b (A.exactCore d.1)) onRail old
  choose direction arm _ simple fits inside coordinates old using fun b =>
    (A.vertex (G.dartPair d).2).exists_radialAccessAt (tipOn b) (fresh b)
  exact ⟨⟨arm,direction,simple,fits,inside,coordinates,old⟩⟩

end SymPlGH.TwoSorted
