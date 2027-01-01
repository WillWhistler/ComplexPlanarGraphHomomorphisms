module

public import SymPlGH.Problem.Qrim.QrimReturnWindow
public import SymPlGH.Problem.Original.OriginalStripRailGeometry

/-!
# Connect an original return rim to its paid crossing

The two new Q strokes start at the original cap tips and taper
to the two column ports of the existing paid crossing window.
Their proper portions are inside the original strip, with
opposite signs of the transverse coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
open Set unitInterval Kasteleyn RadialPottsAssemblyGeometry
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

def flankHeight (upper : Bool) (width : ℝ) : ℝ :=
  if upper then width else -width

/-- The crossing port facing the column: port 2 on the upper side and port 0 on the lower side. -/
def qrimReturnColumnPort (upper : Bool) : Fin 4 := if upper then 2 else 0

/-- The column port is on the same transverse side as its old
cap tip. The two row ports are on the original axis. -/
theorem qrimReturnPort_column (A : ExactRibbonAtlas D) (d : Dart E) (upper : Bool) :
    qrimReturnPort A d (qrimReturnColumnPort upper) =
      (A.strip d.1).chart (qrimReturnClock d.2,
        if upper then qrimReturnRadius A d.1 else -qrimReturnRadius A d.1) := by
  cases upper
  · change (A.strip d.1).chart (placeInBall (qrimReturnClock d.2,0) (qrimReturnRadius A d.1) (0,-1)) = _
    simp [MultiGraph.placeInBall]
  · change (A.strip d.1).chart (placeInBall (qrimReturnClock d.2,0) (qrimReturnRadius A d.1) (0,1)) = _
    simp [MultiGraph.placeInBall]

/-- Return port 1 is at the clock position plus the return radius on the strip axis. -/
theorem qrimReturnPort_rowRight (A : ExactRibbonAtlas D) (d : Dart E) :
    qrimReturnPort A d 1 = (A.strip d.1).chart (qrimReturnClock d.2 + qrimReturnRadius A d.1,0) := by
  change (A.strip d.1).chart (placeInBall (qrimReturnClock d.2,0) (qrimReturnRadius A d.1) (1,0)) = _
  simp [MultiGraph.placeInBall]

/-- Return port 3 is at the clock position minus the return radius on the strip axis. -/
theorem qrimReturnPort_rowLeft (A : ExactRibbonAtlas D) (d : Dart E) :
    qrimReturnPort A d 3 = (A.strip d.1).chart (qrimReturnClock d.2 - qrimReturnRadius A d.1,0) := by
  change (A.strip d.1).chart (placeInBall (qrimReturnClock d.2,0) (qrimReturnRadius A d.1) (-1,0)) = _
  simp [MultiGraph.placeInBall,sub_eq_add_neg]

theorem tip_coordinates (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    (A.strip d.1).stripTip d.2 b = (A.strip d.1).chart (capPosition d.2,flankHeight b (A.strip d.1).width) := by
  rw [ExactDrawingEdgeStrip.stripTip,ExactDrawingEdgeStrip.capArc_coordinates]
  apply congrArg (A.strip d.1).chart
  congr 1
  cases b <;> norm_num [flankHeight,show ((0 : I) : ℝ) = 0 from rfl,show ((1 : I) : ℝ) = 1 from rfl]

def flankModel (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    Path ((capPosition d.2,flankHeight b (A.strip d.1).width) : Plane)
      (qrimReturnClock d.2,flankHeight b (qrimReturnRadius A d.1)) :=
  Path.segment _ _

/-- The actual path is the straight taper in the measured strip
coordinates, with both original endpoints specified. -/
def qrimReturnFlank (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    Path ((A.strip d.1).stripTip d.2 b) (qrimReturnPort A d (qrimReturnColumnPort b)) :=
  ((flankModel A d b).map (A.strip d.1).chart.continuous).cast
    (tip_coordinates A d b) (qrimReturnPort_column A d b)

private theorem flank_coordinates (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) (t : I) :
    ((flankModel A d b t).1 = (1-(t : ℝ))*capPosition d.2 + (t : ℝ)*qrimReturnClock d.2) ∧
    ((flankModel A d b t).2 = (1-(t : ℝ))*flankHeight b (A.strip d.1).width +
      (t : ℝ)*flankHeight b (qrimReturnRadius A d.1)) := by
  rw [flankModel,Path.segment_apply,AffineMap.lineMap_apply_module']
  constructor
  · change (t : ℝ) * (qrimReturnClock d.2-capPosition d.2) + capPosition d.2 = _
    ring
  · change (t : ℝ) * (flankHeight b (qrimReturnRadius A d.1) - flankHeight b (A.strip d.1).width) +
      flankHeight b (A.strip d.1).width = _
    ring

private theorem flank_radius_lt_width (A : ExactRibbonAtlas D) (d : Dart E) :
    qrimReturnRadius A d.1 < (A.strip d.1).width :=
  (min_le_right _ _).trans_lt (half_lt_self (A.strip d.1).width_pos)

private theorem transverse_bounds (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) (t : I) :
    qrimReturnRadius A d.1 ≤ |(flankModel A d b t).2| ∧ |(flankModel A d b t).2| ≤ (A.strip d.1).width ∧
      (t ≠ 1 → qrimReturnRadius A d.1 < |(flankModel A d b t).2|) := by
  let r := qrimReturnRadius A d.1
  let w := (A.strip d.1).width
  let y := (1-(t : ℝ))*w + (t : ℝ)*r
  have pos : 0 < r := qrimReturnRadius_pos A d.1
  have strict : r < w := flank_radius_lt_width A d
  have lower : r ≤ y := by
    have keep := mul_nonneg (sub_nonneg.mpr t.prop.2) (sub_nonneg.mpr strict.le)
    dsimp only [y]
    nlinarith
  have upper : y ≤ w := by
    have keep := mul_nonneg t.prop.1 (sub_nonneg.mpr strict.le)
    dsimp only [y]
    nlinarith
  have atHeight : |(flankModel A d b t).2| = y := by
    rw [(flank_coordinates A d b t).2]
    cases b
    · rw [show (1-(t : ℝ))*flankHeight false w + (t : ℝ)*flankHeight false r = -y by
        simp [flankHeight,y,add_comm]]
      rw [abs_neg,abs_of_pos (pos.trans_le lower)]
    · exact abs_of_pos (pos.trans_le lower)
  rw [atHeight]
  refine ⟨lower,upper,fun unfinished => ?_⟩
  have early : (t : ℝ) < 1 := lt_of_le_of_ne t.prop.2 (fun same => unfinished (Subtype.ext same))
  have margin := mul_pos (sub_pos.mpr early) (sub_pos.mpr strict)
  dsimp only [y]
  nlinarith

private theorem longitudinal_bounds (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) (t : I) :
    (flankModel A d b t).1 ∈ Icc (min (capPosition d.2) (qrimReturnClock d.2))
      (max (capPosition d.2) (qrimReturnClock d.2)) ∧
    (t ≠ 0 → (flankModel A d b t).1 ∈ Ioo 0 1) := by
  rw [(flank_coordinates A d b t).1]
  have later : 0 ≤ (t : ℝ) := t.prop.1
  have earlier : (t : ℝ) ≤ 1 := t.prop.2
  rcases d with ⟨e,direction⟩
  cases direction
  · change (1-(t : ℝ))*1+(t : ℝ)*(3/4) ∈ Icc (min 1 (3/4)) (max 1 (3/4)) ∧
      (t ≠ 0 → (1-(t : ℝ))*1+(t : ℝ)*(3/4) ∈ Ioo 0 1)
    refine ⟨⟨?_,?_⟩,fun begun => ⟨?_,?_⟩⟩
    · rw [min_eq_right (by norm_num)]
      linarith
    · rw [max_eq_left (by norm_num)]
      linarith
    · linarith
    · have live : 0 < (t : ℝ) := lt_of_le_of_ne later (fun same => begun (Subtype.ext same.symm))
      linarith
  · change (1-(t : ℝ))*0+(t : ℝ)*(1/4) ∈ Icc (min 0 (1/4)) (max 0 (1/4)) ∧
      (t ≠ 0 → (1-(t : ℝ))*0+(t : ℝ)*(1/4) ∈ Ioo 0 1)
    refine ⟨⟨?_,?_⟩,fun begun => ⟨?_,?_⟩⟩
    · rw [min_eq_left (by norm_num)]
      linarith
    · rw [max_eq_right (by norm_num)]
      linarith
    · have live : 0 < (t : ℝ) := lt_of_le_of_ne later (fun same => begun (Subtype.ext same.symm))
      linarith
    · linarith

/-- Every return flank is injective. -/
theorem qrimReturnFlank_simple (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    Function.Injective (qrimReturnFlank A d b) := by
  refine (A.strip d.1).chart.injective.comp (Path.segment_injective_of_ne ?_)
  intro same
  have x := congrArg Prod.fst same
  rcases d with ⟨e,direction⟩
  cases direction <;> norm_num [capPosition,qrimReturnClock] at x

/-- Every return flank lies in the closed strip of its edge. -/
theorem qrimReturnFlank_subset_strip (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    range (qrimReturnFlank A d b) ⊆ (A.strip d.1).closedStrip := by
  rintro _ ⟨t,rfl⟩
  let p := flankModel A d b t
  have xBounds := (longitudinal_bounds A d b t).1
  have x : p.1 ∈ Icc 0 1 := by
    rcases d with ⟨e,direction⟩
    cases direction <;> norm_num [qrimReturnClock,capPosition] at xBounds <;>
      exact ⟨by linarith [xBounds.1,xBounds.2],by linarith [xBounds.1,xBounds.2]⟩
  exact ⟨p,⟨x,abs_le.mp (transverse_bounds A d b t).2.1⟩,rfl⟩

/-- The proper path has passed through the old cap and remains
off all original disks, including the mate cap of an old loop. -/
theorem qrimReturnFlank_off_disks (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool)
    (t : I) (begun : t ≠ 0) (v : V) :
    qrimReturnFlank A d b t ∉ (A.vertex v).disk := by
  intro old
  let p := flankModel A d b t
  have x : p.1 ∈ Ioo 0 1 := (longitudinal_bounds A d b t).2 begun
  have y : |p.2| ≤ (A.strip d.1).width := (transverse_bounds A d b t).2.1
  have on : (A.strip d.1).chart (p.1,p.2) ∈ (A.vertex v).rayAligned.disk := by
    rwa [ExactDrawingVertexDisk.rayAligned_disk]
  rcases ((A.strip d.1).contact v p.1 p.2 ⟨x.1.le,x.2.le⟩ y).mp on with ⟨_,atLeft⟩ | ⟨_,atRight⟩
  · exact x.1.ne' atLeft
  · exact x.2.ne atRight

/-- Return flanks avoid the original drawing. -/
theorem qrimReturnFlank_off_oldSupport (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    Disjoint (range (qrimReturnFlank A d b)) D.support := by
  apply disjoint_left.mpr
  rintro z ⟨t,rfl⟩ on
  have inBand := qrimReturnFlank_subset_strip A d b (mem_range_self t)
  obtain ⟨s,old⟩ := (A.exactCore d.1).subset ⟨on,inBand⟩
  have atAxis := (A.strip d.1).chart.injective (((A.strip d.1).axis s).trans old)
  have y : (flankModel A d b t).2 = 0 := (congrArg Prod.snd atAxis).symm
  exact (qrimReturnRadius_pos A d.1).not_ge
    (show qrimReturnRadius A d.1 ≤ 0 by simpa only [y,abs_zero] using (transverse_bounds A d b t).1)

/-- The same actual Q stroke has one and only one contact with
its paid coupon window. -/
theorem qrimReturnFlank_meets_window (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    range (qrimReturnFlank A d b) ∩ qrimReturnWindow A d = {qrimReturnPort A d (qrimReturnColumnPort b)} := by
  have last : qrimReturnPort A d (qrimReturnColumnPort b) ∈ qrimReturnWindow A d := by
    rw [qrimReturnPort_column]
    refine ⟨_,?_,rfl⟩
    change rayLength (((qrimReturnClock d.2,flankHeight b (qrimReturnRadius A d.1)) : Plane) -
      ((qrimReturnClock d.2,0) : Plane)) ≤ qrimReturnRadius A d.1
    cases b <;> simp [rayLength,flankHeight,(qrimReturnRadius_pos A d.1).le]
  ext p
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨z,disc,equal⟩⟩
    have atChart : z = flankModel A d b t := (A.strip d.1).chart.injective equal
    have norm := (norm_le_rayLength (z-((qrimReturnClock d.2,0) : Plane))).trans disc
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,Prod.snd_sub,sub_zero,atChart] at norm
    have finish : t = 1 := by
      by_contra earlier
      exact ((transverse_bounds A d b t).2.2 earlier).not_ge norm.2
    rw [finish,(qrimReturnFlank A d b).target]
    exact mem_singleton _
  · rintro same
    rw [mem_singleton_iff.mp same]
    exact ⟨(qrimReturnFlank A d b).target_mem_range,last⟩

private theorem flank_side (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) (t : I) :
    if b then 0 < (flankModel A d b t).2 else (flankModel A d b t).2 < 0 := by
  have width := (A.strip d.1).width_pos
  have radius := qrimReturnRadius_pos A d.1
  have halfPositive : (1-(t : ℝ))*0 ≤ (1-(t : ℝ))*(A.strip d.1).width :=
    mul_le_mul_of_nonneg_left width.le (sub_nonneg.mpr t.prop.2)
  have remaining : 0 ≤ (t : ℝ)*qrimReturnRadius A d.1 := mul_nonneg t.prop.1 radius.le
  have nonzero : (flankModel A d b t).2 ≠ 0 := by
    intro equal
    have read := (transverse_bounds A d b t).1
    rw [equal,abs_zero] at read
    exact radius.not_ge read
  cases b
  · apply lt_of_le_of_ne _ nonzero
    rw [(flank_coordinates A d false t).2]
    simp only [flankHeight,Bool.false_eq_true,↓reduceIte,mul_neg]
    linarith
  · apply lt_of_le_of_ne _ nonzero.symm
    rw [(flank_coordinates A d true t).2]
    simp only [flankHeight,↓reduceIte]
    linarith

/-- The two flanks at one return and the flanks at all other
directed occurrences are pairwise disjoint. -/
theorem qrimReturnFlanks_disjoint (A : ExactRibbonAtlas D) :
    Pairwise (fun i j : Dart E × Bool =>
      Disjoint (range (qrimReturnFlank A i.1 i.2)) (range (qrimReturnFlank A j.1 j.2))) := by
  rintro ⟨⟨e,a⟩,b⟩ ⟨⟨f,c⟩,d⟩ different
  rcases eq_or_ne e f with rfl | apart
  · refine disjoint_left.mpr ?_
    rintro p ⟨s,rfl⟩ ⟨t,equal⟩
    have coords := (A.strip e).chart.injective equal
    rcases eq_or_ne a c with rfl | opposite
    · have oppositeSide : b ≠ d := fun same => different (Prod.ext rfl same)
      have sideD := Bool.eq_not_of_ne oppositeSide.symm
      subst d
      have locA := flank_side A (e,a) b s
      have locB := flank_side A (e,a) (!b) t
      have atHeight := congrArg Prod.snd coords
      cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at locA locB <;>
        linarith
    · have newEnd := Bool.eq_not_of_ne opposite.symm
      subst c
      have posA := (longitudinal_bounds A (e,a) b s).1
      have posB := (longitudinal_bounds A (e,!a) d t).1
      have atTime := congrArg Prod.fst coords
      cases a <;> norm_num [capPosition,qrimReturnClock] at posA posB <;>
        linarith [posA.1,posA.2,posB.1,posB.2]
  · exact (A.strips apart).mono (qrimReturnFlank_subset_strip A (e,a) b)
      (qrimReturnFlank_subset_strip A (f,c) d)

/-- A return flank also misses the window at the opposite end of
the same old return, as well as windows belonging to other strips. -/
theorem qrimReturnFlank_off_other_window (A : ExactRibbonAtlas D) (d e : Dart E) (b : Bool)
    (different : d ≠ e) :
    Disjoint (range (qrimReturnFlank A d b)) (qrimReturnWindow A e) := by
  rcases d with ⟨edge,a⟩
  rcases e with ⟨other,c⟩
  rcases eq_or_ne edge other with rfl | apart
  · have otherEnd : c = !a := Bool.eq_not_of_ne (fun same => different (Prod.ext rfl same.symm))
    subst c
    refine disjoint_left.mpr ?_
    rintro p ⟨t,rfl⟩ ⟨z,disc,equal⟩
    have coords := (A.strip edge).chart.injective equal
    have norm := (norm_le_rayLength (z-((qrimReturnClock (!a),0) : Plane))).trans disc
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,Prod.fst_sub,coords] at norm
    have near := abs_le.mp (norm.1.trans (min_le_left _ _))
    have path := (longitudinal_bounds A (edge,a) b t).1
    cases a <;> norm_num [capPosition,qrimReturnClock] at near path <;>
      linarith [near.1,near.2,path.1,path.2]
  · exact (A.strips apart).mono (qrimReturnFlank_subset_strip A (edge,a) b)
      (qrimReturnWindow_subset_band A (other,c))

end SymPlGH.TwoSorted
