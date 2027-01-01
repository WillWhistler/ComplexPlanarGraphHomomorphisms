module

public import SymPlGH.Problem.Placed.PlacedQrimFourCycle
public import SymPlGH.Problem.ExactRibbonChartExtension
public import SymPlGH.Problem.Ordered.OrderedCirclePlacement
public import SymPlGH.Problem.Ordered.OrderedPortPrivateHeight
public import PlanarHom.SegmentCollapseData

/-!
# The paid crossing in an original non-tree strip

Each directed end of a return uses its own window within the
old strip. The two windows on one strip are disjoint, including
when the return is a loop. The crossing keeps the numbered
column, row, column, row order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.OrderedPortDrawing
open Set unitInterval Kasteleyn RadialPottsAssemblyGeometry CirclePoleChart
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

/-- The cut is near the original end of the named directed return. -/
def qrimReturnClock (atSource : Bool) : ℝ := if atSource then 1/4 else 3/4

/-- The radius of the return window in the strip of an edge: at most one eighth and at most half
    the strip width. -/
def qrimReturnRadius (A : ExactRibbonAtlas D) (e : E) : ℝ :=
  min (1/8) ((A.strip e).width/2)

/-- The return radius of each edge is positive. -/
theorem qrimReturnRadius_pos (A : ExactRibbonAtlas D) (e : E) : 0 < qrimReturnRadius A e :=
  lt_min (by norm_num) (half_pos (A.strip e).width_pos)

private theorem qrimReturnRadius_lt_width (A : ExactRibbonAtlas D) (e : E) :
    qrimReturnRadius A e < (A.strip e).width :=
  (min_le_right _ _).trans_lt (half_lt_self (A.strip e).width_pos)

/-- The window of a paid crossing: the chart image of a small disc in the strip of the dart. -/
def qrimReturnWindow (A : ExactRibbonAtlas D) (d : Dart E) : Set Plane :=
  (A.strip d.1).chart '' radialDisc (qrimReturnClock d.2,0) (qrimReturnRadius A d.1)

private theorem coordinate_bounds (A : ExactRibbonAtlas D) (d : Dart E) (p : Plane)
    (inside : p ∈ radialDisc (qrimReturnClock d.2,0) (qrimReturnRadius A d.1)) :
    |p.1-qrimReturnClock d.2| ≤ qrimReturnRadius A d.1 ∧ |p.2| ≤ qrimReturnRadius A d.1 := by
  have norm := (norm_le_rayLength (p - ((qrimReturnClock d.2,0) : Plane))).trans inside
  rwa [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,Prod.fst_sub,Prod.snd_sub,sub_zero] at norm

private theorem inside_strip (A : ExactRibbonAtlas D) (d : Dart E) (p : Plane)
    (inside : p ∈ radialDisc (qrimReturnClock d.2,0) (qrimReturnRadius A d.1)) :
    p.1 ∈ Ioo 0 1 ∧ |p.2| ≤ (A.strip d.1).width := by
  have ⟨x,y⟩ := coordinate_bounds A d p inside
  have small : qrimReturnRadius A d.1 ≤ 1/8 := min_le_left _ _
  have limits := abs_le.mp (x.trans small)
  have narrow : |p.2| ≤ (A.strip d.1).width := y.trans (qrimReturnRadius_lt_width A d.1).le
  refine ⟨?_,narrow⟩
  rcases d with ⟨e,direction⟩
  cases direction <;> simp only [qrimReturnClock,Bool.false_eq_true,↓reduceIte] at limits <;>
    exact ⟨by linarith [limits.1],by linarith [limits.2]⟩

/-- Every return window lies in the closed strip of its edge. -/
theorem qrimReturnWindow_subset_band (A : ExactRibbonAtlas D) (d : Dart E) :
    qrimReturnWindow A d ⊆ (A.strip d.1).closedStrip := by
  rintro p ⟨z,atWindow,rfl⟩
  obtain ⟨x,y⟩ := inside_strip A d z atWindow
  exact ⟨z,⟨⟨x.1.le,x.2.le⟩,abs_le.mp y⟩,rfl⟩

/-- Return windows avoid every vertex disk. -/
theorem qrimReturnWindow_off_disks (A : ExactRibbonAtlas D) (d : Dart E) (v : V) :
    Disjoint (qrimReturnWindow A d) (A.vertex v).disk := by
  refine disjoint_left.mpr ?_
  rintro p ⟨z,inside,rfl⟩ old
  obtain ⟨x,y⟩ := inside_strip A d z inside
  rw [← ExactDrawingVertexDisk.rayAligned_disk] at old
  rcases ((A.strip d.1).contact v z.1 z.2 ⟨x.1.le,x.2.le⟩ y).mp old with ⟨_,atLeft⟩ | ⟨_,atRight⟩
  · exact x.1.ne' atLeft
  · exact x.2.ne atRight

/-- The original drawing in the crossing window is just the
horizontal part of its named return edge. -/
theorem qrimReturnWindow_oldSupport (A : ExactRibbonAtlas D) (d : Dart E) :
    D.support ∩ qrimReturnWindow A d =
      (A.strip d.1).chart '' {z : Plane | |z.1-qrimReturnClock d.2| ≤ qrimReturnRadius A d.1 ∧ z.2 = 0} := by
  let S := A.strip d.1
  ext p
  constructor
  · rintro ⟨old,atWindow⟩
    obtain ⟨t,onCore⟩ := (A.exactCore d.1).subset ⟨old,qrimReturnWindow_subset_band A d atWindow⟩
    obtain ⟨z,disc,rfl⟩ := atWindow
    have atAxis := S.chart.injective ((S.axis t).trans onCore)
    exact ⟨z,⟨(coordinate_bounds A d z disc).1,(congrArg Prod.snd atAxis).symm⟩,rfl⟩
  · rintro ⟨z,⟨x,y⟩,rfl⟩
    have disc : z ∈ radialDisc (qrimReturnClock d.2,0) (qrimReturnRadius A d.1) := by
      change rayLength (z - ((qrimReturnClock d.2,0) : Plane)) ≤ qrimReturnRadius A d.1
      simpa [rayLength,y,Real.sqrt_sq_eq_abs] using x
    have bounds := (inside_strip A d z disc).1
    let t : I := ⟨z.1,⟨bounds.1.le,bounds.2.le⟩⟩
    have axis : (S.chart z) ∈ range (edgeCorePath (fun v => (A.vertex v).rayAligned) d.1) :=
      ⟨t,(S.axis t).symm.trans (congrArg S.chart (Prod.ext rfl y.symm))⟩
    exact ⟨((A.exactCore d.1).superset axis).1,⟨z,disc,rfl⟩⟩

/-- A distinct directed occurrence has its own disjoint crossing
window, even when the two occurrences sit on the same strip. -/
theorem qrimReturnWindows_disjoint (A : ExactRibbonAtlas D) :
    Pairwise (fun d e : Dart E => Disjoint (qrimReturnWindow A d) (qrimReturnWindow A e)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ different
  rcases eq_or_ne a c with rfl | separate
  · apply disjoint_left.mpr
    rintro p ⟨u,nearU,rfl⟩ ⟨v,nearV,equal⟩
    have same := (A.strip a).chart.injective equal
    subst v
    have ho := (coordinate_bounds A (a,b) u nearU).1.trans (min_le_left _ _)
    have hi := (coordinate_bounds A (a,d) u nearV).1.trans (min_le_left _ _)
    have direction : b ≠ d := fun h => different (Prod.ext rfl h)
    have reverse : d = !b := Bool.eq_not_of_ne direction.symm
    subst d
    have lo := abs_le.mp ho
    have high := abs_le.mp hi
    cases b <;> simp [qrimReturnClock] at lo high <;> linarith [lo.1,lo.2,high.1,high.2]
  · exact (A.strips separate).mono (qrimReturnWindow_subset_band A (a,b)) (qrimReturnWindow_subset_band A (c,d))

def returnDirection : Fin 4 → Plane := ![(0,-1),(1,0),(0,1),(-1,0)]
private def returnPole : Plane := (-4/5,-3/5)

/-- Alternating Q and P contacts in the fixed original strip
axes, starting with the lower Q lane. -/
def qrimReturnPort (A : ExactRibbonAtlas D) (d : Dart E) (i : Fin 4) : Plane :=
  (A.strip d.1).chart (placeInBall (qrimReturnClock d.2,0) (qrimReturnRadius A d.1) (returnDirection i))

/-- Place that exact paid graph at the named return. It meets
the window boundary only at its four specified ports. -/
theorem exists_qrimReturnCrossingPlacement (A : ExactRibbonAtlas D) (d : Dart E) (h : ℕ) :
    ∃ P : PlaneDrawing (qrimCrossingGraph h), P.support ⊆ qrimReturnWindow A d ∧
      (∀ i, P.point (.inl i) = qrimReturnPort A d i) ∧
      P.support ⊆ (A.strip d.1).chart '' {z : Plane |
        rayLength (z-((qrimReturnClock d.2,0) : Plane)) < qrimReturnRadius A d.1} ∪
          range (qrimReturnPort A d) := by
  obtain ⟨drawing⟩ := exists_qrimCrossingDrawing h
  let pins : Fin 4 ↪ (Fin 4 ⊕ (Fin 4 ⊕ Empty)) := ⟨Sum.inl,Sum.inl_injective⟩
  let ordered : SymPlGH.OrderedPortDrawing (qrimCrossingGraph h) pins :=
    ⟨drawing.drawing,fun v => by
      rcases v with p | v
      · exact (drawing.boundaryAxis p).ge
      · exact (drawing.privateVertices v).le,
      drawing.privateCurves,drawing.boundaryAxis,drawing.boundaryOrder⟩
  have unitPole : rayLength returnPole = 1 := by norm_num [returnPole,rayLength]
  have unitDirection (i : Fin 4) : rayLength (returnDirection i) = 1 := by
    fin_cases i <;> norm_num [returnDirection,rayLength]
  have avoids (i : Fin 4) : returnDirection i ≠ returnPole := by
    intro same
    have horizontal := congrArg Prod.fst same
    fin_cases i <;> norm_num [returnDirection,returnPole] at horizontal
  have order : StrictMono (fun i => height returnPole (returnDirection i)) := by
    intro i j strict
    fin_cases i <;> fin_cases j <;>
      norm_num [returnDirection,returnPole,height,rotate,halfPlaneMap,inverseDen] at *
  obtain ⟨M,vertices,edges,ports,privateVertices⟩ := ordered.exists_placed_on_circle_preserving_height
    (qrimReturnClock d.2,0) returnPole (qrimReturnRadius_pos A d.1) unitPole
    returnDirection unitDirection avoids order
  let S := A.strip d.1
  let chart : C(Plane,Plane) := ⟨S.chart,S.chart.continuous⟩
  let P := M.mapOnSupport chart S.chart.injective.injOn
  have image : P.support = S.chart '' M.support :=
    M.support_mapOnSupport chart S.chart.injective.injOn
  have pinsEq (i : Fin 4) : P.point (.inl i) = qrimReturnPort A d i := congrArg S.chart (ports i)
  refine ⟨P,?_,pinsEq,?_⟩
  · rw [image]
    apply image_mono
    rintro p (⟨v,rfl⟩ | traces)
    · exact vertices v
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp traces
      rcases eq_or_ne t 0 with rfl | later
      · rw [M.curve_zero]
        exact vertices _
      rcases eq_or_ne t 1 with rfl | earlier
      · rw [M.curve_one]
        exact vertices _
      exact (edges e t (inside_of_ne_endpoints later earlier)).le
  · rw [image]
    have placedVertex (v) :
        S.chart (M.point v) ∈ S.chart '' {z : Plane |
          rayLength (z-((qrimReturnClock d.2,0) : Plane)) < qrimReturnRadius A d.1} ∪
            range (qrimReturnPort A d) := by
      rcases v with i | v
      · exact Or.inr ⟨i,(pinsEq i).symm⟩
      · exact Or.inl ⟨_,privateVertices _ (drawing.privateVertices v),rfl⟩
    rintro _ ⟨p,(⟨v,rfl⟩ | traces),rfl⟩
    · exact placedVertex v
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp traces
      rcases eq_or_ne t 0 with rfl | later
      · rw [M.curve_zero]
        exact placedVertex _
      rcases eq_or_ne t 1 with rfl | earlier
      · rw [M.curve_one]
        exact placedVertex _
      exact Or.inl ⟨_,edges e t (inside_of_ne_endpoints later earlier),rfl⟩

end SymPlGH.TwoSorted
