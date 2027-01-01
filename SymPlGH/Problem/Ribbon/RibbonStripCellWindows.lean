module

public import SymPlGH.Problem.Ribbon.RibbonStripBoundaryPaths
public import SymPlGH.Problem.RedexDiskGluing

/-!
# Exact charts for an original strip and its two end windows

A longitudinal restriction keeps the entire incident cap, including
its corners. The opposite cap is excluded, also for a loop.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric

def rectangleChart (H : Plane ≃ₜ Plane) {a c : ℝ}
    (aPos : 0 < a) (cPos : 0 < c) (b d : ℝ) : Plane ≃ₜ Plane :=
  ((affineHomeomorph a b aPos.ne').prodCongr (affineHomeomorph c d cPos.ne')).trans H

private theorem rectangleChart_disk (H : Plane ≃ₜ Plane) {a c : ℝ}
    (aPos : 0 < a) (cPos : 0 < c) (b d : ℝ) :
    homeomorphicClosedDisk (rectangleChart H aPos cPos b d) =
      H '' (Icc (b-a) (b+a) ×ˢ Icc (d-c) (d+c)) := by
  have read (x y : ℝ) : rectangleChart H aPos cPos b d (x,y) = H (a*x+b,c*y+d) := rfl
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,inside,rfl⟩
    have bounds : |x| ≤ 1 ∧ |y| ≤ 1 := by
      simpa only [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using inside
    obtain ⟨xLo,xHi⟩ := abs_le.mp bounds.1
    obtain ⟨yLo,yHi⟩ := abs_le.mp bounds.2
    refine ⟨(a*x+b,c*y+d),⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,(read x y).symm⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨⟨x,y⟩,⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩,rfl⟩
    let s := (x-b)/a
    let t := (y-d)/c
    have lowerX : -1 ≤ s := (le_div_iff₀ aPos).mpr (by linarith)
    have upperX : s ≤ 1 := (div_le_one aPos).mpr (by linarith)
    have lowerY : -1 ≤ t := (le_div_iff₀ cPos).mpr (by linarith)
    have upperY : t ≤ 1 := (div_le_one cPos).mpr (by linarith)
    refine ⟨(s,t),?_,?_⟩
    · rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
      exact ⟨abs_le.mpr ⟨lowerX,upperX⟩,abs_le.mpr ⟨lowerY,upperY⟩⟩
    · have first : a*s+b = x := by
        dsimp only [s]
        rw [mul_comm a,div_mul_cancel₀ _ aPos.ne',sub_add_cancel]
      have second : c*t+d = y := by
        dsimp only [t]
        rw [mul_comm c,div_mul_cancel₀ _ cPos.ne',sub_add_cancel]
      rw [read,first,second]

namespace PlaneDrawing.ExactDrawingEdgeStrip

open Kasteleyn unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane} (S : ExactDrawingEdgeStrip C e R)

/-- The original longitudinal coordinate at a named cap. -/
def capPosition (atSource : Bool) : ℝ := if atSource then 0 else 1

/-- The cap arc at time `t` is the strip chart point at the cap position and height `width * (2t -
    1)`. -/
theorem capArc_coordinates (atSource : Bool) (t : I) :
    S.capArc atSource t = S.chart (capPosition atSource,S.width*(2*(t : ℝ)-1)) := rfl

/-- The exact coordinates of the points on the embedded cap. -/
theorem chart_mem_capArc_iff (atSource : Bool) (x y : ℝ) :
    S.chart (x,y) ∈ range (S.capArc atSource) ↔
      x = capPosition atSource ∧ |y| ≤ S.width := by
  constructor
  · rintro ⟨t,read⟩
    have exactRead := S.chart.injective ((S.capArc_coordinates atSource t).symm.trans read)
    refine ⟨(congrArg Prod.fst exactRead).symm,?_⟩
    have height : S.width*(2*(t : ℝ)-1) = y := congrArg Prod.snd exactRead
    rw [← height,abs_mul,abs_of_pos S.width_pos]
    have clipped : |2*(t : ℝ)-1| ≤ 1 := abs_le.mpr
      ⟨by linarith [t.prop.1],by linarith [t.prop.2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left clipped S.width_pos.le
  · rintro ⟨rfl,bound⟩
    have hi : y / S.width ≤ 1 := (div_le_one S.width_pos).mpr (abs_le.mp bound).2
    have lo : -1 ≤ y / S.width := (le_div_iff₀ S.width_pos).mpr (by
      simpa only [neg_mul,one_mul] using (abs_le.mp bound).1)
    let t : I := ⟨(y / S.width + 1)/2,by constructor <;> linarith⟩
    refine ⟨t,?_⟩
    rw [S.capArc_coordinates]
    apply congrArg (fun height : ℝ => S.chart (capPosition atSource,height))
    change S.width*(2*((y / S.width + 1)/2)-1) = y
    rw [show 2*((y / S.width + 1)/2)-1 = y / S.width by ring,mul_comm]
    exact div_mul_cancel₀ _ S.width_pos.ne'

/-- A closed-disk chart for the longitudinal half adjacent to the
named cap. -/
def endChart (atSource : Bool) : Plane ≃ₜ Plane :=
  rectangleChart S.chart (show (0 : ℝ) < 1/4 by norm_num) S.width_pos
    (if atSource then 1/4 else 3/4) 0

/-- The closed end chart disk is the image of the half strip rectangle at that end. -/
theorem endChart_disk (atSource : Bool) :
    homeomorphicClosedDisk (S.endChart atSource) =
      S.chart '' ((if atSource then Icc 0 (1/2) else Icc (1/2) 1) ×ˢ Icc (-S.width) S.width) := by
  rw [endChart,rectangleChart_disk]
  cases atSource <;> norm_num

/-- The closed end chart disk lies in the closed strip. -/
theorem endChart_subset_strip (atSource : Bool) :
    homeomorphicClosedDisk (S.endChart atSource) ⊆ S.closedStrip := by
  rw [S.endChart_disk]
  refine image_mono (prod_mono ?_ Subset.rfl)
  cases atSource
  · exact Icc_subset_Icc (by norm_num) le_rfl
  · exact Icc_subset_Icc le_rfl (by norm_num)

/-- A chart point lies in the strip interior exactly when its coordinates lie in the open
    rectangle. -/
theorem chart_mem_interior_strip_iff (x y : ℝ) :
    S.chart (x,y) ∈ interior S.closedStrip ↔ x ∈ Ioo 0 1 ∧ y ∈ Ioo (-S.width) S.width := by
  rw [closedStrip,← S.chart.image_interior,interior_prod_eq,interior_Icc,interior_Icc]
  exact S.chart.injective.mem_set_image

/-- A frontier point is on a cap or on one of the two literal
longitudinal sides. -/
theorem frontier_strip_subset_caps_sides :
    frontier S.closedStrip ⊆
      (⋃ b : Bool, range (S.capArc b)) ∪ ⋃ b : Bool, range (S.sideArc b) := by
  rw [S.closedStrip_eq_disk,(homeomorphicClosedDisk_isCompact S.diskChart).isClosed.frontier_eq,
    ← S.closedStrip_eq_disk]
  rintro p ⟨⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩,off⟩
  by_cases first : x = 0
  · exact Or.inl (mem_iUnion_of_mem true ((S.chart_mem_capArc_iff true x y).mpr
      ⟨first,abs_le.mpr hy⟩))
  by_cases last : x = 1
  · exact Or.inl (mem_iUnion_of_mem false ((S.chart_mem_capArc_iff false x y).mpr
      ⟨last,abs_le.mpr hy⟩))
  have along : x ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hx.1 (fun same => first same.symm),lt_of_le_of_ne hx.2 last⟩
  by_cases bottom : y = -S.width
  · exact Or.inr (mem_iUnion_of_mem false ⟨⟨x,hx⟩,by subst y; rfl⟩)
  by_cases top : y = S.width
  · exact Or.inr (mem_iUnion_of_mem true ⟨⟨x,hx⟩,by subst y; rfl⟩)
  exact (off ((S.chart_mem_interior_strip_iff x y).mpr
    ⟨along,lt_of_le_of_ne hy.1 (fun same => bottom same.symm),lt_of_le_of_ne hy.2 top⟩)).elim

end PlaneDrawing.ExactDrawingEdgeStrip
end PlanarHom.MultiGraph
