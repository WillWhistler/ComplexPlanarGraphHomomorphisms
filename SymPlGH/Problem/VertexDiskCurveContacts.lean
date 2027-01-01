module

public import SymPlGH.Problem.ExactDrawingVertexDisk
public import PlanarHom.FisherTrianglePermutation

/-!
# Original edge times at an exact vertex disk

An interior point of an original occurrence is in the disk exactly
on one of its named incident prefixes. For a loop, both opposite
prefixes retain their own parameter bounds.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

/-- The path of a dart is the edge curve run in the dart's direction. -/
theorem dartPath_read_orientedTime (D : PlaneDrawing G) (a : Dart E) (t : I) :
    D.dartPath a t = D.curve a.1 (orientedTime (!a.2) t) := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

/-- Orienting time twice in the same direction gives it back. -/
theorem orientedTime_involutive (b : Bool) : Function.Involutive (orientedTime b) := by
  cases b
  · intro t; rfl
  · exact unitInterval.symm_involutive

namespace ExactDrawingVertexDisk

variable {v : V} {U : Set Plane} (C : ExactDrawingVertexDisk D v U)

/-- The closed vertex disk of the chart. -/
abbrev disk : Set Plane := homeomorphicClosedDisk C.chart

/-- Each dart path meets the vertex disk frontier at its cut time. -/
theorem cut_on_frontier (a : {a : Dart E // (G.dartPair a).1 = v}) :
    D.dartPath a.val (C.cut a) ∈ frontier C.disk := by
  exact (show D.dartPath a.val (C.cut a) ∈ D.support ∩ frontier C.disk from
    C.frontier_exact.symm ▸ mem_range_self a).2

/-- The interior edge contacts of this circle are exactly its named cut
times, read with the appropriate original orientation. -/
theorem curve_mem_frontier_iff {e : E} {t : I} (inside : Inside t) :
    D.curve e t ∈ frontier C.disk ↔
      ∃ a : {a : Dart E // (G.dartPair a).1 = v},
        a.val.1 = e ∧ orientedTime (!a.val.2) t = C.cut a := by
  constructor
  · intro hit
    have onSupport : D.curve e t ∈ D.support := Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
    obtain ⟨a,read⟩ := C.frontier_exact ▸ (show D.curve e t ∈ D.support ∩ frontier C.disk from
      ⟨onSupport,hit⟩)
    change D.dartPath a.val (C.cut a) = D.curve e t at read
    rw [dartPath_read_orientedTime] at read
    have cutInside : Inside (C.cut a) :=
      ⟨C.cut_pos a, (show (C.cut a : ℝ) < (half : ℝ) from C.cut_short a).trans half_inside.2⟩
    obtain ⟨edge,time⟩ := D.interior_injective _ _ _ _ (orientedTime_inside _ _ cutInside) inside read
    exact ⟨a,edge,(congrArg (orientedTime (!a.val.2)) time).symm.trans (orientedTime_involutive _ _)⟩
  · rintro ⟨a,rfl,read⟩
    have atCut := C.cut_on_frontier a
    rw [dartPath_read_orientedTime,← read,orientedTime_involutive] at atCut
    exact atCut

/-- Every interior point of an original edge in the disk comes from
its indicated first-exit ray, with its original parameter. -/
theorem curve_mem_disk_iff {e : E} {t : I} (inside : Inside t) :
    D.curve e t ∈ C.disk ↔
      ∃ a : {a : Dart E // (G.dartPair a).1 = v},
        a.val.1 = e ∧ orientedTime (!a.val.2) t ≤ C.cut a := by
  constructor
  · intro present
    have onSupport : D.curve e t ∈ D.support := Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
    have projected : C.coordinates (D.curve e t) ∈
        Insert.insert (0 : Plane) (⋃ a, segment ℝ (0 : Plane) (C.radius • C.direction a)) :=
      C.support_exact ▸ mem_image_of_mem _ ⟨onSupport,present⟩
    rw [mem_insert_iff] at projected
    rcases projected with centre | onRay
    · exact (D.interior_avoids e t inside v (C.coordinates.injective (centre.trans C.root_exact.symm))).elim
    obtain ⟨a,onA⟩ := mem_iUnion.mp onRay
    rw [← Path.range_segment] at onA
    obtain ⟨s,read⟩ := onA
    rw [Path.segment_apply,AffineMap.lineMap_apply_module',sub_zero,add_zero,smul_smul] at read
    let time := middleParameter 0 (C.cut a) (C.cut_pos a).le s
    have exactPoint : D.dartPath a.val time = D.curve e t := C.coordinates.injective
      ((C.arm_exact a s).trans ((congrArg (fun h : ℝ => h • C.direction a) (mul_comm _ _)).trans read))
    have positive : 0 < time := by
      by_contra no
      have zero : time = 0 := le_antisymm (le_of_not_gt no) bot_le
      have root : D.dartPath a.val 0 = D.point v :=
        (D.dartArc a.val).source.trans (congrArg D.point a.prop)
      rw [zero,root] at exactPoint
      exact D.interior_avoids e t inside v exactPoint.symm
    have atMost : time ≤ C.cut a := (middleParameter_bounds _ _ _ s).2
    have small : (time : ℝ) < (half : ℝ) := atMost.trans_lt (C.cut_short a)
    have internal : Inside time := ⟨positive,small.trans half_inside.2⟩
    rw [dartPath_read_orientedTime] at exactPoint
    obtain ⟨edge,oriented⟩ := D.interior_injective _ _ _ _
      (orientedTime_inside _ _ internal) inside exactPoint
    have parameter : orientedTime (!a.val.2) t = time :=
      (congrArg (orientedTime (!a.val.2)) oriented).symm.trans (orientedTime_involutive _ _)
    exact ⟨a,edge,parameter.symm ▸ atMost⟩
  · rintro ⟨a,edge,before⟩
    rcases before.lt_or_eq with early | endAt
    · have near := C.arm_before a _ early
      rw [dartPath_read_orientedTime,orientedTime_involutive,edge] at near
      exact interior_subset near
    · have onRim := (C.curve_mem_frontier_iff inside).mpr ⟨a,edge,endAt⟩
      exact (homeomorphicClosedDisk_isCompact C.chart).isClosed.closure_subset onRim.1

end ExactDrawingVertexDisk

end PlanarHom.MultiGraph.PlaneDrawing
