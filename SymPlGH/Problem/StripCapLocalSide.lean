module

public import SymPlGH.Problem.Ribbon.RibbonCapLocalDisk

/-!
# The exact working side near an incident cap

At the old source cap the vertex fills the local left side of the
strip chart. At the old target cap it fills the local right side.
The cap axis is the common frontier in either case.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set Metric Kasteleyn unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane} (S : ExactDrawingEdgeStrip C e R)

/-- Translate the named cap midpoint to the model origin while
preserving the two strip axes. -/
def capModelChart (atSource : Bool) : Plane ≃ₜ Plane :=
  (Homeomorph.addLeft (capPosition atSource,0)).trans S.chart

/-- The cap model chart is the strip chart shifted to the cap position. -/
theorem capModelChart_apply (atSource : Bool) (x y : ℝ) :
    S.capModelChart atSource (x,y) = S.chart (capPosition atSource+x,y) := by
  change S.chart (capPosition atSource+x,0+y) = _
  rw [zero_add]

/-- The cap model chart sends the origin to the midpoint of the cap arc. -/
theorem capModelChart_zero (atSource : Bool) :
    S.capModelChart atSource 0 = S.capArc atSource half := by
  change S.capModelChart atSource (0,0) = _
  rw [S.capModelChart_apply,S.capArc_coordinates,add_zero]
  have read : S.width*(2*(half : ℝ)-1) = 0 := by
    change S.width*(2*(1/2 : ℝ)-1) = 0
    ring
  rw [read]

/-- In a small open model square, the adjoining closed and open
vertex sides are the indicated half-squares, including the
frontier axis and the two occurrences of a loop separately. -/
theorem exists_capModelSides (atSource : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ S.width ∧ δ ≤ 1/2 ∧
      ∀ x y : ℝ, |x| < δ → |y| < δ →
        (S.capModelChart atSource (x,y) ∈ (C (G.dartPair (e,atSource)).1).disk ↔
          if atSource then x ≤ 0 else 0 ≤ x) ∧
        (S.capModelChart atSource (x,y) ∈ interior (C (G.dartPair (e,atSource)).1).disk ↔
          if atSource then x < 0 else 0 < x) := by
  let vertex := C (G.dartPair (e,atSource)).1
  let F := S.capModelChart atSource
  let U := F ⁻¹' interior (vertex.disk ∪ S.closedStrip)
  have atOrigin : (0 : Plane) ∈ U := by
    change F 0 ∈ interior (vertex.disk ∪ S.closedStrip)
    rw [S.capModelChart_zero]
    exact S.capArc_mem_interior_vertex_strip atSource half half_inside
  obtain ⟨η,ηPos,ballSub⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage F.continuous) 0 atOrigin
  let δ := min η (min S.width (1/2))
  have δPos : 0 < δ := lt_min ηPos (lt_min S.width_pos (by norm_num))
  have width : δ ≤ S.width := (min_le_right _ _).trans (min_le_left _ _)
  have halfBound : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have unionRead (x y : ℝ) (xNear : |x| < δ) (yNear : |y| < δ) :
      F (x,y) ∈ vertex.disk ∪ S.closedStrip := by
    apply interior_subset
    apply ballSub
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
    exact ⟨xNear.trans_le (min_le_left _ _),yNear.trans_le (min_le_left _ _)⟩
  have read (x y : ℝ) (xNear : |x| < δ) (yNear : |y| < δ) :
      F (x,y) ∈ vertex.disk ↔ if atSource then x ≤ 0 else 0 ≤ x := by
    have yFits : |y| ≤ S.width := yNear.le.trans width
    have xShort : |x| < 1/2 := xNear.trans_le halfBound
    have room := unionRead x y xNear yNear
    change S.capModelChart atSource (x,y) ∈ vertex.disk ∪ S.closedStrip at room
    change S.capModelChart atSource (x,y) ∈ vertex.disk ↔ _
    rw [S.capModelChart_apply] at room ⊢
    by_cases atAxis : x = 0
    · subst x
      rw [add_zero]
      have atWall : S.chart (capPosition atSource,y) ∈ frontier vertex.disk := by
        cases atSource
        · exact (S.cap_frontier y yFits).2
        · exact (S.cap_frontier y yFits).1
      have atDisk : S.chart (capPosition atSource,y) ∈ vertex.disk :=
        (homeomorphicClosedDisk_isCompact vertex.chart).isClosed.closure_subset atWall.1
      cases atSource <;> simp only [Bool.false_eq_true, ↓reduceIte,le_refl,iff_true] <;> exact atDisk
    cases atSource
    · change S.chart (1+x,y) ∈ (C (G.dst e)).disk ↔ 0 ≤ x
      change S.chart (1+x,y) ∈ (C (G.dst e)).disk ∪ S.closedStrip at room
      constructor
      · intro inDisk
        by_contra! negative
        have along : 1+x ∈ Icc (0 : ℝ) 1 := by
          exact ⟨by linarith [(abs_lt.mp xShort).1],by linarith⟩
        have contact := (S.contact (G.dst e) (1+x) y along yFits).mp inDisk
        rcases contact with ⟨_,edge⟩ | ⟨_,edge⟩
        · linarith [(abs_lt.mp xShort).1]
        · linarith
      · intro positive
        apply room.resolve_right
        intro inStrip
        have coordinates := (S.chart.injective.mem_set_image).mp inStrip
        have upper : 1+x ≤ (1 : ℝ) := coordinates.1.2
        exact atAxis (by linarith)
    · change S.chart (0+x,y) ∈ (C (G.src e)).disk ↔ x ≤ 0
      change S.chart (0+x,y) ∈ (C (G.src e)).disk ∪ S.closedStrip at room
      simp only [zero_add] at room ⊢
      constructor
      · intro inDisk
        by_contra! positive
        have along : x ∈ Icc (0 : ℝ) 1 := ⟨positive.le,by linarith [(abs_lt.mp xShort).2]⟩
        have contact := (S.contact (G.src e) x y along yFits).mp inDisk
        rcases contact with ⟨_,edge⟩ | ⟨_,edge⟩
        · linarith
        · linarith [(abs_lt.mp xShort).2]
      · intro negative
        apply room.resolve_right
        intro inStrip
        have coordinates := (S.chart.injective.mem_set_image).mp inStrip
        have lower : (0 : ℝ) ≤ x := coordinates.1.1
        exact atAxis (by linarith)
  let box := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  let insideSide := if atSource then {p : Plane | p.1 < 0} else {p : Plane | 0 < p.1}
  have sideOpen : IsOpen insideSide := by
    unfold insideSide
    split
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt continuous_const continuous_fst
  have regionOpen : IsOpen (F '' (box ∩ insideSide)) :=
    F.isOpenMap _ ((isOpen_Ioo.prod isOpen_Ioo).inter sideOpen)
  have regionIn : F '' (box ∩ insideSide) ⊆ vertex.disk := by
    rintro _ ⟨⟨x,y⟩,⟨inBox,inSide⟩,rfl⟩
    apply (read x y (abs_lt.mpr inBox.1) (abs_lt.mpr inBox.2)).mpr
    change (x,y) ∈ (if atSource then {p : Plane | p.1 < 0} else {p : Plane | 0 < p.1}) at inSide
    cases atSource
    · exact (show 0 < x from inSide).le
    · exact (show x < 0 from inSide).le
  refine ⟨δ,δPos,width,halfBound,fun x y hx hy => ⟨read x y hx hy,?_⟩⟩
  constructor
  · intro inInterior
    have chosen := (read x y hx hy).mp (interior_subset inInterior)
    have notAxis : x ≠ 0 := by
      intro onAxis
      subst x
      have atWall : F (0,y) ∈ frontier vertex.disk := by
        change S.capModelChart atSource (0,y) ∈ _
        rw [S.capModelChart_apply,add_zero]
        cases atSource
        · exact (S.cap_frontier y (hy.le.trans width)).2
        · exact (S.cap_frontier y (hy.le.trans width)).1
      exact atWall.2 inInterior
    cases atSource
    · exact lt_of_le_of_ne (show 0 ≤ x from chosen) notAxis.symm
    · exact lt_of_le_of_ne (show x ≤ 0 from chosen) notAxis
  · intro chosen
    have on : F (x,y) ∈ F '' (box ∩ insideSide) := by
      refine ⟨(x,y),⟨⟨abs_lt.mp hx,abs_lt.mp hy⟩,?_⟩,rfl⟩
      cases atSource <;> exact chosen
    exact interior_mono regionIn (regionOpen.interior_eq.symm ▸ on)

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
