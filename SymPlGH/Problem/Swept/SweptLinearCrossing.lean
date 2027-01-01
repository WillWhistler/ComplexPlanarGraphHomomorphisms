module

public import SymPlGH.Problem.RoundDiskChord

/-!
# A crossing in one common affine subdivision

The two original segment parameters are retained. The transverse
chart sends its horizontal and vertical axes to the two named
segments with their original speeds at the crossing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Polygonal
open scoped Convex

/-- A linear piece: a segment with distinct start and finish points. -/
structure SweptLinearPiece where
  start : Plane
  finish : Plane
  different : start ≠ finish

namespace SweptLinearPiece

/-- The direction of a linear piece. -/
def direction (p : SweptLinearPiece) : Plane := p.finish-p.start

/-- The point of a linear piece at time `t`. -/
def atTime (p : SweptLinearPiece) (t : ℝ) : Plane := p.start+t • p.direction

/-- The segment covered by a linear piece. -/
def support (p : SweptLinearPiece) : Set Plane := [p.start -[ℝ] p.finish]

/-- A linear piece at time `t` is the affine combination of its ends. -/
theorem atTime_eq_lineMap (p : SweptLinearPiece) (t : ℝ) :
    p.atTime t = AffineMap.lineMap p.start p.finish t := by
  rw [atTime,direction,AffineMap.lineMap_apply_module]
  module

/-- The support of a linear piece is its image of the unit interval. -/
theorem support_eq (p : SweptLinearPiece) : p.support = p.atTime '' Icc 0 1 := by
  have times : p.atTime = AffineMap.lineMap p.start p.finish := funext p.atTime_eq_lineMap
  rw [support,segment_eq_image_lineMap,times]

/-- A swept linear piece is injective in time. -/
theorem atTime_injective (p : SweptLinearPiece) : Function.Injective p.atTime := by
  intro s t same
  rw [p.atTime_eq_lineMap,p.atTime_eq_lineMap] at same
  exact (AffineMap.lineMap_injective ℝ p.different) same

/-- Interior points of a linear piece differ from its ends. -/
theorem interior_ne_end {p : SweptLinearPiece} {t : ℝ} (live : t ∈ Ioo 0 1) :
    p.atTime t ≠ p.start ∧ p.atTime t ≠ p.finish := by
  have startRead : p.atTime 0 = p.start := by simp [p.atTime_eq_lineMap]
  have endRead : p.atTime 1 = p.finish := by simp [p.atTime_eq_lineMap]
  exact ⟨fun atStart => live.1.ne' (p.atTime_injective (atStart.trans startRead.symm)),
    fun atEnd => live.2.ne (p.atTime_injective (atEnd.trans endRead.symm))⟩

/-- A linear piece moves at constant velocity. -/
theorem atTime_add (p : SweptLinearPiece) (s t : ℝ) :
    p.atTime (s+t) = t • p.direction+p.atTime s := by
  simp only [atTime,add_smul]
  abel

def crossingAxes (u v : Plane) (nonparallel : cross u v ≠ 0) : Plane ≃ₜ Plane where
  toEquiv := {
    toFun := fun t => t.1 • u+t.2 • v
    invFun := fun p => (cross p v/cross u v,cross u p/cross u v)
    left_inv := by
      intro t
      refine Prod.ext ?_ ?_
      · change cross (t.1 • u+t.2 • v) v/cross u v = t.1
        rw [cross_add_left,cross_smul_left,cross_smul_left,cross_self,mul_zero,add_zero,
          mul_div_cancel_right₀ _ nonparallel]
      · change cross u (t.1 • u+t.2 • v)/cross u v = t.2
        rw [cross_add_right,cross_smul_right,cross_smul_right,cross_self,mul_zero,zero_add,
          mul_div_cancel_right₀ _ nonparallel]
    right_inv := by
      intro p
      apply Prod.ext
      · change (cross p v/cross u v)*u.1+(cross u p/cross u v)*v.1 = p.1
        field_simp
        unfold cross
        ring
      · change (cross p v/cross u v)*u.2+(cross u p/cross u v)*v.2 = p.2
        field_simp
        unfold cross
        ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by
    change Continuous (fun p : Plane => (cross p v/cross u v,cross u p/cross u v))
    unfold cross
    fun_prop

/-- Named parameters of one interior nonparallel meeting. -/
structure Contact (p q : SweptLinearPiece) where
  first : ℝ
  second : ℝ
  firstInside : first ∈ Ioo 0 1
  secondInside : second ∈ Ioo 0 1
  nonparallel : cross p.direction q.direction ≠ 0
  read : p.atTime first = q.atTime second

namespace Contact

variable {p q : SweptLinearPiece}

/-- The crossing point of a contact. -/
def point (h : Contact p q) : Plane := p.atTime h.first

/-- The contact point lies on the first piece. -/
theorem onFirst (h : Contact p q) : h.point ∈ p.support := by
  rw [support_eq]
  exact ⟨h.first,Ioo_subset_Icc_self h.firstInside,rfl⟩

/-- The contact point lies on the second piece. -/
theorem onSecond (h : Contact p q) : h.point ∈ q.support := by
  rw [support_eq]
  exact ⟨h.second,Ioo_subset_Icc_self h.secondInside,h.read.symm⟩

/-- The chart of a contact: the crossing axes of the two directions, translated to the crossing
    point. -/
def chart (h : Contact p q) : Plane ≃ₜ Plane :=
  (crossingAxes p.direction q.direction h.nonparallel).trans (Homeomorph.addRight h.point)

/-- The contact chart along the first axis traces the first piece from the contact time. -/
theorem chart_first (h : Contact p q) (t : ℝ) : h.chart (t,0) = p.atTime (h.first+t) := by
  change t • p.direction+(0 : ℝ) • q.direction+h.point = _
  rw [zero_smul,add_zero,atTime_add]
  rfl

/-- The contact chart along the second axis traces the second piece from the contact time. -/
theorem chart_second (h : Contact p q) (t : ℝ) : h.chart (0,t) = q.atTime (h.second+t) := by
  change (0 : ℝ) • p.direction+t • q.direction+p.atTime h.first = _
  rw [zero_smul,zero_add,h.read,atTime_add]

/-- Two contacting pieces meet only at their contact times. -/
theorem compare_times (h : Contact p q) {s t : ℝ}
    (same : p.atTime s = q.atTime t) : s = h.first ∧ t = h.second := by
  have compare : h.chart (s-h.first,0) = h.chart (0,t-h.second) := by
    rw [h.chart_first,h.chart_second]
    convert same using 2 <;> ring
  have parameters := h.chart.injective compare
  have a : s-h.first = 0 := congrArg Prod.fst parameters
  have b : (0 : ℝ) = t-h.second := congrArg Prod.snd parameters
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b.symm⟩

/-- A crossing of two pieces is unique. -/
theorem eq_of_times (h k : Contact p q) : h = k := by
  obtain ⟨a,b⟩ := h.compare_times k.read
  cases h
  cases k
  cases a
  cases b
  rfl

instance : Subsingleton (Contact p q) := ⟨eq_of_times⟩

end Contact

/-- No simultaneous labelled contact occurs at a subdividing
vertex or between parallel pieces. This condition refers only
to pairs that actually meet. -/
def CleanMeeting (p q : SweptLinearPiece) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p.atTime s = q.atTime t →
    s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ cross p.direction q.direction ≠ 0

end SweptLinearPiece

end PlanarHom.MultiGraph
