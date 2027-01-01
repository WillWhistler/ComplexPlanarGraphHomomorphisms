module

public import PlanarHom.PlanarityLRRealizationGermPieces
public import PlanarHom.PlaneDrawingEdgeInjectivity
public import PlanarHom.PlaneDrawingReverse

/-!
# Original directed arcs and their endpoint rays

Use the same curve instance when reading or reversing an
occurrence. Concatenation preserves the first and last germ
rays, with the corresponding positive speed changes.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace PlanarHom.PlanarityLRRealization

open MultiGraph

/-- A straight germ of `path` at its source with ray `ray` is also a straight germ of `path.trans
    next` there. -/
theorem StraightGerm.trans_source {a b c : Plane} {path : Path a b} {next : Path b c} {ray : Plane}
    (germ : StraightGerm path a ray) : StraightGerm (path.trans next) a ray := by
  obtain ⟨ε,k,epsPos,kPos,read⟩ := germ
  let limit := min (ε/2) (1/2)
  refine ⟨limit,2*k,lt_min (half_pos epsPos) (by norm_num),mul_pos (by norm_num) kPos,?_⟩
  intro t early
  have first : (t : ℝ) ≤ 1/2 := early.trans (min_le_right _ _)
  rw [Path.trans_apply,dite_eq_left first]
  let time : I := ⟨2*(t : ℝ),⟨mul_nonneg (by norm_num) t.property.1,by linarith⟩⟩
  have small : (time : ℝ) ≤ ε := by
    change 2*(t:ℝ) ≤ ε
    have limitTime : (t : ℝ) ≤ ε/2 := early.trans (min_le_left _ _)
    linarith
  change path time = a + (2*k*(t : ℝ)) • ray
  rw [read time small]
  have rescale : k*(time : ℝ) = 2*k*(t : ℝ) := by dsimp [time]; ring
  rw [rescale]

/-- A straight germ of the reverse of `next` at its target is also a straight germ of the reverse
    of `path.trans next` there. -/
theorem StraightGerm.trans_target {a b c : Plane} {path : Path a b} {next : Path b c} {ray : Plane}
    (germ : StraightGerm next.symm c ray) : StraightGerm (path.trans next).symm c ray := by
  rw [Path.trans_symm]
  exact germ.trans_source

end PlanarHom.PlanarityLRRealization

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)

/-- The literal original occurrence, traversed in the indicated direction. -/
def dartArc (a : Dart E) : Path (D.point (G.dartPair a).1) (D.point (G.dartPair a).2) where
  toFun := D.dartPath a
  continuous_toFun := (D.dartPath a).continuous
  source' := by
    rcases a with ⟨e,b⟩
    cases b
    · simp [dartPath,dartPair,D.curve_one]
    · exact D.curve_zero e
  target' := by
    rcases a with ⟨e,b⟩
    cases b
    · simp [dartPath,dartPair,D.curve_zero]
    · exact D.curve_one e

/-- The arc of a dart has the range of the edge curve. -/
theorem dartArc_range (a : Dart E) : range (D.dartArc a) = range (D.curve a.1) := by
  rcases a with ⟨e,b⟩
  cases b
  · change range (D.curve e ∘ unitInterval.symm) = _
    rw [range_comp,unitInterval.symm_bijective.surjective.range_eq,image_univ]
  · rfl

/-- The arc of a dart of a non-loop edge is injective. -/
theorem dartArc_injective (a : Dart E) (distinct : G.src a.1 ≠ G.dst a.1) :
    Function.Injective (D.dartArc a) := by
  rcases a with ⟨e,b⟩
  cases b
  · exact (D.edgePath_injective e distinct).comp unitInterval.symm_involutive.injective
  · exact D.edgePath_injective e distinct

/-- The reversed arc of a dart is the path of the opposite dart. -/
theorem dartArc_reversed (a : Dart E) (t : I) : (D.dartArc a).symm t = D.dartPath (a.1,!a.2) t := by
  rcases a with ⟨e,b⟩
  cases b
  · change D.curve e (unitInterval.symm (unitInterval.symm t)) = D.curve e t
    rw [unitInterval.symm_symm]
  · rfl

/-- A straight germ of the path of the reversed dart at its source gives a straight germ of the
    reversed dart arc of `a` at the target point of `a`. -/
theorem dartArc_target_germ (a : Dart E) (ray : Plane)
    (germ : StraightGerm (D.dartPath (a.1,!a.2)) (D.point (G.dartPair (a.1,!a.2)).1) ray) :
    StraightGerm (D.dartArc a).symm (D.point (G.dartPair a).2) ray := by
  have place : (G.dartPair (a.1,!a.2)).1 = (G.dartPair a).2 := by
    rcases a with ⟨e,b⟩
    cases b <;> rfl
  rw [place] at germ
  obtain ⟨ε,k,pos,speed,read⟩ := germ
  exact ⟨ε,k,pos,speed,fun t early => (D.dartArc_reversed a t).trans (read t early)⟩

end PlanarHom.MultiGraph.PlaneDrawing
