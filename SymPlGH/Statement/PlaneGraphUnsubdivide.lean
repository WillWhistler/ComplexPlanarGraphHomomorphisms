module

public import SymPlGH.Statement.PlaneGraphSubdivision

@[expose] public section

/-
Adapted from `PlanarHom/PlaneDrawingUnsubdivide.lean` and the two
half-interval path lemmas in `PlanarHom/PolygonalSegmentIncidence.lean`
in the Apache-licensed `planar-homomorphisms-lean` repository, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8`.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

/-!
# Suppressing edge midpoints in a plane multigraph

Joining the two curves at each subdivision vertex gives a plane drawing
of the original graph. Loops and parallel edges are included.
-/

noncomputable section

namespace PlanarCounting.Statement

open unitInterval

namespace PlaneDrawing

variable {V E : Type} {G : MultiGraph V E}

/-- The path along the first half of a subdivided edge, from its source to its midpoint. -/
def leftPath (d : PlaneDrawing G.subdivide) (e : E) :
    Path (d.point (.inl (G.src e))) (d.point (.inr e)) where
  toContinuousMap := d.curve (e, false)
  source' := by simpa [MultiGraph.subdivide] using d.curve_zero (e, false)
  target' := by simpa [MultiGraph.subdivide] using d.curve_one (e, false)

/-- The path along the second half of a subdivided edge, from its midpoint to its target. -/
def rightPath (d : PlaneDrawing G.subdivide) (e : E) :
    Path (d.point (.inr e)) (d.point (.inl (G.dst e))) where
  toContinuousMap := d.curve (e, true)
  source' := by simpa [MultiGraph.subdivide] using d.curve_zero (e, true)
  target' := by simpa [MultiGraph.subdivide] using d.curve_one (e, true)

/-- The path along a whole subdivided edge. -/
def joinedPath (d : PlaneDrawing G.subdivide) (e : E) :=
  (leftPath d e).trans (rightPath d e)

private theorem trans_left_half {x y z : Plane}
    (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (halfParameter false t) = p t := by
  have ht : ((halfParameter false t : I) : ℝ) ≤ 1 / 2 := by
    change (t : ℝ) / 2 ≤ 1 / 2
    linarith [t.2.2]
  rw [Path.trans_apply, dite_eq_left ht]
  apply congrArg p
  apply Subtype.ext
  dsimp [halfParameter]
  ring

private theorem trans_right_half {x y z : Plane}
    (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (halfParameter true t) = q t := by
  by_cases ht0 : t = 0
  · subst t
    rw [halfParameter_true_zero, Path.trans_apply]
    norm_num [half]
  · have htpos : (0 : ℝ) < t :=
      lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht : ¬ (((halfParameter true t : I) : ℝ) ≤ 1 / 2) := by
      change ¬ ((1 + (t : ℝ)) / 2 ≤ 1 / 2)
      linarith
    rw [Path.trans_apply, dite_eq_right ht]
    apply congrArg q
    apply Subtype.ext
    dsimp [halfParameter]
    ring

/-- The joined path of `e` at the half parameter of `(b, t)` is the subdivided curve of `(e, b)` at
    `t`. -/
@[simp] theorem joined_half (d : PlaneDrawing G.subdivide)
    (e : E) (b : Bool) (t : I) :
    joinedPath d e (halfParameter b t) = d.curve (e, b) t := by
  cases b
  · exact trans_left_half (leftPath d e) (rightPath d e) t
  · exact trans_right_half (leftPath d e) (rightPath d e) t

/-- The joined path of a subdivided edge passes through the subdivision vertex at the midpoint
    parameter. -/
@[simp] theorem joined_midpoint (d : PlaneDrawing G.subdivide)
    (e : E) : joinedPath d e half = d.point (.inr e) := by
  rw [← halfParameter_false_one, joined_half]
  simpa [MultiGraph.subdivide] using d.curve_one (e, false)

/-- Every interior time is the midpoint or an interior time of one half. -/
theorem inside_half_or_midpoint (t : I) (ht : Inside t) :
    t = half ∨ ∃ b s, Inside s ∧ halfParameter b s = t := by
  by_cases h : t = half
  · exact Or.inl h
  · right
    by_cases hl : (t : ℝ) < 1 / 2
    · refine ⟨false, ⟨2 * (t : ℝ), by constructor <;> linarith [ht.1]⟩, ?_, ?_⟩
      · constructor <;> dsimp <;> linarith [ht.1]
      · apply Subtype.ext
        dsimp [halfParameter]
        ring
    · have hne : (t : ℝ) ≠ 1 / 2 := fun hh => h (Subtype.ext hh)
      have hgt : (1 / 2 : ℝ) < t :=
        lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hne)
      refine ⟨true, ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [ht.2]⟩, ?_, ?_⟩
      · constructor <;> dsimp <;> linarith [ht.2]
      · apply Subtype.ext
        dsimp [halfParameter]
        ring

/-- Suppress every geometric midpoint and concatenate its incident curves. -/
def unsubdivide (d : PlaneDrawing G.subdivide) : PlaneDrawing G where
  point v := d.point (.inl v)
  point_injective := by
    intro v w h
    exact Sum.inl.inj (d.point_injective h)
  curve e := (joinedPath d e).toContinuousMap
  curve_zero e := (joinedPath d e).source
  curve_one e := (joinedPath d e).target
  interior_injective e f s t hs ht h := by
    change joinedPath d e s = joinedPath d f t at h
    rcases inside_half_or_midpoint s hs with rfl | ⟨b, u, hu, rfl⟩
    · rcases inside_half_or_midpoint t ht with rfl | ⟨c, v, hv, rfl⟩
      · rw [joined_midpoint, joined_midpoint] at h
        exact ⟨Sum.inr.inj (d.point_injective h), rfl⟩
      · rw [joined_midpoint, joined_half] at h
        exact False.elim (d.interior_avoids (f, c) v hv (.inr e) h.symm)
    · rcases inside_half_or_midpoint t ht with rfl | ⟨c, v, hv, rfl⟩
      · rw [joined_half, joined_midpoint] at h
        exact False.elim (d.interior_avoids (e, b) u hu (.inr f) h)
      · rw [joined_half, joined_half] at h
        obtain ⟨hef, huv⟩ := d.interior_injective (e, b) (f, c) u v hu hv h
        have he := congrArg Prod.fst hef
        have hb := congrArg Prod.snd hef
        dsimp only at he hb
        subst f
        subst c
        subst v
        exact ⟨rfl, rfl⟩
  interior_avoids e t ht v h := by
    change joinedPath d e t = d.point (.inl v) at h
    rcases inside_half_or_midpoint t ht with rfl | ⟨b, s, hs, rfl⟩
    · rw [joined_midpoint] at h
      cases d.point_injective h
    · rw [joined_half] at h
      exact d.interior_avoids (e, b) s hs (.inl v) h

end PlaneDrawing

/-- A plane drawing of an edge subdivision proves planarity of the original
multigraph, including loops and parallel edge occurrences. -/
theorem MultiGraph.IsPlane.of_subdivide {V E : Type}
    {G : MultiGraph V E} (h : G.subdivide.IsPlane) : G.IsPlane := by
  obtain ⟨drawing⟩ := h
  exact ⟨drawing.unsubdivide⟩

end PlanarCounting.Statement
