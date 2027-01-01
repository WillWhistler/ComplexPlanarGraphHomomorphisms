module

public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Problem.Local.LocalPeriodBoundaryRays

/-!
# One-page drawings of official graphs with an ordered boundary

Put every vertex of an official two-sorted graph at an integer point of the horizontal axis, and draw
each edge as the arc of a parabola above the interval between its two ends. If the intervals of
any two edges are disjoint or strictly nested (they may share an end), no two arcs meet away from
their ends, and the arcs avoid the vertices. With the ports at increasing positions this is an
ordered boundary (`hasOrderedBoundary_of_arcs`): a strict upper-half-plane drawing with the ports
on the axis in their order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted PlanarHom.MultiGraph unitInterval
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)

variable (g : GraphCode) (h : g.Valid) (pos : ShoreVertices g → ℕ)

/-- The position of the left end of an edge. -/
def arcStart (e : Fin g.edges.length) : ℕ := pos (.inl ⟨(g.edges.get e).1, (h e).1⟩)

/-- The position of the right end of an edge. -/
def arcEnd (e : Fin g.edges.length) : ℕ := pos (.inr ⟨(g.edges.get e).2, (h e).2⟩)

/-- The lower end of the interval of an edge. -/
def arcLo (e : Fin g.edges.length) : ℕ := min (arcStart g h pos e) (arcEnd g h pos e)

/-- The upper end of the interval of an edge. -/
def arcHi (e : Fin g.edges.length) : ℕ := max (arcStart g h pos e) (arcEnd g h pos e)

/-- The intervals of two different edges are disjoint or strictly nested. -/
def ArcsLaminar : Prop :=
  ∀ e f : Fin g.edges.length, e ≠ f →
    arcHi g h pos e ≤ arcLo g h pos f ∨ arcHi g h pos f ≤ arcLo g h pos e ∨
      (arcLo g h pos e ≤ arcLo g h pos f ∧ arcHi g h pos f ≤ arcHi g h pos e ∧
        (arcLo g h pos e < arcLo g h pos f ∨ arcHi g h pos f < arcHi g h pos e)) ∨
      (arcLo g h pos f ≤ arcLo g h pos e ∧ arcHi g h pos e ≤ arcHi g h pos f ∧
        (arcLo g h pos f < arcLo g h pos e ∨ arcHi g h pos e < arcHi g h pos f))

/-- The horizontal coordinate along the arc of an edge. -/
def arcX (e : Fin g.edges.length) (t : I) : ℝ :=
  (arcStart g h pos e : ℝ) + (t : ℝ) * ((arcEnd g h pos e : ℝ) - arcStart g h pos e)

/-- The height of the arc of an edge over a horizontal coordinate. -/
def arcY (e : Fin g.edges.length) (x : ℝ) : ℝ :=
  (x - arcStart g h pos e) * (arcEnd g h pos e - x)

/-- The arc of an edge. -/
def arcCurve (e : Fin g.edges.length) : C(I, Plane) where
  toFun t := (arcX g h pos e t, arcY g h pos e (arcX g h pos e t))
  continuous_toFun := by
    unfold arcX arcY
    fun_prop

variable {g h pos}

theorem arcY_eq_lo_hi (e : Fin g.edges.length) (x : ℝ) :
    arcY g h pos e x = (x - arcLo g h pos e) * (arcHi g h pos e - x) := by
  unfold arcY arcLo arcHi
  rcases le_total (arcStart g h pos e) (arcEnd g h pos e) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle]
    ring

theorem arcX_between (hne : ∀ e, arcStart g h pos e ≠ arcEnd g h pos e) (e : Fin g.edges.length)
    (t : I) (ht : Inside t) :
    (arcLo g h pos e : ℝ) < arcX g h pos e t ∧ arcX g h pos e t < arcHi g h pos e := by
  have h0 : 0 < (t : ℝ) := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  unfold arcX arcLo arcHi
  rcases lt_or_gt_of_ne (hne e) with hlt | hlt
  · have hr : (arcStart g h pos e : ℝ) < arcEnd g h pos e := by exact_mod_cast hlt
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    constructor <;> nlinarith
  · have hr : (arcEnd g h pos e : ℝ) < arcStart g h pos e := by exact_mod_cast hlt
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    constructor <;> nlinarith

theorem arcCurve_height_pos (hne : ∀ e, arcStart g h pos e ≠ arcEnd g h pos e) (e : Fin g.edges.length)
    (t : I) (ht : Inside t) : 0 < (arcCurve g h pos e t).2 := by
  change 0 < arcY g h pos e (arcX g h pos e t)
  rw [arcY_eq_lo_hi]
  obtain ⟨a, b⟩ := arcX_between hne e t ht
  exact mul_pos (by linarith) (by linarith)

/-- Two products of positive factors, each factor of the first at least the matching factor of the
second, are equal only if the factors are. -/
private theorem factors_eq_of_mul_eq {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c) (hb : 0 < b)
    (hd : 0 < d) (eq : a * c = b * d) : a = b ∧ c = d := by
  have hc : 0 < c := lt_of_lt_of_le hd hcd
  have split : (a - b) * c + b * (c - d) = 0 := by linear_combination eq
  have t1 : 0 ≤ (a - b) * c := mul_nonneg (by linarith) hc.le
  have t2 : 0 ≤ b * (c - d) := mul_nonneg hb.le (by linarith)
  have z1 : (a - b) * c = 0 := by linarith
  have z2 : b * (c - d) = 0 := by linarith
  exact ⟨by linarith [(mul_eq_zero.mp z1).resolve_right hc.ne'],
    by linarith [(mul_eq_zero.mp z2).resolve_left hb.ne']⟩

theorem nested_absurd {e f : Fin g.edges.length} {x : ℝ}
    (hf : (arcLo g h pos f : ℝ) < x ∧ x < arcHi g h pos f)
    (lo : arcLo g h pos e ≤ arcLo g h pos f) (hi : arcHi g h pos f ≤ arcHi g h pos e)
    (strict : arcLo g h pos e < arcLo g h pos f ∨ arcHi g h pos f < arcHi g h pos e)
    (eq : (x - arcLo g h pos e) * (arcHi g h pos e - x) = (x - arcLo g h pos f) * (arcHi g h pos f - x)) :
    False := by
  have lo' : (arcLo g h pos e : ℝ) ≤ arcLo g h pos f := by exact_mod_cast lo
  have hi' : (arcHi g h pos f : ℝ) ≤ arcHi g h pos e := by exact_mod_cast hi
  obtain ⟨a, b⟩ := factors_eq_of_mul_eq (by linarith) (by linarith) (by linarith) (by linarith) eq
  rcases strict with s | s
  · have s' : (arcLo g h pos e : ℝ) < arcLo g h pos f := by exact_mod_cast s
    linarith
  · have s' : (arcHi g h pos f : ℝ) < arcHi g h pos e := by exact_mod_cast s
    linarith

/-- **The one-page drawing** of an official graph: vertices on the axis, edges as arcs above it. -/
def arcDrawing (hinj : Function.Injective pos) (hne : ∀ e, arcStart g h pos e ≠ arcEnd g h pos e)
    (laminar : ArcsLaminar g h pos) : PlaneDrawing (toPlanarHomGraph (g.toGraph h)) where
  point v := ((pos v : ℝ), 0)
  point_injective v w eq := by
    have x : ((pos v : ℕ) : ℝ) = pos w := congrArg Prod.fst eq
    exact hinj (by exact_mod_cast x)
  curve := arcCurve g h pos
  curve_zero e := by
    change ((arcX g h pos e 0, arcY g h pos e (arcX g h pos e 0)) : Plane) = ((arcStart g h pos e : ℝ), 0)
    simp [arcX, arcY]
  curve_one e := by
    change ((arcX g h pos e 1, arcY g h pos e (arcX g h pos e 1)) : Plane) = ((arcEnd g h pos e : ℝ), 0)
    simp [arcX, arcY]
  interior_injective e f s t hs ht meet := by
    have sameX : arcX g h pos e s = arcX g h pos f t := congrArg Prod.fst meet
    have sameY := congrArg Prod.snd meet
    change arcY g h pos e (arcX g h pos e s) = arcY g h pos f (arcX g h pos f t) at sameY
    rw [← sameX, arcY_eq_lo_hi, arcY_eq_lo_hi] at sameY
    have he := arcX_between hne e s hs
    have hf := arcX_between hne f t ht
    rw [← sameX] at hf
    by_cases same : e = f
    · subst f
      refine ⟨rfl, Subtype.ext ?_⟩
      have d : ((arcEnd g h pos e : ℝ) - arcStart g h pos e) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (hne e).symm
      unfold arcX at sameX
      exact mul_right_cancel₀ d (by linarith)
    · exfalso
      rcases laminar e f same with c | c | ⟨lo, hi, st⟩ | ⟨lo, hi, st⟩
      · have c' : (arcHi g h pos e : ℝ) ≤ arcLo g h pos f := by exact_mod_cast c
        linarith [he.2, hf.1]
      · have c' : (arcHi g h pos f : ℝ) ≤ arcLo g h pos e := by exact_mod_cast c
        linarith [he.1, hf.2]
      · exact nested_absurd hf lo hi st sameY
      · exact nested_absurd he lo hi st sameY.symm
  interior_avoids e t ht v eq := by
    have y := congrArg Prod.snd eq
    have pos' := arcCurve_height_pos hne e t ht
    change (arcCurve g h pos e t).2 = 0 at y
    linarith

/-- The official graph with its one-page drawing, as a plane input. -/
def arcPlane (hinj : Function.Injective pos) (hne : ∀ e, arcStart g h pos e ≠ arcEnd g h pos e)
    (laminar : ArcsLaminar g h pos) : PlaneInput :=
  ⟨g, h, fromPlanarHomGraph_isPlane ⟨arcDrawing hinj hne laminar⟩⟩

/-- **An ordered boundary from a one-page drawing**: ports at increasing positions on the axis. -/
theorem hasOrderedBoundary_of_arcs (hinj : Function.Injective pos)
    (hne : ∀ e, arcStart g h pos e ≠ arcEnd g h pos e) (laminar : ArcsLaminar g h pos) {n : ℕ}
    (ports : Fin n ↪ ShoreVertices g) (order : StrictMono fun i => pos (ports i)) :
    (arcPlane hinj hne laminar).HasOrderedBoundary ports := by
  refine ⟨arcDrawing hinj hne laminar, fun _ => le_rfl, arcCurve_height_pos hne, fun _ => rfl, ?_⟩
  intro i j lt
  change (pos (ports i) : ℝ) < pos (ports j)
  exact_mod_cast order lt

end SymPlGH.Paper.Examples14
