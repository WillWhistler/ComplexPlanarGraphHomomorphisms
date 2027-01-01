module

public import SymPlGH.Problem.SignedStarGraph

/-!
# The theta frames

Lemma 15.6 (the identity of a typed letter is an actual map of the cyclic
palette). The frame `K_{2,m}` has two port vertices on one shore,
drawn on the axis at `(0,0)` and `(1,0)`, and `m` centres on the other shore at `(1/2, i+1)`,
each joined to both ports by a straight segment. Every segment from the first port lies in
the left half of the strip and every segment from the second port in the right half, so the
drawing is plane, and both ports lie on the axis below all edges.

* `leftThetaFrame m`: ports on the left shore, centres on the right shore;
* `rightThetaFrame m`: ports on the right shore, centres on the left shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted PlanarCounting.Statement
open PlanarHom.MultiGraph
open PlanarHom.Fisher (straightCurve straightCurve_zero straightCurve_one)
open unitInterval

/-- The edge list of the theta frame with left ports: edge `e` joins port `e % 2` to centre
`e / 2`. -/
abbrev leftThetaCode (m : ℕ) : SymPlGH.TwoSorted.GraphCode :=
  ⟨2, m, List.ofFn fun e : Fin (m * 2) => (e.val % 2, e.val / 2)⟩

/-- The edge list of the theta frame with right ports: edge `e` joins centre `e / 2` to
port `e % 2`. -/
abbrev rightThetaCode (m : ℕ) : SymPlGH.TwoSorted.GraphCode :=
  ⟨m, 2, List.ofFn fun e : Fin (m * 2) => (e.val / 2, e.val % 2)⟩

/-- The edge `e` of the left theta code is `(e % 2, e / 2)`. -/
theorem leftThetaCode_get (m : ℕ) (e : Fin (leftThetaCode m).edges.length) :
    (leftThetaCode m).edges.get e = (e.val % 2, e.val / 2) := by
  rw [List.get_ofFn]
  rfl

/-- The edge `e` of the right theta code is `(e / 2, e % 2)`. -/
theorem rightThetaCode_get (m : ℕ) (e : Fin (rightThetaCode m).edges.length) :
    (rightThetaCode m).edges.get e = (e.val / 2, e.val % 2) := by
  rw [List.get_ofFn]
  rfl

/-- The left theta code has `2 m` edges. -/
theorem leftThetaCode_length (m : ℕ) : (leftThetaCode m).edges.length = m * 2 := by
  simp

/-- The right theta code has `2 m` edges. -/
theorem rightThetaCode_length (m : ℕ) : (rightThetaCode m).edges.length = m * 2 := by
  simp

private theorem div_lt {m : ℕ} {e : ℕ} (h : e < m * 2) : e / 2 < m := by omega

/-- The graph code of the left theta frame is valid. -/
theorem leftThetaCode_valid (m : ℕ) : (leftThetaCode m).Valid := by
  intro e
  have h : e.val < m * 2 := by simpa using e.isLt
  rw [leftThetaCode_get]
  exact ⟨Nat.mod_lt _ (by decide), div_lt h⟩

/-- The graph code of the right theta frame is valid. -/
theorem rightThetaCode_valid (m : ℕ) : (rightThetaCode m).Valid := by
  intro e
  have h : e.val < m * 2 := by simpa using e.isLt
  rw [rightThetaCode_get]
  exact ⟨div_lt h, Nat.mod_lt _ (by decide)⟩

/-- Positions of ports on the axis. -/
def portPoint (a : ℕ) : PlanarHom.MultiGraph.Plane := ((a : ℝ), 0)

/-- Positions of centres above the axis. -/
def centrePoint (i : ℕ) : PlanarHom.MultiGraph.Plane := (1 / 2, (i : ℝ) + 1)

/-- The segment from port `a` to centre `i` at parameter `t`. -/
theorem segment_apply (a i : ℕ) (t : I) :
    straightCurve (portPoint a) (centrePoint i) t =
      ((1 - (t : ℝ)) * a + (t : ℝ) / 2, (t : ℝ) * ((i : ℝ) + 1)) := by
  simp [straightCurve, portPoint, centrePoint]
  ring

/-- The segment from centre `i` to port `a` at parameter `t`. -/
theorem segment'_apply (a i : ℕ) (t : I) :
    straightCurve (centrePoint i) (portPoint a) t =
      ((1 - (t : ℝ)) / 2 + (t : ℝ) * a, (1 - (t : ℝ)) * ((i : ℝ) + 1)) := by
  simp [straightCurve, portPoint, centrePoint]
  ring

theorem ThetaFrame.edge_eq {n : ℕ} {e f : Fin n} (h1 : e.val % 2 = f.val % 2)
    (h2 : e.val / 2 = f.val / 2) : e = f := by
  apply Fin.ext
  rw [← Nat.div_add_mod e.val 2, ← Nat.div_add_mod f.val 2, h1, h2]
open ThetaFrame

/-- The two segments of a theta frame meet in their interiors only when they are the same
segment at the same parameter. Stated for the port-to-centre parametrization. -/
theorem segment_injective {a b i k : ℕ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    {s t : I} (hs : PlanarHom.MultiGraph.Inside s) (ht : PlanarHom.MultiGraph.Inside t)
    (h : straightCurve (portPoint a) (centrePoint i) s = straightCurve (portPoint b) (centrePoint k) t) :
    a = b ∧ i = k ∧ s = t := by
  rw [segment_apply, segment_apply] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have s0 := hs.1
  have s1 := hs.2
  have t0 := ht.1
  have t1 := ht.2
  have same_ab : a = b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exfalso
      push_cast at h1
      linarith
    · exfalso
      push_cast at h1
      linarith
    · rfl
  subst same_ab
  have same_st : (s : ℝ) = t := by
    rcases ha with rfl | rfl
    · push_cast at h1; linarith
    · push_cast at h1; linarith
  refine ⟨rfl, ?_, Subtype.ext same_st⟩
  rw [same_st] at h2
  have := mul_left_cancel₀ t0.ne' h2
  exact_mod_cast (add_right_cancel this)

/-- A theta segment avoids every vertex in its interior. -/
theorem segment_avoids {a i : ℕ} (ha : a = 0 ∨ a = 1) {t : I} (ht : PlanarHom.MultiGraph.Inside t) :
    (∀ b : ℕ, straightCurve (portPoint a) (centrePoint i) t ≠ portPoint b) ∧
      ∀ k : ℕ, straightCurve (portPoint a) (centrePoint i) t ≠ centrePoint k := by
  have t0 := ht.1
  have t1 := ht.2
  constructor
  · intro b h
    rw [segment_apply] at h
    have h2 := congrArg Prod.snd h
    simp only [portPoint] at h2
    have : (0 : ℝ) < (t : ℝ) * ((i : ℝ) + 1) := by positivity
    linarith
  · intro k h
    rw [segment_apply] at h
    have h1 := congrArg Prod.fst h
    simp only [centrePoint] at h1
    rcases ha with rfl | rfl
    · push_cast at h1; linarith
    · push_cast at h1; linarith

/-- A straight segment from a port point to a centre point has positive height at interior
    parameters. -/
theorem segment_height {a i : ℕ} {t : I} (ht : PlanarHom.MultiGraph.Inside t) :
    0 < (straightCurve (portPoint a) (centrePoint i) t).2 := by
  rw [segment_apply]
  have := ht.1
  positivity

/-- The segment from a centre to a port is the reversed segment from the port. -/
theorem segment_symm (a i : ℕ) (t : I) :
    straightCurve (centrePoint i) (portPoint a) t = straightCurve (portPoint a) (centrePoint i) (σ t) := by
  rw [segment'_apply, segment_apply, unitInterval.coe_symm_eq]
  ext <;> ring

/-- The reflection of an interior parameter of the unit interval is interior. -/
theorem inside_symm {t : I} (ht : PlanarHom.MultiGraph.Inside t) : PlanarHom.MultiGraph.Inside (σ t) := by
  have := ht.1
  have := ht.2
  constructor <;> rw [unitInterval.coe_symm_eq] <;> linarith

theorem ThetaFrame.portPoint_injective {a b : ℕ} (h : portPoint a = portPoint b) : a = b := by
  have := congrArg Prod.fst h
  simp only [portPoint] at this
  exact_mod_cast this

theorem centrePoint_injective {i k : ℕ} (h : centrePoint i = centrePoint k) : i = k := by
  have := congrArg Prod.snd h
  simp only [centrePoint] at this
  exact_mod_cast add_right_cancel this

theorem portPoint_ne_centrePoint (a i : ℕ) : portPoint a ≠ centrePoint i := by
  intro h
  have := congrArg Prod.snd h
  simp only [portPoint, centrePoint] at this
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  linarith

theorem ThetaFrame.mod_two (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n

/-- The vertex positions of the left theta frame. -/
def leftThetaPoint (m : ℕ) : Fin 2 ⊕ Fin m → PlanarHom.MultiGraph.Plane
  | .inl a => portPoint a.val
  | .inr i => centrePoint i.val

/-- The vertex positions of the right theta frame. -/
def rightThetaPoint (m : ℕ) : Fin m ⊕ Fin 2 → PlanarHom.MultiGraph.Plane
  | .inl i => centrePoint i.val
  | .inr a => portPoint a.val

/-- The straight drawing of the left theta frame. -/
def leftThetaDrawing (m : ℕ) : PlanarHom.MultiGraph.PlaneDrawing
    (toPlanarHomGraph ((leftThetaCode m).toGraph (leftThetaCode_valid m))) where
  point := leftThetaPoint m
  point_injective := by
    rintro (a | i) (b | k) h
    · exact congrArg Sum.inl (Fin.ext (portPoint_injective h))
    · exact (portPoint_ne_centrePoint _ _ h).elim
    · exact (portPoint_ne_centrePoint _ _ h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (centrePoint_injective h))
  curve e := straightCurve (portPoint (e.val % 2)) (centrePoint (e.val / 2))
  curve_zero e := by
    rw [straightCurve_zero]
    change portPoint _ = portPoint ((leftThetaCode m).edges.get e).1
    rw [leftThetaCode_get]
  curve_one e := by
    rw [straightCurve_one]
    change centrePoint _ = centrePoint ((leftThetaCode m).edges.get e).2
    rw [leftThetaCode_get]
  interior_injective e f s t hs ht h := by
    obtain ⟨h1, h2, h3⟩ := segment_injective (mod_two _) (mod_two _) hs ht h
    exact ⟨edge_eq h1 h2, h3⟩
  interior_avoids e t ht v := by
    obtain ⟨ports, centres⟩ := segment_avoids (i := e.val / 2) (mod_two e.val) ht
    rcases v with a | i
    · exact ports a.val
    · exact centres i.val

/-- The straight drawing of the right theta frame. -/
def rightThetaDrawing (m : ℕ) : PlanarHom.MultiGraph.PlaneDrawing
    (toPlanarHomGraph ((rightThetaCode m).toGraph (rightThetaCode_valid m))) where
  point := rightThetaPoint m
  point_injective := by
    rintro (i | a) (k | b) h
    · exact congrArg Sum.inl (Fin.ext (centrePoint_injective h))
    · exact (portPoint_ne_centrePoint _ _ h.symm).elim
    · exact (portPoint_ne_centrePoint _ _ h).elim
    · exact congrArg Sum.inr (Fin.ext (portPoint_injective h))
  curve e := straightCurve (centrePoint (e.val / 2)) (portPoint (e.val % 2))
  curve_zero e := by
    rw [straightCurve_zero]
    change centrePoint _ = centrePoint ((rightThetaCode m).edges.get e).1
    rw [rightThetaCode_get]
  curve_one e := by
    rw [straightCurve_one]
    change portPoint _ = portPoint ((rightThetaCode m).edges.get e).2
    rw [rightThetaCode_get]
  interior_injective e f s t hs ht h := by
    rw [segment_symm, segment_symm] at h
    obtain ⟨h1, h2, h3⟩ := segment_injective (mod_two _) (mod_two _) (inside_symm hs) (inside_symm ht) h
    refine ⟨edge_eq h1 h2, ?_⟩
    have := congrArg (fun x : I => σ x) h3
    simpa only [unitInterval.symm_symm] using this
  interior_avoids e t ht v := by
    rw [segment_symm]
    obtain ⟨ports, centres⟩ := segment_avoids (i := e.val / 2) (mod_two e.val) (inside_symm ht)
    rcases v with i | a
    · exact centres i.val
    · exact ports a.val

/-- The left theta frame as a plane input. -/
def leftThetaFrame (m : ℕ) : PlaneInput :=
  ⟨leftThetaCode m, leftThetaCode_valid m, fromPlanarHomGraph_isPlane ⟨leftThetaDrawing m⟩⟩

/-- The right theta frame as a plane input. -/
def rightThetaFrame (m : ℕ) : PlaneInput :=
  ⟨rightThetaCode m, rightThetaCode_valid m, fromPlanarHomGraph_isPlane ⟨rightThetaDrawing m⟩⟩

/-- The two ports of the left theta frame. -/
def leftThetaPorts (m : ℕ) :
    Fin 2 ↪ Fin (leftThetaFrame m).val.leftVertices ⊕ Fin (leftThetaFrame m).val.rightVertices :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- The two ports of the right theta frame. -/
def rightThetaPorts (m : ℕ) :
    Fin 2 ↪ Fin (rightThetaFrame m).val.leftVertices ⊕ Fin (rightThetaFrame m).val.rightVertices :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-- The left theta frame has ordered boundary. -/
theorem leftThetaFrame_ordered (m : ℕ) : (leftThetaFrame m).HasOrderedBoundary (leftThetaPorts m) := by
  refine ⟨leftThetaDrawing m, ?_, ?_, ?_, ?_⟩
  · rintro (a | i)
    · simp [leftThetaDrawing, leftThetaPoint, portPoint]
    · change (0 : ℝ) ≤ (i.val : ℝ) + 1
      positivity
  · intro e t ht
    exact segment_height ht
  · intro i
    rfl
  · intro i j h
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast h

/-- The right theta frame has ordered boundary. -/
theorem rightThetaFrame_ordered (m : ℕ) : (rightThetaFrame m).HasOrderedBoundary (rightThetaPorts m) := by
  refine ⟨rightThetaDrawing m, ?_, ?_, ?_, ?_⟩
  · rintro (i | a)
    · change (0 : ℝ) ≤ (i.val : ℝ) + 1
      positivity
    · simp [rightThetaDrawing, rightThetaPoint, portPoint]
  · intro e t ht
    change 0 < (straightCurve (centrePoint _) (portPoint _) t).2
    rw [segment_symm]
    exact segment_height (inside_symm ht)
  · intro i
    rfl
  · intro i j h
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast h

end SymPlGH.Evaluation.Odd.Typed
