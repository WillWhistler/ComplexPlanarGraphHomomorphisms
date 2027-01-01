module

public import PlanarHom.PlanarFaces
public import Mathlib.Tactic

/-!
# Rectangular drawings for four-port graph gadgets

The two ports at each side of a square occur at its corners.
Vertices and edge interiors other than those ports lie strictly
inside. Composition pastes two copies along a side and then moves
the two joined vertices into the interior.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {V W E F : Type}

/-- The corners in counterclockwise order, starting at the lower left. -/
def channelCorner (i : Fin 4) : Plane :=
  ![(0,0),(1,0),(1,1),(0,1)] i

/-- A rectangular four-port drawing with no private boundary points. -/
structure ChannelRectangle (G : MultiGraph (Fin 4 ⊕ V) E) where
  drawing : PlaneDrawing G
  corners : ∀ i, drawing.point (.inl i) = channelCorner i
  privateVertices : ∀ v, (drawing.point (.inr v)).1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    (drawing.point (.inr v)).2 ∈ Set.Ioo (0 : ℝ) 1
  privateCurves : ∀ e t, Inside t → (drawing.curve e t).1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    (drawing.curve e t).2 ∈ Set.Ioo (0 : ℝ) 1

/-- Retain the left ports of the first gadget. Its right ports
become the two private junctions. -/
def channelSeriesLeft : Fin 4 ⊕ V → Fin 4 ⊕ (Bool ⊕ (V ⊕ W))
  | .inl i => ![.inl 0,.inr (.inl false),.inr (.inl true),.inl 3] i
  | .inr v => .inr (.inr (.inl v))

/-- The left ports of the second gadget meet the corresponding
junctions of the first. Its right ports remain exposed. -/
def channelSeriesRight : Fin 4 ⊕ W → Fin 4 ⊕ (Bool ⊕ (V ⊕ W))
  | .inl i => ![.inr (.inl false),.inl 1,.inl 2,.inr (.inl true)] i
  | .inr v => .inr (.inr (.inr v))

/-- The series composition of two four-port graphs. -/
def channelSeriesGraph (G : MultiGraph (Fin 4 ⊕ V) E) (H : MultiGraph (Fin 4 ⊕ W) F) :
    MultiGraph (Fin 4 ⊕ (Bool ⊕ (V ⊕ W))) (E ⊕ F) where
  src := Sum.elim (channelSeriesLeft ∘ G.src) (channelSeriesRight ∘ H.src)
  dst := Sum.elim (channelSeriesLeft ∘ G.dst) (channelSeriesRight ∘ H.dst)

namespace ChannelRectangle

variable {G : MultiGraph (Fin 4 ⊕ V) E} {H : MultiGraph (Fin 4 ⊕ W) F}
variable (L : ChannelRectangle G) (R : ChannelRectangle H)

def leftPlace : C(Plane, Plane) where
  toFun p := (p.1 / 2, p.2)
  continuous_toFun := by fun_prop

def rightPlace : C(Plane, Plane) where
  toFun p := ((1 + p.1) / 2, p.2)
  continuous_toFun := by fun_prop

theorem leftPlace_injective : Function.Injective leftPlace := by
  intro p q h
  have vertical : (leftPlace p).2 = (leftPlace q).2 := congrArg Prod.snd h
  refine Prod.ext ?_ (show p.2 = q.2 from vertical)
  calc
    p.1 = (leftPlace p).1 * 2 := by change _ = p.1 / 2 * 2; ring
    _ = (leftPlace q).1 * 2 := by rw [h]
    _ = q.1 := by change q.1 / 2 * 2 = _; ring

theorem rightPlace_injective : Function.Injective rightPlace := by
  intro p q h
  have vertical : (rightPlace p).2 = (rightPlace q).2 := congrArg Prod.snd h
  refine Prod.ext ?_ (show p.2 = q.2 from vertical)
  calc
    p.1 = (rightPlace p).1 * 2 - 1 := by change _ = (1 + p.1) / 2 * 2 - 1; ring
    _ = (rightPlace q).1 * 2 - 1 := by rw [h]
    _ = q.1 := by change (1 + q.1) / 2 * 2 - 1 = _; ring

def ProblemChannelRectangle.seriesPoint : Fin 4 ⊕ (Bool ⊕ (V ⊕ W)) → Plane
  | .inl i => channelCorner i
  | .inr (.inl b) => (1/2, if b then 1 else 0)
  | .inr (.inr (.inl v)) => leftPlace (L.drawing.point (.inr v))
  | .inr (.inr (.inr w)) => rightPlace (R.drawing.point (.inr w))
open ProblemChannelRectangle

theorem ProblemChannelRectangle.seriesPoint_left (v : Fin 4 ⊕ V) :
    seriesPoint L R (channelSeriesLeft v) = leftPlace (L.drawing.point v) := by
  rcases v with p | v
  · rw [L.corners]
    fin_cases p <;> norm_num [channelSeriesLeft, seriesPoint, channelCorner, leftPlace]
  · rfl

theorem ProblemChannelRectangle.seriesPoint_right (w : Fin 4 ⊕ W) :
    seriesPoint L R (channelSeriesRight w) = rightPlace (R.drawing.point w) := by
  rcases w with p | w
  · rw [R.corners]
    fin_cases p <;> norm_num [channelSeriesRight, seriesPoint, channelCorner, rightPlace]
  · rfl

theorem seriesPoint_left_preimage {x : Fin 4 ⊕ (Bool ⊕ (V ⊕ W))}
    (h : (seriesPoint L R x).1 < 1/2) : ∃ y, x = channelSeriesLeft y := by
  rcases x with p | (b | (v | w))
  · fin_cases p
    · exact ⟨.inl 0,rfl⟩
    · exfalso
      norm_num [seriesPoint, channelCorner] at h
    · exfalso
      norm_num [seriesPoint, channelCorner] at h
    · exact ⟨.inl 3,rfl⟩
  · change (1:ℝ)/2 < 1/2 at h
    exact False.elim ((lt_irrefl _) h)
  · exact ⟨.inr v,rfl⟩
  · change (1 + (R.drawing.point (.inr w)).1)/2 < 1/2 at h
    linarith [(R.privateVertices w).1.1]

theorem seriesPoint_right_preimage {x : Fin 4 ⊕ (Bool ⊕ (V ⊕ W))}
    (h : 1/2 < (seriesPoint L R x).1) : ∃ y, x = channelSeriesRight y := by
  rcases x with p | (b | (v | w))
  · fin_cases p
    · exfalso
      norm_num [seriesPoint, channelCorner] at h
    · exact ⟨.inl 1,rfl⟩
    · exact ⟨.inl 2,rfl⟩
    · exfalso
      norm_num [seriesPoint, channelCorner] at h
  · change (1:ℝ)/2 < 1/2 at h
    exact False.elim ((lt_irrefl _) h)
  · change 1/2 < (L.drawing.point (.inr v)).1 / 2 at h
    linarith [(L.privateVertices v).1.2]
  · exact ⟨.inr w,rfl⟩

private theorem seriesPoint_middle_preimage {x : Fin 4 ⊕ (Bool ⊕ (V ⊕ W))}
    (h : (seriesPoint L R x).1 = 1/2) : ∃ b, x = .inr (.inl b) := by
  rcases x with p | (b | (v | w))
  · exfalso
    fin_cases p <;> norm_num [seriesPoint, channelCorner] at h
  · exact ⟨b,rfl⟩
  · change (L.drawing.point (.inr v)).1 / 2 = 1/2 at h
    linarith [(L.privateVertices v).1.2]
  · change (1 + (R.drawing.point (.inr w)).1) / 2 = 1/2 at h
    linarith [(R.privateVertices w).1.1]

theorem ProblemChannelRectangle.seriesPoint_injective : Function.Injective (seriesPoint L R) := by
  intro x y eq
  have xx := congrArg Prod.fst eq
  rcases lt_trichotomy (seriesPoint L R x).1 (1/2) with h | h | h
  · obtain ⟨a,rfl⟩ := seriesPoint_left_preimage L R h
    obtain ⟨b,rfl⟩ := seriesPoint_left_preimage L R (xx ▸ h)
    rw [seriesPoint_left, seriesPoint_left] at eq
    exact congrArg channelSeriesLeft (L.drawing.point_injective (leftPlace_injective eq))
  · obtain ⟨a,rfl⟩ := seriesPoint_middle_preimage L R h
    obtain ⟨b,rfl⟩ := seriesPoint_middle_preimage L R (xx ▸ h)
    have heights := congrArg Prod.snd eq
    cases a <;> cases b <;> simp [seriesPoint] at heights ⊢
  · obtain ⟨a,rfl⟩ := seriesPoint_right_preimage L R h
    obtain ⟨b,rfl⟩ := seriesPoint_right_preimage L R (xx ▸ h)
    rw [seriesPoint_right, seriesPoint_right] at eq
    exact congrArg channelSeriesRight (R.drawing.point_injective (rightPlace_injective eq))

theorem left_curve_x (e : E) (t : I) (ht : Inside t) :
    (leftPlace (L.drawing.curve e t)).1 < 1/2 := by
  change (L.drawing.curve e t).1 / 2 < 1/2
  linarith [(L.privateCurves e t ht).1.2]

theorem right_curve_x (e : F) (t : I) (ht : Inside t) :
    1/2 < (rightPlace (R.drawing.curve e t)).1 := by
  change 1/2 < (1 + (R.drawing.curve e t).1) / 2
  linarith [(R.privateCurves e t ht).1.1]

def seriesUnpushed : PlaneDrawing (channelSeriesGraph G H) where
  point := seriesPoint L R
  point_injective := seriesPoint_injective L R
  curve := Sum.elim (fun e => leftPlace.comp (L.drawing.curve e))
    (fun e => rightPlace.comp (R.drawing.curve e))
  curve_zero e := by
    cases e <;> simp [channelSeriesGraph, L.drawing.curve_zero, R.drawing.curve_zero,
      seriesPoint_left, seriesPoint_right]
  curve_one e := by
    cases e <;> simp [channelSeriesGraph, L.drawing.curve_one, R.drawing.curve_one,
      seriesPoint_left, seriesPoint_right]
  interior_injective := by
    rintro (e | e) (f | f) s t hs ht eq
    · have h := L.drawing.interior_injective e f s t hs ht (leftPlace_injective eq)
      exact ⟨congrArg Sum.inl h.1,h.2⟩
    · have ex := left_curve_x L e s hs
      have fx := right_curve_x R f t ht
      have h : (leftPlace (L.drawing.curve e s)).1 =
          (rightPlace (R.drawing.curve f t)).1 := congrArg Prod.fst eq
      linarith
    · have ex := right_curve_x R e s hs
      have fx := left_curve_x L f t ht
      have h : (rightPlace (R.drawing.curve e s)).1 =
          (leftPlace (L.drawing.curve f t)).1 := congrArg Prod.fst eq
      linarith
    · have h := R.drawing.interior_injective e f s t hs ht (rightPlace_injective eq)
      exact ⟨congrArg Sum.inr h.1,h.2⟩
  interior_avoids := by
    rintro (e | e) t ht v eq
    · have ex := left_curve_x L e t ht
      have vx : (leftPlace (L.drawing.curve e t)).1 = (seriesPoint L R v).1 :=
        congrArg Prod.fst eq
      obtain ⟨u,rfl⟩ := seriesPoint_left_preimage L R (vx ▸ ex)
      change leftPlace (L.drawing.curve e t) = seriesPoint L R (channelSeriesLeft u) at eq
      rw [seriesPoint_left] at eq
      exact L.drawing.interior_avoids e t ht u (leftPlace_injective eq)
    · have ex := right_curve_x R e t ht
      have vx : (rightPlace (R.drawing.curve e t)).1 = (seriesPoint L R v).1 :=
        congrArg Prod.fst eq
      obtain ⟨u,rfl⟩ := seriesPoint_right_preimage L R (vx ▸ ex)
      change rightPlace (R.drawing.curve e t) = seriesPoint L R (channelSeriesRight u) at eq
      rw [seriesPoint_right] at eq
      exact R.drawing.interior_avoids e t ht u (rightPlace_injective eq)

theorem seriesPoint_private (v : Bool ⊕ (V ⊕ W)) :
    (seriesPoint L R (.inr v)).1 ∈ Set.Ioo (0:ℝ) 1 ∧
      (seriesPoint L R (.inr v)).2 ∈ Set.Icc (0:ℝ) 1 := by
  rcases v with b | (v | w)
  · cases b <;> norm_num [seriesPoint]
  · have h := L.privateVertices v
    change (L.drawing.point (.inr v)).1 / 2 ∈ Set.Ioo (0:ℝ) 1 ∧
      (L.drawing.point (.inr v)).2 ∈ Set.Icc (0:ℝ) 1
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,h.2.1.le,h.2.2.le⟩
  · have h := R.privateVertices w
    change (1 + (R.drawing.point (.inr w)).1) / 2 ∈ Set.Ioo (0:ℝ) 1 ∧
      (R.drawing.point (.inr w)).2 ∈ Set.Icc (0:ℝ) 1
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,h.2.1.le,h.2.2.le⟩

theorem seriesCurve_private (e : E ⊕ F) (t : I) (ht : Inside t) :
    ((seriesUnpushed L R).curve e t).1 ∈ Set.Ioo (0:ℝ) 1 ∧
      ((seriesUnpushed L R).curve e t).2 ∈ Set.Icc (0:ℝ) 1 := by
  rcases e with e | e
  · have h := L.privateCurves e t ht
    change (L.drawing.curve e t).1 / 2 ∈ Set.Ioo (0:ℝ) 1 ∧
      (L.drawing.curve e t).2 ∈ Set.Icc (0:ℝ) 1
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,h.2.1.le,h.2.2.le⟩
  · have h := R.privateCurves e t ht
    change (1 + (R.drawing.curve e t).1) / 2 ∈ Set.Ioo (0:ℝ) 1 ∧
      (R.drawing.curve e t).2 ∈ Set.Icc (0:ℝ) 1
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,h.2.1.le,h.2.2.le⟩

def inset (x : ℝ) : ℝ := x * (1-x) / 2

def pushFromHorizontalSides : C(Plane, Plane) where
  toFun p := (p.1, inset p.1 + (1 - 2 * inset p.1) * p.2)
  continuous_toFun := by unfold inset; fun_prop

theorem push_injective : Function.Injective pushFromHorizontalSides := by
  intro p q h
  have h' : (pushFromHorizontalSides p).1 = (pushFromHorizontalSides q).1 :=
    congrArg Prod.fst h
  have x : p.1 = q.1 := h'
  have y : inset p.1 + (1 - 2 * inset p.1) * p.2 =
      inset q.1 + (1 - 2 * inset q.1) * q.2 := congrArg Prod.snd h
  rw [← x] at y
  have coefficient : 0 < 1 - 2 * inset p.1 := by
    unfold inset
    nlinarith [sq_nonneg (p.1 - 1/2)]
  exact Prod.ext x (mul_left_cancel₀ coefficient.ne' (add_left_cancel y))

theorem push_corners (i : Fin 4) :
    pushFromHorizontalSides (channelCorner i) = channelCorner i := by
  fin_cases i <;> norm_num [pushFromHorizontalSides,inset,channelCorner]

theorem push_private {p : Plane} (x : p.1 ∈ Set.Ioo (0:ℝ) 1)
    (y : p.2 ∈ Set.Icc (0:ℝ) 1) :
    (pushFromHorizontalSides p).1 ∈ Set.Ioo (0:ℝ) 1 ∧
      (pushFromHorizontalSides p).2 ∈ Set.Ioo (0:ℝ) 1 := by
  have insetPos : 0 < inset p.1 := div_pos (mul_pos x.1 (sub_pos.mpr x.2)) (by norm_num)
  have coefficient : 0 ≤ 1 - 2 * inset p.1 := by
    unfold inset
    nlinarith [sq_nonneg (p.1 - 1/2)]
  refine ⟨x,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg insetPos (mul_nonneg coefficient y.1)
  · have hy := mul_le_mul_of_nonneg_left y.2 coefficient
    change inset p.1 + (1 - 2 * inset p.1) * p.2 < 1
    linarith

/-- Pasting along the two vertical sides gives another rectangular drawing. -/
def series : ChannelRectangle (channelSeriesGraph G H) where
  drawing := {
    point := pushFromHorizontalSides ∘ (seriesUnpushed L R).point
    point_injective := push_injective.comp (seriesUnpushed L R).point_injective
    curve e := pushFromHorizontalSides.comp ((seriesUnpushed L R).curve e)
    curve_zero e := by simp [(seriesUnpushed L R).curve_zero]
    curve_one e := by simp [(seriesUnpushed L R).curve_one]
    interior_injective e f s t hs ht h :=
      (seriesUnpushed L R).interior_injective e f s t hs ht (push_injective h)
    interior_avoids e t ht v h :=
      (seriesUnpushed L R).interior_avoids e t ht v (push_injective h) }
  corners i := push_corners i
  privateVertices v := push_private (seriesPoint_private L R v).1 (seriesPoint_private L R v).2
  privateCurves e t ht := push_private (seriesCurve_private L R e t ht).1
    (seriesCurve_private L R e t ht).2

end ChannelRectangle
end SymPlGH
