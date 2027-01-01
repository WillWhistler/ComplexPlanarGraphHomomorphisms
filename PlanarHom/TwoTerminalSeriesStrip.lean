module

public import PlanarHom.PlanarGadgetInsertion
public import Mathlib.Tactic

/-!
# Series composition of outer-cofacial two-terminal gadgets

Put the first strip drawing in the left half of the square and the second
in the right half. Their adjoining terminal points become one interior
junction, and the two open edge families remain separated by `x = 1/2`.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

open unitInterval MultiGraph

def TwoTerminalSeriesStrip.mid : I := ⟨1 / 2, by norm_num⟩
open TwoTerminalSeriesStrip

def leftHalf (p : I × I) : I × I :=
  (⟨(p.1 : ℝ) / 2, by
    rcases p.1.property with ⟨h0, h1⟩
    constructor <;> linarith⟩, p.2)

def rightHalf (p : I × I) : I × I :=
  (⟨(1 + (p.1 : ℝ)) / 2, by
    rcases p.1.property with ⟨h0, h1⟩
    constructor <;> linarith⟩, p.2)

def leftHalfMap : C(I × I, I × I) where
  toFun := leftHalf
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun p : I × I => (p.1 : ℝ) / 2)
      fun_prop
    · exact continuous_snd

def rightHalfMap : C(I × I, I × I) where
  toFun := rightHalf
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun p : I × I => (1 + (p.1 : ℝ)) / 2)
      fun_prop
    · exact continuous_snd

@[simp] theorem leftHalf_zero : leftHalf (0, 0) = (0, 0) := by
  ext <;> norm_num [leftHalf]

@[simp] theorem leftHalf_one : leftHalf (1, 0) = (mid, 0) := by
  ext <;> norm_num [leftHalf, mid]

@[simp] theorem rightHalf_zero : rightHalf (0, 0) = (mid, 0) := by
  ext <;> norm_num [rightHalf, mid]

@[simp] theorem rightHalf_one : rightHalf (1, 0) = (1, 0) := by
  ext <;> norm_num [rightHalf]

theorem leftHalf_injective : Function.Injective leftHalf := by
  intro p q h
  have hx : p.1 = q.1 := by
    apply Subtype.ext
    have hr := congrArg (fun z : I × I => (z.1 : ℝ)) h
    change (p.1 : ℝ) / 2 = (q.1 : ℝ) / 2 at hr
    linarith
  have hy : p.2 = q.2 := by
    have hh := congrArg (fun z : I × I => z.2) h
    simpa [leftHalf] using hh
  exact Prod.ext hx hy

theorem rightHalf_injective : Function.Injective rightHalf := by
  intro p q h
  have hx : p.1 = q.1 := by
    apply Subtype.ext
    have hr := congrArg (fun z : I × I => (z.1 : ℝ)) h
    change (1 + (p.1 : ℝ)) / 2 = (1 + (q.1 : ℝ)) / 2 at hr
    linarith
  have hy : p.2 = q.2 := by
    have hh := congrArg (fun z : I × I => z.2) h
    simpa [rightHalf] using hh
  exact Prod.ext hx hy

theorem leftHalf_open {p : I × I} (hp : Inside p.1) :
    0 < ((leftHalf p).1 : ℝ) ∧ ((leftHalf p).1 : ℝ) < 1 / 2 := by
  change 0 < (p.1 : ℝ) / 2 ∧ (p.1 : ℝ) / 2 < 1 / 2
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

theorem rightHalf_open {p : I × I} (hp : Inside p.1) :
    1 / 2 < ((rightHalf p).1 : ℝ) ∧ ((rightHalf p).1 : ℝ) < 1 := by
  change 1 / 2 < (1 + (p.1 : ℝ)) / 2 ∧
    (1 + (p.1 : ℝ)) / 2 < 1
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

private theorem leftHalf_le_mid (p : I × I) :
    ((leftHalf p).1 : ℝ) ≤ 1 / 2 := by
  change (p.1 : ℝ) / 2 ≤ 1 / 2
  linarith [p.1.property.2]

private theorem rightHalf_ge_mid (p : I × I) :
    1 / 2 ≤ ((rightHalf p).1 : ℝ) := by
  change 1 / 2 ≤ (1 + (p.1 : ℝ)) / 2
  linarith [p.1.property.1]

theorem leftHalf_ne_rightHalf_of_left_inside {p q : I × I}
    (hp : Inside p.1) : leftHalf p ≠ rightHalf q := by
  intro h
  have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
  linarith [(leftHalf_open hp).2, rightHalf_ge_mid q]

theorem leftHalf_ne_rightHalf_of_right_inside {p q : I × I}
    (hq : Inside q.1) : leftHalf p ≠ rightHalf q := by
  intro h
  have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
  linarith [leftHalf_le_mid p, (rightHalf_open hq).1]

def TwoTerminalSeriesStrip.seriesPoint
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L) :
    Bool ⊕ (PUnit ⊕ (A ⊕ B)) → I × I
  | .inl false => (0, 0)
  | .inl true => (1, 0)
  | .inr (.inl _) => (mid, 0)
  | .inr (.inr (.inl a)) => leftHalf (left.point (.inr a))
  | .inr (.inr (.inr b)) => rightHalf (right.point (.inr b))

theorem TwoTerminalSeriesStrip.seriesPoint_left
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L)
    (v : Bool ⊕ A) :
    seriesPoint left right (seriesLeft v) = leftHalf (left.point v) := by
  rcases v with b | a
  · cases b
    · simp [seriesPoint, seriesLeft, left.left]
    · simp [seriesPoint, seriesLeft, left.right]
  · rfl

theorem TwoTerminalSeriesStrip.seriesPoint_right
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L)
    (v : Bool ⊕ B) :
    seriesPoint left right (seriesRight v) = rightHalf (right.point v) := by
  rcases v with b | a
  · cases b
    · simp [seriesPoint, seriesRight, right.left]
    · simp [seriesPoint, seriesRight, right.right]
  · rfl

theorem TwoTerminalSeriesStrip.seriesPoint_injective
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L) :
    Function.Injective (seriesPoint left right) := by
  intro a b h
  rcases a with a | (a | (a | a)) <;>
    rcases b with b | (b | (b | b))
  · cases a <;> cases b <;>
      simp [seriesPoint] at h ⊢
  · cases a <;> cases b
    all_goals
      have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      norm_num [seriesPoint, mid] at hx
  · cases a
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := leftHalf_open (left.internal_inside b)
      change (0 : ℝ) = ((leftHalf (left.point (.inr b))).1 : ℝ) at hx
      linarith [hi.1]
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := leftHalf_open (left.internal_inside b)
      change (1 : ℝ) = ((leftHalf (left.point (.inr b))).1 : ℝ) at hx
      linarith [hi.2]
  · cases a
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := rightHalf_open (right.internal_inside b)
      change (0 : ℝ) = ((rightHalf (right.point (.inr b))).1 : ℝ) at hx
      linarith [hi.1]
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := rightHalf_open (right.internal_inside b)
      change (1 : ℝ) = ((rightHalf (right.point (.inr b))).1 : ℝ) at hx
      linarith [hi.2]
  · cases a
    cases b
    all_goals
      have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      norm_num [seriesPoint, mid] at hx
  · cases a
    cases b
    rfl
  · cases a
    have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
    have hi := leftHalf_open (left.internal_inside b)
    change (1 / 2 : ℝ) = ((leftHalf (left.point (.inr b))).1 : ℝ) at hx
    linarith [hi.2]
  · cases a
    have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
    have hi := rightHalf_open (right.internal_inside b)
    change (1 / 2 : ℝ) = ((rightHalf (right.point (.inr b))).1 : ℝ) at hx
    linarith [hi.1]
  · cases b
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := leftHalf_open (left.internal_inside a)
      change ((leftHalf (left.point (.inr a))).1 : ℝ) = (0 : ℝ) at hx
      linarith [hi.1]
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := leftHalf_open (left.internal_inside a)
      change ((leftHalf (left.point (.inr a))).1 : ℝ) = (1 : ℝ) at hx
      linarith [hi.2]
  · cases b
    have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
    have hi := leftHalf_open (left.internal_inside a)
    change ((leftHalf (left.point (.inr a))).1 : ℝ) = (1 / 2 : ℝ) at hx
    linarith [hi.2]
  · have hp := leftHalf_injective h
    have hab : a = b := Sum.inr.inj (left.point_injective hp)
    cases hab
    rfl
  · exact (leftHalf_ne_rightHalf_of_left_inside
      (left.internal_inside a) h).elim
  · cases b
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := rightHalf_open (right.internal_inside a)
      change ((rightHalf (right.point (.inr a))).1 : ℝ) = (0 : ℝ) at hx
      linarith [hi.1]
    · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := rightHalf_open (right.internal_inside a)
      change ((rightHalf (right.point (.inr a))).1 : ℝ) = (1 : ℝ) at hx
      linarith [hi.2]
  · cases b
    have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
    have hi := rightHalf_open (right.internal_inside a)
    change ((rightHalf (right.point (.inr a))).1 : ℝ) = (1 / 2 : ℝ) at hx
    linarith [hi.1]
  · exact (leftHalf_ne_rightHalf_of_right_inside
      (right.internal_inside a) h.symm).elim
  · have hp := rightHalf_injective h
    have hab : a = b := Sum.inr.inj (right.point_injective hp)
    cases hab
    rfl

/-- Series composition preserves the literal strip geometry, with the glued
terminal represented by one internal junction vertex at `x = 1/2`. -/
def StripDrawing.series
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L) :
    StripDrawing (K.series L) where
  point := seriesPoint left right
  point_injective := seriesPoint_injective left right
  left := rfl
  right := rfl
  internal_inside := by
    intro v
    rcases v with p | (a | b)
    · cases p
      norm_num [seriesPoint, mid, Inside]
    · have hi := leftHalf_open (left.internal_inside a)
      change 0 < ((leftHalf (left.point (.inr a))).1 : ℝ) ∧
        ((leftHalf (left.point (.inr a))).1 : ℝ) < 1
      exact ⟨hi.1, by linarith [hi.2]⟩
    · have hi := rightHalf_open (right.internal_inside b)
      change 0 < ((rightHalf (right.point (.inr b))).1 : ℝ) ∧
        ((rightHalf (right.point (.inr b))).1 : ℝ) < 1
      exact ⟨by linarith [hi.1], hi.2⟩
  curve := Sum.elim
    (fun e => leftHalfMap.comp (left.curve e))
    (fun f => rightHalfMap.comp (right.curve f))
  curve_zero := by
    rintro (e | f)
    · change leftHalf (left.curve e 0) =
        seriesPoint left right (seriesLeft (K.src e))
      rw [left.curve_zero, seriesPoint_left]
    · change rightHalf (right.curve f 0) =
        seriesPoint left right (seriesRight (L.src f))
      rw [right.curve_zero, seriesPoint_right]
  curve_one := by
    rintro (e | f)
    · change leftHalf (left.curve e 1) =
        seriesPoint left right (seriesLeft (K.dst e))
      rw [left.curve_one, seriesPoint_left]
    · change rightHalf (right.curve f 1) =
        seriesPoint left right (seriesRight (L.dst f))
      rw [right.curve_one, seriesPoint_right]
  curve_inside := by
    rintro (e | f) t ht
    · have hi := leftHalf_open (left.curve_inside e t ht)
      change 0 < ((leftHalf (left.curve e t)).1 : ℝ) ∧
        ((leftHalf (left.curve e t)).1 : ℝ) < 1
      exact ⟨hi.1, by linarith [hi.2]⟩
    · have hi := rightHalf_open (right.curve_inside f t ht)
      change 0 < ((rightHalf (right.curve f t)).1 : ℝ) ∧
        ((rightHalf (right.curve f t)).1 : ℝ) < 1
      exact ⟨by linarith [hi.1], hi.2⟩
  interior_injective := by
    rintro (e | e) (f | f) s t hs ht h
    · have hp := leftHalf_injective h
      obtain ⟨hef, hst⟩ := left.interior_injective e f s t hs ht hp
      exact ⟨congrArg Sum.inl hef, hst⟩
    · exact (leftHalf_ne_rightHalf_of_left_inside
        (left.curve_inside e s hs) h).elim
    · exact (leftHalf_ne_rightHalf_of_right_inside
        (right.curve_inside e s hs) h.symm).elim
    · have hp := rightHalf_injective h
      obtain ⟨hef, hst⟩ := right.interior_injective e f s t hs ht hp
      exact ⟨congrArg Sum.inr hef, hst⟩
  interior_avoids := by
    rintro (e | e) t ht (b | (p | (a | a))) h
    · cases b
      · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
        have hi := leftHalf_open (left.curve_inside e t ht)
        change ((leftHalf (left.curve e t)).1 : ℝ) = (0 : ℝ) at hx
        linarith [hi.1]
      · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
        have hi := leftHalf_open (left.curve_inside e t ht)
        change ((leftHalf (left.curve e t)).1 : ℝ) = (1 : ℝ) at hx
        linarith [hi.2]
    · cases p
      have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := leftHalf_open (left.curve_inside e t ht)
      change ((leftHalf (left.curve e t)).1 : ℝ) = (1 / 2 : ℝ) at hx
      linarith [hi.2]
    · exact left.interior_avoids e t ht (.inr a)
        (leftHalf_injective h)
    · exact leftHalf_ne_rightHalf_of_left_inside
        (left.curve_inside e t ht) h
    · cases b
      · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
        have hi := rightHalf_open (right.curve_inside e t ht)
        change ((rightHalf (right.curve e t)).1 : ℝ) = (0 : ℝ) at hx
        linarith [hi.1]
      · have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
        have hi := rightHalf_open (right.curve_inside e t ht)
        change ((rightHalf (right.curve e t)).1 : ℝ) = (1 : ℝ) at hx
        linarith [hi.2]
    · cases p
      have hx := congrArg (fun z : I × I => (z.1 : ℝ)) h
      have hi := rightHalf_open (right.curve_inside e t ht)
      change ((rightHalf (right.curve e t)).1 : ℝ) = (1 / 2 : ℝ) at hx
      linarith [hi.1]
    · exact leftHalf_ne_rightHalf_of_right_inside
        (right.curve_inside e t ht) h.symm
    · exact right.interior_avoids e t ht (.inr a)
        (rightHalf_injective h)

/-- Series composition preserves actual outer-cofacial two-terminal gadgets
for arbitrary finite internal vertex and edge types. -/
theorem PlanarEdgeGadget.series
    {A B E F : Type*} [Finite A] [Finite B] [Finite E] [Finite F]
    {K : TwoTerminal A E} {L : TwoTerminal B F}
    (hK : PlanarEdgeGadget K) (hL : PlanarEdgeGadget L) :
    PlanarEdgeGadget (K.series L) := by
  obtain ⟨left⟩ := hK.exists_stripDrawing
  obtain ⟨right⟩ := hL.exists_stripDrawing
  exact (left.series right).planarEdgeGadget

end PlanarHom.TwoTerminal
