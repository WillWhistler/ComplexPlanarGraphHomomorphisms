module

public import PlanarHom.PlanarGadgetInsertion
public import Mathlib.Tactic

/-!
# Parallel composition of outer-cofacial two-terminal gadgets

Two strip drawings can share their terminal points while occupying
disjoint lanes in the open unit square. The vertical coordinate is
multiplied by `x(1-x)`, so both lanes meet the horizontal axis only at
the two terminal endpoints. This constructs an actual strip drawing
for the parallel gadget, retaining its outer-face certificate.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

open unitInterval
open MultiGraph

def laneBump (x : I) : ℝ :=
  (x : ℝ) * (1 - (x : ℝ))

theorem laneBump_nonneg (x : I) :
    0 ≤ laneBump x := by
  have hx := x.property
  dsimp [laneBump]
  exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

theorem laneBump_le_quarter (x : I) :
    laneBump x ≤ 1 / 4 := by
  dsimp [laneBump]
  nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]

private theorem laneBump_pos {x : I} (hx : Inside x) :
    0 < laneBump x := by
  dsimp [laneBump]
  exact mul_pos hx.1 (sub_pos.mpr hx.2)

def laneWeight (upper : Bool) (y : I) : ℝ :=
  if upper then 3 + (y : ℝ) else 1 + (y : ℝ)

theorem laneWeight_bounds (upper : Bool) (y : I) :
    0 ≤ laneWeight upper y ∧ laneWeight upper y ≤ 4 := by
  rcases y.property with ⟨hy0, hy1⟩
  cases upper <;> simp only [laneWeight, Bool.false_eq_true,
    ↓reduceIte] <;> constructor <;> linarith

/-- Both lanes have the same terminal points. Interior x-coordinates
separate the lanes by a strict vertical gap. -/
def lanePoint (upper : Bool) (p : I × I) : I × I :=
  (p.1, ⟨laneBump p.1 * laneWeight upper p.2, by
    have hb0 := laneBump_nonneg p.1
    have hb1 := laneBump_le_quarter p.1
    obtain ⟨hw0, hw1⟩ := laneWeight_bounds upper p.2
    constructor
    · exact mul_nonneg hb0 hw0
    · nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hw1)]⟩)

@[simp] theorem lanePoint_first (upper : Bool)
    (p : I × I) : (lanePoint upper p).1 = p.1 := rfl

@[simp] theorem lanePoint_left (upper : Bool) :
    lanePoint upper (0, 0) = (0, 0) := by
  ext <;> simp [lanePoint, laneBump]

@[simp] theorem lanePoint_right (upper : Bool) :
    lanePoint upper (1, 0) = (1, 0) := by
  ext <;> simp [lanePoint, laneBump]

theorem lanePoint_injective_of_inside (upper : Bool)
    {p q : I × I} (hp : Inside p.1)
    (h : lanePoint upper p = lanePoint upper q) : p = q := by
  have hx : p.1 = q.1 := by
    simpa only [lanePoint_first] using
      congrArg (fun z : I × I => z.1) h
  have hy : laneBump p.1 * laneWeight upper p.2 =
      laneBump q.1 * laneWeight upper q.2 := by
    exact congrArg (fun z : I × I => (z.2 : ℝ)) h
  rw [← hx] at hy
  have hw : laneWeight upper p.2 = laneWeight upper q.2 :=
    (mul_left_cancel₀ (ne_of_gt (laneBump_pos hp))) hy
  have hsecond : p.2 = q.2 := by
    apply Subtype.ext
    cases upper <;> dsimp [laneWeight] at hw <;> linarith
  exact Prod.ext hx hsecond

theorem lanePoint_disjoint_of_inside
    {p q : I × I} (hp : Inside p.1) :
    lanePoint false p ≠ lanePoint true q := by
  intro h
  have hx : p.1 = q.1 := by
    simpa only [lanePoint_first] using
      congrArg (fun z : I × I => z.1) h
  have hy : laneBump p.1 * (1 + (p.2 : ℝ)) =
      laneBump q.1 * (3 + (q.2 : ℝ)) := by
    simpa [lanePoint, laneWeight] using
      congrArg (fun z : I × I => (z.2 : ℝ)) h
  rw [← hx] at hy
  have hb := laneBump_pos hp
  have hgap : 0 < 2 + (q.2 : ℝ) - (p.2 : ℝ) := by
    have hp1 := p.2.property.2
    have hq0 := q.2.property.1
    linarith
  nlinarith [mul_pos hb hgap]

theorem lanePoint_ne_left_of_inside (upper : Bool)
    {p : I × I} (hp : Inside p.1) :
    lanePoint upper p ≠ (0, 0) := by
  intro h
  have hx := congrArg (fun z : I × I => z.1) h
  have hzero : p.1 = (0 : I) := by simpa using hx
  exact (ne_of_gt hp.1) (congrArg (fun z : I => (z : ℝ)) hzero)

theorem lanePoint_ne_right_of_inside (upper : Bool)
    {p : I × I} (hp : Inside p.1) :
    lanePoint upper p ≠ (1, 0) := by
  intro h
  have hx := congrArg (fun z : I × I => z.1) h
  have hone : p.1 = (1 : I) := by simpa using hx
  exact (ne_of_lt hp.2) (congrArg (fun z : I => (z : ℝ)) hone)

def laneMap (upper : Bool) : C(I × I, I × I) where
  toFun := lanePoint upper
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst
    · apply Continuous.subtype_mk
      change Continuous (fun p : I × I =>
        laneBump p.1 * laneWeight upper p.2)
      cases upper <;> simp only [laneBump, laneWeight,
        Bool.false_eq_true, ↓reduceIte] <;> fun_prop

def parallelPoint
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L) :
    Bool ⊕ (A ⊕ B) → I × I
  | .inl b => lanePoint false (left.point (.inl b))
  | .inr (.inl i) => lanePoint false (left.point (.inr i))
  | .inr (.inr j) => lanePoint true (right.point (.inr j))

theorem parallelPoint_left
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L)
    (v : Bool ⊕ A) :
    parallelPoint left right (parallelLeft v) =
      lanePoint false (left.point v) := by
  cases v <;> rfl

theorem parallelPoint_right
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L)
    (v : Bool ⊕ B) :
    parallelPoint left right (parallelRight v) =
      lanePoint true (right.point v) := by
  rcases v with b | j
  · cases b
    · simp [parallelPoint, parallelRight, left.left, right.left]
    · simp [parallelPoint, parallelRight, left.right, right.right]
  · rfl

/-- Two finite strip gadgets occupy disjoint lanes in the same unit
square and retain the shared, outer-cofacial terminal pair. -/
def StripDrawing.parallel
    {A B E F : Type*} {K : TwoTerminal A E} {L : TwoTerminal B F}
    (left : StripDrawing K) (right : StripDrawing L) :
    StripDrawing (K.parallel L) where
  point := parallelPoint left right
  point_injective := by
    intro a b h
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    · cases a <;> cases b <;>
        simp [parallelPoint, left.left, left.right] at h ⊢
    · cases a
      · have hleft := lanePoint_ne_left_of_inside false (left.internal_inside b)
        simp [parallelPoint, left.left] at h
        exact (hleft h.symm).elim
      · have hright := lanePoint_ne_right_of_inside false (left.internal_inside b)
        simp [parallelPoint, left.right] at h
        exact (hright h.symm).elim
    · cases a
      · have hleft := lanePoint_ne_left_of_inside true (right.internal_inside b)
        simp [parallelPoint, left.left] at h
        exact (hleft h.symm).elim
      · have hright := lanePoint_ne_right_of_inside true (right.internal_inside b)
        simp [parallelPoint, left.right] at h
        exact (hright h.symm).elim
    · cases b
      · have hleft := lanePoint_ne_left_of_inside false (left.internal_inside a)
        simp [parallelPoint, left.left] at h
        exact (hleft h).elim
      · have hright := lanePoint_ne_right_of_inside false (left.internal_inside a)
        simp [parallelPoint, left.right] at h
        exact (hright h).elim
    · have hp := lanePoint_injective_of_inside false
        (left.internal_inside a) h
      have hab : a = b := Sum.inr.inj (left.point_injective hp)
      exact congrArg (fun v : A => (Sum.inr (Sum.inl v) : Bool ⊕ (A ⊕ B))) hab
    · exact (lanePoint_disjoint_of_inside
        (left.internal_inside a) h).elim
    · cases b
      · have hleft := lanePoint_ne_left_of_inside true (right.internal_inside a)
        simp [parallelPoint, left.left] at h
        exact (hleft h).elim
      · have hright := lanePoint_ne_right_of_inside true (right.internal_inside a)
        simp [parallelPoint, left.right] at h
        exact (hright h).elim
    · exact (lanePoint_disjoint_of_inside
        (left.internal_inside b) h.symm).elim
    · have hp := lanePoint_injective_of_inside true
        (right.internal_inside a) h
      have hab : a = b := Sum.inr.inj (right.point_injective hp)
      exact congrArg (fun v : B => (Sum.inr (Sum.inr v) : Bool ⊕ (A ⊕ B))) hab
  left := by simp [parallelPoint, left.left]
  right := by simp [parallelPoint, left.right]
  internal_inside := by
    intro w
    rcases w with i | j
    · simpa [parallelPoint] using left.internal_inside i
    · simpa [parallelPoint] using right.internal_inside j
  curve := Sum.elim
    (fun e => (laneMap false).comp (left.curve e))
    (fun f => (laneMap true).comp (right.curve f))
  curve_zero := by
    rintro (e | f)
    · change lanePoint false (left.curve e 0) =
        parallelPoint left right (parallelLeft (K.src e))
      rw [left.curve_zero, parallelPoint_left]
    · change lanePoint true (right.curve f 0) =
        parallelPoint left right (parallelRight (L.src f))
      rw [right.curve_zero, parallelPoint_right]
  curve_one := by
    rintro (e | f)
    · change lanePoint false (left.curve e 1) =
        parallelPoint left right (parallelLeft (K.dst e))
      rw [left.curve_one, parallelPoint_left]
    · change lanePoint true (right.curve f 1) =
        parallelPoint left right (parallelRight (L.dst f))
      rw [right.curve_one, parallelPoint_right]
  curve_inside := by
    rintro (e | f) t ht
    · change Inside (lanePoint false (left.curve e t)).1
      simpa only [lanePoint_first] using left.curve_inside e t ht
    · change Inside (lanePoint true (right.curve f t)).1
      simpa only [lanePoint_first] using right.curve_inside f t ht
  interior_injective := by
    rintro (e | e) (f | f) s t hs ht h
    · have hp := lanePoint_injective_of_inside false
        (left.curve_inside e s hs) h
      obtain ⟨hef, hst⟩ := left.interior_injective e f s t hs ht hp
      exact ⟨congrArg Sum.inl hef, hst⟩
    · exact (lanePoint_disjoint_of_inside
        (left.curve_inside e s hs) h).elim
    · exact (lanePoint_disjoint_of_inside
        (left.curve_inside f t ht) h.symm).elim
    · have hp := lanePoint_injective_of_inside true
        (right.curve_inside e s hs) h
      obtain ⟨hef, hst⟩ := right.interior_injective e f s t hs ht hp
      exact ⟨congrArg Sum.inr hef, hst⟩
  interior_avoids := by
    rintro (e | e) t ht (b | (v | v)) h
    · cases b
      · change lanePoint false (left.curve e t) =
          parallelPoint left right (.inl false) at h
        exact lanePoint_ne_left_of_inside false
          (left.curve_inside e t ht)
          (by simpa [parallelPoint, left.left] using h)
      · change lanePoint false (left.curve e t) =
          parallelPoint left right (.inl true) at h
        exact lanePoint_ne_right_of_inside false
          (left.curve_inside e t ht)
          (by simpa [parallelPoint, left.right] using h)
    · exact left.interior_avoids e t ht (.inr v)
        (lanePoint_injective_of_inside false
          (left.curve_inside e t ht) h)
    · exact lanePoint_disjoint_of_inside
        (left.curve_inside e t ht) h
    · cases b
      · change lanePoint true (right.curve e t) =
          parallelPoint left right (.inl false) at h
        exact lanePoint_ne_left_of_inside true
          (right.curve_inside e t ht)
          (by simpa [parallelPoint, left.left] using h)
      · change lanePoint true (right.curve e t) =
          parallelPoint left right (.inl true) at h
        exact lanePoint_ne_right_of_inside true
          (right.curve_inside e t ht)
          (by simpa [parallelPoint, left.right] using h)
    · exact lanePoint_disjoint_of_inside
        (left.internal_inside v) h.symm
    · exact right.interior_avoids e t ht (.inr v)
        (lanePoint_injective_of_inside true
          (right.curve_inside e t ht) h)

/-- Parallel composition preserves the actual outer-cofacial edge
gadget condition for arbitrary finite two-terminal gadgets. -/
theorem PlanarEdgeGadget.parallel
    {A B E F : Type*} [Finite A] [Finite B] [Finite E] [Finite F]
    {K : TwoTerminal A E} {L : TwoTerminal B F}
    (hK : PlanarEdgeGadget K) (hL : PlanarEdgeGadget L) :
    PlanarEdgeGadget (K.parallel L) := by
  obtain ⟨left⟩ := hK.exists_stripDrawing
  obtain ⟨right⟩ := hL.exists_stripDrawing
  exact (left.parallel right).planarEdgeGadget

end PlanarHom.TwoTerminal
