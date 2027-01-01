module

public import SymPlGH.Paper.Section15LegsDiagramsExpand

/-!
# A diagram is a gadget

The second half of the proof of Lemma 15.6(a). Every wire and every free leg of a diagram receives
a vertex of its side in the middle; an end of a wire at a copying tensor, at a weight or at the
end of a free leg is replaced by bundles: new vertices of the other side, each joined by `T - 1`
parallel edges to the one vertex and by one edge to the other, as many as the degree of the leg;
and the left leg of an edge tensor becomes an edge. The result is an ordered gadget whose terminals
are the ends of the free legs, carry no weights and have the degrees of the legs, and whose value
is a nonzero multiple of the value of the diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LegShape

open SymPlGH PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.LegRelay
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {T n : ℕ} {word : Fin n → Bool}

/-- The left legs among the free legs. -/
abbrev TermL (word : Fin n → Bool) := {i : Fin n // word i = false}

/-- The right legs among the free legs. -/
abbrev TermR (word : Fin n → Bool) := {i : Fin n // word i = true}

variable (S : LegShape P T word)

/-- The left links: the wires between left legs and the free left legs. -/
abbrev LL := Fin S.leftWireCount ⊕ TermL word

/-- The right links: the wires between right legs and the free right legs. -/
abbrev RL := Fin S.rightWireCount ⊕ TermR word

/-- The vertices of the gadget other than those of the bundles, on the left: the ends of the free
left legs, the copying tensors and the weights of the left side, and the middles of the left
links. -/
abbrev LMain := TermL word ⊕ ((Fin S.leftCopies ⊕ Fin S.leftWeightCount) ⊕ S.LL)

/-- The vertices of the gadget other than those of the bundles, on the right: the ends of the free
right legs, the copying tensors and the weights of the right side, the edges, and the middles of
the right links. -/
abbrev RMain := TermR word ⊕ ((Fin S.rightCopies ⊕ Fin S.rightWeightCount ⊕ Fin S.edges) ⊕ S.RL)

/-- The left vertices of the gadget: the main ones, and the bundles of the ends of right links. -/
abbrev LV := S.LMain ⊕ (S.RL × Bool) × Fin T

/-- The right vertices of the gadget: the main ones, and the bundles of the ends of left links. -/
abbrev RV := S.RMain ⊕ (S.LL × Bool) × Fin T

instance : DecidableEq S.LL := inferInstanceAs (DecidableEq (Fin S.leftWireCount ⊕ TermL word))
instance : DecidableEq S.RL := inferInstanceAs (DecidableEq (Fin S.rightWireCount ⊕ TermR word))
instance : DecidableEq S.LMain :=
  inferInstanceAs (DecidableEq (TermL word ⊕ ((Fin S.leftCopies ⊕ Fin S.leftWeightCount) ⊕ S.LL)))
instance : DecidableEq S.RMain :=
  inferInstanceAs (DecidableEq (TermR word ⊕ ((Fin S.rightCopies ⊕ Fin S.rightWeightCount ⊕ Fin S.edges) ⊕ S.RL)))
instance : DecidableEq S.LV := inferInstanceAs (DecidableEq (S.LMain ⊕ (S.RL × Bool) × Fin T))
instance : DecidableEq S.RV := inferInstanceAs (DecidableEq (S.RMain ⊕ (S.LL × Bool) × Fin T))
instance : Fintype S.LV := inferInstanceAs (Fintype (S.LMain ⊕ (S.RL × Bool) × Fin T))
instance : Fintype S.RV := inferInstanceAs (Fintype (S.RMain ⊕ (S.LL × Bool) × Fin T))

/-- The tensor, or the end of a free leg, at an end of a left link. -/
def leftTarget : S.LL × Bool → S.LeftNode ⊕ TermL word
  | (.inl w, false) => .inl (S.leftWires w).src
  | (.inl w, true) => .inl (S.leftWires w).dst
  | (.inr i, false) => .inl (S.leftFree i)
  | (.inr i, true) => .inr i

/-- The tensor, or the end of a free leg, at an end of a right link. -/
def rightTarget : S.RL × Bool → S.RightNode ⊕ TermR word
  | (.inl w, false) => .inl (S.rightWires w).src
  | (.inl w, true) => .inl (S.rightWires w).dst
  | (.inr i, false) => .inl (S.rightFree i)
  | (.inr i, true) => .inr i

variable (tags : Fin n → Fin T)

/-- The degree of the first end of a left link. -/
def leftTag : S.LL → Fin T
  | .inl w => (S.leftWires w).degree
  | .inr i => tags i.1

/-- The degree of the first end of a right link. -/
def rightTag : S.RL → Fin T
  | .inl w => (S.rightWires w).degree
  | .inr i => tags i.1

/-- The degree of the leg at an end of a link: the second end has the opposite degree. -/
def endDeg (g : Fin T) (b : Bool) : ZMod T := if b then -((g : ℕ) : ZMod T) else ((g : ℕ) : ZMod T)

/-- The number of bundles at an end of a link: a number from `1` to `T` in the class of the degree
of the leg. -/
def relayCount (g : Fin T) (b : Bool) : ℕ := if b then T - g.val else if g.val = 0 then T else g.val

theorem relayCount_pos (g : Fin T) (b : Bool) : 1 ≤ relayCount g b := by
  unfold relayCount
  have := g.isLt
  split_ifs <;> omega

theorem relayCount_le (g : Fin T) (b : Bool) : relayCount g b ≤ T := by
  unfold relayCount
  have := g.isLt
  split_ifs <;> omega

theorem relayCount_cast (g : Fin T) (b : Bool) : ((relayCount g b : ℕ) : ZMod T) = endDeg g b := by
  unfold relayCount endDeg
  have := g.isLt
  cases b
  · by_cases h : g.val = 0
    · simp [h]
    · simp [h]
  · simp only [ite_true]
    rw [Nat.cast_sub g.isLt.le, ZMod.natCast_self, zero_sub]

/-- The vertex of the gadget at the tensor or the end of a free leg at an end of a left link: a
left vertex, or the right vertex of an edge. -/
def leftVertex : S.LeftNode ⊕ TermL word → S.LMain ⊕ S.RMain
  | .inl (.copy i) => .inl (.inr (.inl (.inl i)))
  | .inl (.weight j) => .inl (.inr (.inl (.inr j)))
  | .inl (.edge k) => .inr (.inr (.inl (.inr (.inr k))))
  | .inr i => .inl (.inl i)

/-- The vertex of the gadget at the tensor or the end of a free leg at an end of a right link. -/
def rightVertex : S.RightNode ⊕ TermR word → S.RMain
  | .inl (.copy i) => .inr (.inl (.inl i))
  | .inl (.weight j) => .inr (.inl (.inr (.inl j)))
  | .inl (.edge k) => .inr (.inl (.inr (.inr k)))
  | .inr i => .inl i

/-- The middle of a left link. -/
def leftMid (lk : S.LL) : S.LMain := .inr (.inr lk)

/-- The middle of a right link. -/
def rightMid (lk : S.RL) : S.RMain := .inr (.inr lk)

/-- The left vertex at an end of a left link, if the end is not at an edge; the middle of the
link otherwise. -/
def leftNear (d : S.LL × Bool) : S.LMain := Sum.elim id (fun _ => S.leftMid d.1) (S.leftVertex (S.leftTarget d))

variable (positive : 0 < T)

/-- The right vertex at an end of a left link at an edge; a vertex of a bundle otherwise. -/
def leftFar (d : S.LL × Bool) : S.RV :=
  Sum.elim (fun _ => .inr (d, ⟨0, positive⟩)) Sum.inl (S.leftVertex (S.leftTarget d))

/-- An end of a left link is replaced by bundles unless it is at an edge. -/
def leftRelay (d : S.LL × Bool) : Bool := (S.leftVertex (S.leftTarget d)).isLeft

/-- The numbers of edges of the bundle `j` at an end of a left link: to the vertex at the end, and
to the middle of the link. -/
def leftNearMult (d : S.LL × Bool) (j : Fin T) : ℕ :=
  if S.leftRelay d ∧ j.val < relayCount (S.leftTag tags d.1) d.2 then T - 1 else 0

def leftMidMult (d : S.LL × Bool) (j : Fin T) : ℕ :=
  if S.leftRelay d ∧ j.val < relayCount (S.leftTag tags d.1) d.2 then 1 else T

/-- The numbers of edges of the bundle `j` at an end of a right link. -/
def rightNearMult (d : S.RL × Bool) (j : Fin T) : ℕ :=
  if j.val < relayCount (S.rightTag tags d.1) d.2 then T - 1 else 0

def rightMidMult (d : S.RL × Bool) (j : Fin T) : ℕ :=
  if j.val < relayCount (S.rightTag tags d.1) d.2 then 1 else T

/-- The edges of the gadget at an end of a left link. -/
def leftEndEdges (d : S.LL × Bool) : Multiset (S.LV × S.RV) :=
  (if S.leftRelay d then 0 else 1) • {(Sum.inl (S.leftMid d.1), S.leftFar positive d)} +
    ∑ j : Fin T, (S.leftNearMult tags d j • {(Sum.inl (S.leftNear d), Sum.inr (d, j))} +
      S.leftMidMult tags d j • {(Sum.inl (S.leftMid d.1), Sum.inr (d, j))})

/-- The edges of the gadget at an end of a right link. -/
def rightEndEdges (d : S.RL × Bool) : Multiset (S.LV × S.RV) :=
  ∑ j : Fin T, (S.rightNearMult tags d j • {(Sum.inr (d, j), Sum.inl (S.rightVertex (S.rightTarget d)))} +
    S.rightMidMult tags d j • {(Sum.inr (d, j), Sum.inl (S.rightMid d.1))})

/-- **The edges of the gadget of a diagram.** -/
def gadgetEdges : Multiset (S.LV × S.RV) :=
  (∑ d, S.leftEndEdges tags positive d) + ∑ d, S.rightEndEdges tags d

/-! ### Sums over multisets of edges -/

/-- The sum of a function over a multiset, as an additive map. -/
def msum {α A : Type*} [AddCommMonoid A] (g : α → A) : Multiset α →+ A :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)

theorem msum_apply {α A : Type*} [AddCommMonoid A] (g : α → A) (s : Multiset α) :
    msum g s = (s.map g).sum := rfl

@[simp] theorem msum_nsmul_singleton {α A : Type*} [AddCommMonoid A] (g : α → A) (k : ℕ) (x : α) :
    msum g (k • ({x} : Multiset α)) = k • g x := by
  rw [map_nsmul, msum_apply, Multiset.map_singleton, Multiset.sum_singleton]

theorem sum_fin_lt {A : Type*} [AddCommMonoid A] {T : ℕ} (c : ℕ) (hc : c ≤ T) (x y : A) :
    (∑ j : Fin T, if j.val < c then x else y) = c • x + (T - c) • y := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < c then x else y) T, ← Finset.sum_range_add_sum_Ico _ hc]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi), Finset.sum_const, Finset.card_range]
  · rw [Finset.sum_congr rfl fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), Finset.sum_const,
      Nat.card_Ico]

/-- The degree of the leg at an end of a left link. -/
def leftEndDeg (d : S.LL × Bool) : ZMod T := endDeg (S.leftTag tags d.1) d.2

/-- The degree of the leg at an end of a right link. -/
def rightEndDeg (d : S.RL × Bool) : ZMod T := endDeg (S.rightTag tags d.1) d.2

include positive in
theorem sum_leftNearMult (d : S.LL × Bool) :
    (∑ j, ((S.leftNearMult tags d j : ℕ) : ZMod T)) = if S.leftRelay d then -S.leftEndDeg tags d else 0 := by
  unfold leftNearMult leftEndDeg
  by_cases h : S.leftRelay d = true
  · simp only [h, true_and, ite_true, Nat.cast_ite, Nat.cast_zero]
    rw [sum_fin_lt _ (relayCount_le _ _), smul_zero, add_zero, nsmul_eq_mul, relayCount_cast,
      Nat.cast_sub positive, ZMod.natCast_self, Nat.cast_one]
    ring
  · simp [h]

theorem sum_leftMidMult (d : S.LL × Bool) :
    (∑ j, ((S.leftMidMult tags d j : ℕ) : ZMod T)) = if S.leftRelay d then S.leftEndDeg tags d else 0 := by
  unfold leftMidMult leftEndDeg
  by_cases h : S.leftRelay d = true
  · simp only [h, true_and, ite_true, Nat.cast_ite, Nat.cast_one]
    rw [sum_fin_lt _ (relayCount_le _ _), nsmul_eq_mul, nsmul_eq_mul, relayCount_cast, ZMod.natCast_self]
    ring
  · simp [h]

include positive in
theorem sum_rightNearMult (d : S.RL × Bool) :
    (∑ j, ((S.rightNearMult tags d j : ℕ) : ZMod T)) = -S.rightEndDeg tags d := by
  unfold rightNearMult rightEndDeg
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [sum_fin_lt _ (relayCount_le _ _), smul_zero, add_zero, nsmul_eq_mul, relayCount_cast,
    Nat.cast_sub positive, ZMod.natCast_self, Nat.cast_one]
  ring

theorem sum_rightMidMult (d : S.RL × Bool) :
    (∑ j, ((S.rightMidMult tags d j : ℕ) : ZMod T)) = S.rightEndDeg tags d := by
  unfold rightMidMult rightEndDeg
  simp only [Nat.cast_ite, Nat.cast_one]
  rw [sum_fin_lt _ (relayCount_le _ _), nsmul_eq_mul, nsmul_eq_mul, relayCount_cast, ZMod.natCast_self]
  ring

include positive in
theorem near_add_mid_left (d : S.LL × Bool) (j : Fin T) :
    ((S.leftNearMult tags d j + S.leftMidMult tags d j : ℕ) : ZMod T) = 0 := by
  unfold leftNearMult leftMidMult
  split_ifs
  · rw [Nat.sub_add_cancel positive, ZMod.natCast_self]
  · rw [Nat.zero_add, ZMod.natCast_self]

include positive in
theorem near_add_mid_right (d : S.RL × Bool) (j : Fin T) :
    ((S.rightNearMult tags d j + S.rightMidMult tags d j : ℕ) : ZMod T) = 0 := by
  unfold rightNearMult rightMidMult
  split_ifs
  · rw [Nat.sub_add_cancel positive, ZMod.natCast_self]
  · rw [Nat.zero_add, ZMod.natCast_self]

/-- The number of ends of edges of the gadget at a main left vertex, modulo the period: at the
middle of a link the degrees of its ends that are replaced by bundles and one for an end at an
edge, and at the vertex of an end the opposite of its degree. -/
theorem leftDeg_main (m : S.LMain) :
    msum (fun e : S.LV × S.RV => if e.1 = Sum.inl m then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) =
      ∑ d : S.LL × Bool, ((if S.leftMid d.1 = m then (if S.leftRelay d then S.leftEndDeg tags d else 1) else 0) -
        (if S.leftNear d = m then (if S.leftRelay d then S.leftEndDeg tags d else 0) else 0)) := by
  unfold gadgetEdges
  rw [map_add, map_sum, map_sum]
  have right (d : S.RL × Bool) :
      msum (fun e : S.LV × S.RV => if e.1 = Sum.inl m then (1 : ZMod T) else 0) (S.rightEndEdges tags d) = 0 := by
    unfold rightEndEdges
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by simp
  rw [Finset.sum_congr rfl fun d _ => right d, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold leftEndEdges
  rw [map_add, map_sum]
  simp only [map_add, msum_nsmul_singleton, Sum.inl.injEq, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib]
  have near : (∑ j, if S.leftNear d = m then ((S.leftNearMult tags d j : ℕ) : ZMod T) else 0) =
      if S.leftNear d = m then (if S.leftRelay d then -S.leftEndDeg tags d else 0) else 0 := by
    split_ifs with h1 h2
    · rw [S.sum_leftNearMult tags positive d, ite_eq_left h2]
    · rw [S.sum_leftNearMult tags positive d, ite_eq_right h2]
    · exact Finset.sum_const_zero
  have mid : (∑ j, if S.leftMid d.1 = m then ((S.leftMidMult tags d j : ℕ) : ZMod T) else 0) =
      if S.leftMid d.1 = m then (if S.leftRelay d then S.leftEndDeg tags d else 0) else 0 := by
    split_ifs with h1 h2
    · rw [S.sum_leftMidMult tags d, ite_eq_left h2]
    · rw [S.sum_leftMidMult tags d, ite_eq_right h2]
    · exact Finset.sum_const_zero
  rw [near, mid]
  by_cases h1 : S.leftMid d.1 = m <;> by_cases h2 : S.leftNear d = m <;> by_cases h3 : S.leftRelay d = true <;>
    simp [h1, h2, h3]

include positive in
theorem leftDeg_slot (x : (S.RL × Bool) × Fin T) :
    msum (fun e : S.LV × S.RV => if e.1 = Sum.inr x then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) = 0 := by
  unfold gadgetEdges
  rw [map_add, map_sum, map_sum]
  have left (d : S.LL × Bool) :
      msum (fun e : S.LV × S.RV => if e.1 = Sum.inr x then (1 : ZMod T) else 0) (S.leftEndEdges tags positive d) = 0 := by
    unfold leftEndEdges
    rw [map_add, map_sum, msum_nsmul_singleton]
    simp only [reduceCtorEq, ite_false, smul_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ => by simp
  have right (d : S.RL × Bool) :
      msum (fun e : S.LV × S.RV => if e.1 = Sum.inr x then (1 : ZMod T) else 0) (S.rightEndEdges tags d) = 0 := by
    unfold rightEndEdges
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [map_add, msum_nsmul_singleton, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [← Nat.cast_add]
      exact S.near_add_mid_right tags positive d j
    · simp
  rw [Finset.sum_congr rfl fun d _ => left d, Finset.sum_congr rfl fun d _ => right d]
  simp

include positive in
theorem rightDeg_slot (x : (S.LL × Bool) × Fin T) :
    msum (fun e : S.LV × S.RV => if e.2 = Sum.inr x then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) = 0 := by
  unfold gadgetEdges
  rw [map_add, map_sum, map_sum]
  have left (d : S.LL × Bool) :
      msum (fun e : S.LV × S.RV => if e.2 = Sum.inr x then (1 : ZMod T) else 0) (S.leftEndEdges tags positive d) = 0 := by
    unfold leftEndEdges
    rw [map_add, map_sum]
    have kept : msum (fun e : S.LV × S.RV => if e.2 = Sum.inr x then (1 : ZMod T) else 0)
        ((if S.leftRelay d then 0 else 1) • {(Sum.inl (S.leftMid d.1), S.leftFar positive d)}) = 0 := by
      rw [msum_nsmul_singleton]
      by_cases h : S.leftRelay d = true
      · simp [h]
      · have far : S.leftFar positive d ≠ Sum.inr x := by
          unfold leftFar
          unfold leftRelay at h
          rcases hv : S.leftVertex (S.leftTarget d) with u | u
          · rw [hv] at h
            simp at h
          · simp
        simp [far]
    rw [kept, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [map_add, msum_nsmul_singleton, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [← Nat.cast_add]
      exact S.near_add_mid_left tags positive d j
    · simp
  have right (d : S.RL × Bool) :
      msum (fun e : S.LV × S.RV => if e.2 = Sum.inr x then (1 : ZMod T) else 0) (S.rightEndEdges tags d) = 0 := by
    unfold rightEndEdges
    rw [map_sum]
    simp
  rw [Finset.sum_congr rfl fun d _ => left d, Finset.sum_congr rfl fun d _ => right d]
  simp

/-- The number of ends of edges of the gadget at a main right vertex, modulo the period. -/
theorem rightDeg_main (m : S.RMain) :
    msum (fun e : S.LV × S.RV => if e.2 = Sum.inl m then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) =
      (∑ d : S.LL × Bool, if S.leftVertex (S.leftTarget d) = Sum.inr m then (1 : ZMod T) else 0) +
      ∑ d : S.RL × Bool, ((if S.rightMid d.1 = m then S.rightEndDeg tags d else 0) -
        (if S.rightVertex (S.rightTarget d) = m then S.rightEndDeg tags d else 0)) := by
  unfold gadgetEdges
  rw [map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    unfold leftEndEdges
    rw [map_add, map_sum]
    have slots : (∑ j, msum (fun e : S.LV × S.RV => if e.2 = Sum.inl m then (1 : ZMod T) else 0)
        (S.leftNearMult tags d j • {(Sum.inl (S.leftNear d), Sum.inr (d, j))} +
          S.leftMidMult tags d j • {(Sum.inl (S.leftMid d.1), Sum.inr (d, j))})) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [slots, add_zero, msum_nsmul_singleton]
    unfold leftFar leftRelay
    rcases S.leftVertex (S.leftTarget d) with u | u
    · simp
    · simp
  · refine Finset.sum_congr rfl fun d _ => ?_
    unfold rightEndEdges
    rw [map_sum]
    simp only [map_add, msum_nsmul_singleton, Sum.inl.injEq, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_add_distrib]
    have near : (∑ j, if S.rightVertex (S.rightTarget d) = m then ((S.rightNearMult tags d j : ℕ) : ZMod T) else 0) =
        if S.rightVertex (S.rightTarget d) = m then -S.rightEndDeg tags d else 0 := by
      split_ifs with h1
      · exact S.sum_rightNearMult tags positive d
      · exact Finset.sum_const_zero
    have mid : (∑ j, if S.rightMid d.1 = m then ((S.rightMidMult tags d j : ℕ) : ZMod T) else 0) =
        if S.rightMid d.1 = m then S.rightEndDeg tags d else 0 := by
      split_ifs with h1
      · exact S.sum_rightMidMult tags d
      · exact Finset.sum_const_zero
    rw [near, mid]
    by_cases h1 : S.rightMid d.1 = m <;> by_cases h2 : S.rightVertex (S.rightTarget d) = m <;> simp [h1, h2]

/-! ### The legs of a diagram, by the ends of its links -/

/-- The tensor at an end of a left link, if the end is not the end of a free leg. -/
def leftNodeOf : S.LeftNode ⊕ TermL word → Option S.Node := Sum.elim (fun u => some u.toNode) (fun _ => none)

/-- The tensor at an end of a right link, if the end is not the end of a free leg. -/
def rightNodeOf : S.RightNode ⊕ TermR word → Option S.Node := Sum.elim (fun u => some u.toNode) (fun _ => none)

/-- A sum over the legs at a tensor is a sum over the ends of the links at it. -/
theorem legs_map_sum {A : Type*} [AddCommMonoid A] (g : Bool × ZMod T → A) (v : S.Node) :
    ((S.legs tags v).map g).sum =
      (∑ d : S.LL × Bool, if S.leftNodeOf (S.leftTarget d) = some v then g (false, S.leftEndDeg tags d) else 0) +
      ∑ d : S.RL × Bool, if S.rightNodeOf (S.rightTarget d) = some v then g (true, S.rightEndDeg tags d) else 0 := by
  simp only [legs, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, leftTarget, rightTarget, leftNodeOf,
    rightNodeOf, leftEndDeg, rightEndDeg, leftTag, rightTag, endDeg, Sum.elim_inl, Sum.elim_inr, Option.some.injEq,
    reduceCtorEq, ite_false, ite_true, Bool.false_eq_true, add_zero, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter]
  simp only [Finset.sum_map_val, Finset.sum_const_zero, add_zero]
  abel

theorem near_relay_ite (d : S.LL × Bool) (m : S.LMain) (x : ZMod T) :
    (if S.leftNear d = m then (if S.leftRelay d then x else 0) else 0) =
      if S.leftVertex (S.leftTarget d) = Sum.inl m then x else 0 := by
  unfold leftNear leftRelay
  rcases S.leftVertex (S.leftTarget d) with u | u <;> simp

theorem leftVertex_copy (t : S.LeftNode ⊕ TermL word) (i : Fin S.leftCopies) :
    S.leftVertex t = Sum.inl (.inr (.inl (.inl i))) ↔ S.leftNodeOf t = some (.leftCopy i) := by
  rcases t with (u | u | u) | t <;> simp [leftVertex, leftNodeOf, LeftLegNode.toNode]

theorem leftVertex_weight (t : S.LeftNode ⊕ TermL word) (j : Fin S.leftWeightCount) :
    S.leftVertex t = Sum.inl (.inr (.inl (.inr j))) ↔ S.leftNodeOf t = some (.leftWeight j) := by
  rcases t with (u | u | u) | t <;> simp [leftVertex, leftNodeOf, LeftLegNode.toNode]

theorem leftVertex_edge (t : S.LeftNode ⊕ TermL word) (k : Fin S.edges) :
    S.leftVertex t = Sum.inr (.inr (.inl (.inr (.inr k)))) ↔ S.leftNodeOf t = some (.edge k) := by
  rcases t with (u | u | u) | t <;> simp [leftVertex, leftNodeOf, LeftLegNode.toNode]

theorem leftVertex_term (t : S.LeftNode ⊕ TermL word) (i : TermL word) :
    S.leftVertex t = Sum.inl (.inl i) ↔ t = .inr i := by
  rcases t with (u | u | u) | t <;> simp [leftVertex]

theorem leftVertex_ne_mid (t : S.LeftNode ⊕ TermL word) (lk : S.LL) :
    S.leftVertex t ≠ Sum.inl (S.leftMid lk) := by
  rcases t with (u | u | u) | t <;> simp [leftVertex, leftMid]

theorem leftVertex_inr (t : S.LeftNode ⊕ TermL word) (m : S.RMain) (h : S.leftVertex t = Sum.inr m) :
    ∃ k, m = .inr (.inl (.inr (.inr k))) := by
  rcases t with (u | u | u) | t <;> simp [leftVertex] at h
  exact ⟨u, h.symm⟩

theorem rightVertex_copy (t : S.RightNode ⊕ TermR word) (i : Fin S.rightCopies) :
    S.rightVertex t = .inr (.inl (.inl i)) ↔ S.rightNodeOf t = some (.rightCopy i) := by
  rcases t with (u | u | u) | t <;> simp [rightVertex, rightNodeOf, RightLegNode.toNode]

theorem rightVertex_weight (t : S.RightNode ⊕ TermR word) (j : Fin S.rightWeightCount) :
    S.rightVertex t = .inr (.inl (.inr (.inl j))) ↔ S.rightNodeOf t = some (.rightWeight j) := by
  rcases t with (u | u | u) | t <;> simp [rightVertex, rightNodeOf, RightLegNode.toNode]

theorem rightVertex_edge (t : S.RightNode ⊕ TermR word) (k : Fin S.edges) :
    S.rightVertex t = .inr (.inl (.inr (.inr k))) ↔ S.rightNodeOf t = some (.edge k) := by
  rcases t with (u | u | u) | t <;> simp [rightVertex, rightNodeOf, RightLegNode.toNode]

theorem rightVertex_term (t : S.RightNode ⊕ TermR word) (i : TermR word) :
    S.rightVertex t = .inl i ↔ t = .inr i := by
  rcases t with (u | u | u) | t <;> simp [rightVertex]

theorem rightVertex_ne_mid (t : S.RightNode ⊕ TermR word) (lk : S.RL) : S.rightVertex t ≠ S.rightMid lk := by
  rcases t with (u | u | u) | t <;> simp [rightVertex, rightMid]

theorem leftNodeOf_ne_rightCopy (t : S.LeftNode ⊕ TermL word) (i : Fin S.rightCopies) :
    S.leftNodeOf t ≠ some (.rightCopy i) := by
  rcases t with (u | u | u) | t <;> simp [leftNodeOf, LeftLegNode.toNode]

theorem leftNodeOf_ne_rightWeight (t : S.LeftNode ⊕ TermL word) (i : Fin S.rightWeightCount) :
    S.leftNodeOf t ≠ some (.rightWeight i) := by
  rcases t with (u | u | u) | t <;> simp [leftNodeOf, LeftLegNode.toNode]

theorem rightNodeOf_ne_leftCopy (t : S.RightNode ⊕ TermR word) (i : Fin S.leftCopies) :
    S.rightNodeOf t ≠ some (.leftCopy i) := by
  rcases t with (u | u | u) | t <;> simp [rightNodeOf, RightLegNode.toNode]

theorem rightNodeOf_ne_leftWeight (t : S.RightNode ⊕ TermR word) (i : Fin S.leftWeightCount) :
    S.rightNodeOf t ≠ some (.leftWeight i) := by
  rcases t with (u | u | u) | t <;> simp [rightNodeOf, RightLegNode.toNode]

theorem sum_ends_mid {A : Type*} [AddCommMonoid A] {Lk : Type} [Fintype Lk] [DecidableEq Lk] (lk : Lk)
    (f : Lk × Bool → A) :
    (∑ d : Lk × Bool, if d.1 = lk then f d else 0) = f (lk, true) + f (lk, false) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single lk]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ lk) h

theorem endDeg_add (g : Fin T) : endDeg g true + endDeg g false = 0 := by
  simp [endDeg]

/-- The left leg of an edge has the degree one. -/
theorem leftEndDeg_of_edge (legal : ∀ v, S.Legal tags v) (d : S.LL × Bool) (k : Fin S.edges)
    (h : S.leftNodeOf (S.leftTarget d) = some (.edge k)) : S.leftEndDeg tags d = 1 := by
  have key := S.legs_map_sum tags (fun p => ({p} : Multiset (Bool × ZMod T))) (.edge k)
  rw [Multiset.sum_map_singleton] at key
  have mem : (false, S.leftEndDeg tags d) ∈ S.legs tags (.edge k) := by
    rw [key, Multiset.mem_add]
    refine Or.inl (Multiset.mem_sum.mpr ⟨d, Finset.mem_univ d, ?_⟩)
    rw [ite_eq_left h]
    exact Multiset.mem_singleton_self _
  have legs : S.legs tags (.edge k) = {(false, 1), (true, 1)} := legal (.edge k)
  rw [legs] at mem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq,
    Bool.false_eq_true, false_and, or_false, true_and] at mem
  exact mem

theorem leftRelay_eq_false (d : S.LL × Bool) (h : S.leftRelay d = false) :
    ∃ k, S.leftNodeOf (S.leftTarget d) = some (.edge k) := by
  unfold leftRelay at h
  rcases hv : S.leftVertex (S.leftTarget d) with u | u
  · rw [hv] at h
    simp at h
  · obtain ⟨k, rfl⟩ := S.leftVertex_inr _ _ hv
    exact ⟨k, (S.leftVertex_edge _ k).mp hv⟩

/-- The contribution of an end of a left link to its middle: the degree of its leg. -/
theorem leftMid_contribution (legal : ∀ v, S.Legal tags v) (d : S.LL × Bool) :
    (if S.leftRelay d then S.leftEndDeg tags d else 1) = S.leftEndDeg tags d := by
  by_cases h : S.leftRelay d = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := S.leftRelay_eq_false d (by simpa using h)
    exact (S.leftEndDeg_of_edge tags legal d k hk).symm

/-! ### The degrees of the vertices of the gadget -/

theorem leftDeg_node (m : S.LMain) (v : S.Node) (hmid : ∀ lk, S.leftMid lk ≠ m)
    (hv : ∀ t, S.leftVertex t = Sum.inl m ↔ S.leftNodeOf t = some v) (hr : ∀ t, S.rightNodeOf t ≠ some v) :
    msum (fun e : S.LV × S.RV => if e.1 = Sum.inl m then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) =
      -((S.legs tags v).map Prod.snd).sum := by
  rw [S.leftDeg_main tags positive m, S.legs_map_sum tags Prod.snd v,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (S.RL × Bool))) fun d _ => ite_eq_right (hr _), add_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ite_eq_right (hmid d.1), zero_sub, S.near_relay_ite]
  exact congrArg Neg.neg (if_congr (hv _) rfl rfl)

theorem leftDeg_mid (legal : ∀ v, S.Legal tags v) (lk : S.LL) :
    msum (fun e : S.LV × S.RV => if e.1 = Sum.inl (S.leftMid lk) then (1 : ZMod T) else 0)
      (S.gadgetEdges tags positive) = 0 := by
  rw [S.leftDeg_main tags positive, Finset.sum_sub_distrib]
  have second : (∑ d : S.LL × Bool, if S.leftNear d = S.leftMid lk then
      (if S.leftRelay d then S.leftEndDeg tags d else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun d _ => by
      rw [S.near_relay_ite]
      exact ite_eq_right (S.leftVertex_ne_mid _ lk)
  have first : (∑ d : S.LL × Bool, if S.leftMid d.1 = S.leftMid lk then
      (if S.leftRelay d then S.leftEndDeg tags d else 1) else 0) =
      ∑ d : S.LL × Bool, if d.1 = lk then S.leftEndDeg tags d else 0 :=
    Finset.sum_congr rfl fun d _ => by
      rw [S.leftMid_contribution tags legal d]
      exact if_congr (by simp [leftMid]) rfl rfl
  rw [first, second, sub_zero, sum_ends_mid]
  exact endDeg_add _

theorem leftTarget_eq_term (d : S.LL × Bool) (t : TermL word) : S.leftTarget d = .inr t ↔ d = (.inr t, true) := by
  rcases d with ⟨w | i, _ | _⟩ <;> simp [leftTarget]

theorem rightTarget_eq_term (d : S.RL × Bool) (t : TermR word) : S.rightTarget d = .inr t ↔ d = (.inr t, true) := by
  rcases d with ⟨w | i, _ | _⟩ <;> simp [rightTarget]

theorem leftDeg_term (t : TermL word) :
    msum (fun e : S.LV × S.RV => if e.1 = Sum.inl (Sum.inl t) then (1 : ZMod T) else 0)
      (S.gadgetEdges tags positive) = ((tags t.1 : ℕ) : ZMod T) := by
  rw [S.leftDeg_main tags positive]
  have each (d : S.LL × Bool) :
      ((if S.leftMid d.1 = Sum.inl t then (if S.leftRelay d then S.leftEndDeg tags d else 1) else 0) -
        (if S.leftNear d = Sum.inl t then (if S.leftRelay d then S.leftEndDeg tags d else 0) else 0)) =
      if d = (.inr t, true) then -S.leftEndDeg tags d else 0 := by
    rw [ite_eq_right (by simp [leftMid]), zero_sub, S.near_relay_ite,
      if_congr ((S.leftVertex_term _ t).trans (S.leftTarget_eq_term d t)) rfl rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun d _ => each d, Finset.sum_ite_eq' Finset.univ]
  simp [leftEndDeg, leftTag, endDeg]

theorem rightDeg_node (m : S.RMain) (v : S.Node) (hmid : ∀ lk, S.rightMid lk ≠ m)
    (hv : ∀ t, S.rightVertex t = m ↔ S.rightNodeOf t = some v) (hl : ∀ t, S.leftVertex t ≠ Sum.inr m)
    (hl' : ∀ t, S.leftNodeOf t ≠ some v) :
    msum (fun e : S.LV × S.RV => if e.2 = Sum.inl m then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) =
      -((S.legs tags v).map Prod.snd).sum := by
  rw [S.rightDeg_main tags positive m, S.legs_map_sum tags Prod.snd v,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (S.LL × Bool))) fun d _ => ite_eq_right (hl' _),
    Finset.sum_eq_zero (s := (Finset.univ : Finset (S.LL × Bool))) fun d _ => ite_eq_right (hl _),
    zero_add, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ite_eq_right (hmid d.1), zero_sub]
  exact congrArg Neg.neg (if_congr (hv _) rfl rfl)

theorem rightDeg_mid (lk : S.RL) :
    msum (fun e : S.LV × S.RV => if e.2 = Sum.inl (S.rightMid lk) then (1 : ZMod T) else 0)
      (S.gadgetEdges tags positive) = 0 := by
  rw [S.rightDeg_main tags positive,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (S.LL × Bool))) fun d _ => ite_eq_right fun h => by
      obtain ⟨k, hk⟩ := S.leftVertex_inr _ _ h
      simp [rightMid] at hk, zero_add, Finset.sum_sub_distrib,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (S.RL × Bool)))
      (f := fun d => if S.rightVertex (S.rightTarget d) = S.rightMid lk then S.rightEndDeg tags d else 0)
      fun d _ => ite_eq_right (S.rightVertex_ne_mid _ lk), sub_zero]
  have first : (∑ d : S.RL × Bool, if S.rightMid d.1 = S.rightMid lk then S.rightEndDeg tags d else 0) =
      ∑ d : S.RL × Bool, if d.1 = lk then S.rightEndDeg tags d else 0 :=
    Finset.sum_congr rfl fun d _ => if_congr (by simp [rightMid]) rfl rfl
  rw [first, sum_ends_mid]
  exact endDeg_add _

theorem rightDeg_term (t : TermR word) :
    msum (fun e : S.LV × S.RV => if e.2 = Sum.inl (Sum.inl t) then (1 : ZMod T) else 0)
      (S.gadgetEdges tags positive) = ((tags t.1 : ℕ) : ZMod T) := by
  rw [S.rightDeg_main tags positive,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (S.LL × Bool))) fun d _ => ite_eq_right fun h => by
      obtain ⟨k, hk⟩ := S.leftVertex_inr _ _ h
      simp at hk, zero_add]
  have each (d : S.RL × Bool) :
      ((if S.rightMid d.1 = Sum.inl t then S.rightEndDeg tags d else 0) -
        (if S.rightVertex (S.rightTarget d) = Sum.inl t then S.rightEndDeg tags d else 0)) =
      if d = (.inr t, true) then -S.rightEndDeg tags d else 0 := by
    rw [ite_eq_right (by simp [rightMid]), zero_sub,
      if_congr ((S.rightVertex_term _ t).trans (S.rightTarget_eq_term d t)) rfl rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun d _ => each d, Finset.sum_ite_eq' Finset.univ]
  simp [rightEndDeg, rightTag, endDeg]

theorem rightDeg_edge (legal : ∀ v, S.Legal tags v) (k : Fin S.edges) :
    msum (fun e : S.LV × S.RV => if e.2 = Sum.inl (.inr (.inl (.inr (.inr k)))) then (1 : ZMod T) else 0)
      (S.gadgetEdges tags positive) = 0 := by
  have key := S.legs_map_sum tags (fun p : Bool × ZMod T => if p.1 then -p.2 else 1) (.edge k)
  have legs : S.legs tags (.edge k) = {(false, 1), (true, 1)} := legal (.edge k)
  rw [legs] at key
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Bool.false_eq_true, ite_false, ite_true, add_neg_cancel] at key
  refine (S.rightDeg_main tags positive _).trans (Eq.trans ?_ key.symm)
  rw [Finset.sum_sub_distrib]
  have mids : (∑ d : S.RL × Bool, if S.rightMid d.1 = (.inr (.inl (.inr (.inr k))) : S.RMain) then
      S.rightEndDeg tags d else 0) = 0 :=
    Finset.sum_eq_zero fun d _ => ite_eq_right (by simp [rightMid])
  rw [mids, zero_sub, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun d _ => if_congr (S.leftVertex_edge _ k) rfl rfl
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [if_congr (S.rightVertex_edge _ k) rfl rfl]
    split_ifs <;> simp

/-! ### The weights and the terminals of the gadget -/

/-- The weights at the left vertices of the gadget: the weights of the diagram. -/
def gadgetLeftMarks : S.LV → List (Fin P.leftFields.length × Fin T)
  | .inl (.inr (.inl (.inr j))) => [S.leftWeights j]
  | _ => []

/-- The weights at the right vertices of the gadget. -/
def gadgetRightMarks : S.RV → List (Fin P.rightFields.length × Fin T)
  | .inl (.inr (.inl (.inr (.inl j)))) => [S.rightWeights j]
  | _ => []

/-- The terminals of the gadget: the ends of the free legs. -/
def gadgetPort (i : Fin n) : S.LV ⊕ S.RV :=
  if h : word i = false then .inl (.inl (.inl ⟨i, h⟩)) else .inr (.inl (.inl ⟨i, (Bool.not_eq_false _).mp h⟩))

theorem gadgetPort_injective : Function.Injective S.gadgetPort := by
  intro i j h
  by_cases hi : word i = false <;> by_cases hj : word j = false <;> simp [gadgetPort, hi, hj] at h <;> exact h

/-- The terminals of the gadget, in the order of the free legs. -/
def gadgetPorts : Fin n ↪ S.LV ⊕ S.RV := ⟨S.gadgetPort, S.gadgetPort_injective⟩

theorem gadgetPort_typed (i : Fin n) : shoreSide (S.gadgetPorts i) = word i := by
  change shoreSide (S.gadgetPort i) = word i
  by_cases hi : word i = false
  · simp [gadgetPort, hi, shoreSide]
  · simp [gadgetPort, hi, shoreSide, (Bool.not_eq_false _).mp hi]

theorem leftDeg_eq (L : List (S.LV × S.RV)) (hL : (L : Multiset (S.LV × S.RV)) = S.gadgetEdges tags positive)
    (u : S.LV) :
    LegBuild.leftDeg L T u =
      msum (fun e : S.LV × S.RV => if e.1 = u then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) := by
  rw [← hL]
  simp [LegBuild.leftDeg, msum_apply]

theorem rightDeg_eq (L : List (S.LV × S.RV)) (hL : (L : Multiset (S.LV × S.RV)) = S.gadgetEdges tags positive)
    (u : S.RV) :
    LegBuild.rightDeg L T u =
      msum (fun e : S.LV × S.RV => if e.2 = u then (1 : ZMod T) else 0) (S.gadgetEdges tags positive) := by
  rw [← hL]
  simp [LegBuild.rightDeg, msum_apply]

theorem gadget_leftClosed (legal : ∀ v, S.Legal tags v) (L : List (S.LV × S.RV))
    (hL : (L : Multiset (S.LV × S.RV)) = S.gadgetEdges tags positive) (u : S.LV)
    (off : Sum.inl u ∉ Set.range S.gadgetPorts) :
    LegBuild.mass (S.gadgetLeftMarks u) = LegBuild.leftDeg L T u := by
  rw [S.leftDeg_eq tags positive L hL]
  rcases u with (t | ((i | j) | lk)) | x
  · exact absurd ⟨t.1, by simp [gadgetPorts, gadgetPort, t.2]⟩ off
  · rw [S.leftDeg_node tags positive _ (.leftCopy i) (by simp [leftMid]) (fun t => S.leftVertex_copy t i)
      (fun t => S.rightNodeOf_ne_leftCopy t i)]
    have sum : ((S.legs tags (.leftCopy i)).map Prod.snd).sum = 0 := legal (.leftCopy i)
    rw [sum]
    simp [LegBuild.mass, gadgetLeftMarks]
  · rw [S.leftDeg_node tags positive _ (.leftWeight j) (by simp [leftMid]) (fun t => S.leftVertex_weight t j)
      (fun t => S.rightNodeOf_ne_leftWeight t j)]
    have legs : S.legs tags (.leftWeight j) = {(false, -(((S.leftWeights j).2 : ℕ) : ZMod T))} :=
      legal (.leftWeight j)
    rw [legs]
    simp [LegBuild.mass, gadgetLeftMarks]
  · rw [show (Sum.inl (Sum.inr (Sum.inr lk)) : S.LV) = Sum.inl (S.leftMid lk) from rfl,
      S.leftDeg_mid tags positive legal lk]
    simp [LegBuild.mass, gadgetLeftMarks, leftMid]
  · rw [S.leftDeg_slot tags positive x]
    simp [LegBuild.mass, gadgetLeftMarks]

theorem gadget_rightClosed (legal : ∀ v, S.Legal tags v) (L : List (S.LV × S.RV))
    (hL : (L : Multiset (S.LV × S.RV)) = S.gadgetEdges tags positive) (u : S.RV)
    (off : Sum.inr u ∉ Set.range S.gadgetPorts) :
    LegBuild.mass (S.gadgetRightMarks u) = LegBuild.rightDeg L T u := by
  rw [S.rightDeg_eq tags positive L hL]
  rcases u with (t | ((i | (j | k)) | lk)) | x
  · exact absurd ⟨t.1, by simp [gadgetPorts, gadgetPort, t.2]⟩ off
  · rw [S.rightDeg_node tags positive _ (.rightCopy i) (by simp [rightMid]) (fun t => S.rightVertex_copy t i)
      (fun t h => by obtain ⟨k, hk⟩ := S.leftVertex_inr _ _ h; simp at hk)
      (fun t => S.leftNodeOf_ne_rightCopy t i)]
    have sum : ((S.legs tags (.rightCopy i)).map Prod.snd).sum = 0 := legal (.rightCopy i)
    rw [sum]
    simp [LegBuild.mass, gadgetRightMarks]
  · rw [S.rightDeg_node tags positive _ (.rightWeight j) (by simp [rightMid]) (fun t => S.rightVertex_weight t j)
      (fun t h => by obtain ⟨k, hk⟩ := S.leftVertex_inr _ _ h; simp at hk)
      (fun t => S.leftNodeOf_ne_rightWeight t j)]
    have legs : S.legs tags (.rightWeight j) = {(true, -(((S.rightWeights j).2 : ℕ) : ZMod T))} :=
      legal (.rightWeight j)
    rw [legs]
    simp [LegBuild.mass, gadgetRightMarks]
  · rw [S.rightDeg_edge tags positive legal k]
    simp [LegBuild.mass, gadgetRightMarks]
  · rw [show (Sum.inl (Sum.inr (Sum.inr lk)) : S.RV) = Sum.inl (S.rightMid lk) from rfl,
      S.rightDeg_mid tags positive lk]
    simp [LegBuild.mass, gadgetRightMarks, rightMid]
  · rw [S.rightDeg_slot tags positive x]
    simp [LegBuild.mass, gadgetRightMarks]

/-! ### The drawing of the gadget -/

/-- The free legs, by their sides. -/
def termSplit (word : Fin n → Bool) : Fin n ≃ TermL word ⊕ TermR word where
  toFun i := if h : word i = false then .inl ⟨i, h⟩ else .inr ⟨i, (Bool.not_eq_false _).mp h⟩
  invFun := Sum.elim (fun t => t.1) (fun t => t.1)
  left_inv i := by by_cases h : word i = false <;> simp [h]
  right_inv := by
    rintro (t | t)
    · simp [t.2]
    · simp [t.2]

/-- The edges of the graph of a diagram. -/
abbrev Link := (Fin S.leftWireCount ⊕ Fin S.rightWireCount) ⊕ Fin n

/-- The edges of the graph of a diagram, as left and right links. -/
def linkEquiv : S.Link ≃ S.LL ⊕ S.RL where
  toFun
    | .inl (.inl w) => .inl (.inl w)
    | .inl (.inr w) => .inr (.inl w)
    | .inr i => Sum.map Sum.inr Sum.inr (termSplit word i)
  invFun
    | .inl (.inl w) => .inl (.inl w)
    | .inl (.inr t) => .inr t.1
    | .inr (.inl w) => .inl (.inr w)
    | .inr (.inr t) => .inr t.1
  left_inv := by
    rintro ((w | w) | i)
    · rfl
    · rfl
    · have back := (termSplit word).symm_apply_apply i
      rcases h : termSplit word i with t | t
      · rw [h] at back
        dsimp only
        rw [h]
        exact congrArg Sum.inr back
      · rw [h] at back
        dsimp only
        rw [h]
        exact congrArg Sum.inr back
  right_inv := by
    rintro ((w | t) | (w | t))
    · rfl
    · exact congrArg (Sum.map Sum.inr Sum.inr) ((termSplit word).apply_symm_apply (.inl t))
    · rfl
    · exact congrArg (Sum.map Sum.inr Sum.inr) ((termSplit word).apply_symm_apply (.inr t))

/-- The vertex of the gadget at a tensor. -/
def nodeVertex : S.Node → S.LV ⊕ S.RV
  | .leftCopy i => .inl (.inl (.inr (.inl (.inl i))))
  | .rightCopy i => .inr (.inl (.inr (.inl (.inl i))))
  | .edge k => .inr (.inl (.inr (.inl (.inr (.inr k)))))
  | .leftWeight j => .inl (.inl (.inr (.inl (.inr j))))
  | .rightWeight j => .inr (.inl (.inr (.inl (.inr (.inl j)))))

/-- The vertices of the drawn graph, as the vertices of the gadget. -/
def vertexEquiv : ((Fin n ⊕ S.Node) ⊕ S.Link) ⊕ (S.Link × Bool) × Fin T ≃ S.LV ⊕ S.RV where
  toFun
    | .inl (.inl (.inl i)) => Sum.map (fun t => .inl (.inl t)) (fun t => .inl (.inl t)) (termSplit word i)
    | .inl (.inl (.inr v)) => S.nodeVertex v
    | .inl (.inr e) => Sum.map (fun lk => .inl (S.leftMid lk)) (fun lk => .inl (S.rightMid lk)) (S.linkEquiv e)
    | .inr ((e, b), j) => Sum.elim (fun lk => .inr (.inr ((lk, b), j))) (fun lk => .inl (.inr ((lk, b), j)))
        (S.linkEquiv e)
  invFun
    | .inl (.inl (.inl t)) => .inl (.inl (.inl t.1))
    | .inl (.inl (.inr (.inl (.inl i)))) => .inl (.inl (.inr (.leftCopy i)))
    | .inl (.inl (.inr (.inl (.inr j)))) => .inl (.inl (.inr (.leftWeight j)))
    | .inl (.inl (.inr (.inr lk))) => .inl (.inr (S.linkEquiv.symm (.inl lk)))
    | .inl (.inr ((lk, b), j)) => .inr ((S.linkEquiv.symm (.inr lk), b), j)
    | .inr (.inl (.inl t)) => .inl (.inl (.inl t.1))
    | .inr (.inl (.inr (.inl (.inl i)))) => .inl (.inl (.inr (.rightCopy i)))
    | .inr (.inl (.inr (.inl (.inr (.inl j))))) => .inl (.inl (.inr (.rightWeight j)))
    | .inr (.inl (.inr (.inl (.inr (.inr k))))) => .inl (.inl (.inr (.edge k)))
    | .inr (.inl (.inr (.inr lk))) => .inl (.inr (S.linkEquiv.symm (.inr lk)))
    | .inr (.inr ((lk, b), j)) => .inr ((S.linkEquiv.symm (.inl lk), b), j)
  left_inv := by
    rintro (((i | v) | e) | ⟨⟨e, b⟩, j⟩)
    · have back := (termSplit word).symm_apply_apply i
      rcases h : termSplit word i with t | t
      · rw [h] at back
        simp only [h, Sum.map_inl]
        exact congrArg (fun x => Sum.inl (Sum.inl (Sum.inl x))) back
      · rw [h] at back
        simp only [h, Sum.map_inr]
        exact congrArg (fun x => Sum.inl (Sum.inl (Sum.inl x))) back
    · cases v <;> rfl
    · obtain ⟨x, rfl⟩ := S.linkEquiv.symm.surjective e
      rcases x with lk | lk <;> simp [leftMid, rightMid]
    · obtain ⟨x, rfl⟩ := S.linkEquiv.symm.surjective e
      rcases x with lk | lk <;> simp
  right_inv := by
    rintro (((t | ((i | j) | lk)) | ⟨⟨lk, b⟩, j⟩) | ((t | ((i | (j | k)) | lk)) | ⟨⟨lk, b⟩, j⟩))
    · simp [termSplit, t.2]
    · rfl
    · rfl
    · simp [leftMid]
    · simp
    · simp [termSplit, t.2]
    · rfl
    · rfl
    · rfl
    · simp [rightMid]
    · simp

theorem vertexEquiv_term (i : Fin n) : S.vertexEquiv (.inl (.inl (.inl i))) = S.gadgetPort i := by
  change Sum.map _ _ (termSplit word i) = _
  by_cases h : word i = false <;> simp [termSplit, gadgetPort, h]

/-- The vertex of the gadget at the tensor or the end of a free leg at an end of a link. -/
def endV (x : S.LL ⊕ S.RL) (b : Bool) : S.LV ⊕ S.RV :=
  Sum.elim (fun lk => Sum.map Sum.inl Sum.inl (S.leftVertex (S.leftTarget (lk, b))))
    (fun lk => .inr (.inl (S.rightVertex (S.rightTarget (lk, b))))) x

/-- The vertex of the gadget in the middle of a link. -/
def midV (x : S.LL ⊕ S.RL) : S.LV ⊕ S.RV :=
  Sum.map (fun lk => .inl (S.leftMid lk)) (fun lk => .inl (S.rightMid lk)) x

theorem nodeVertex_left (u : S.LeftNode) :
    S.nodeVertex u.toNode = Sum.map Sum.inl Sum.inl (S.leftVertex (.inl u)) := by
  cases u <;> rfl

theorem nodeVertex_right (u : S.RightNode) :
    S.nodeVertex u.toNode = .inr (.inl (S.rightVertex (.inl u))) := by
  cases u <;> rfl

theorem vertexEquiv_src (e : S.Link) :
    S.vertexEquiv (.inl (.inl (S.graph.src e))) = S.endV (S.linkEquiv e) false := by
  rcases e with (w | w) | i
  · exact S.nodeVertex_left _
  · exact S.nodeVertex_right _
  · change S.nodeVertex (S.freeNode i) = S.endV (Sum.map Sum.inr Sum.inr (termSplit word i)) false
    unfold freeNode
    by_cases h : word i = false
    · simp only [termSplit, Equiv.coe_fn_mk, h, dite_true, Sum.map_inl]
      exact S.nodeVertex_left _
    · simp only [termSplit, Equiv.coe_fn_mk, h, dite_false, Sum.map_inr]
      exact S.nodeVertex_right _

theorem vertexEquiv_dst (e : S.Link) :
    S.vertexEquiv (.inl (.inl (S.graph.dst e))) = S.endV (S.linkEquiv e) true := by
  rcases e with (w | w) | i
  · exact S.nodeVertex_left _
  · exact S.nodeVertex_right _
  · change Sum.map _ _ (termSplit word i) = S.endV (Sum.map Sum.inr Sum.inr (termSplit word i)) true
    rcases termSplit word i with t | t <;> rfl

theorem vertexEquiv_mid (e : S.Link) : S.vertexEquiv (.inl (.inr e)) = S.midV (S.linkEquiv e) := rfl

/-- The numbers of copies of the edges in the drawing of the gadget. -/
def keptMult (x : S.LL ⊕ S.RL) (b : Bool) : ℕ :=
  Sum.elim (fun lk => if S.leftRelay (lk, b) then 0 else 1) (fun _ => 0) x

def slotMult (x : S.LL ⊕ S.RL) (b : Bool) (j : Fin T) (h : Bool) : ℕ :=
  Sum.elim (fun lk => if h = b then S.leftNearMult tags (lk, b) j else S.leftMidMult tags (lk, b) j)
    (fun lk => if h = b then S.rightNearMult tags (lk, b) j else S.rightMidMult tags (lk, b) j) x

/-- The edges of the gadget in its drawing. -/
def keptPair (x : S.LL ⊕ S.RL) (b : Bool) : S.LV × S.RV :=
  Sum.elim (fun lk => (.inl (S.leftMid lk), S.leftFar positive (lk, b)))
    (fun lk => (.inr ((lk, b), ⟨0, positive⟩), .inl (S.rightMid lk))) x

def slotPair (x : S.LL ⊕ S.RL) (b : Bool) (j : Fin T) (h : Bool) : S.LV × S.RV :=
  Sum.elim (fun lk => (.inl (if h = b then S.leftNear (lk, b) else S.leftMid lk), .inr ((lk, b), j)))
    (fun lk => (.inr ((lk, b), j), .inl (if h = b then S.rightVertex (S.rightTarget (lk, b)) else S.rightMid lk))) x

def drawMult : (S.Link × Bool) ⊕ ((S.Link × Bool) × Fin T) × Bool → ℕ
  | .inl (e, b) => S.keptMult (S.linkEquiv e) b
  | .inr (((e, b), j), h) => S.slotMult tags (S.linkEquiv e) b j h

def drawPair : (S.Link × Bool) ⊕ ((S.Link × Bool) × Fin T) × Bool → S.LV × S.RV
  | .inl (e, b) => S.keptPair positive (S.linkEquiv e) b
  | .inr (((e, b), j), h) => S.slotPair (S.linkEquiv e) b j h

theorem drawPair_sum :
    (∑ y, S.drawMult tags y • ({S.drawPair positive y} : Multiset (S.LV × S.RV))) = S.gadgetEdges tags positive := by
  have hK : (∑ e : S.Link, ∑ b, S.keptMult (S.linkEquiv e) b •
      ({S.keptPair positive (S.linkEquiv e) b} : Multiset (S.LV × S.RV))) =
      ∑ x : S.LL ⊕ S.RL, ∑ b, S.keptMult x b • ({S.keptPair positive x b} : Multiset (S.LV × S.RV)) :=
    Equiv.sum_comp S.linkEquiv (fun x => ∑ b, S.keptMult x b • ({S.keptPair positive x b} : Multiset (S.LV × S.RV)))
  have hS : (∑ e : S.Link, ∑ b, ∑ j, ∑ h, S.slotMult tags (S.linkEquiv e) b j h •
      ({S.slotPair (S.linkEquiv e) b j h} : Multiset (S.LV × S.RV))) =
      ∑ x : S.LL ⊕ S.RL, ∑ b, ∑ j, ∑ h, S.slotMult tags x b j h • ({S.slotPair x b j h} : Multiset (S.LV × S.RV)) :=
    Equiv.sum_comp S.linkEquiv (fun x => ∑ b, ∑ j, ∑ h, S.slotMult tags x b j h •
      ({S.slotPair x b j h} : Multiset (S.LV × S.RV)))
  have hLeft (lk : S.LL) (b : Bool) :
      S.keptMult (.inl lk) b • ({S.keptPair positive (.inl lk) b} : Multiset (S.LV × S.RV)) +
        ∑ j, ∑ h, S.slotMult tags (.inl lk) b j h • ({S.slotPair (.inl lk) b j h} : Multiset (S.LV × S.RV)) =
      S.leftEndEdges tags positive (lk, b) := by
    unfold leftEndEdges
    simp only [keptMult, keptPair, slotMult, slotPair, Sum.elim_inl, Fintype.sum_bool]
    cases b
    · simp only [Bool.true_eq_false, ite_false, ite_true]
      congr 1
      exact Finset.sum_congr rfl fun j _ => add_comm _ _
    · simp only [Bool.false_eq_true, ite_false, ite_true]
  have hRight (lk : S.RL) (b : Bool) :
      S.keptMult (.inr lk) b • ({S.keptPair positive (.inr lk) b} : Multiset (S.LV × S.RV)) +
        ∑ j, ∑ h, S.slotMult tags (.inr lk) b j h • ({S.slotPair (.inr lk) b j h} : Multiset (S.LV × S.RV)) =
      S.rightEndEdges tags (lk, b) := by
    unfold rightEndEdges
    simp only [keptMult, keptPair, slotMult, slotPair, Sum.elim_inr, Fintype.sum_bool, zero_smul, zero_add]
    cases b
    · simp only [Bool.true_eq_false, ite_false, ite_true]
      exact Finset.sum_congr rfl fun j _ => add_comm _ _
    · simp only [Bool.false_eq_true, ite_false, ite_true]
  calc (∑ y, S.drawMult tags y • ({S.drawPair positive y} : Multiset (S.LV × S.RV)))
      = (∑ e : S.Link, ∑ b, S.keptMult (S.linkEquiv e) b •
          ({S.keptPair positive (S.linkEquiv e) b} : Multiset (S.LV × S.RV))) +
        ∑ e : S.Link, ∑ b, ∑ j, ∑ h, S.slotMult tags (S.linkEquiv e) b j h •
          ({S.slotPair (S.linkEquiv e) b j h} : Multiset (S.LV × S.RV)) := by
        rw [Fintype.sum_sum_type]
        simp only [Fintype.sum_prod_type, drawMult, drawPair]
    _ = _ := by
        rw [hK, hS, ← Finset.sum_add_distrib]
        simp only [← Finset.sum_add_distrib]
        rw [Fintype.sum_sum_type]
        unfold gadgetEdges
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [hLeft, hRight]

theorem nonempty_gadget_drawn (plane : Nonempty (OrderedPortDrawing S.graph S.ports))
    (L : List (S.LV × S.RV)) (hL : (L : Multiset (S.LV × S.RV)) = S.gadgetEdges tags positive) :
    Nonempty (OrderedPortDrawing (LegBuild.listGraph L) S.gadgetPorts) := by
  obtain ⟨D0⟩ := plane
  obtain ⟨D2⟩ := D0.subdivideAll.nonempty_expand T (S.drawMult tags)
  have hp : S.gadgetPorts = (((S.ports.trans ⟨Sum.inl, Sum.inl_injective⟩).trans
      ⟨Sum.inl, Sum.inl_injective⟩).trans S.vertexEquiv.toEmbedding) := by
    ext i
    exact (S.vertexEquiv_term i).symm
  rw [hp]
  refine LegBuild.nonempty_drawn D2 S.vertexEquiv (fun x => S.drawPair positive x.1) ?_ L ?_
  · rintro ⟨y, c⟩
    rcases y with ⟨e, b⟩ | ⟨⟨⟨e, b⟩, j⟩, h⟩
    · have hsrc : (S.graph.subdivide.expand T (S.drawMult tags)).src ⟨.inl (e, b), c⟩ =
          .inl (if b then .inr e else .inl (S.graph.src e)) := rfl
      have hdst : (S.graph.subdivide.expand T (S.drawMult tags)).dst ⟨.inl (e, b), c⟩ =
          .inl (if b then .inl (S.graph.dst e) else .inr e) := rfl
      rw [hsrc, hdst]
      change Fin (S.keptMult (S.linkEquiv e) b) at c
      change (_ = Sum.inl (S.keptPair positive (S.linkEquiv e) b).1 ∧ _ = Sum.inr (S.keptPair positive (S.linkEquiv e) b).2) ∨
        (_ = Sum.inl (S.keptPair positive (S.linkEquiv e) b).1 ∧ _ = Sum.inr (S.keptPair positive (S.linkEquiv e) b).2)
      have e1 := S.vertexEquiv_src e
      have e2 := S.vertexEquiv_dst e
      have e3 := S.vertexEquiv_mid e
      clear hsrc hdst
      generalize S.linkEquiv e = x at c e1 e2 e3 ⊢
      rcases x with lk | lk
      · by_cases hr : S.leftRelay (lk, b) = true
        · exact absurd c.isLt (by simp [keptMult, hr])
        · have hv : ∃ m, S.leftVertex (S.leftTarget (lk, b)) = Sum.inr m := by
            unfold leftRelay at hr
            rcases hv : S.leftVertex (S.leftTarget (lk, b)) with u | u
            · rw [hv] at hr
              simp at hr
            · exact ⟨u, rfl⟩
          obtain ⟨m, hm⟩ := hv
          cases b
          · right
            simp only [Bool.false_eq_true, ite_false, e1, e3, endV, midV, keptPair, leftFar, hm, Sum.elim_inl,
              Sum.map_inl, Sum.map_inr, Sum.elim_inr, and_self]
          · left
            simp only [ite_true, e2, e3, endV, midV, keptPair, leftFar, hm, Sum.elim_inl,
              Sum.map_inl, Sum.map_inr, Sum.elim_inr, and_self]
      · exact absurd c.isLt (by simp [keptMult])
    · have hsrc : (S.graph.subdivide.expand T (S.drawMult tags)).src ⟨.inr (((e, b), j), h), c⟩ =
          if h then .inr ((e, b), j) else .inl (if b then .inr e else .inl (S.graph.src e)) := rfl
      have hdst : (S.graph.subdivide.expand T (S.drawMult tags)).dst ⟨.inr (((e, b), j), h), c⟩ =
          if h then .inl (if b then .inl (S.graph.dst e) else .inr e) else .inr ((e, b), j) := rfl
      rw [hsrc, hdst]
      change Fin (S.slotMult tags (S.linkEquiv e) b j h) at c
      change (_ = Sum.inl (S.slotPair (S.linkEquiv e) b j h).1 ∧ _ = Sum.inr (S.slotPair (S.linkEquiv e) b j h).2) ∨
        (_ = Sum.inl (S.slotPair (S.linkEquiv e) b j h).1 ∧ _ = Sum.inr (S.slotPair (S.linkEquiv e) b j h).2)
      have e1 := S.vertexEquiv_src e
      have e2 := S.vertexEquiv_dst e
      have e3 := S.vertexEquiv_mid e
      have e4 : S.vertexEquiv (.inr ((e, b), j)) = Sum.elim (fun lk => .inr (.inr ((lk, b), j)))
          (fun lk => .inl (.inr ((lk, b), j))) (S.linkEquiv e) := rfl
      clear hsrc hdst
      generalize S.linkEquiv e = x at c e1 e2 e3 e4 ⊢
      rcases x with lk | lk
      · have near (hb : h = b) : S.leftVertex (S.leftTarget (lk, b)) = Sum.inl (S.leftNear (lk, b)) := by
          have hr : S.leftRelay (lk, b) = true := by
            by_contra hr
            exact absurd c.isLt (by simp [slotMult, hb, leftNearMult, hr])
          unfold leftRelay at hr
          unfold leftNear
          rcases hv : S.leftVertex (S.leftTarget (lk, b)) with u | u
          · rfl
          · rw [hv] at hr
            simp at hr
        cases b <;> cases h
        · left
          simp only [Bool.false_eq_true, ite_false, e1, e4, endV, midV, slotPair, near rfl, Sum.elim_inl,
            Sum.map_inl, ite_true, and_self]
        · right
          simp only [Bool.false_eq_true, ite_false, ite_true, e3, e4, endV, midV, slotPair, Sum.elim_inl,
            Sum.map_inl, and_self, Bool.true_eq_false]
        · left
          simp only [Bool.false_eq_true, ite_false, ite_true, e3, e4, endV, midV, slotPair, Sum.elim_inl,
            Sum.map_inl, and_self]
        · right
          simp only [ite_true, e2, e4, endV, midV, slotPair, near rfl, Sum.elim_inl, Sum.map_inl, and_self]
      · cases b <;> cases h
        · right
          simp only [Bool.false_eq_true, ite_false, e1, e4, endV, midV, slotPair, Sum.elim_inr,
            Sum.map_inr, ite_true, and_self]
        · left
          simp only [Bool.false_eq_true, ite_false, ite_true, e3, e4, endV, midV, slotPair, Sum.elim_inr,
            Sum.map_inr, and_self, Bool.true_eq_false]
        · right
          simp only [Bool.false_eq_true, ite_false, ite_true, e3, e4, endV, midV, slotPair, Sum.elim_inr,
            Sum.map_inr, and_self]
        · left
          simp only [ite_true, e2, e4, endV, midV, slotPair, Sum.elim_inr, Sum.map_inr, and_self]
  · rw [LegBuild.map_sigma_fin, hL, S.drawPair_sum tags positive]

/-! ### The value of the gadget -/

theorem prod_map_finset_sum {α ι K : Type*} [CommMonoid K] (s : Finset ι) (m : ι → Multiset α) (f : α → K) :
    ((∑ i ∈ s, m i).map f).prod = ∏ i ∈ s, ((m i).map f).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

theorem prod_map_nsmul_singleton {α K : Type*} [CommMonoid K] (k : ℕ) (x : α) (f : α → K) :
    ((k • ({x} : Multiset α)).map f).prod = f x ^ k := by
  rw [Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton]

theorem prod_fin_lt {K : Type*} [CommMonoid K] {T : ℕ} (c : ℕ) (hc : c ≤ T) (x : K) :
    (∏ j : Fin T, if j.val < c then x else 1) = x ^ c := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < c then x else 1) T, ← Finset.prod_range_mul_prod_Ico _ hc,
    Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi), Finset.prod_const, Finset.card_range,
    Finset.prod_congr rfl fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), Finset.prod_const_one,
    mul_one]

theorem sum_sumElim {α β γ K : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [AddCommMonoid K] (F : (α ⊕ β → γ) → K) :
    (∑ c : α ⊕ β → γ, F c) = ∑ a : α → γ, ∑ b : β → γ, F (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type (f := fun p : (α → γ) × (β → γ) => F (Sum.elim p.1 p.2))]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β γ) _ _ fun c => by
    congr 1
    funext x
    rcases x with x | x <;> rfl

variable (I : BundleIdentity P T)

/-- The product of the entries of the edges of the gadget at an end of a left link. -/
def leftEndProd (d : S.LL × Bool) (cL : S.LV → Fin l) (cR : S.RV → Fin r) : P.field.K :=
  P.block (cL (.inl (S.leftMid d.1))) (cR (S.leftFar positive d)) ^ (if S.leftRelay d then 0 else 1) *
    ∏ j : Fin T, (P.block (cL (.inl (S.leftNear d))) (cR (.inr (d, j))) ^ S.leftNearMult tags d j *
      P.block (cL (.inl (S.leftMid d.1))) (cR (.inr (d, j))) ^ S.leftMidMult tags d j)

/-- The product of the entries of the edges of the gadget at an end of a right link. -/
def rightEndProd (d : S.RL × Bool) (cL : S.LV → Fin l) (cR : S.RV → Fin r) : P.field.K :=
  ∏ j : Fin T, (P.block (cL (.inr (d, j))) (cR (.inl (S.rightVertex (S.rightTarget d)))) ^ S.rightNearMult tags d j *
    P.block (cL (.inr (d, j))) (cR (.inl (S.rightMid d.1))) ^ S.rightMidMult tags d j)

theorem edges_prod (cL : S.LV → Fin l) (cR : S.RV → Fin r) :
    ((S.gadgetEdges tags positive).map fun e => P.block (cL e.1) (cR e.2)).prod =
      (∏ d, S.leftEndProd tags positive d cL cR) * ∏ d, S.rightEndProd tags d cL cR := by
  unfold gadgetEdges
  rw [Multiset.map_add, Multiset.prod_add, prod_map_finset_sum, prod_map_finset_sum]
  congr 1
  · refine Finset.prod_congr rfl fun d _ => ?_
    unfold leftEndEdges leftEndProd
    rw [Multiset.map_add, Multiset.prod_add, prod_map_nsmul_singleton, prod_map_finset_sum]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Multiset.map_add, Multiset.prod_add, prod_map_nsmul_singleton, prod_map_nsmul_singleton]
  · refine Finset.prod_congr rfl fun d _ => ?_
    unfold rightEndEdges rightEndProd
    rw [prod_map_finset_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Multiset.map_add, Multiset.prod_add, prod_map_nsmul_singleton, prod_map_nsmul_singleton]

/-- The factor of an end of a left link in the value: the bracket that the middle of the link and
the vertex at the end have the same colour, or the entry of the block at an edge. -/
def leftEndFactor (d : S.LL × Bool) (mL : S.LMain → Fin l) (mR : S.RMain → Fin r) : P.field.K :=
  Sum.elim (fun u => if mL (S.leftMid d.1) = mL u then 1 else 0)
    (fun m => P.block (mL (S.leftMid d.1)) (mR m)) (S.leftVertex (S.leftTarget d))

/-- The factor of an end of a right link in the value. -/
def rightEndFactor (d : S.RL × Bool) (mR : S.RMain → Fin r) : P.field.K :=
  if mR (S.rightMid d.1) = mR (S.rightVertex (S.rightTarget d)) then 1 else 0

include positive in
theorem left_slot_sum (d : S.LL × Bool) (j : Fin T) (a m : Fin l) :
    (∑ y, P.block a y ^ S.leftNearMult tags d j * P.block m y ^ S.leftMidMult tags d j) =
      I.leftScale * (if S.leftRelay d ∧ j.val < relayCount (S.leftTag tags d.1) d.2 then
        (if m = a then 1 else 0) else 1) := by
  unfold leftNearMult leftMidMult
  have pendant : (∑ y, P.block m y ^ T) = I.leftScale := by
    have h := I.left m m
    rw [ite_eq_left rfl] at h
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← pow_succ', Nat.sub_add_cancel positive]
  split_ifs with h1 h2
  · have h := I.left m a
    rw [ite_eq_left h2] at h
    rw [mul_one, ← h]
    exact Finset.sum_congr rfl fun y _ => by rw [pow_one, mul_comm]
  · have h := I.left m a
    rw [ite_eq_right h2] at h
    rw [mul_zero, ← h]
    exact Finset.sum_congr rfl fun y _ => by rw [pow_one, mul_comm]
  · simpa using pendant

include positive in
theorem right_slot_sum (d : S.RL × Bool) (j : Fin T) (a m : Fin r) :
    (∑ x, P.block x a ^ S.rightNearMult tags d j * P.block x m ^ S.rightMidMult tags d j) =
      I.rightScale * (if j.val < relayCount (S.rightTag tags d.1) d.2 then (if m = a then 1 else 0) else 1) := by
  unfold rightNearMult rightMidMult
  have pendant : (∑ x, P.block x m ^ T) = I.rightScale := by
    have h := I.right m m
    rw [ite_eq_left rfl] at h
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← pow_succ', Nat.sub_add_cancel positive]
  split_ifs with h1 h2
  · have h := I.right m a
    rw [ite_eq_left h2] at h
    rw [mul_one, ← h]
    exact Finset.sum_congr rfl fun y _ => by rw [pow_one, mul_comm]
  · have h := I.right m a
    rw [ite_eq_right h2] at h
    rw [mul_zero, ← h]
    exact Finset.sum_congr rfl fun y _ => by rw [pow_one, mul_comm]
  · simpa using pendant

theorem bracket_pow {K : Type*} [CommMonoidWithZero K] (p : Prop) [Decidable p] {c : ℕ} (hc : 1 ≤ c) :
    (if p then (1 : K) else 0) ^ c = if p then 1 else 0 := by
  split_ifs
  · exact one_pow c
  · exact zero_pow (by omega)

/-- The product of the entries at an end of a left link, by the colours of the main vertices and
of the vertices of its bundles. -/
def leftSlotProd (d : S.LL × Bool) (mL : S.LMain → Fin l) (mR : S.RMain → Fin r)
    (sR : (S.LL × Bool) × Fin T → Fin r) : P.field.K :=
  Sum.elim (fun _ => 1) (fun m => P.block (mL (S.leftMid d.1)) (mR m)) (S.leftVertex (S.leftTarget d)) *
    ∏ j : Fin T, (P.block (mL (S.leftNear d)) (sR (d, j)) ^ S.leftNearMult tags d j *
      P.block (mL (S.leftMid d.1)) (sR (d, j)) ^ S.leftMidMult tags d j)

theorem leftEndProd_elim (d : S.LL × Bool) (mL : S.LMain → Fin l) (sL : (S.RL × Bool) × Fin T → Fin l)
    (mR : S.RMain → Fin r) (sR : (S.LL × Bool) × Fin T → Fin r) :
    S.leftEndProd tags positive d (Sum.elim mL sL) (Sum.elim mR sR) = S.leftSlotProd tags d mL mR sR := by
  unfold leftEndProd leftSlotProd leftFar leftRelay
  rcases S.leftVertex (S.leftTarget d) with u | u <;> simp

/-- The product of the entries at an end of a right link. -/
def rightSlotProd (d : S.RL × Bool) (mR : S.RMain → Fin r) (sL : (S.RL × Bool) × Fin T → Fin l) : P.field.K :=
  ∏ j : Fin T, (P.block (sL (d, j)) (mR (S.rightVertex (S.rightTarget d))) ^ S.rightNearMult tags d j *
    P.block (sL (d, j)) (mR (S.rightMid d.1)) ^ S.rightMidMult tags d j)

theorem rightEndProd_elim (d : S.RL × Bool) (mL : S.LMain → Fin l) (sL : (S.RL × Bool) × Fin T → Fin l)
    (mR : S.RMain → Fin r) (sR : (S.LL × Bool) × Fin T → Fin r) :
    S.rightEndProd tags d (Sum.elim mL sL) (Sum.elim mR sR) = S.rightSlotProd tags d mR sL := rfl

include positive in
theorem sum_leftSlotProd (mL : S.LMain → Fin l) (mR : S.RMain → Fin r) :
    (∑ sR : (S.LL × Bool) × Fin T → Fin r, ∏ d, S.leftSlotProd tags d mL mR sR) =
      ∏ d : S.LL × Bool, (I.leftScale ^ T * S.leftEndFactor d mL mR) := by
  let G : (S.LL × Bool) × Fin T → Fin r → P.field.K := fun x y =>
    P.block (mL (S.leftNear x.1)) y ^ S.leftNearMult tags x.1 x.2 *
      P.block (mL (S.leftMid x.1.1)) y ^ S.leftMidMult tags x.1 x.2
  let kf : S.LL × Bool → P.field.K := fun d =>
    Sum.elim (fun _ => 1) (fun m => P.block (mL (S.leftMid d.1)) (mR m)) (S.leftVertex (S.leftTarget d))
  have step1 : (∑ sR : (S.LL × Bool) × Fin T → Fin r, ∏ d, S.leftSlotProd tags d mL mR sR) =
      (∏ d, kf d) * ∑ sR : (S.LL × Bool) × Fin T → Fin r, ∏ d : S.LL × Bool, ∏ j : Fin T, G (d, j) (sR (d, j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun sR _ => Finset.prod_mul_distrib
  have slots : (∑ sR : (S.LL × Bool) × Fin T → Fin r, ∏ d : S.LL × Bool, ∏ j : Fin T, G (d, j) (sR (d, j))) =
      ∏ d : S.LL × Bool, ∏ j : Fin T, (I.leftScale *
        (if S.leftRelay d ∧ j.val < relayCount (S.leftTag tags d.1) d.2 then
          (if mL (S.leftMid d.1) = mL (S.leftNear d) then 1 else 0) else 1)) :=
    calc (∑ sR : (S.LL × Bool) × Fin T → Fin r, ∏ d : S.LL × Bool, ∏ j : Fin T, G (d, j) (sR (d, j)))
        = ∑ sR : (S.LL × Bool) × Fin T → Fin r, ∏ x, G x (sR x) :=
          Finset.sum_congr rfl fun sR _ => (Fintype.prod_prod_type (fun x => G x (sR x))).symm
      _ = ∏ x, ∑ y, G x y := (Fintype.prod_sum G).symm
      _ = ∏ d : S.LL × Bool, ∏ j : Fin T, ∑ y, G (d, j) y := Fintype.prod_prod_type (fun x => ∑ y, G x y)
      _ = _ := Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun j _ =>
          S.left_slot_sum tags positive I d j _ _
  rw [step1, slots, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [kf]
  unfold leftEndFactor leftRelay leftNear
  rcases S.leftVertex (S.leftTarget d) with u | u
  · simp only [Sum.elim_inl, Sum.isLeft_inl, true_and, id_eq, one_mul]
    rw [prod_fin_lt _ (relayCount_le _ _)]
    congr 1
    exact bracket_pow _ (relayCount_pos _ _)
  · simp only [Sum.elim_inr, Sum.isLeft_inr, Bool.false_eq_true, false_and, ite_false, Finset.prod_const_one,
      mul_one]
    ring

include positive in
theorem sum_rightSlotProd (mR : S.RMain → Fin r) :
    (∑ sL : (S.RL × Bool) × Fin T → Fin l, ∏ d, S.rightSlotProd tags d mR sL) =
      ∏ d : S.RL × Bool, (I.rightScale ^ T * S.rightEndFactor d mR) := by
  let G : (S.RL × Bool) × Fin T → Fin l → P.field.K := fun x y =>
    P.block y (mR (S.rightVertex (S.rightTarget x.1))) ^ S.rightNearMult tags x.1 x.2 *
      P.block y (mR (S.rightMid x.1.1)) ^ S.rightMidMult tags x.1 x.2
  have slots : (∑ sL : (S.RL × Bool) × Fin T → Fin l, ∏ d, S.rightSlotProd tags d mR sL) =
      ∏ d : S.RL × Bool, ∏ j : Fin T, (I.rightScale *
        (if j.val < relayCount (S.rightTag tags d.1) d.2 then
          (if mR (S.rightMid d.1) = mR (S.rightVertex (S.rightTarget d)) then 1 else 0) else 1)) :=
    calc (∑ sL : (S.RL × Bool) × Fin T → Fin l, ∏ d, S.rightSlotProd tags d mR sL)
        = ∑ sL : (S.RL × Bool) × Fin T → Fin l, ∏ x, G x (sL x) :=
          Finset.sum_congr rfl fun sL _ => (Fintype.prod_prod_type (fun x => G x (sL x))).symm
      _ = ∏ x, ∑ y, G x y := (Fintype.prod_sum G).symm
      _ = ∏ d : S.RL × Bool, ∏ j : Fin T, ∑ y, G (d, j) y := Fintype.prod_prod_type (fun x => ∑ y, G x y)
      _ = _ := Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun j _ =>
          S.right_slot_sum tags positive I d j _ _
  rw [slots]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_fin_lt _ (relayCount_le _ _)]
  congr 1
  exact bracket_pow _ (relayCount_pos _ _)

/-- The colour of a terminal of the gadget in a colouring of the main vertices. -/
def portColour (mL : S.LMain → Fin l) (mR : S.RMain → Fin r) (i : Fin n) : Fin l ⊕ Fin r :=
  if h : word i = false then .inl (mL (.inl ⟨i, h⟩)) else .inr (mR (.inl ⟨i, (Bool.not_eq_false _).mp h⟩))

theorem map_gadgetPort (mL : S.LMain → Fin l) (sL : (S.RL × Bool) × Fin T → Fin l)
    (mR : S.RMain → Fin r) (sR : (S.LL × Bool) × Fin T → Fin r) (i : Fin n) :
    Sum.map (Sum.elim mL sL) (Sum.elim mR sR) (S.gadgetPorts i) = S.portColour mL mR i := by
  change Sum.map _ _ (S.gadgetPort i) = _
  unfold gadgetPort portColour
  by_cases h : word i = false <;> simp [h]

/-- **The sum over the colours of the main vertices**: the weights, the brackets at the terminals,
and the factors of the ends of the links. -/
def mainValue (colour : Fin n → Fin l ⊕ Fin r) : P.field.K :=
  ∑ mL : S.LMain → Fin l, ∑ mR : S.RMain → Fin r,
    (∏ m, gradedProductTable P.leftFields ((S.gadgetLeftMarks (.inl m)).map Prod.fst) (mL m)) *
    (∏ m, gradedProductTable P.rightFields ((S.gadgetRightMarks (.inl m)).map Prod.fst) (mR m)) *
    (∏ i, if colour i = S.portColour mL mR i then 1 else 0) *
    (∏ d, S.leftEndFactor d mL mR) * ∏ d, S.rightEndFactor d mR

theorem leftMarks_prod (mL : S.LMain → Fin l) (sL : (S.RL × Bool) × Fin T → Fin l) :
    (∏ u : S.LV, gradedProductTable P.leftFields ((S.gadgetLeftMarks u).map Prod.fst) (Sum.elim mL sL u)) =
      ∏ m, gradedProductTable P.leftFields ((S.gadgetLeftMarks (.inl m)).map Prod.fst) (mL m) := by
  rw [Fintype.prod_sum_type]
  simp [gadgetLeftMarks, gradedProductTable_apply]

theorem rightMarks_prod (mR : S.RMain → Fin r) (sR : (S.LL × Bool) × Fin T → Fin r) :
    (∏ u : S.RV, gradedProductTable P.rightFields ((S.gadgetRightMarks u).map Prod.fst) (Sum.elim mR sR u)) =
      ∏ m, gradedProductTable P.rightFields ((S.gadgetRightMarks (.inl m)).map Prod.fst) (mR m) := by
  rw [Fintype.prod_sum_type]
  simp [gadgetRightMarks, gradedProductTable_apply]

theorem gadget_term (L : List (S.LV × S.RV)) (hL : (L : Multiset (S.LV × S.RV)) = S.gadgetEdges tags positive)
    (mL : S.LMain → Fin l) (sL : (S.RL × Bool) × Fin T → Fin l) (mR : S.RMain → Fin r)
    (sR : (S.LL × Bool) × Fin T → Fin r) (colour : Fin n → Fin l ⊕ Fin r) :
    (L.map fun e => P.block (Sum.elim mL sL e.1) (Sum.elim mR sR e.2)).prod *
      (∏ u, gradedProductTable P.leftFields ((S.gadgetLeftMarks u).map Prod.fst) (Sum.elim mL sL u)) *
      (∏ u, gradedProductTable P.rightFields ((S.gadgetRightMarks u).map Prod.fst) (Sum.elim mR sR u)) *
      (∏ i, if colour i = Sum.map (Sum.elim mL sL) (Sum.elim mR sR) (S.gadgetPorts i) then 1 else 0) =
    (∏ d, S.leftSlotProd tags d mL mR sR) * (∏ d, S.rightSlotProd tags d mR sL) *
      ((∏ m, gradedProductTable P.leftFields ((S.gadgetLeftMarks (.inl m)).map Prod.fst) (mL m)) *
        (∏ m, gradedProductTable P.rightFields ((S.gadgetRightMarks (.inl m)).map Prod.fst) (mR m)) *
        ∏ i, if colour i = S.portColour mL mR i then 1 else 0) := by
  have e : (L.map fun e => P.block (Sum.elim mL sL e.1) (Sum.elim mR sR e.2)).prod =
      ((S.gadgetEdges tags positive).map fun e => P.block (Sum.elim mL sL e.1) (Sum.elim mR sR e.2)).prod := by
    rw [← hL]
    simp
  rw [e, S.edges_prod tags positive, S.leftMarks_prod, S.rightMarks_prod]
  simp only [S.leftEndProd_elim tags positive, S.rightEndProd_elim tags, S.map_gadgetPort]
  ring

theorem sum_two {K α β : Type*} [CommSemiring K] [Fintype α] [Fintype β] (f : β → K) (g : α → K) (c : K) :
    (∑ a, ∑ b, f b * g a * c) = c * (∑ b, f b) * ∑ a, g a := by
  simp only [← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

end SymPlGH.TwoSorted.LegShape

namespace SymPlGH.TwoSorted.LegDiagram

open SymPlGH PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.LegRelay SymPlGH.TwoSorted.LegShape
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {T n : ℕ} {word : Fin n → Bool}
  {tags : Fin n → Fin T} (D : LegDiagram R T word tags) (positive : 0 < T) {a b : ℕ}
  (φL : D.toLegShape.LV ≃ Fin a) (φR : D.toLegShape.RV ≃ Fin b)
  (L : List (D.toLegShape.LV × D.toLegShape.RV))
  (hL : (L : Multiset (D.toLegShape.LV × D.toLegShape.RV)) = D.toLegShape.gadgetEdges tags positive)
  (drawn : Nonempty (OrderedPortDrawing (LegBuild.listGraph L) D.toLegShape.gadgetPorts))

/-- **The gadget of a diagram**, for a numbering of its vertices and a list of its edges. -/
def toGadget : CyclicBoundaryGadget R T word :=
  LegBuild.gadget φL φR L D.toLegShape.gadgetPorts R word D.toLegShape.gadgetLeftMarks
    D.toLegShape.gadgetRightMarks D.toLegShape.gadgetPort_typed drawn
    (fun u entry mem => by
      rcases u with (t | ((i | j) | lk)) | x <;> simp [gadgetLeftMarks] at mem
      subst mem
      exact D.leftLift j)
    (fun u entry mem => by
      rcases u with (t | ((i | (j | k)) | lk)) | x <;> simp [gadgetRightMarks] at mem
      subst mem
      exact D.rightLift j)
    (D.toLegShape.gadget_leftClosed tags positive D.legal L hL)
    (D.toLegShape.gadget_rightClosed tags positive D.legal L hL)

/-- The terminals of the gadget of a diagram have the degrees of the free legs. -/
theorem toGadget_terminalTag : (D.toGadget positive φL φR L hL drawn).terminalTag positive = tags := by
  funext i
  refine LegBuild.fin_eq_of_cast _ _ ?_
  unfold toGadget
  rw [LegBuild.gadget_terminalTag]
  by_cases hi : word i = false
  · have port : D.toLegShape.gadgetPorts i = .inl (.inl (.inl ⟨i, hi⟩)) := by
      simp [gadgetPorts, gadgetPort, hi]
    rw [port, Sum.elim_inl, D.toLegShape.leftDeg_eq tags positive L hL, D.toLegShape.leftDeg_term tags positive]
    simp [LegBuild.mass, gadgetLeftMarks]
  · have hi' : word i = true := (Bool.not_eq_false _).mp hi
    have port : D.toLegShape.gadgetPorts i = .inr (.inl (.inl ⟨i, hi'⟩)) := by
      simp [gadgetPorts, gadgetPort, hi]
    rw [port, Sum.elim_inr, D.toLegShape.rightDeg_eq tags positive L hL, D.toLegShape.rightDeg_term tags positive]
    simp [LegBuild.mass, gadgetRightMarks]

variable (I : BundleIdentity P T)

/-- **The value of the gadget of a diagram**: a power of the constants of the bundle sums times the
sum over the colours of the main vertices. -/
theorem toGadget_tensor (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (colour : Fin n → Fin l ⊕ Fin r) :
    ((D.toGadget positive φL φR L hL drawn).toLocal leftDivides rightDivides).tensor colour =
      (I.leftScale ^ T) ^ Fintype.card (D.toLegShape.LL × Bool) *
        (I.rightScale ^ T) ^ Fintype.card (D.toLegShape.RL × Bool) * D.toLegShape.mainValue colour := by
  unfold toGadget
  rw [LegBuild.gadget_tensor, sum_sumElim]
  have inner (mL : D.toLegShape.LMain → Fin l) :
      (∑ sL : (D.toLegShape.RL × Bool) × Fin T → Fin l, ∑ cR : D.toLegShape.RV → Fin r,
        (L.map fun e => P.block (Sum.elim mL sL e.1) (cR e.2)).prod *
        (∏ u, gradedProductTable P.leftFields ((D.toLegShape.gadgetLeftMarks u).map Prod.fst) (Sum.elim mL sL u)) *
        (∏ u, gradedProductTable P.rightFields ((D.toLegShape.gadgetRightMarks u).map Prod.fst) (cR u)) *
        ∏ i, if colour i = Sum.map (Sum.elim mL sL) cR (D.toLegShape.gadgetPorts i) then 1 else 0) =
      ∑ mR : D.toLegShape.RMain → Fin r,
        ((∏ m, gradedProductTable P.leftFields ((D.toLegShape.gadgetLeftMarks (.inl m)).map Prod.fst) (mL m)) *
          (∏ m, gradedProductTable P.rightFields ((D.toLegShape.gadgetRightMarks (.inl m)).map Prod.fst) (mR m)) *
          ∏ i, if colour i = D.toLegShape.portColour mL mR i then 1 else 0) *
        (∏ d : D.toLegShape.LL × Bool, (I.leftScale ^ T * D.toLegShape.leftEndFactor d mL mR)) *
        ∏ d : D.toLegShape.RL × Bool, (I.rightScale ^ T * D.toLegShape.rightEndFactor d mR) := by
    rw [Finset.sum_congr rfl fun sL _ => sum_sumElim _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun mR _ => ?_
    rw [Finset.sum_congr rfl fun sL _ => Finset.sum_congr rfl fun sR _ =>
      D.toLegShape.gadget_term tags positive L hL mL sL mR sR colour, sum_two,
      D.toLegShape.sum_leftSlotProd tags positive I, D.toLegShape.sum_rightSlotProd tags positive I]
  rw [Finset.sum_congr rfl fun mL _ => inner mL]
  unfold mainValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mR _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    Finset.card_univ]
  ring

end SymPlGH.TwoSorted.LegDiagram
