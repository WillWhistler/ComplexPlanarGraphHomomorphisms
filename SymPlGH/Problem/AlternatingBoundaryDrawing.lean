module

public import SymPlGH.Problem.EmbeddedPermutationLoop

/-!
# A geometric face walk with its strip and corner arcs kept distinct

Each original visit has its two literal directed arcs, with matching
endpoints and strict separation apart from those incidences. The
alternating permutation remembers the full original face successor.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {A : Type} (P : Equiv.Perm A)

/-- Keep both the strip and the corner step of each face occurrence. -/
def alternatingBoundaryStep : Equiv.Perm (A × Bool) where
  toFun a := if a.2 then (P a.1,false) else (a.1,true)
  invFun a := if a.2 then (a.1,false) else (P.symm a.1,true)
  left_inv := by rintro ⟨a,turn⟩; cases turn <;> simp
  right_inv := by rintro ⟨a,turn⟩; cases turn <;> simp

/-- In the alternating boundary walk a strip step is followed by the corner step of the same dart. -/
@[simp] theorem alternatingBoundaryStep_strip (a : A) : alternatingBoundaryStep P (a,false) = (a,true) := rfl

/-- At a corner, the alternating boundary step moves to `P a` with flag `false`. -/
@[simp] theorem alternatingBoundaryStep_corner (a : A) : alternatingBoundaryStep P (a,true) = (P a,false) := rfl

/-- The two arcs together give the directed planar drawing, with exact
corner and strip names. -/
def alternatingBoundaryDrawing
    (strip turn : A → C(I,Plane))
    (start : ∀ a, turn a 0 = strip a 1) (finish : ∀ a, turn a 1 = strip (P a) 0)
    (stripSimple : ∀ a, Function.Injective (strip a))
    (turnSimple : ∀ a, Function.Injective (turn a))
    (stripApart : Pairwise fun a b => Disjoint (range (strip a)) (range (strip b)))
    (turnApart : Pairwise fun a b => Disjoint (range (turn a)) (range (turn b)))
    (meet : ∀ a b s t, strip a s = turn b t →
      (a = b ∧ s = 1 ∧ t = 0) ∨ (a = P b ∧ s = 0 ∧ t = 1)) :
    PlaneDrawing (permutationArrows (alternatingBoundaryStep P)) := by
  have exactStrip (a b : A) (s t : I) (same : strip a s = strip b t) : a = b ∧ s = t := by
    have label : a = b := by
      by_contra apart
      exact Set.disjoint_left.mp (stripApart apart) ⟨s,rfl⟩ ⟨t,same.symm⟩
    subst b
    exact ⟨rfl,stripSimple a same⟩
  have exactTurn (a b : A) (s t : I) (same : turn a s = turn b t) : a = b ∧ s = t := by
    have label : a = b := by
      by_contra apart
      exact Set.disjoint_left.mp (turnApart apart) ⟨s,rfl⟩ ⟨t,same.symm⟩
    subst b
    exact ⟨rfl,turnSimple a same⟩
  let point (a : A × Bool) := strip a.1 (if a.2 then 1 else 0)
  let curve (a : A × Bool) := if a.2 then turn a.1 else strip a.1
  refine {
    point := point
    curve := curve
    point_injective := ?_
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }
  · rintro ⟨a,b⟩ ⟨c,d⟩ same
    have read := exactStrip a c (if b then 1 else 0) (if d then 1 else 0) same
    rcases read with ⟨rfl,time⟩
    cases b <;> cases d <;> first | rfl | exact (zero_ne_one time).elim | exact (one_ne_zero time).elim
  · rintro ⟨a,b⟩
    cases b
    · rfl
    · exact start a
  · rintro ⟨a,b⟩
    cases b
    · rfl
    · exact finish a
  · rintro ⟨a,b⟩ ⟨c,d⟩ s t ss tt same
    cases b <;> cases d
    · have read := exactStrip a c s t same
      exact ⟨Prod.ext read.1 rfl,read.2⟩
    · have read := meet a c s t same
      exact (read.elim (fun h => ss.2.ne (congrArg Subtype.val h.2.1)) (fun h => ss.1.ne' (congrArg Subtype.val h.2.1))).elim
    · have read := meet c a t s same.symm
      exact (read.elim (fun h => tt.2.ne (congrArg Subtype.val h.2.1)) (fun h => tt.1.ne' (congrArg Subtype.val h.2.1))).elim
    · have read := exactTurn a c s t same
      exact ⟨Prod.ext read.1 rfl,read.2⟩
  · rintro ⟨a,b⟩ t live ⟨c,d⟩ same
    cases b
    · have read := exactStrip a c t (if d then 1 else 0) same
      cases d
      · exact live.1.ne' (congrArg Subtype.val read.2)
      · exact live.2.ne (congrArg Subtype.val read.2)
    · have read := meet c a (if d then 1 else 0) t same.symm
      exact read.elim (fun h => live.1.ne' (congrArg Subtype.val h.2.2)) (fun h => live.2.ne (congrArg Subtype.val h.2.2))

/-- The strip edges of the alternating boundary drawing are drawn by the given strip arcs. -/
@[simp] theorem alternatingBoundaryDrawing_strip
    (strip turn : A → C(I,Plane)) (start finish stripSimple turnSimple stripApart turnApart meet) (a : A) :
    (alternatingBoundaryDrawing P strip turn start finish stripSimple turnSimple stripApart turnApart meet).curve
      (a,false) = strip a := rfl

/-- The corner edges of the alternating boundary drawing are drawn by the given turn arcs. -/
@[simp] theorem alternatingBoundaryDrawing_corner
    (strip turn : A → C(I,Plane)) (start finish stripSimple turnSimple stripApart turnApart meet) (a : A) :
    (alternatingBoundaryDrawing P strip turn start finish stripSimple turnSimple stripApart turnApart meet).curve
      (a,true) = turn a := rfl

end PlanarHom.MultiGraph
