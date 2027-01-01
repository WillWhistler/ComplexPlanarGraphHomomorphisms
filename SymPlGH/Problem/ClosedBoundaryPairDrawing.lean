module

public import SymPlGH.Problem.Actual.ActualBoundaryGrams
public import SymPlGH.Problem.Ordered.OrderedBoundaryAlignment
public import PlanarHom.PlaneDrawingMap

/-!
# Closing two graphs along their ordered boundary

Align the boundary coordinates and put the second graph below the
horizontal axis. Identifying the matched terminals preserves both
sets of edge occurrences and keeps the two interiors disjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {n : ℕ} {V W E F : Type}

/-- The first graph keeps its own private vertices. -/
def boundaryPairLeft : Fin n ⊕ V → Fin n ⊕ (V ⊕ W) :=
  Sum.map id Sum.inl

/-- The second graph shares exactly the exposed vertex set. -/
def boundaryPairRight : Fin n ⊕ W → Fin n ⊕ (V ⊕ W) :=
  Sum.map id Sum.inr

/-- Keep the two private vertex sets and identify just the
corresponding exposed terminals. -/
def closedBoundaryPairGraph (G : MultiGraph (Fin n ⊕ V) E)
    (H : MultiGraph (Fin n ⊕ W) F) : MultiGraph (Fin n ⊕ (V ⊕ W)) (E ⊕ F) where
  src := Sum.elim (boundaryPairLeft ∘ G.src) (boundaryPairRight ∘ H.src)
  dst := Sum.elim (boundaryPairLeft ∘ G.dst) (boundaryPairRight ∘ H.dst)

private def oppositeHalfPlane (align : C(ℝ, ℝ)) : C(Plane, Plane) where
  toFun p := (align p.1,-p.2)
  continuous_toFun := by
    exact (align.continuous.comp continuous_fst).prodMk continuous_snd.neg

private theorem oppositeHalfPlane_injective {align : C(ℝ, ℝ)}
    (strict : StrictMono align) : Function.Injective (oppositeHalfPlane align) := by
  intro p q eq
  exact Prod.ext (strict.injective (congrArg Prod.fst eq))
    (neg_injective (congrArg Prod.snd eq))

namespace OrderedBoundaryDrawing

variable {G : MultiGraph (Fin n ⊕ V) E} {H : MultiGraph (Fin n ⊕ W) F}
  (first : OrderedBoundaryDrawing G) (second : OrderedBoundaryDrawing H)

private def pairPoint (opposite : PlaneDrawing H) : Fin n ⊕ (V ⊕ W) → Plane
  | .inl i => first.drawing.point (.inl i)
  | .inr (.inl v) => first.drawing.point (.inr v)
  | .inr (.inr w) => opposite.point (.inr w)

private theorem pairPoint_left (opposite : PlaneDrawing H) (u : Fin n ⊕ V) :
    first.pairPoint opposite (boundaryPairLeft u) = first.drawing.point u := by
  rcases u with i | v <;> rfl

private theorem pairPoint_right (opposite : PlaneDrawing H)
    (agree : ∀ i, opposite.point (.inl i) = first.drawing.point (.inl i))
    (v : Fin n ⊕ W) : first.pairPoint opposite (boundaryPairRight v) = opposite.point v := by
  rcases v with i | v
  · exact (agree i).symm
  · rfl

private theorem every_pairVertex (w : Fin n ⊕ (V ⊕ W)) :
    (∃ u, boundaryPairLeft u = w) ∨ (∃ v, boundaryPairRight v = w) := by
  rcases w with i | (v | w)
  · exact Or.inl ⟨.inl i,rfl⟩
  · exact Or.inl ⟨.inr v,rfl⟩
  · exact Or.inr ⟨.inr w,rfl⟩

private theorem pairPoint_cross (opposite : PlaneDrawing H)
    (agree : ∀ i, opposite.point (.inl i) = first.drawing.point (.inl i))
    (below : ∀ v : W, (opposite.point (.inr v)).2 < 0)
    (u : Fin n ⊕ V) (v : Fin n ⊕ W)
    (same : first.drawing.point u = opposite.point v) : boundaryPairLeft u = boundaryPairRight v := by
  rcases v with i | v
  · rw [agree] at same
    rw [first.drawing.point_injective same]
    rfl
  · have firstNonneg := first.support_nonnegative (p := first.drawing.point u)
      (Or.inl ⟨u,rfl⟩)
    rw [same] at firstNonneg
    exact ((below v).not_ge firstNonneg).elim

include first second in
/-- A physical closing along every ordered port, with the second
set of private vertices and curves reflected below the axis. -/
theorem closedBoundaryPair_planar :
    (closedBoundaryPairGraph G H).Planar := by
  obtain ⟨align,strict,aligned⟩ := exists_orderedBoundaryAlignment
    (fun i => (second.drawing.point (.inl i)).1) (fun i => (first.drawing.point (.inl i)).1)
    second.boundaryOrder first.boundaryOrder
  let opposite := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing second.drawing
    (oppositeHalfPlane align) (oppositeHalfPlane_injective strict)
  have agree (i : Fin n) : opposite.point (.inl i) = first.drawing.point (.inl i) := by
    apply Prod.ext
    · exact aligned i
    · change -(second.drawing.point (.inl i)).2 = (first.drawing.point (.inl i)).2
      rw [second.boundaryAxis,first.boundaryAxis,neg_zero]
  have below (v : W) : (opposite.point (.inr v)).2 < 0 :=
    neg_lt_zero.mpr (second.privateVertices v)
  have leftCurve (e : E) (t : I) (ht : Inside t) : 0 < (first.drawing.curve e t).2 :=
    first.privateCurves e t ht
  have rightCurve (f : F) (t : I) (ht : Inside t) : (opposite.curve f t).2 < 0 :=
    neg_lt_zero.mpr (second.privateCurves f t ht)
  have leftOnly (a : Fin n ⊕ V) : 0 ≤ (first.drawing.point a).2 :=
    first.support_nonnegative (Or.inl ⟨a,rfl⟩)
  have rightOnly (a : Fin n ⊕ W) : (opposite.point a).2 ≤ 0 := by
    rcases a with i | v
    · rw [agree,first.boundaryAxis]
    · exact (below v).le
  refine ⟨{
    point := first.pairPoint opposite
    point_injective := ?_
    curve := Sum.elim first.drawing.curve opposite.curve
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }⟩
  · intro a b eq
    rcases every_pairVertex a with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;>
      rcases every_pairVertex b with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [first.pairPoint_left,first.pairPoint_left] at eq
      exact congrArg boundaryPairLeft (first.drawing.point_injective eq)
    · rw [first.pairPoint_left,first.pairPoint_right opposite agree] at eq
      exact first.pairPoint_cross opposite agree below u v eq
    · rw [first.pairPoint_right opposite agree,first.pairPoint_left] at eq
      exact (first.pairPoint_cross opposite agree below v u eq.symm).symm
    · rw [first.pairPoint_right opposite agree,first.pairPoint_right opposite agree] at eq
      exact congrArg boundaryPairRight (opposite.point_injective eq)
  · rintro (e|f)
    · exact (first.drawing.curve_zero e).trans (first.pairPoint_left opposite _).symm
    · exact (opposite.curve_zero f).trans (first.pairPoint_right opposite agree _).symm
  · rintro (e|f)
    · exact (first.drawing.curve_one e).trans (first.pairPoint_left opposite _).symm
    · exact (opposite.curve_one f).trans (first.pairPoint_right opposite agree _).symm
  · intro e f s t hs ht eq
    rcases e with e | e <;> rcases f with f | f
    · obtain ⟨rfl,rfl⟩ := first.drawing.interior_injective e f s t hs ht eq
      exact ⟨rfl,rfl⟩
    · have same := congrArg Prod.snd eq
      have up := leftCurve e s hs
      have down := rightCurve f t ht
      change (first.drawing.curve e s).2 = (opposite.curve f t).2 at same
      exact False.elim (lt_irrefl (0 : ℝ) ((same ▸ up).trans down))
    · have same := congrArg Prod.snd eq
      have up := leftCurve f t ht
      have down := rightCurve e s hs
      change (opposite.curve e s).2 = (first.drawing.curve f t).2 at same
      exact False.elim (lt_irrefl (0 : ℝ) ((same.symm ▸ up).trans down))
    · obtain ⟨rfl,rfl⟩ := opposite.interior_injective e f s t hs ht eq
      exact ⟨rfl,rfl⟩
  · intro e t ht v eq
    rcases every_pairVertex v with ⟨w,rfl⟩ | ⟨w,rfl⟩ <;> rcases e with e | e
    · rw [first.pairPoint_left] at eq
      exact first.drawing.interior_avoids e t ht w eq
    · rw [first.pairPoint_left] at eq
      exact (rightCurve e t ht).not_ge (congrArg Prod.snd eq ▸ leftOnly w)
    · rw [first.pairPoint_right opposite agree] at eq
      exact (leftCurve e t ht).not_ge (congrArg Prod.snd eq ▸ rightOnly w)
    · rw [first.pairPoint_right opposite agree] at eq
      exact opposite.interior_avoids e t ht w eq

end OrderedBoundaryDrawing
end SymPlGH
