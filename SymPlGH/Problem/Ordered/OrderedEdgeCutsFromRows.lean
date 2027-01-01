module

public import SymPlGH.Problem.Ordered.OrderedEdgeCuts
public import Mathlib.Order.Fin.Tuple

/-!
# Subdivision by a supplied ordered crossing roster

Two sets of parameters in the same ordered roster give the
same subdivision graph. Each inserted vertex reads the original
curve at the parameter of its own roster entry.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open unitInterval

variable {E V : Type*}

theorem strictMono_snoc_one {n : ℕ} (times : Fin n → I) (ordered : StrictMono times)
    (below : ∀ i, times i < (1 : I)) : StrictMono (Fin.snoc times (1 : I)) := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · intro j before
    exact (before.not_ge (Fin.le_last j)).elim
  · intro earlier j
    refine Fin.lastCases ?_ ?_ j
    · intro _
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using below earlier
    · intro later before
      simpa only [Fin.snoc_castSucc] using ordered ((Fin.castSucc_lt_castSucc_iff).mp before)

/-- Add the two old endpoints to a strictly increasing row
of original interior crossing times. -/
def ofSortedTimes (count : E → ℕ) (times : ∀ e, Fin (count e) → I)
    (ordered : ∀ e, StrictMono (times e)) (inside : ∀ e i, Inside (times e i)) :
    OrderedEdgeCuts E where
  count := count
  time e := by
    let tail : Fin (count e + 1) → I := Fin.snoc (α := fun _ => I) (times e) 1
    have tailStrict : StrictMono tail :=
      strictMono_snoc_one (times e) (ordered e) (fun i => (inside e i).2)
    have tailPositive (j : Fin (count e + 1)) : (0 : I) < tail j := by
      refine Fin.lastCases ?_ ?_ j
      · change (0 : I) < Fin.snoc (α := fun _ => I) (times e) 1 (Fin.last (count e))
        rw [Fin.snoc_last]
        exact zero_lt_one
      · intro i
        change (0 : I) < Fin.snoc (α := fun _ => I) (times e) 1 i.castSucc
        rw [Fin.snoc_castSucc]
        exact (inside e i).1
    exact OrderEmbedding.ofStrictMono (Fin.cons (α := fun _ => I) 0 tail)
      (Fin.strictMono_cons.mpr ⟨tailPositive, tailStrict⟩)
  start _ := rfl
  finish e := by
    have last : Fin.last (count e + 1) = (Fin.last (count e)).succ := Fin.ext rfl
    change Fin.cons (α := fun _ => I) 0 (Fin.snoc (α := fun _ => I) (times e) 1)
      (Fin.last (count e + 1)) = 1
    rw [last, Fin.cons_succ, Fin.snoc_last]

/-- The subdivision built from sorted cut times places the `i`-th cut of edge `e` at the `i`-th
    given time. -/
theorem ofSortedTimes_cutTime (count : E → ℕ) (times : ∀ e, Fin (count e) → I)
    (ordered : ∀ e, StrictMono (times e)) (inside : ∀ e i, Inside (times e i))
    (e : E) (i : Fin (count e)) :
    let cuts := ofSortedTimes count times ordered inside
    cuts.time e (cuts.cutIndex ⟨e, i⟩) = times e i := by
  have middle : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  change Fin.cons (α := fun _ => I) 0 (Fin.snoc (α := fun _ => I) (times e) 1)
    i.succ.castSucc = times e i
  rw [middle, Fin.cons_succ, Fin.snoc_castSucc]

/-- The numbered cut vertex keeps the designated original curve
parameter in the actual subdivided drawing. -/
theorem ofSortedTimes_drawing_cutVertex {G : MultiGraph V E} (D : PlaneDrawing G)
    (count : E → ℕ) (times : ∀ e, Fin (count e) → I)
    (ordered : ∀ e, StrictMono (times e)) (inside : ∀ e i, Inside (times e i))
    (e : E) (i : Fin (count e)) :
    let cuts := ofSortedTimes count times ordered inside
    (cuts.drawing D).point (.inr ⟨e, i⟩) = D.curve e (times e i) := by
  intro cuts
  change D.curve e (cuts.time e (cuts.cutIndex ⟨e, i⟩)) = D.curve e (times e i)
  exact congrArg (D.curve e) (ofSortedTimes_cutTime count times ordered inside e i)

end PlanarHom.MultiGraph.OrderedEdgeCuts
