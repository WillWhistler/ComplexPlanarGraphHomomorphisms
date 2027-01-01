module

public import SymPlGH.Paper.Section14RecordLeafChains

/-!
# The closings of the removed crossings of the shaded bigon, entry by entry (proof of Lemma 14.23)

The closings of the removed crossings in the reading of the merged face of the shaded bigon (`stubCloses`) read the
lengths on a fixed program. The closing of the entry `j` closes the node written by the entry before it (the given
node `a` for the first), at the letters of the items before its key in the reading without the keys of the earlier
entries (`closeItems`). So the loop is a map over its entries (`stubCloses_eq`), for every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH

/-- The node closed by the entry `j`. -/
def sbCloseNode (a n j : ℕ) : ℕ := if j = 0 then a else n + j - 1

/-- **The closing node of the entry `j`.** -/
def sbCloseAt (ws : WordProgram) (its : List RItem) (Z : List (ℕ × ℕ × Bool)) (a n j : ℕ) (z : ℕ × ℕ × Bool) :
    ENode :=
  .close (sbCloseNode a n j) (sbItemsLen ws ((closeItems its Z j).takeWhile fun it => decide (it.key ≠ z.1))) z.2.1

theorem sbCloseNode_succ (a n j : ℕ) : sbCloseNode n (n + 1) j = sbCloseNode a n (j + 1) := by
  rcases j with _ | j
  · simp [sbCloseNode]
  · simp only [sbCloseNode, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    omega

/-- **The closings of the removed crossings, entry by entry.** -/
theorem stubCloses_eq (ws : WordProgram) : ∀ (Z : List (ℕ × ℕ × Bool)) (its : List RItem) (a n : ℕ),
    stubCloses ws Z its a n = (Z.mapIdx (sbCloseAt ws its Z a n), closeItems its Z Z.length,
      sbCloseNode a n Z.length)
  | [], its, a, n => by simp [stubCloses, closeItems, sbCloseNode]
  | (key, p, inv) :: Z, its, a, n => by
    rw [stubCloses]; dsimp only; rw [stubCloses_eq ws Z]
    simp only [List.mapIdx_cons, List.length_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [sbCloseAt, sbCloseNode, if_true, closeItems, List.take_zero, List.map_nil, List.not_mem_nil,
        not_false_eq_true, decide_true, List.filter_true]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h₁ h₂
      simp only [List.getElem_mapIdx]
      unfold sbCloseAt
      rw [closeItems_succ its (key, p, inv) Z j, sbCloseNode_succ a n j]
    · exact closeItems_succ its (key, p, inv) Z Z.length
    · exact sbCloseNode_succ a n Z.length

end SymPlGH.Paper.Section14Record
