module

public import PlanarHom.NatWordPrefixConvexity

/-!
# Order separation of lexicographic prefix blocks

All words with one fixed prefix form a convex interval in lexicographic
order. A word outside the block is therefore on the same side of every
word inside it. Two disjoint prefix blocks retain their order under any
choice of members.
-/

@[expose] public section

namespace PlanarHom.NatWordPrefix

/-- A word outside a prefix block lies before all displayed members or
after all displayed members. -/
theorem outside_order {pre a b c : List ℕ}
    (ha : pre.IsPrefix a) (hb : pre.IsPrefix b)
    (hc : ¬pre.IsPrefix c) :
    (c < a ∧ c < b) ∨ (a < c ∧ b < c) := by
  have hca : c ≠ a := by
    intro h
    exact hc (h ▸ ha)
  rcases lt_or_gt_of_ne hca with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    by_contra hnot
    have hbc : b ≤ c := le_of_not_gt hnot
    exact hc (convex hb ha hbc hlt.le)
  · right
    refine ⟨hgt, ?_⟩
    by_contra hnot
    have hcb : c ≤ b := le_of_not_gt hnot
    exact hc (convex ha hb hgt.le hcb)

/-- Once two different prefix blocks have one pair in order, every member
of the first block precedes every member of the second. -/
theorem disjoint_blocks_order {p q a a' b b' : List ℕ}
    (hpa : p.IsPrefix a) (hpa' : p.IsPrefix a')
    (hqb : q.IsPrefix b) (hqb' : q.IsPrefix b')
    (hpb : ¬p.IsPrefix b) (hqa' : ¬q.IsPrefix a')
    (hab : a < b) : a' < b' := by
  have hab' : a' < b := by
    rcases outside_order hpa hpa' hpb with h | h
    · exact False.elim (not_lt_of_ge h.1.le hab)
    · exact h.2
  rcases outside_order hqb hqb' hqa' with h | h
  · exact h.2
  · exact False.elim (not_lt_of_ge h.1.le hab')

end PlanarHom.NatWordPrefix
