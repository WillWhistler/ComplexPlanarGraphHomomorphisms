module

public import SymPlGH.Paper.Section14RecordMoveWLPClear
public import SymPlGH.Paper.Section14RecordMoveClearVertexShape

/-!
# The cleared record at an unshaded doubled leaf, as the move reads it (proof of Lemma 14.11)

The clearing before the move at an unshaded doubled leaf at `d` (`wlpClear`) clears the tree of the hub at the corner
`P_x` of the dart `R (L d)`. Read as the move reads it (`hubSplit`), the cleared tree of the hub has further legs that
carry a leaf, or none (`wlpClear_hubRest`): it is the equality tensor over the chains of the clearing after the grafts,
each chain carrying a leaf when the tree of the hub has no empty equality tensor, and a tree of a vertex in normal form
or with no further leg keeps this shape when it is not cleared.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem RForest.leaves_pos_of_normal : ∀ {cs : RForest}, cs.Normal → cs ≠ .nil → 0 < cs.leaves
  | .nil, _, h => absurd rfl h
  | .cons t rest, h, _ => by
    have := RTree.Normal.leaves_pos h.1
    simp only [RForest.leaves]; omega

/-- **A tree of a vertex in normal form, or with no further leg, read as the move reads it**: its further legs after
the first carry a leaf. -/
theorem hubSplit_rest_of_vertexNormal {t : RTree} (ht : t.VertexNormal) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ}
    {th : RForest} (h : hubSplit t = some (U, cz, th)) : 0 < th.leaves ∨ th = .nil := by
  rcases leafHub_cases h with ⟨k, p, inv, -, (rfl | ⟨rfl, rfl⟩)⟩ | ⟨-, (rfl | ⟨rfl, rfl⟩)⟩
  · rcases ht with ht | ht
    · have hl := RForest.length_pos_of_cons_normal ht
      left
      refine RForest.leaves_pos_of_normal ht.2.2.2 ?_
      rintro rfl; simp [RForest.length] at hl
    · cases ht
  · exact Or.inr rfl
  · rcases ht with ht | ht
    · have hl := RForest.length_pos_of_cons_normal ht
      left
      refine RForest.leaves_pos_of_normal ht.2.2.2 ?_
      rintro rfl; simp [RForest.length] at hl
    · cases ht
  · exact Or.inr rfl

theorem lookup_set_cases {β : Type} {x : ℕ} {v w : β} :
    ∀ (l : List (ℕ × β)) (n : ℕ), (l.set n (x, v)).lookup x = some w → w = v ∨ (x, w) ∈ l
  | [], _, h => by simp at h
  | (a, b) :: l, 0, h => by
    rw [List.set_cons_zero, lookup_cons_self] at h
    exact Or.inl (Option.some.inj h).symm
  | (a, b) :: l, n + 1, h => by
    rw [List.set_cons_succ] at h
    by_cases e : x = a
    · subst e
      rw [lookup_cons_self] at h
      exact Or.inr (by rw [← Option.some.inj h]; exact List.mem_cons_self)
    · rw [lookup_cons_ne _ e] at h
      rcases lookup_set_cases l n h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

/-- The chains of the clearing of a tree of a vertex in normal form, or with no further leg, after the grafts: each
carries a leaf and is not an equality tensor. -/
theorem clear_chains_ok (c : DartCode) (b x ρ : ℕ) {t : RTree} (ht : t.VertexNormal) (s : BState) :
    ∀ u ∈ ((rerootAt c b x ρ t).bare none s).1.dropWhile (fun u => u.cornerNames.isEmpty),
      0 < u.leaves ∧ u.NotEquality := by
  rcases ht with ht | rfl
  · intro u hu
    have he : (rerootAt c b x ρ t).emptyEqs = 0 := by
      rw [(rerootAt_counts c b x ρ t).2.2.2]; exact ht.emptyEqs
    exact RTree.bare_leaves_pos _ none s he u ((List.dropWhile_sublist _).subset hu)
  · have e : rerootAt c b x ρ (.equality .nil) = .equality .nil := by
      unfold rerootAt
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [RTree.cornerNames, RForest.cornerNames]))]
    rw [e]
    have hc : (RTree.equality .nil).cornerNames = [] := rfl
    intro u hu
    simp [RTree.bare, List.dropWhile, hc] at hu

variable {r : Record} {d : ℕ}

/-- **The cleared tree of the hub has further legs that carry a leaf, or none**, read as the move at the doubled leaf
reads it, when the trees of the vertices are in normal form or have no further leg. -/
theorem wlpClear_hubRest (hN : ∀ v ∈ r.vertexTrees, v.2.VertexNormal) :
    ∀ U cz th, hubSplit ((wlpClear r d).vertexTreeAt ((wlpClear r d).graph.leafR₂ d)) = some (U, cz, th) →
      0 < th.leaves ∨ th = .nil := by
  intro U cz th h
  have hg : (wlpClear r d).graph = r.graph := Record.clearVertex_graph r _
  rw [hg] at h
  -- a tree of a vertex of the record keeps the shape
  have hold : ∀ w, (r.graph.leafR₂ d, w) ∈ r.vertexTrees → hubSplit w = some (U, cz, th) →
      0 < th.leaves ∨ th = .nil := fun w hw hs => hubSplit_rest_of_vertexNormal (hN _ hw) hs
  unfold Record.vertexTreeAt at h
  cases hl : (wlpClear r d).vertexTrees.lookup (r.graph.leafR₂ d) with
  | none => rw [hl] at h; simp [hubSplit] at h
  | some w =>
    rw [hl, Option.getD_some] at h
    unfold wlpClear at hl
    cases hcd : r.clearData (r.graph.R (r.graph.L d)) with
    | none =>
      have e : r.clearVertex (r.graph.R (r.graph.L d)) = r := by unfold Record.clearVertex; rw [hcd]
      rw [e] at hl
      exact hold w (mem_of_lookup_eq_some hl) h
    | some data =>
      obtain ⟨ρ, ch, gp, ws⟩ := data
      obtain ⟨hv, -⟩ := Record.clearVertex_some hcd
      obtain ⟨hi, hρ, hch, -⟩ := Record.clearData_some hcd
      rw [hv] at hl
      rcases lookup_set_cases _ _ hl with rfl | hw
      · refine hubSplit_collapse_rest ?_ h
        rw [hch]
        exact clear_chains_ok _ _ _ _ (hN _ (List.getElem_mem hi)) _
      · exact hold w hw h

end SymPlGH.Paper.Section14Record
