module

public import SymPlGH.Paper.Section14RecordMoveWLPClear
public import SymPlGH.Paper.Section14RecordMoveWLPHubMatch

/-!
# The further legs of the cleared hub are no equality tensors (Lemma 14.11, Lemma 14.23)

A tree in normal form holds no empty equality tensor (`RTree.NilFree`), and re-rooting keeps this. The chains of a
tree without empty equality tensors made bare have no equality tensor at their roots (`RTree.bare_notEquality`). So
after the clearing of a vertex of a record with its trees in normal form, every vertex tree split as the move reads the
hub has further legs without equality tensors at their roots (`wlpClear_hubSplit_noEquality`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- A tree holds no empty equality tensor. -/
def RTree.NilFree : RTree → Prop
  | .equality cs => cs ≠ .nil ∧ RForest.NilFreeF cs
  | .crossing _ _ _ c => RTree.NilFree c
  | .readout _ _ _ _ => True
  | .corner _ => True

/-- A forest holds no empty equality tensor. -/
def RForest.NilFreeF : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.NilFree t ∧ RForest.NilFreeF rest
end

mutual
theorem RTree.nilFree_of_normal : ∀ t : RTree, t.Normal → t.NilFree
  | .equality cs, h => ⟨fun e => by subst e; exact absurd h.1 (by simp [RForest.length]), RForest.nilFree_of_normal cs h.2.2⟩
  | .crossing _ _ _ c, h => RTree.nilFree_of_normal c h.2
  | .readout _ _ _ _, _ => trivial
  | .corner _, _ => trivial

theorem RForest.nilFree_of_normal : ∀ cs : RForest, cs.Normal → cs.NilFreeF
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.nilFree_of_normal t h.1, RForest.nilFree_of_normal rest h.2⟩
end

theorem RForest.nilFree_trees : ∀ {cs : RForest}, cs.NilFreeF → ∀ t ∈ cs.trees, t.NilFree
  | .nil, _, t, ht => by simp [RForest.trees] at ht
  | .cons u rest, h, t, ht => by
    simp only [RForest.trees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact RForest.nilFree_trees h.2 t ht

theorem RForest.nilFree_ofTrees : ∀ {L : List RTree}, (∀ t ∈ L, t.NilFree) → (RForest.ofTrees L).NilFreeF
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, RForest.nilFree_ofTrees fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

mutual
theorem RTree.nilFree_rerootIn (b k : ℕ) : ∀ (t H : RTree), t.NilFree → H.NilFree → (t.rerootIn b k H).NilFree
  | .equality cs, H, ht, hH => RForest.nilFree_rerootIn b k cs H [] ht.2 hH (by simp)
  | .crossing _ _ _ c, H, ht, hH => RTree.nilFree_rerootIn b k c _ ht hH
  | .readout _ _ _ _, _, _, hH => hH
  | .corner _, _, _, hH => hH

theorem RForest.nilFree_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), cs.NilFreeF →
    H.NilFree → (∀ p ∈ pre, p.NilFree) → (RForest.rerootIn b k cs H pre).NilFree
  | .nil, _, _, _, hH, _ => hH
  | .cons t rest, H, pre, hc, hH, hp => by
    unfold RForest.rerootIn
    split
    · refine RTree.nilFree_rerootIn b k t _ hc.1 ⟨?_, RForest.nilFree_ofTrees fun u hu => ?_⟩
      · cases hr : rest.trees with
        | nil => simp [RForest.ofTrees]
        | cons a l => simp [RForest.ofTrees]
      · rcases List.mem_append.mp hu with hu | hu
        · exact RForest.nilFree_trees hc.2 u hu
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact hH
          · exact hp u (List.mem_reverse.mp hu)
    · exact RForest.nilFree_rerootIn b k rest H (t :: pre) hc.2 hH fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hc.1
        · exact hp p hp'
end

mutual
/-- **The chains of a tree without empty equality tensors made bare have no equality tensor at their roots.** -/
theorem RTree.bare_notEquality : ∀ (acc : Option ℕ) (t : RTree) (s : BState), t.NilFree →
    ∀ u ∈ (RTree.bare acc t s).1, u.NotEquality
  | none, .equality .nil, _, h, _, _ => absurd rfl h.1
  | some _, .equality .nil, _, _, u, hu => by simp [RTree.bare] at hu; subst hu; trivial
  | acc, .equality (.cons a rest), s, h, u, hu => by
    have e : RTree.bare acc (.equality (.cons a rest)) s = RForest.bare acc (.cons a rest) s := by
      cases acc <;> rfl
    rw [e] at hu
    exact RForest.bare_notEquality acc (.cons a rest) s h.2 u hu
  | acc, .crossing _ p inv c, s, h, u, hu => by
    simp only [RTree.bare] at hu
    exact RTree.bare_notEquality _ c _ h u hu
  | none, .readout _ _ _ _, _, _, u, hu => by simp [RTree.bare] at hu; subst hu; trivial
  | some _, .readout _ _ _ _, _, _, u, hu => by simp [RTree.bare] at hu; subst hu; trivial
  | none, .corner _, _, _, u, hu => by simp [RTree.bare] at hu; subst hu; trivial
  | some _, .corner _, _, _, u, hu => by simp [RTree.bare] at hu; subst hu; trivial

theorem RForest.bare_notEquality : ∀ (acc : Option ℕ) (cs : RForest) (s : BState), cs.NilFreeF →
    ∀ u ∈ (RForest.bare acc cs s).1, u.NotEquality
  | _, .nil, _, _, u, hu => by simp [RForest.bare] at hu
  | acc, .cons t rest, s, h, u, hu => by
    simp only [RForest.bare, List.mem_append] at hu
    rcases hu with hu | hu
    · exact RTree.bare_notEquality acc t s h.1 u hu
    · exact RForest.bare_notEquality acc rest _ h.2 u hu
end

theorem RForest.noEquality_ofTrees_hub : ∀ {L : List RTree}, (∀ t ∈ L, t.NotEquality) → (RForest.ofTrees L).NoEquality
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, RForest.noEquality_ofTrees_hub fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- A tree whose split as the move reads the hub has further legs without equality tensors at their roots. -/
def RTree.TailFree (t : RTree) : Prop := ∀ U cz th, hubSplit t = some (U, cz, th) → th.NoEquality

theorem RTree.tailFree_of_normal {t : RTree} (h : t.Normal) : t.TailFree := by
  intro U cz th hs
  rcases hubSplit_shape hs with rfl | ⟨rfl, -⟩
  · exact h.2.1.2
  · trivial

theorem RTree.tailFree_collapse {L : List RTree} (h : ∀ t ∈ L, t.NotEquality) : (RTree.collapse L).TailFree := by
  intro U cz th hs
  rcases hubSplit_shape hs with e | ⟨rfl, -⟩
  · match L, h, e with
    | [], _, e => simp [RTree.collapse] at e
    | [t], h, e =>
      simp only [RTree.collapse] at e
      have := h t List.mem_cons_self
      rw [e] at this
      exact this.elim
    | t :: u :: ts, h, e =>
      simp only [RTree.collapse, RForest.ofTrees, RTree.equality.injEq, RForest.cons.injEq] at e
      rw [← e.2]
      exact RForest.noEquality_ofTrees_hub fun v hv => h v (List.mem_cons_of_mem _ hv)
  · trivial

/-- **After the clearing of a vertex of a record with its trees in normal form, every vertex tree has further legs
without equality tensors at their roots.** -/
theorem clearVertex_tailFree {r : Record} (hN : r.TreesNormal) (x : ℕ) :
    ∀ v ∈ (r.clearVertex x).vertexTrees, v.2.TailFree := by
  have old : ∀ v ∈ r.vertexTrees, v.2.TailFree := by
    intro v hv
    rcases hN.1 v hv with h | h
    · exact RTree.tailFree_of_normal h
    · intro U cz th hs; rw [h] at hs; simp [hubSplit] at hs
  unfold Record.clearVertex
  split
  · exact old
  · rename_i ρ ch gp ws hcd
    intro v hv
    simp only at hv
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact old v hv
    · refine RTree.tailFree_collapse fun t ht => ?_
      have ht' := (List.dropWhile_suffix _).subset ht
      unfold Record.clearData at hcd
      split at hcd
      · rename_i hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at hcd
        obtain ⟨-, rfl, -, -⟩ := hcd
        have hv₀ := hN.1 _ (List.getElem_mem hlt)
        rcases hv₀ with h | h
        · refine RTree.bare_notEquality none _ _ ?_ t ht'
          unfold rerootAt
          split
          · exact RTree.nilFree_rerootIn _ _ _ _ (RTree.nilFree_of_normal _ h) trivial
          · exact RTree.nilFree_of_normal _ h
        · exfalso
          rw [h] at ht
          simp [rerootAt, RTree.bare, RTree.cornerNames, RForest.cornerNames] at ht
          have hc : (RTree.equality RForest.nil).cornerNames = [] := rfl
          simp [List.dropWhile, hc] at ht
      · simp at hcd

/-- **The cleared hub has further legs without equality tensors at their roots**, when the trees of the record are
in normal form. -/
theorem mem_of_lookup_wlp {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [List.lookup, beq_false_of_ne hx] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_wlp h)

theorem wlpClear_hubSplit_noEquality {r : Record} (hN : r.TreesNormal) (d i : ℕ) {U : Option (ℕ × ℕ × Bool)}
    {cz : ℕ} {th : RForest} (hs : hubSplit ((wlpClear r d).vertexTreeAt i) = some (U, cz, th)) : th.NoEquality := by
  unfold Record.vertexTreeAt at hs
  cases hl : (wlpClear r d).vertexTrees.lookup i with
  | none => rw [hl] at hs; simp [hubSplit] at hs
  | some t =>
    rw [hl] at hs
    simp only [Option.getD_some] at hs
    exact clearVertex_tailFree hN _ (i, t) (mem_of_lookup_wlp hl) U cz th hs

end SymPlGH.Paper.Section14Record
