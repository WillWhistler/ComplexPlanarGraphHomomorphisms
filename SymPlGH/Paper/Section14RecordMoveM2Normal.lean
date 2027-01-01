module

public import SymPlGH.Paper.Section14RecordMoveWBReroot

/-!
# Re-rooting keeps the normal form (Lemma 14.23, `Trees`)

A tree in normal form re-rooted at one of its corner leaves, with the leaf of the old root attached at the old root
leg, is again in normal form (`RTree.normal_rerootIn`): an equality tensor on the path is rebuilt with all its legs
but the one towards the new root, the attached part (a crossing, the rebuilt equality tensor or the old root leaf)
never being an equality tensor below an equality tensor, nor a crossing or a readout leaf below a crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **The attached part may stand where the tree stood**: it is in normal form, not an equality tensor when the tree
is one, and neither a crossing nor a readout leaf when the tree is a crossing. -/
def RootOK (t H : RTree) : Prop :=
  H.Normal ∧ (match t with
    | .equality _ => H.NotEquality
    | .crossing _ _ _ _ => H.NotCrossingOrReadout
    | _ => True)

theorem RForest.length_ofTrees_m2 : ∀ ts : List RTree, (RForest.ofTrees ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.length, RForest.length_ofTrees_m2 ts]

theorem RForest.length_trees : ∀ cs : RForest, cs.trees.length = cs.length
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.length, RForest.length_trees rest]

theorem RForest.normal_ofTrees_all : ∀ ts : List RTree, (∀ t ∈ ts, t.Normal) → (RForest.ofTrees ts).Normal
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.normal_ofTrees_all ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.noEquality_ofTrees : ∀ ts : List RTree, (∀ t ∈ ts, t.NotEquality) →
    (RForest.ofTrees ts).NoEquality
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.noEquality_ofTrees ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.normal_trees : ∀ cs : RForest, cs.Normal → ∀ t ∈ cs.trees, t.Normal
  | .nil, _, _, h => by simp [RForest.trees] at h
  | .cons u rest, hn, t, h => by
    simp only [RForest.trees, List.mem_cons] at h
    rcases h with rfl | h
    · exact hn.1
    · exact RForest.normal_trees rest hn.2 t h

theorem RForest.noEquality_trees : ∀ cs : RForest, cs.NoEquality → ∀ t ∈ cs.trees, t.NotEquality
  | .nil, _, _, h => by simp [RForest.trees] at h
  | .cons u rest, hn, t, h => by
    simp only [RForest.trees, List.mem_cons] at h
    rcases h with rfl | h
    · exact hn.1
    · exact RForest.noEquality_trees rest hn.2 t h

mutual
/-- **Re-rooting keeps the normal form.** -/
theorem RTree.normal_rerootIn (b k : ℕ) : ∀ (t H : RTree), t.Normal → RootOK t H → k ∈ t.cornerNames →
    (t.rerootIn b k H).Normal
  | .equality cs, H, hn, hH, hk => by
    obtain ⟨hlen, hne, hcs⟩ := hn
    simp only [RTree.rerootIn]
    exact RForest.normal_rerootIn b k cs H [] hcs hne (by simp) (by simp) hH.1 hH.2 (by simpa using hlen)
      (by simpa [RTree.cornerNames] using hk)
  | .crossing key p inv c, H, hn, hH, hk => by
    obtain ⟨hc₁, hc₂⟩ := hn
    simp only [RTree.rerootIn]
    refine RTree.normal_rerootIn b k c _ hc₂ ⟨⟨hH.2, hH.1⟩, ?_⟩ (by simpa [RTree.cornerNames] using hk)
    cases c <;> simp_all [RTree.NotEquality, RTree.NotCrossingOrReadout]
  | .readout _ _ _ _, H, _, hH, _ => hH.1
  | .corner _, H, _, hH, _ => hH.1

/-- Re-rooting at an equality tensor keeps the normal form, the passed legs and the attached part not being
equality tensors. -/
theorem RForest.normal_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), cs.Normal →
    cs.NoEquality → (∀ t ∈ pre, t.Normal) → (∀ t ∈ pre, t.NotEquality) → H.Normal → H.NotEquality →
    2 ≤ cs.length + pre.length → k ∈ cs.cornerNames → (RForest.rerootIn b k cs H pre).Normal
  | .nil, _, _, _, _, _, _, _, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hn, hne, hpn, hpe, hH, hHe, hlen, hk => by
    simp only [RForest.rerootIn]
    split_ifs with hkt
    · have hE : (RTree.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))).Normal := by
        refine ⟨?_, ?_, ?_⟩
        · rw [RForest.length_ofTrees_m2]
          simp only [List.length_append, List.length_cons, List.length_reverse, RForest.length_trees]
          simp only [RForest.length] at hlen
          omega
        · refine RForest.noEquality_ofTrees _ fun u hu => ?_
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
          rcases hu with hu | rfl | hu
          · exact RForest.noEquality_trees rest hne.2 u hu
          · exact hHe
          · exact hpe u hu
        · refine RForest.normal_ofTrees_all _ fun u hu => ?_
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
          rcases hu with hu | rfl | hu
          · exact RForest.normal_trees rest hn.2 u hu
          · exact hH
          · exact hpn u hu
      refine RTree.normal_rerootIn b k t _ hn.1 ⟨hE, ?_⟩ hkt
      have ht := hne.1
      cases t <;> simp_all [RTree.NotEquality, RTree.NotCrossingOrReadout]
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      refine RForest.normal_rerootIn b k rest H (t :: pre) hn.2 hne.2 ?_ ?_ hH hHe ?_ hkr
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hn.1
        · exact hpn u hu
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hne.1
        · exact hpe u hu
      · simp only [RForest.length, List.length_cons] at hlen ⊢
        omega
end

/-- **A tree in normal form re-rooted at a corner leaf, with a corner leaf attached, is in normal form.** -/
theorem RTree.normal_rerootIn_corner (b k c : ℕ) (t : RTree) (hn : t.Normal) (hk : k ∈ t.cornerNames) :
    (t.rerootIn b k (.corner c)).Normal :=
  RTree.normal_rerootIn b k t _ hn ⟨trivial, by cases t <;> trivial⟩ hk

end SymPlGH.Paper.Section14Record
