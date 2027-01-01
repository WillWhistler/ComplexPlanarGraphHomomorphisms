module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMergeLeaves
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The nodes of the program that do not reach a node (Lemma 14.40)

A node of a program that refers backwards does not reach a later node (`slGood_lt`); a concatenation, a dual or a
letter other than the node does not reach it when its parts do not (`slGood_cat`, `slGood_dual`, `slGood_letter`),
and the parts of a node that does not reach it do not either (`slGood_catL`, `slGood_catR`, `slGood_dualOf`).

The nodes of a tree satisfy a property (`RTree.NodesOK`). The normal form of a tree whose nodes do not reach a node
`q` has the same property when the nodes it appends to the program are not `q`: they are concatenations and duals of
nodes of the tree and of nodes appended before them (`RTree.norm_nodesOK`). The nodes of the items of a tree are nodes
of the tree (`RTree.items_nodesOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Nodes that do not reach a node -/

section Good

variable {W : WordProgram} {q : ℕ}

theorem slGood_lt (hB : Backward W) (hq : q < W.length) {a : ℕ} (ha : a < q) : VacGood W q a :=
  ⟨by omega, fun h => by have := progReach_le hB h (by omega); omega⟩

theorem slGood_cat {a l r : ℕ} (ha : a < W.length) (haq : a ≠ q) (hn : W.getD a .empty = .cat l r)
    (hl : VacGood W q l) (hr : VacGood W q r) : VacGood W q a := by
  refine ⟨ha, fun h => ?_⟩
  cases h with
  | refl => exact haq rfl
  | catL h' h'' => rw [hn] at h'; cases h'; exact hl.2 h''
  | catR h' h'' => rw [hn] at h'; cases h'; exact hr.2 h''
  | dual h' _ => rw [hn] at h'; cases h'

theorem slGood_dual {a l : ℕ} (ha : a < W.length) (haq : a ≠ q) (hn : W.getD a .empty = .dual l)
    (hl : VacGood W q l) : VacGood W q a := by
  refine ⟨ha, fun h => ?_⟩
  cases h with
  | refl => exact haq rfl
  | catL h' _ => rw [hn] at h'; cases h'
  | catR h' _ => rw [hn] at h'; cases h'
  | dual h' h'' => rw [hn] at h'; cases h'; exact hl.2 h''

theorem slGood_letter {a : ℕ} (ha : a < W.length) (haq : a ≠ q) {c : ℕ} {o : Bool}
    (hn : W.getD a .empty = .letter c o) : VacGood W q a := by
  refine ⟨ha, fun h => ?_⟩
  cases h with
  | refl => exact haq rfl
  | catL h' _ => rw [hn] at h'; cases h'
  | catR h' _ => rw [hn] at h'; cases h'
  | dual h' _ => rw [hn] at h'; cases h'

theorem slGood_child_lt (hB : Backward W) {a : ℕ} (ha : a < W.length) :
    (∀ l r, W.getD a .empty = .cat l r → l < a ∧ r < a) ∧ (∀ l, W.getD a .empty = .dual l → l < a) := by
  have := hB a ha
  rw [← List.getD_eq_getElem _ WordNode.empty ha] at this
  refine ⟨fun l r hn => ?_, fun l hn => ?_⟩
  · rw [hn] at this; exact this
  · rw [hn] at this; exact this

theorem slGood_catL (hB : Backward W) {a l r : ℕ} (h : VacGood W q a) (hn : W.getD a .empty = .cat l r) :
    VacGood W q l :=
  ⟨by have := ((slGood_child_lt hB h.1).1 l r hn).1; have := h.1; omega, fun h' => h.2 (.catL hn h')⟩

theorem slGood_catR (hB : Backward W) {a l r : ℕ} (h : VacGood W q a) (hn : W.getD a .empty = .cat l r) :
    VacGood W q r :=
  ⟨by have := ((slGood_child_lt hB h.1).1 l r hn).2; have := h.1; omega, fun h' => h.2 (.catR hn h')⟩

theorem slGood_dualOf (hB : Backward W) {a l : ℕ} (h : VacGood W q a) (hn : W.getD a .empty = .dual l) :
    VacGood W q l :=
  ⟨by have := (slGood_child_lt hB h.1).2 l hn; have := h.1; omega, fun h' => h.2 (.dual hn h')⟩

/-- The node at a place of a program extending a list of nodes. -/
theorem getD_of_prefix {A more : WordProgram} (hW : W = A ++ more) {i : ℕ} (hi : i < A.length) :
    W.getD i .empty = A.getD i .empty := by
  rw [hW]; exact List.getD_append _ _ _ _ hi

end Good

/-! ## The nodes of a tree -/

mutual
/-- **Every node of the program that a tree refers to satisfies `G`.** -/
def RTree.NodesOK (G : ℕ → Prop) : RTree → Prop
  | .equality cs => cs.NodesOK G
  | .crossing _ p _ c => G p ∧ c.NodesOK G
  | .readout _ _ p _ => G p
  | .corner _ => True

/-- Every node of the program that a forest refers to satisfies `G`. -/
def RForest.NodesOK (G : ℕ → Prop) : RForest → Prop
  | .nil => True
  | .cons t rest => t.NodesOK G ∧ rest.NodesOK G
end

mutual
theorem RTree.nodesOK_of_below {G : ℕ → Prop} {b : ℕ} (hG : ∀ p < b, G p) :
    ∀ t : RTree, t.NodesBelow b → t.NodesOK G
  | .equality cs, h => RForest.nodesOK_of_below hG cs h
  | .crossing _ p _ c, h => ⟨hG p h.1, RTree.nodesOK_of_below hG c h.2⟩
  | .readout _ _ p _, h => hG p h
  | .corner _, _ => trivial

theorem RForest.nodesOK_of_below {G : ℕ → Prop} {b : ℕ} (hG : ∀ p < b, G p) :
    ∀ cs : RForest, cs.NodesBelow b → cs.NodesOK G
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.nodesOK_of_below hG t h.1, RForest.nodesOK_of_below hG rest h.2⟩
end

theorem RForest.nodesOK_ofTrees {G : ℕ → Prop} : ∀ ts : List RTree, (∀ u ∈ ts, u.NodesOK G) →
    (RForest.ofTrees ts).NodesOK G
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.nodesOK_ofTrees ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.nodesOK_trees {G : ℕ → Prop} : ∀ cs : RForest, cs.NodesOK G → ∀ u ∈ cs.trees, u.NodesOK G
  | .nil, _, u, hu => by simp [RForest.trees] at hu
  | .cons t rest, h, u, hu => by
    simp only [RForest.trees, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h.1
    · exact RForest.nodesOK_trees rest h.2 u hu

theorem RTree.nodesOK_collapse {G : ℕ → Prop} : ∀ ts : List RTree, (∀ u ∈ ts, u.NodesOK G) →
    (RTree.collapse ts).NodesOK G
  | [], _ => trivial
  | [t], h => h t List.mem_cons_self
  | t :: u :: ts, h => RForest.nodesOK_ofTrees (t :: u :: ts) h

theorem RTree.nodesOK_spliceOne {G : ℕ → Prop} (t : RTree) (h : t.NodesOK G) : ∀ u ∈ t.spliceOne, u.NodesOK G := by
  cases t with
  | equality cs => exact RForest.nodesOK_trees cs h
  | crossing k p i c => intro u hu; simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact h
  | readout k k' p d => intro u hu; simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact h
  | corner c => intro u hu; simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact h

/-! ## The normal form keeps the nodes away from a node -/

section Norm

variable {W : WordProgram} {q : ℕ}

/-- **A crossing over a tree in normal form keeps the nodes away from `q`**, when its appended nodes are not `q`. -/
theorem RTree.crossOn_nodesOK (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ)
    (hW : ∃ more, W = (RTree.crossOn key p inv c s).2.1.1 ++ more)
    (hnq : ∀ a, s.1.length ≤ a → a < (RTree.crossOn key p inv c s).2.1.1.length → a ≠ q)
    (hp : VacGood W q p) (hc : c.NodesOK (VacGood W q)) :
    (RTree.crossOn key p inv c s).1.NodesOK (VacGood W q) := by
  obtain ⟨more, hW⟩ := hW
  match c with
  | .equality .nil => exact trivial
  | .equality (.cons t rest) => exact ⟨hp, hc⟩
  | .corner cc => exact ⟨hp, hc⟩
  | .crossing k₂ p₂ inv₂ c₂ =>
    refine ⟨?_, hc.2⟩
    have hp₂ := hc.1
    simp only [RTree.crossOn] at hW hnq ⊢
    set ws := s.1 with hws
    unfold mergeNodes at hW hnq ⊢
    split
    · rename_i he
      simp only [he, ite_true] at hW hnq
      have hn : W.getD ws.length .empty = mergeNode p p₂ inv := by
        rw [getD_of_prefix hW (by simp)]; simp [he]
      have hL : ws.length < W.length := by rw [hW]; simp
      have hq' := hnq ws.length (le_refl _) (by simp)
      unfold mergeNode at hn
      split at hn
      · exact slGood_cat hL hq' hn hp hp₂
      · exact slGood_cat hL hq' hn hp₂ hp
    · rename_i he
      simp only [he, ite_false] at hW hnq
      split
      · rename_i hi
        simp only [hi, ite_true] at hW hnq
        have hL : ws.length + 1 < W.length := by rw [hW]; simp
        have hn₀ : W.getD ws.length .empty = .dual p := by rw [getD_of_prefix hW (by simp)]; simp
        have hn₁ : W.getD (ws.length + 1) .empty = .cat p₂ ws.length := by rw [getD_of_prefix hW (by simp)]; simp
        have g₀ := slGood_dual (by omega) (hnq ws.length (le_refl _) (by simp)) hn₀ hp
        exact slGood_cat hL (hnq _ (by omega) (by simp)) hn₁ hp₂ g₀
      · rename_i hi
        simp only [hi] at hW hnq
        have hL : ws.length + 1 < W.length := by rw [hW]; simp
        have hn₀ : W.getD ws.length .empty = .dual p₂ := by rw [getD_of_prefix hW (by simp)]; simp
        have hn₁ : W.getD (ws.length + 1) .empty = .cat ws.length p := by rw [getD_of_prefix hW (by simp)]; simp
        have g₀ := slGood_dual (by omega) (hnq ws.length (le_refl _) (by simp)) hn₀ hp₂
        exact slGood_cat hL (hnq _ (by omega) (by simp)) hn₁ g₀ hp
  | .readout kr k z d =>
    have hz : VacGood W q z := hc
    simp only [RTree.crossOn] at hW hnq ⊢
    show VacGood W q (s.1.length + 2)
    set ws := s.1 with hws
    have hL : ws.length + 2 < W.length := by rw [hW]; cases inv <;> simp [absorbNodes]
    have hq₀ := hnq ws.length (le_refl _) (by cases inv <;> simp [absorbNodes])
    have hq₁ := hnq (ws.length + 1) (by omega) (by cases inv <;> simp [absorbNodes])
    have hq₂ := hnq (ws.length + 2) (by omega) (by cases inv <;> simp [absorbNodes])
    have hn₀ : W.getD ws.length .empty = .dual p := by
      rw [getD_of_prefix hW (by cases inv <;> simp [absorbNodes])]; cases inv <;> simp [absorbNodes]
    have g₀ := slGood_dual (by omega) hq₀ hn₀ hp
    cases inv
    · have hn₁ : W.getD (ws.length + 1) .empty = .cat ws.length z := by
        rw [getD_of_prefix hW (by simp [absorbNodes])]; simp [absorbNodes]
      have hn₂ : W.getD (ws.length + 2) .empty = .cat (ws.length + 1) p := by
        rw [getD_of_prefix hW (by simp [absorbNodes])]; simp [absorbNodes]
      exact slGood_cat hL hq₂ hn₂ (slGood_cat (by omega) hq₁ hn₁ g₀ hz) hp
    · have hn₁ : W.getD (ws.length + 1) .empty = .cat p z := by
        rw [getD_of_prefix hW (by simp [absorbNodes])]; simp [absorbNodes]
      have hn₂ : W.getD (ws.length + 2) .empty = .cat (ws.length + 1) ws.length := by
        rw [getD_of_prefix hW (by simp [absorbNodes])]; simp [absorbNodes]
      exact slGood_cat hL hq₂ hn₂ (slGood_cat (by omega) hq₁ hn₁ hp hz) g₀

mutual
/-- **The normal form of a tree whose nodes do not reach `q` has nodes that do not reach `q`**, when the nodes it
appends to the program are not `q`. -/
theorem RTree.norm_nodesOK : ∀ (t : RTree) (s : WordProgram × ℕ), (∃ more, W = (t.norm s).2.1.1 ++ more) →
    (∀ a, s.1.length ≤ a → a < (t.norm s).2.1.1.length → a ≠ q) → t.NodesOK (VacGood W q) →
    (t.norm s).1.NodesOK (VacGood W q)
  | .equality cs, s, hW, hnq, h => by
    simp only [RTree.norm] at hW hnq ⊢
    exact RTree.nodesOK_collapse _ (RForest.norm_nodesOK cs s hW hnq h)
  | .crossing key p inv c, s, hW, hnq, h => by
    simp only [RTree.norm] at hW hnq ⊢
    obtain ⟨m₂, h₂⟩ := RTree.crossOn_grow key p inv (c.norm s).1 (c.norm s).2.1
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow c s
    obtain ⟨more, hW'⟩ := hW
    have hc := RTree.norm_nodesOK c s ⟨m₂ ++ more, by rw [hW', h₂, List.append_assoc]⟩
      (fun a ha ha' => hnq a ha (by rw [h₂, List.length_append]; omega)) h.2
    refine RTree.crossOn_nodesOK key p inv _ _ ⟨more, hW'⟩ (fun a ha ha' => hnq a ?_ ha') h.1 hc
    rw [h₁, List.length_append] at ha; omega
  | .readout _ _ _ _, _, _, _, h => h
  | .corner _, _, _, _, h => h

theorem RForest.norm_nodesOK : ∀ (cs : RForest) (s : WordProgram × ℕ), (∃ more, W = (cs.norm s).2.1.1 ++ more) →
    (∀ a, s.1.length ≤ a → a < (cs.norm s).2.1.1.length → a ≠ q) → cs.NodesOK (VacGood W q) →
    ∀ u ∈ (cs.norm s).1, u.NodesOK (VacGood W q)
  | .nil, _, _, _, _ => by simp [RForest.norm]
  | .cons t rest, s, hW, hnq, h => by
    simp only [RForest.norm] at hW hnq ⊢
    obtain ⟨m₂, h₂⟩ := RForest.norm_grow rest (t.norm s).2.1
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨more, hW'⟩ := hW
    have ht := RTree.norm_nodesOK t s ⟨m₂ ++ more, by rw [hW', h₂, List.append_assoc]⟩
      (fun a ha ha' => hnq a ha (by rw [h₂, List.length_append]; omega)) h.1
    have hr := RForest.norm_nodesOK rest (t.norm s).2.1 ⟨more, hW'⟩
      (fun a ha ha' => hnq a (by rw [h₁, List.length_append] at ha; omega) ha') h.2
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact RTree.nodesOK_spliceOne _ ht u hu
    · exact hr u hu
end

end Norm

/-! ## The items of a tree -/

mutual
/-- **The nodes of the items of a tree are nodes of the tree.** -/
theorem RTree.items_nodesOK {G : ℕ → Prop} : ∀ (t : RTree) (l : List Item), t.items = some l → t.NodesOK G →
    ∀ i b, Item.node i b ∈ l → G i
  | .equality cs, l, hl, h, i, b, hm => RForest.items_nodesOK cs l hl h i b hm
  | .crossing _ p inv c, l, hl, h, i, b, hm => by
    simp only [RTree.items, Option.map_eq_some_iff] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    have ih := RTree.items_nodesOK c l₀ hl₀ h.2
    split at hm <;>
    · simp only [List.cons_append, List.mem_cons, List.mem_append, Item.node.injEq] at hm
      rcases hm with ⟨rfl, -⟩ | hm | ⟨rfl, -⟩ | hm
      · exact h.1
      · exact ih i b hm
      · exact h.1
      · simp at hm
  | .readout _ _ p _, l, hl, h, i, b, hm => by
    simp only [RTree.items, Option.some.injEq] at hl
    subst hl
    simp only [List.mem_singleton, Item.node.injEq] at hm
    rw [hm.1]; exact h
  | .corner _, l, hl, _, _, _, _ => by simp [RTree.items] at hl

theorem RForest.items_nodesOK {G : ℕ → Prop} : ∀ (cs : RForest) (l : List Item), cs.items = some l → cs.NodesOK G →
    ∀ i b, Item.node i b ∈ l → G i
  | .nil, l, hl, _, i, b, hm => by
    simp only [RForest.items, Option.some.injEq] at hl; subst hl; simp at hm
  | .cons t rest, l, hl, h, i, b, hm => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := hl
    rcases List.mem_append.mp hm with hm | hm
    · exact RTree.items_nodesOK t l₁ hl₁ h.1 i b hm
    · exact RForest.items_nodesOK rest l₂ hl₂ h.2 i b hm
end

theorem dualItems_node {l : List Item} {i : ℕ} {b : Bool} (h : Item.node i b ∈ dualItems l) :
    ∃ b', Item.node i b' ∈ l := by
  simp only [dualItems, List.mem_map, List.mem_reverse] at h
  obtain ⟨it, hit, he⟩ := h
  cases it with
  | node j c => simp only [Item.dual, Item.node.injEq] at he; exact ⟨c, he.1 ▸ hit⟩
  | wire a => simp [Item.dual] at he

end SymPlGH.Paper.Section14Record
