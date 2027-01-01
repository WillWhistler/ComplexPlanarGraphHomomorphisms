module

public import SymPlGH.Even.Direct.DerivedAddrs

/-!
# The nodes and the spines of the copies of the recipe words

Lemma 14.37 (every stored word has an immutable address). The copy of the tree of an address writes
the copies of the children before their node, the left one first,
so its root reads its children at the roots of their copies: the last copy ends just before the root and the first one
the size of the tree of the last before that (`copyRootNode`, `getD_copyTree`). Along the right spine of a word the
copies of the pieces lie at the prefix sums of the sizes of their trees from the first address of the copy
(`catSpine_copy`). So the node at the copy of a recipe word, its leg and the pieces of its spine are read off the word
program of the drawing and the sizes of its trees, none of the copies being written.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (ws : WordProgram)

/-- **The node at the root `R` of the copy of the tree of `a`**, read in the word program: the children at the roots
of their copies, a child not before its node at the root itself. -/
def copyRootNode (a R : ℕ) : WordNode ℕ ℕ :=
  match ws.getD a .empty with
  | .cat l r =>
    .cat (if l < a then (if r < a then R - 1 - treeSize ws r else R - 1) else R) (if r < a then R - 1 else R)
  | .dual x => .dual (if x < a then R - 1 else R)
  | n => n

/-- **A root of the copy of a tree** in a program: the root of a copy of the tree, from its first address, whose program
the program extends. -/
def IsCopyRoot (P : DecoProgram) (a R start : ℕ) : Prop :=
  ∃ (ps : DecoProgram) (labs : List StrandStart), Ext (copyTree ws ps a labs).1 P ∧
    (copyTree ws ps a labs).2 = R ∧ ps.length = start

/-- A copy root ends the copied tree and lies inside the program. -/
theorem IsCopyRoot.root {ws : WordProgram} {P : DecoProgram} {a R start : ℕ} (h : IsCopyRoot ws P a R start) :
    R + 1 = start + treeSize ws a ∧ R < P.length := by
  obtain ⟨ps, labs, he, rfl, rfl⟩ := h
  exact ⟨snd_copyTree ws a ps labs, lt_of_lt_of_le (copyTree_lt ws a ps labs) he.length⟩

/-- An extension keeps the nodes at old addresses. -/
theorem node_ext_of {P Q : DecoProgram} (h : Ext P Q) {j : ℕ} (hj : j < P.length) : Q.node j = P.node j := by
  obtain ⟨extra, rfl⟩ := h
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]

/-- The node at the old length after appending `n` is `n`. -/
theorem node_append_singleton (X : DecoProgram) (n : DecoNode) : DecoProgram.node (X ++ [n]) X.length = n := by
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **The root of a copy reads its children at the roots of their copies.** -/
theorem getD_copyTree (a : ℕ) (ps : DecoProgram) (labs : List StrandStart) (P : DecoProgram)
    (h : Ext (copyTree ws ps a labs).1 P) :
    (eraseDecorated P).getD (copyTree ws ps a labs).2 .empty = copyRootNode ws a (copyTree ws ps a labs).2 := by
  rw [getD_eraseDecorated, node_ext_of h (copyTree_lt ws a ps labs)]
  unfold copyRootNode
  cases hn : ws.getD a .empty with
  | empty =>
      rw [copyTree, hn]
      simp only [DecoProgram.push]
      rw [node_append_singleton]
      rfl
  | letter x d =>
      rw [copyTree, hn]
      simp only [DecoProgram.push]
      rw [node_append_singleton]
      rfl
  | cat l r =>
      rw [copyTree, hn]
      simp only [DecoProgram.push]
      rw [node_append_singleton]
      simp only [DecoNode.eraseAt]
      by_cases hl : l < a <;> by_cases hr : r < a <;> simp only [hl, hr, ↓reduceDIte, ↓reduceIte]
      · have h1 := snd_copyTree ws l ps (labs.take (ws.word l).length)
        have h3 := length_copyTree ws l ps (labs.take (ws.word l).length)
        have h2 := snd_copyTree ws r (copyTree ws ps l (labs.take (ws.word l).length)).1
          (labs.drop (ws.word l).length)
        have h4 := length_copyTree ws r (copyTree ws ps l (labs.take (ws.word l).length)).1
          (labs.drop (ws.word l).length)
        congr 1 <;> omega
      · have h1 := snd_copyTree ws l ps (labs.take (ws.word l).length)
        have h3 := length_copyTree ws l ps (labs.take (ws.word l).length)
        congr 1
        omega
      · have h2 := snd_copyTree ws r ps (labs.drop 0)
        have h4 := length_copyTree ws r ps (labs.drop 0)
        congr 1
        omega
  | dual x =>
      rw [copyTree, hn]
      simp only [DecoProgram.push]
      rw [node_append_singleton]
      simp only [DecoNode.eraseAt]
      by_cases hx : x < a <;> simp only [hx, ↓reduceDIte, ↓reduceIte]
      · have h1 := snd_copyTree ws x ps labs.reverse
        have h3 := length_copyTree ws x ps labs.reverse
        congr 1
        omega

variable {ws}

/-- The erased program at a copy root is the copy root node. -/
theorem IsCopyRoot.getD {P : DecoProgram} {a R start : ℕ} (h : IsCopyRoot ws P a R start) :
    (eraseDecorated P).getD R .empty = copyRootNode ws a R := by
  obtain ⟨ps, labs, he, rfl, -⟩ := h
  exact getD_copyTree ws a ps labs P he

/-- A copy root is a copy of the address. -/
theorem IsCopyRoot.copy_rel {P : DecoProgram} {a R start : ℕ} (h : IsCopyRoot ws P a R start) :
    CopyRel ws (eraseDecorated P) a R := by
  obtain ⟨ps, labs, he, rfl, -⟩ := h
  exact copyTree_copyRel ws a ps labs P he

/-- **The copy of the right child of a concatenation ends just before the copy of the node.** -/
theorem IsCopyRoot.cat_right {P : DecoProgram} {a R start l r : ℕ} (h : IsCopyRoot ws P a R start)
    (hn : ws.getD a .empty = .cat l r) (hr : r < a) :
    IsCopyRoot ws P r (R - 1) (start + if l < a then treeSize ws l else 0) := by
  obtain ⟨ps, labs, he, rfl, rfl⟩ := h
  have hc := copyTree_ext ws
  rw [copyTree, hn] at he ⊢
  simp only [DecoProgram.push] at he ⊢
  by_cases hl : l < a <;> simp only [hl, hr, ↓reduceDIte, ↓reduceIte] at he ⊢
  · refine ⟨(copyTree ws ps l (labs.take (ws.word l).length)).1, labs.drop (ws.word l).length,
      Ext.trans ⟨_, rfl⟩ he, ?_, ?_⟩
    · have := snd_copyTree ws r (copyTree ws ps l (labs.take (ws.word l).length)).1 (labs.drop (ws.word l).length)
      have := length_copyTree ws r (copyTree ws ps l (labs.take (ws.word l).length)).1 (labs.drop (ws.word l).length)
      omega
    · exact length_copyTree ws l ps _
  · refine ⟨ps, labs.drop 0, Ext.trans ⟨_, rfl⟩ he, ?_, by simp⟩
    have := snd_copyTree ws r ps (labs.drop 0)
    have := length_copyTree ws r ps (labs.drop 0)
    omega

/-- **The copy of the left child of a concatenation starts the copy of the node.** -/
theorem IsCopyRoot.cat_left {P : DecoProgram} {a R start l r : ℕ} (h : IsCopyRoot ws P a R start)
    (hn : ws.getD a .empty = .cat l r) (hl : l < a) :
    IsCopyRoot ws P l (start + treeSize ws l - 1) start := by
  obtain ⟨ps, labs, he, rfl, rfl⟩ := h
  rw [copyTree, hn] at he
  simp only [DecoProgram.push] at he
  refine ⟨ps, labs.take (ws.word l).length, ?_, ?_, rfl⟩
  · by_cases hr : r < a <;> simp only [hl, hr, ↓reduceDIte, ↓reduceIte] at he
    · exact Ext.trans (copyTree_ext ws r _ _) (Ext.trans ⟨_, rfl⟩ he)
    · exact Ext.trans ⟨_, rfl⟩ he
  · have := snd_copyTree ws l ps (labs.take (ws.word l).length)
    omega

/-- **The copy of the child of a dual ends just before the copy of the node.** -/
theorem IsCopyRoot.dual {P : DecoProgram} {a R start x : ℕ} (h : IsCopyRoot ws P a R start)
    (hn : ws.getD a .empty = .dual x) (hx : x < a) : IsCopyRoot ws P x (R - 1) start := by
  obtain ⟨ps, labs, he, rfl, rfl⟩ := h
  rw [copyTree, hn] at he ⊢
  simp only [DecoProgram.push] at he ⊢
  simp only [hx, ↓reduceDIte] at he ⊢
  refine ⟨ps, labs.reverse, Ext.trans ⟨_, rfl⟩ he, ?_, rfl⟩
  have := snd_copyTree ws x ps labs.reverse
  have := length_copyTree ws x ps labs.reverse
  omega

/-- **The spine of a copy**: the copies of the pieces of the spine lie at the prefix sums of the sizes of their trees
from the first address of the copy. -/
theorem catSpine_copy : ∀ (f : ℕ) {P : DecoProgram} {a R start : ℕ}, IsCopyRoot ws P a R start →
    catSpine (eraseDecorated P) f R =
      (catSpine ws f a).mapIdx fun i _ => start + (((catSpine ws f a).take (i + 1)).map (treeSize ws)).sum - 1
  | 0, P, a, R, start, h => by
      have hr := h.root.1
      simp only [catSpine, List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      congr 1
      omega
  | f + 1, P, a, R, start, h => by
      have hr := h.root.1
      rw [catSpine, catSpine, h.getD]
      unfold copyRootNode
      cases hn : ws.getD a .empty with
      | cat c r =>
          simp only
          have hTa := treeSize_cat hn
          by_cases hcr : c < a ∧ r < a
          · rw [ite_eq_left hcr]
            simp only [hcr.1, hcr.2, ↓reduceIte] at hTa ⊢
            have hT := one_le_treeSize ws c
            rw [ite_eq_left ⟨by omega, by omega⟩, catSpine_copy f (h.cat_right hn hcr.2), List.mapIdx_cons]
            simp only [hcr.1, ↓reduceIte, List.take_succ_cons, List.map_cons, List.sum_cons, List.take_zero,
              List.map_nil, List.sum_nil, add_zero]
            congr 1
            · omega
            · apply List.ext_getElem (by simp)
              intro n h1 h2
              simp only [List.getElem_mapIdx]
              omega
          · rw [ite_eq_right hcr]
            simp only [List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
            rw [ite_eq_right]
            · congr 1
              omega
            · intro hh
              apply hcr
              constructor
              · by_contra hc
                simp only [hc, ↓reduceIte] at hh
                omega
              · by_contra hr'
                simp only [hr', ↓reduceIte] at hh
                omega
      | empty => rfl
      | letter x d =>
          simp only [List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          congr 1
          omega
      | dual x =>
          simp only [List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          congr 1
          omega

end SymPlGH.Record.Direct
