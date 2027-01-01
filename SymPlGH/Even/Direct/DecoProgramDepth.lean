module

public import SymPlGH.Even.Direct.RecordDecorated

/-!
# The depth of a decorated word program and the size of a piece

See Lemma 14.34. The depth of a node is the length of its longest chain of references to earlier
nodes (`depth`). A prefix or suffix (`DecoProgram.piece`) descends one path and pushes at most one node
per level and one more at the end, so it adds at most `depth + 1` nodes (`length_piece`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

namespace DecoProgram

/-- **The depth of a node**: the longest chain of references to earlier nodes. -/
def depth (ps : DecoProgram) (i : ℕ) : ℕ :=
  match node ps i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then max (depth ps l) (depth ps r) + 1 else depth ps l
      else if _hr : r < i then depth ps r else 0
  | .dual j => if _hj : j < i then depth ps j + 1 else 0
  | .deco _ j => if _hj : j < i then depth ps j + 1 else 0
  | _ => 0
termination_by i
decreasing_by all_goals assumption

/-- Pushing a node adds one node. -/
theorem length_push (ps : DecoProgram) (n : DecoNode) : (push ps n).1.length = ps.length + 1 := by
  simp [push]

/-- **A piece adds at most `depth + 1` nodes.** -/
theorem length_piece (ps : DecoProgram) : ∀ (i k : ℕ) (front : Bool),
    (piece ps i k front).1.length ≤ ps.length + depth ps i + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  rw [piece, depth]
  generalize node ps i = n
  cases n <;> simp only <;> split_ifs
  all_goals first
    | (dsimp only; omega)
    | (simp only [length_push]; omega)
    | (refine le_trans (ih _ ?_ _ _) ?_ <;> first | assumption | omega)
    | (simp only [length_push]
       refine le_trans (Nat.add_le_add_right (ih _ ?_ _ _) 1) ?_ <;> first | assumption | omega)

/-- Appending nodes keeps the nodes at old addresses. -/
theorem node_append (ps extra : DecoProgram) {i : ℕ} (hi : i < ps.length) : node (ps ++ extra) i = node ps i := by
  simp [node, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The node at an address outside the program is empty. -/
theorem node_of_length_le (ps : DecoProgram) {i : ℕ} (hi : ps.length ≤ i) : node ps i = .empty := by
  simp [node, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- The node at the old length after appending `n` is `n`. -/
theorem node_push (ps : DecoProgram) (n : DecoNode) : node (ps ++ [n]) ps.length = n := by
  simp [node]

/-- Appending nodes keeps the depths of the earlier nodes. -/
theorem depth_append (ps extra : DecoProgram) : ∀ i, i < ps.length → depth (ps ++ extra) i = depth ps i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  rw [depth, depth, node_append ps extra hi]
  generalize node ps i = n
  cases n with
  | empty => rfl
  | letter _ => rfl
  | cat l r =>
      by_cases hl : l < i <;> by_cases hr : r < i <;>
        simp only [hl, hr, ↓reduceDIte] <;>
        first
          | rw [ih l hl (by omega), ih r hr (by omega)]
          | rw [ih l hl (by omega)]
          | rw [ih r hr (by omega)]
  | dual j =>
      by_cases hj : j < i <;> simp only [hj, ↓reduceDIte]
      rw [ih j hj (by omega)]
  | deco h j =>
      by_cases hj : j < i <;> simp only [hj, ↓reduceDIte]
      rw [ih j hj (by omega)]

/-- The depths of a program are at most `D`. -/
def DepthLE (ps : DecoProgram) (D : ℕ) : Prop := ∀ i, depth ps i ≤ D

/-- The depth at an address outside the program is zero. -/
theorem depth_le_of_ge (ps : DecoProgram) {i : ℕ} (hi : ps.length ≤ i) : depth ps i = 0 := by
  rw [depth, node_of_length_le ps hi]

/-- **The depth of a pushed node** is one more than the depths it refers to. -/
theorem depthLE_push {ps : DecoProgram} {D : ℕ} (h : DepthLE ps D) (n : DecoNode) :
    DepthLE (push ps n).1 (D + 1) := by
  intro i
  by_cases hi : i < ps.length
  · rw [push, depth_append ps [n] i hi]; exact le_trans (h i) (Nat.le_succ D)
  by_cases he : i = ps.length
  · subst he
    rw [push, depth, node_push ps n]
    cases n with
    | empty => simp
    | letter _ => simp
    | cat l r =>
        by_cases hl : l < ps.length <;> by_cases hr : r < ps.length <;>
          simp only [hl, hr, ↓reduceDIte] <;>
          first
            | (rw [depth_append ps [_] l hl, depth_append ps [_] r hr]; have := h l; have := h r; omega)
            | (rw [depth_append ps [_] l hl]; have := h l; omega)
            | (rw [depth_append ps [_] r hr]; have := h r; omega)
            | omega
    | dual j =>
        by_cases hj : j < ps.length <;> simp only [hj, ↓reduceDIte]
        · rw [depth_append ps [_] j hj]; have := h j; omega
        · omega
    | deco g j =>
        by_cases hj : j < ps.length <;> simp only [hj, ↓reduceDIte]
        · rw [depth_append ps [_] j hj]; have := h j; omega
        · omega
  · rw [push, depth_le_of_ge]
    · omega
    · simp; omega

/-- A pushed concatenation has depth at most one more than its parts. -/
theorem depth_push_cat (qs : DecoProgram) (a b : ℕ) :
    depth (push qs (.cat a b)).1 qs.length ≤ max (depth qs a) (depth qs b) + 1 := by
  rw [push, depth, node_push qs (.cat a b)]
  by_cases ha : a < qs.length <;> by_cases hb : b < qs.length <;> simp only [ha, hb, ↓reduceDIte] <;>
    first
      | (rw [depth_append qs [_] a ha, depth_append qs [_] b hb])
      | (rw [depth_append qs [_] a ha]; omega)
      | (rw [depth_append qs [_] b hb]; omega)
      | omega

/-- A pushed unary node has depth at most one more than its argument. -/
theorem depth_push_unary (qs : DecoProgram) (n : DecoNode) (j : ℕ)
    (hn : n = .dual j ∨ ∃ g, n = .deco g j) : depth (push qs n).1 qs.length ≤ depth qs j + 1 := by
  rw [push, depth, node_push qs n]
  rcases hn with rfl | ⟨g,rfl⟩ <;>
  · by_cases hj : j < qs.length <;> simp only [hj, ↓reduceDIte]
    · rw [depth_append qs [_] j hj]
    · omega

/-- A pushed empty node has depth zero. -/
theorem depth_push_empty (qs : DecoProgram) : depth (push qs .empty).1 qs.length = 0 := by
  rw [push, depth, node_push qs .empty]

/-- Pushing a node of depth at most `D` keeps the depth bound. -/
theorem depthLE_push_of {qs : DecoProgram} {D : ℕ} (h : DepthLE qs D) (n : DecoNode)
    (hn : depth (push qs n).1 qs.length ≤ D) : DepthLE (push qs n).1 D := by
  intro i
  by_cases hi : i < qs.length
  · rw [push, depth_append qs [n] i hi]; exact h i
  by_cases he : i = qs.length
  · subst he; exact hn
  · rw [push, depth_le_of_ge]
    · omega
    · simp; omega

/-- An extension keeps the depth at old addresses. -/
theorem depth_ext_le {qs qs' : DecoProgram} (e : ∃ extra, qs' = qs ++ extra) {j : ℕ} (hj : j < qs.length) :
    depth qs' j = depth qs j := by
  obtain ⟨extra,rfl⟩ := e
  exact depth_append qs extra j hj

/-- **A piece keeps the depth bound** and its node is no deeper than the node it is cut from. -/
theorem depth_piece (ps : DecoProgram) {D : ℕ} (h : DepthLE ps D) : ∀ (i k : ℕ) (front : Bool),
    DepthLE (piece ps i k front).1 D ∧ depth (piece ps i k front).1 (piece ps i k front).2 ≤ depth ps i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  have hiD : depth ps i ≤ D := h i
  have self : depth ps i ≤ depth ps i := le_refl _
  have pushE : DepthLE (push ps .empty).1 D ∧ depth (push ps .empty).1 (push ps .empty).2 ≤ depth ps i := by
    refine ⟨depthLE_push_of h _ (by rw [depth_push_empty]; omega), ?_⟩
    change depth (push ps .empty).1 ps.length ≤ _
    rw [depth_push_empty]; omega
  have depth_i := depth ps i
  rw [piece]
  by_cases h1 : (front && decide (len ps i ≤ k)) = true
  · simp only [h1, ↓reduceIte]; exact ⟨h, self⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (!front && decide (k = 0)) = true
  · simp only [h2, ↓reduceIte]; exact ⟨h, self⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!front && decide (len ps i ≤ k)) = true
  · simp only [h3, ↓reduceIte]; exact pushE
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have hd := (rfl : depth ps i = depth ps i)
  conv at hd => rhs; rw [depth]
  generalize hn : node ps i = n at hd ⊢
  cases n with
  | empty => exact ⟨h, self⟩
  | letter p =>
      simp only
      split_ifs
      · exact pushE
      · exact ⟨h, self⟩
  | cat l r =>
      simp only
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hd ⊢
          have hiL : i < ps.length := lt_length_of_node_ne (by rw [hn]; exact DecoNode.noConfusion)
          split_ifs
          · obtain ⟨a,b⟩ := ih l hl k true; exact ⟨a, by omega⟩
          · obtain ⟨a,b⟩ := ih r hr (k - len ps l) true
            have e := (piece_spec ps r (k - len ps l) true).1
            have bound : depth (push (piece ps r (k - len ps l) true).1 (.cat l (piece ps r (k - len ps l) true).2)).1
                (piece ps r (k - len ps l) true).1.length ≤ depth ps i := by
              refine le_trans (depth_push_cat _ _ _) ?_
              rw [depth_ext_le e (by omega)]
              omega
            exact ⟨depthLE_push_of a _ (le_trans bound hiD), bound⟩
          · obtain ⟨a,b⟩ := ih r hr (k - len ps l) false; exact ⟨a, by omega⟩
          · obtain ⟨a,b⟩ := ih l hl k false
            have e := (piece_spec ps l k false).1
            have bound : depth (push (piece ps l k false).1 (.cat (piece ps l k false).2 r)).1
                (piece ps l k false).1.length ≤ depth ps i := by
              refine le_trans (depth_push_cat _ _ _) ?_
              rw [depth_ext_le e (j := r) (by omega)]
              omega
            exact ⟨depthLE_push_of a _ (le_trans bound hiD), bound⟩
        · simp only [hl, hr, ↓reduceDIte] at hd ⊢
          obtain ⟨a,b⟩ := ih l hl k front; exact ⟨a, by omega⟩
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hd ⊢
          obtain ⟨a,b⟩ := ih r hr k front; exact ⟨a, by omega⟩
        · simp only [hl, hr, ↓reduceDIte] at hd ⊢
          exact ⟨h, self⟩
  | dual j =>
      simp only
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hd ⊢
        obtain ⟨a,b⟩ := ih j hj (len ps j - k) (!front)
        have bound : depth (push (piece ps j (len ps j - k) (!front)).1
            (.dual (piece ps j (len ps j - k) (!front)).2)).1 (piece ps j (len ps j - k) (!front)).1.length ≤
              depth ps i := by
          refine le_trans (depth_push_unary _ _ _ (Or.inl rfl)) ?_
          omega
        exact ⟨depthLE_push_of a _ (le_trans bound hiD), bound⟩
      · simp only [hj, ↓reduceDIte] at hd ⊢
        exact ⟨h, self⟩
  | deco g j =>
      simp only
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hd ⊢
        obtain ⟨a,b⟩ := ih j hj k front
        have bound : depth (push (piece ps j k front).1 (.deco g (piece ps j k front).2)).1
            (piece ps j k front).1.length ≤ depth ps i := by
          refine le_trans (depth_push_unary _ _ _ (Or.inr ⟨g,rfl⟩)) ?_
          omega
        exact ⟨depthLE_push_of a _ (le_trans bound hiD), bound⟩
      · simp only [hj, ↓reduceDIte] at hd ⊢
        exact ⟨h, self⟩

/-- Every depth is at most the address (references point to earlier nodes). -/
theorem depth_le_self (ps : DecoProgram) : ∀ i, depth ps i ≤ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [depth]
  generalize node ps i = n
  cases n with
  | empty => simp
  | letter _ => simp
  | cat l r =>
      by_cases hl : l < i <;> by_cases hr : r < i <;> simp only [hl, hr, ↓reduceDIte] <;>
        first | (have := ih l hl; have := ih r hr; omega) | (have := ih l hl; omega) | (have := ih r hr; omega) | omega
  | dual j =>
      by_cases hj : j < i <;> simp only [hj, ↓reduceDIte]
      · have := ih j hj; omega
      · omega
  | deco g j =>
      by_cases hj : j < i <;> simp only [hj, ↓reduceDIte]
      · have := ih j hj; omega
      · omega

/-- The depths of a program are at most its length. -/
theorem depthLE_length (ps : DecoProgram) : DepthLE ps ps.length := by
  intro i
  by_cases hi : i < ps.length
  · exact le_trans (depth_le_self ps i) hi.le
  · rw [depth_le_of_ge ps (by omega)]; omega


/-- A larger bound. -/
theorem DepthLE.mono {ps : DecoProgram} {D D' : ℕ} (h : DepthLE ps D) (hD : D ≤ D') : DepthLE ps D' :=
  fun i => le_trans (h i) hD

end DecoProgram

end SymPlGH.Record.Direct
