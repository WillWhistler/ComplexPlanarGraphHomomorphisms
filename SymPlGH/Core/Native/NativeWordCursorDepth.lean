module

public import SymPlGH.Core.Native.NativeWordCursor

/-!
# A persistent cut leaves the depth bound unchanged

Count depth in the word DAG. A cursor copies its ancestors as
needed. Each new piece has depth root most its original word.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordNode

variable {A I J : Type*}

/-- The height of a word node, given the heights of its operands. -/
def height (read : I → ℕ) : WordNode A I → ℕ
  | .empty | .letter _ _ => 0
  | .cat a b => max (read a) (read b) + 1
  | .dual a => read a + 1

/-- The height of a mapped node is computed through the map. -/
@[simp] theorem height_map (f : I → J) (read : J → ℕ) (node : WordNode A I) :
    (node.map f).height read = node.height (read ∘ f) := by
  cases node <;> rfl

end WordNode

namespace WordDag

variable {A : Type*}

/-- The greatest number of constructor edges from one node to a
leaf. Sharing adds no edges to the selected path. -/
def height : {n : ℕ} → WordDag A n → Fin n → ℕ
  | _, .nil, i => i.elim0
  | _, .push d node, i => Fin.lastCases (node.height d.height) d.height i

variable {n : ℕ} (d : WordDag A n) (node : WordNode A (Fin n))

/-- Pushing a node keeps the heights of existing nodes. -/
@[simp] theorem height_push_existing (i : Fin n) :
    (d.push node).height i.castSucc = d.height i := by simp [height]

/-- The height of the last node after pushing `node` is the height of `node` computed from the old
    heights. -/
@[simp] theorem height_push_last : (d.push node).height (Fin.last n) = node.height d.height := by simp [height]

/-- The height of a node computed from the table's heights is the height of its address. -/
theorem height_node (i : Fin n) : (d.node i).height d.height = d.height i := by
  induction d with
  | nil => exact i.elim0
  | push old k ih =>
    have keep : (old.push k).height ∘ Fin.castSucc = old.height := funext (height_push_existing old k)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [node_push_last,WordNode.height_map,keep,height_push_last]
    · rw [node_push_castSucc,WordNode.height_map,keep,height_push_existing,ih]

/-- A bound on all addresses, including those introduced by a
persistent cut. -/
def HeightBound {n : ℕ} (d : WordDag A n) (bound : ℕ) : Prop :=
  ∀ i, d.height i ≤ bound

/-- Pushing a node whose height is within the bound keeps the height bound. -/
theorem HeightBound.push {n : ℕ} {d : WordDag A n} {bound : ℕ}
    (old : d.HeightBound bound) (node : WordNode A (Fin n)) (fresh : node.height d.height ≤ bound) :
    (d.push node).HeightBound bound := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [height_push_last] using fresh
  · simpa only [height_push_existing] using old j

namespace Extension

variable {d : WordDag A n}

/-- Pushing a node keeps the heights of existing nodes. -/
@[simp] theorem push_height_existing (p : Extension d) (k : WordNode A (Fin p.size)) (j : Fin p.size) :
    (p.push k).dag.height j.castSucc = p.dag.height j :=
  height_push_existing p.dag k j

/-- The height of the last node after pushing `k` onto an extension is the height of `k` computed
    from the old heights. -/
@[simp] theorem push_height_last (p : Extension d) (k : WordNode A (Fin p.size)) :
    (p.push k).dag.height (Fin.last p.size) = k.height p.dag.height :=
  height_push_last p.dag k

/-- Pushing keeps the heights of embedded nodes. -/
theorem push_keeps_height (p : Extension d) (k : WordNode A (Fin p.size))
    (heights : ∀ j : Fin n, p.dag.height (j.castLE p.grows) = d.height j) (j : Fin n) :
    (p.push k).dag.height (j.castLE (p.push k).grows) = d.height j := by
  rw [show j.castLE (p.push k).grows = (j.castLE p.grows).castSucc by exact Fin.ext rfl]
  rw [push_height_existing,heights]

end Extension
end WordDag

namespace WordCursor

variable {A : Type*} {n : ℕ} {d : WordDag A n} {i : Fin n}

/-- The depth of a cursor is at most the height of its word. -/
theorem depth_le_wordHeight (c : WordCursor d i) : c.depth ≤ d.height i := by
  induction c with
  | before j => exact Nat.zero_le (d.height j)
  | after j => exact Nat.zero_le (d.height j)
  | @catLeft root j k same tail ih =>
    rw [← d.height_node root,same]
    exact Nat.succ_le_succ (Nat.le_trans ih (le_max_left _ _))
  | @catRight root j k same tail ih =>
    rw [← d.height_node root,same]
    exact Nat.succ_le_succ (Nat.le_trans ih (le_max_right _ _))
  | @dual root j same tail ih =>
    rw [← d.height_node root,same]
    exact Nat.succ_le_succ ih

/-- The split preserves the heights of all old addresses. Both
pieces fit within the old root height, and all new addresses
fit within the previous global depth bound. -/
theorem split_preserves_height (c : WordCursor d i) (empty : Fin n) (emptyRead : d.read empty = [])
    (emptyNode : d.node empty = .empty) {bound : ℕ} (bounded : d.HeightBound bound) :
    let result := c.split empty emptyRead
    (∀ j : Fin n, result.extended.dag.height (j.castLE result.extended.grows) = d.height j) ∧
      result.extended.dag.height result.left ≤ d.height i ∧
      result.extended.dag.height result.right ≤ d.height i ∧
      result.extended.dag.HeightBound bound := by
  have emptyHeight : d.height empty = 0 := by rw [← d.height_node empty,emptyNode,WordNode.height]
  induction c with
  | before j =>
      simp [split,WordDag.Extension.initial,emptyHeight,bounded]
      intro k
      exact congrArg d.height (Fin.ext rfl)
  | after j =>
      simp [split,WordDag.Extension.initial,emptyHeight,bounded]
      intro k
      exact congrArg d.height (Fin.ext rfl)
  | @catLeft root j k same tail ih =>
      let r := tail.split empty emptyRead
      let sibling := k.castLE r.extended.grows
      let node : WordNode A (Fin r.extended.size) := .cat r.right sibling
      let next := r.extended.push node
      have read : d.height root = max (d.height j) (d.height k) + 1 := by
        rw [← d.height_node root,same,WordNode.height]
      have newHeight : node.height r.extended.dag.height ≤ d.height root := by
        rw [read,WordNode.height,ih.1 k]
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.le_trans ih.2.2.1 (le_max_left _ _),le_max_right _ _⟩)
      change (∀ u : Fin n, next.dag.height (u.castLE next.grows) = d.height u) ∧
        next.dag.height r.left.castSucc ≤ d.height root ∧ next.dag.height (Fin.last r.extended.size) ≤ d.height root ∧
        next.dag.HeightBound bound
      refine ⟨r.extended.push_keeps_height node ih.1,?_,?_,
        ih.2.2.2.push node (Nat.le_trans newHeight (bounded root))⟩
      · simp only [next,WordDag.Extension.push_height_existing,read]
        exact Nat.le_trans ih.2.1 (Nat.le_trans (le_max_left _ _) (Nat.le_succ _))
      · simpa only [next,WordDag.Extension.push_height_last] using newHeight
  | @catRight root j k same tail ih =>
      let r := tail.split empty emptyRead
      let sibling := j.castLE r.extended.grows
      let node : WordNode A (Fin r.extended.size) := .cat sibling r.left
      let next := r.extended.push node
      have read : d.height root = max (d.height j) (d.height k) + 1 := by
        rw [← d.height_node root,same,WordNode.height]
      have newHeight : node.height r.extended.dag.height ≤ d.height root := by
        rw [read,WordNode.height,ih.1 j]
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨le_max_left _ _,Nat.le_trans ih.2.1 (le_max_right _ _)⟩)
      change (∀ u : Fin n, next.dag.height (u.castLE next.grows) = d.height u) ∧
        next.dag.height (Fin.last r.extended.size) ≤ d.height root ∧ next.dag.height r.right.castSucc ≤ d.height root ∧
        next.dag.HeightBound bound
      refine ⟨r.extended.push_keeps_height node ih.1,?_,?_,
        ih.2.2.2.push node (Nat.le_trans newHeight (bounded root))⟩
      · simpa only [next,WordDag.Extension.push_height_last] using newHeight
      · simp only [next,WordDag.Extension.push_height_existing,read]
        exact Nat.le_trans ih.2.2.1 (Nat.le_trans (le_max_right _ _) (Nat.le_succ _))
  | @dual root j same tail ih =>
      let r := tail.split empty emptyRead
      let leftNode : WordNode A (Fin r.extended.size) := .dual r.right
      let first := r.extended.push leftNode
      let rightNode : WordNode A (Fin first.size) := .dual r.left.castSucc
      let both := first.push rightNode
      have read : d.height root = d.height j + 1 := by rw [← d.height_node root,same,WordNode.height]
      have newLeft : leftNode.height r.extended.dag.height ≤ d.height root := by
        rw [read,WordNode.height]
        exact Nat.succ_le_succ ih.2.2.1
      have newRight : rightNode.height first.dag.height ≤ d.height root := by
        simp only [read,rightNode,WordNode.height,first,WordDag.Extension.push_height_existing]
        exact Nat.succ_le_succ ih.2.1
      have firstBound := ih.2.2.2.push leftNode (Nat.le_trans newLeft (bounded root))
      change (∀ u : Fin n, both.dag.height (u.castLE both.grows) = d.height u) ∧
        both.dag.height (Fin.last r.extended.size).castSucc ≤ d.height root ∧
        both.dag.height (Fin.last first.size) ≤ d.height root ∧ both.dag.HeightBound bound
      refine ⟨first.push_keeps_height rightNode (r.extended.push_keeps_height leftNode ih.1),?_,?_,
        firstBound.push rightNode (Nat.le_trans newRight (bounded root))⟩
      · calc
          _ = first.dag.height (Fin.last r.extended.size) :=
            WordDag.Extension.push_height_existing first rightNode (Fin.last r.extended.size)
          _ = leftNode.height r.extended.dag.height :=
            WordDag.Extension.push_height_last r.extended leftNode
          _ ≤ _ := newLeft
      · simpa only [both,WordDag.Extension.push_height_last] using newRight

end WordCursor
end SymPlGH.NativeOwner
