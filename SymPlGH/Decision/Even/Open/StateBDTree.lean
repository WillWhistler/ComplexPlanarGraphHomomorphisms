module

public import SymPlGH.Decision.Even.Open.StateBO
public import SymPlGH.Decision.Even.Open.StatePass

/-!
# The detached tree of an outer black bigon

Lemma 14.9 (the separating bigon) and Theorem 42.1 (a detached marked
tree is retained): when the endpoint `x` of an outer black bigon has degree two, its tree, rooted at the corner
`P_x` and reading
its white corner `P ++ m :: Q` around its mark `m`, becomes the tree rooted at `m` with the graft at `P_x` in place of
the old root (`CTree.rerootIn`, `CTree.substAt`). Its contour is `Q ++ g ++ P` (`CTree.items_detach`): read from the
mark, it is the reading of the side of `x` in `bo_split`, with no run on that side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The contour of the detached tree**: a tree with contour `P ++ m :: Q`, distinct leaves and no leaf `nx`,
re-rooted at its leaf `m` with the leaf `nx` at the old root and the graft `g` in place of that leaf, reads
`Q ++ g ++ P`. -/
theorem CTree.items_detach {T g : CTree} {m nx : ℕ} {P Q : List Item} (hT : T.items = P ++ Sum.inr m :: Q)
    (hnd : T.leaves.Nodup) (hnx : nx ∉ T.leaves) :
    ((T.rerootIn m (.leaf nx)).substAt nx g).items = Q ++ g.items ++ P := by
  have rights : T.leaves = itemRights P ++ m :: itemRights Q := by
    rw [CTree.leaves_eq_items, hT]
    show itemRights (P ++ Sum.inr m :: Q) = _
    rw [itemRights_append]
    rfl
  have hm : m ∈ T.leaves := by
    rw [rights]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨P', Q', e₁, e₂⟩ := CTree.items_rerootIn m (.leaf nx) T hm
  rw [rights] at hnd hnx
  obtain ⟨-, ndQ, apart⟩ := List.nodup_append.mp hnd
  have nP : Sum.inr m ∉ P := fun h => apart m (mem_itemRights.mpr h) m List.mem_cons_self rfl
  have nQ : Sum.inr m ∉ Q := fun h => (List.nodup_cons.mp ndQ).1 (mem_itemRights.mpr h)
  obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem nP nQ).mp (hT.symm.trans e₁)
  have offP : ∀ i ∈ P, i ≠ Sum.inr nx := fun i hi e =>
    hnx (List.mem_append_left _ (mem_itemRights.mpr (e ▸ hi)))
  have offQ : ∀ i ∈ Q, i ≠ Sum.inr nx := fun i hi e =>
    hnx (List.mem_append_right _ (List.mem_cons_of_mem _ (mem_itemRights.mpr (e ▸ hi))))
  rw [CTree.items_substAt, e₂, List.flatMap_append, List.flatMap_append,
    flatMap_replace_of_not_mem nx g.items Q offQ, flatMap_replace_of_not_mem nx g.items P offP]
  simp [CTree.items]

/-- **The leaves of the detached tree**: those of the old contour around the mark and those of the graft. -/
theorem CTree.leaves_detach {T g : CTree} {m nx : ℕ} {P Q : List Item} (hT : T.items = P ++ Sum.inr m :: Q)
    (hnd : T.leaves.Nodup) (hnx : nx ∉ T.leaves) :
    ((T.rerootIn m (.leaf nx)).substAt nx g).leaves = itemRights Q ++ g.leaves ++ itemRights P := by
  rw [CTree.leaves_eq_items, CTree.items_detach hT hnd hnx]
  show itemRights (Q ++ g.items ++ P) = _
  rw [itemRights_append, itemRights_append, CTree.leaves_eq_items g]
  rfl

end SymPlGH.Decision.Even.Open
