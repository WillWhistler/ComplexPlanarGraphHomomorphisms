module

public import SymPlGH.Decision.Even.Open.StateBDTree
public import SymPlGH.Decision.Even.Open.TreeReroot
public import SymPlGH.Decision.Even.Open.Surgery

/-!
# The detached tree is a tree of its shore

Theorem 42.1 (a detached marked tree is retained) and Lemma 14.9 (the separating bigon; the black
leaf petal whose hub has degree two): a tree re-rooted at a leaf `m` with the leaf `nx` at the old root, and a graft
in place of
that leaf, is well formed, reads the letters of its legs and has the listed decoders when the tree and the graft do
(`CTree.wordLegs_rerootIn`, `CTree.detach_ok`). With the contour of `CTree.items_detach` this gives the facts of a
detached piece of the outer region.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : StrandKit} {letters : List ℕ}

/-- **A re-rooted tree reads the letters of its legs** when the tree and the attached tree do. -/
theorem CTree.wordLegs_rerootIn (ltr : ℕ → Letter) {t : CTree} {k : ℕ} (H : CTree) (hwf : t.WF K letters)
    (hk : k ∈ t.leaves) (hword : t.word K = t.legs.map ltr) (hH : H.word K = H.legs.map ltr) :
    (t.rerootIn k H).word K = (t.rerootIn k H).legs.map ltr := by
  obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CTree.word_rerootIn K k t H hwf hk
  have legsOld : t.legs = itemLegs P ++ itemLegs Q := by
    rw [CTree.legs_eq_items t, e₁, List.filterMap_append, List.filterMap_cons]
    rfl
  have legsNew : (t.rerootIn k H).legs = itemLegs Q ++ H.legs ++ itemLegs P := by
    rw [CTree.legs_eq_items (t.rerootIn k H), e₂, List.filterMap_append, List.filterMap_append,
      ← CTree.legs_eq_items H]
    rfl
  have parts : WP = (itemLegs P).map ltr ∧ WQ = (itemLegs Q).map ltr := by
    have joined : WP ++ WQ = (itemLegs P).map ltr ++ (itemLegs Q).map ltr := by
      rw [← e₃, hword, legsOld, List.map_append]
    exact List.append_inj joined (by rw [List.length_map, e₅])
  rw [e₄, legsNew, parts.1, parts.2, hH, List.map_append, List.map_append]

/-- **The detached tree is a tree of its shore**: the tree `T` re-rooted at its leaf `m` with the leaf `nx` at the old
root, and the graft `g` in place of that leaf, is well formed, reads the letters of its legs and has the listed
decoders `ds`, when `T` and `g` are and do. -/
theorem CTree.detach_ok (ltr : ℕ → Letter) (ds : List ℕ) {T g : CTree} {m nx : ℕ} (hwf : T.WF K letters)
    (hword : T.word K = T.legs.map ltr) (hdec : T.DecsIn ds) (hm : m ∈ T.leaves) (gwf : g.WF K letters)
    (gword : g.word K = g.legs.map ltr) (gdec : g.DecsIn ds) :
    ((T.rerootIn m (.leaf nx)).substAt nx g).WF K letters ∧
      ((T.rerootIn m (.leaf nx)).substAt nx g).word K = ((T.rerootIn m (.leaf nx)).substAt nx g).legs.map ltr ∧
      ((T.rerootIn m (.leaf nx)).substAt nx g).DecsIn ds := by
  have rwf : (T.rerootIn m (.leaf nx)).WF K letters := CTree.WF_rerootIn K m T _ trivial hwf
  have rword : (T.rerootIn m (.leaf nx)).word K = (T.rerootIn m (.leaf nx)).legs.map ltr :=
    CTree.wordLegs_rerootIn ltr (.leaf nx) hwf hm hword rfl
  exact ⟨CTree.WF_substAt nx gwf _ rwf, CTree.wordLegs_substAt ltr nx gword _ rwf rword,
    CTree.DecsIn_substAt ds nx gdec _ (CTree.DecsIn_rerootIn ds m T _ trivial hdec)⟩

end SymPlGH.Decision.Even.Open
