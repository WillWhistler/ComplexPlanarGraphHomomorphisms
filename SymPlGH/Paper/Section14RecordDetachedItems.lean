module

public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Paper.Section14RecordPlusLegs

/-!
# The string of the box of a detached tree is the string of its items (Lemma 14.22)

The contour string of a tree of a record, read by the kit, is the string of its items (`RTree.items`), when every
readout leaf spells the string of its node: a crossing by the string of a node shows the string and its dual on its
two sides in the order of the items, and a readout leaf is one item. So the map `φ_ψ` of a detached tree goes to the
string of its items (`detachedMap_tgt_items`).

Lemma 14.22, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit

section Spell

variable (K : StrandKit) (ws : WordProgram) (nm : Naming)

mutual
/-- **Every readout leaf of a tree spells the string of its node**: the contour of the tree of the readout is the
string of its node. -/
def RTree.ReadoutsSpell : RTree → Prop
  | .equality cs => RForest.ReadoutsSpell cs
  | .crossing _ _ _ c => RTree.ReadoutsSpell c
  | .readout key k p d => (readoutC nm key k (peel ws p d).1 0 (ws.word p).length).word K = ws.word p
  | .corner _ => True

/-- Every readout leaf of a forest spells the string of its node. -/
def RForest.ReadoutsSpell : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.ReadoutsSpell t ∧ RForest.ReadoutsSpell rest
end

theorem dualWord_dualWord'' (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

mutual
/-- **The contour string of a tree is the string of its items.** -/
theorem toCTree_word_items : ∀ (t : RTree) (l : List Item), t.items = some l → t.ReadoutsSpell K ws nm →
    (t.toCTree ws nm).word K = itemsWord ws l
  | .equality cs, l, h, hs => toCForest_word_items cs l h hs
  | .crossing _ p inv c, l, h, hs => by
      simp only [RTree.items, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      have ih := toCTree_word_items c l' hl' hs
      simp only [RTree.toCTree, CTree.word, ih, crossWord]
      cases inv
      · simp [itemsWord, Item.word, List.flatMap_append]
      · simp [itemsWord, Item.word, List.flatMap_append, dualWord_dualWord'']
  | .readout key k p d, l, h, hs => by
      simp only [RTree.items, Option.some.injEq] at h
      subst h
      simp only [RTree.toCTree]
      rw [hs]
      simp [itemsWord, Item.word]
  | .corner _, l, h, _ => by simp [RTree.items] at h

theorem toCForest_word_items : ∀ (cs : RForest) (l : List Item), cs.items = some l → cs.ReadoutsSpell K ws nm →
    (cs.toCForest ws nm).word K = itemsWord ws l
  | .nil, l, h, _ => by
      simp only [RForest.items, Option.some.injEq] at h
      subst h
      rfl
  | .cons t rest, l, h, ⟨ht, hr⟩ => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨lt, hlt, lr, hlr, rfl⟩ := h
      simp only [RForest.toCForest, CForest.word, toCTree_word_items t lt hlt ht, toCForest_word_items rest lr hlr hr,
        itemsWord, List.flatMap_append]
end

end Spell

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- **The box of a detached tree on the wire `w` starts on `w`**, for every tree. -/
theorem detachedMap_src (t : RTree) (ws : WordProgram) (w : ℕ) : (detachedMap X t ws w).src = [(w, false)] := rfl

/-- **The box of a detached tree goes to the string of its items**, when its readout leaves spell their nodes. -/
theorem detachedMap_tgt_items (t : RTree) (ws : WordProgram) (w : ℕ) (l : List Item) (h : t.items = some l)
    (hs : t.ReadoutsSpell (Ks (routeBlocks X) (sideOf (w / 4))) ws nm0) :
    (detachedMap X t ws w).src = [(w, false)] ∧ (detachedMap X t ws w).tgt = itemsWord ws l :=
  ⟨rfl, toCTree_word_items _ ws nm0 t l h hs⟩

end Route

end SymPlGH.Paper.Section14Record
