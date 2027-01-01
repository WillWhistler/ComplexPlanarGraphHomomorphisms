module

public import SymPlGH.Paper.Section14RecordMoveWLPMembers
public import SymPlGH.Paper.Section14RecordMoveWLPNaming

/-!
# The letters of the legs after the move at a doubled leaf (Lemma 14.11)

The new key of the readout leaf of (B2) is used by no tree of the record (`freshKey_not_mem`). The trees of the record
after the move are read under the new naming as the old trees with their legs renamed (`wlp_tree_cases`), and the
renaming keeps the letters; so every leg of a tree after the move has the letter of its contour
(`letters_mapLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- **The new key is used by no tree of the record.** -/
theorem freshKey_not_mem (r : Record) {t : RTree} (ht : t ∈ r.trees) : r.freshKey ∉ t.keys := by
  intro h
  have : r.freshKey ≤ ((r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, h⟩))
  unfold Record.freshKey at this
  omega

/-- **Renamed legs keep their letters**: if the legs of a tree carry the letters of its contour and the renaming
keeps the letters, so do the renamed legs. -/
theorem letters_mapLegs {K : StrandKit} (ltr : ℕ → Letter) (σ : ℕ → ℕ) (hσ : ∀ x, ltr (σ x) = ltr x) (t : CTree)
    (h : ∀ a ∈ t.legs.zip (t.word K), ltr a.1 = a.2) : ∀ a ∈ (t.mapLegs σ).legs.zip ((t.mapLegs σ).word K),
      ltr a.1 = a.2 := by
  intro a ha
  rw [CTree.legs_mapLegs, CTree.word_mapLegs] at ha
  rw [List.zip_map_left] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  simp only [Prod.map_fst, Prod.map_snd, id]
  rw [hσ]
  exact h b hb

/-- The letters of a contour split along an append of the legs and the words, when the first parts are as long. -/
theorem zip_append_right_mem {α β : Type} {l₁ l₂ : List α} {w₁ w₂ : List β} (hl : l₁.length = w₁.length) {a : α × β}
    (ha : a ∈ l₂.zip w₂) : a ∈ (l₁ ++ l₂).zip (w₁ ++ w₂) := by
  rw [List.zip_append hl]
  exact List.mem_append_right _ ha

theorem zip_append_left_mem {α β : Type} {l₁ l₂ : List α} {w₁ w₂ : List β} (hl : l₁.length = w₁.length) {a : α × β}
    (ha : a ∈ l₁.zip w₁) : a ∈ (l₁ ++ l₂).zip (w₁ ++ w₂) := by
  rw [List.zip_append hl]
  exact List.mem_append_left _ ha

theorem mem_trees_of_vertex {r : Record} {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2 ∈ r.trees :=
  List.mem_append_left _ (List.mem_map_of_mem hw)

theorem mem_of_lookup_some {β : Type} {i : ℕ} {v : β} :
    ∀ {l : List (ℕ × β)}, l.lookup i = some v → (i, v) ∈ l
  | [], h => by simp at h
  | (k, b) :: l, h => by
    simp only [List.lookup] at h
    by_cases e : i = k
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [show (i == k) = false from beq_false_of_ne e] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

theorem stretchAt_mem {r : Record} {i : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchAt i) :
    ∃ s ∈ r.stretches, t ∈ s.2 := by
  unfold Record.stretchAt at ht
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at ht; exact absurd ht List.not_mem_nil
  | some l =>
    rw [hl] at ht
    obtain ⟨s, hs, e⟩ : ∃ s ∈ r.stretches, s.1 = i ∧ s.2 = l := by
      exact ⟨(i, l), mem_of_lookup_some hl, rfl, rfl⟩
    exact ⟨s, hs, e.2 ▸ ht⟩

theorem mem_trees_of_stretchAt {r : Record} {i : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchAt i) : t.2 ∈ r.trees := by
  obtain ⟨s, hs, ht'⟩ := stretchAt_mem ht
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem ht'⟩)

theorem strand_of_stretchAt {r : Record} {nm : Naming} {i : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchAt i) :
    (t.1, t.2.toCTree r.program nm) ∈ r.strandTrees nm := by
  obtain ⟨s, hs, ht'⟩ := stretchAt_mem ht
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht', rfl⟩⟩)

theorem strand_of_vertex {r : Record} {nm : Naming} {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) :
    (r.graph.shore.getD w.1 false, w.2.toCTree r.program nm) ∈ r.strandTrees nm :=
  List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)

/-- **The letters after the move**: every leg of every tree after the move has the letter of its contour, given the
letters before the move, a renaming that keeps the letters, and the letters of the new tree of the hub. -/
theorem wlp_letters {Kt : OpenKit} {K : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt' letters' bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ} (h : wlpStep ops lk r d = some r')
    {nm : Naming} (n : List ℕ) (σ : ℕ → ℕ) (ltr : ℕ → Letter) (hσ : ∀ x, ltr (σ x) = ltr x)
    (hB : Backward r.program) (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hroots : ∀ w ∈ r.vertexTrees, w.1 ≠ d → w.1 ≠ r.graph.leafR₂ d →
      w.1 < r.graph.count ∧ r.graph.leafKeep d w.1 = true)
    (hold : ∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), ltr a.1 = a.2)
    (hhub : ∀ th : RForest, ∀ U cz, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) →
      ∀ a ∈ ((hubAfter (wlpReadout lk r d) th).toCTree r'.program (leafNaming nm r.freshKey n σ)).legs.zip
        (((hubAfter (wlpReadout lk r d) th).toCTree r'.program (leafNaming nm r.freshKey n σ)).word
          (Kt.strand (r'.graph.shore.getD (r.graph.leafRank d (r.graph.leafKi d)) false))), ltr a.1 = a.2)
    (hleaf : ∃ w ∈ r.vertexTrees, w.1 = d ∧ w.2 = r.vertexTreeAt d) :
    ∀ t ∈ r'.strandTrees (leafNaming nm r.freshKey n σ), ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)),
      ltr a.1 = a.2 := by
  obtain ⟨U, cz, th, hs, hg, hv, hst, ⟨more, hp⟩, -⟩ := wlpStep_fields h
  have tree_eq : ∀ t ∈ r.trees, t.toCTree r'.program (leafNaming nm r.freshKey n σ) =
      (t.toCTree r.program nm).mapLegs σ := fun t ht => by
    rw [hp, List.append_assoc]
    exact toCTree_leafNaming nm r.freshKey n σ r.program (lk.prog r d ++ more) hB t (hbelow t ht)
      (freshKey_not_mem r ht)
  intro t ht
  unfold Record.strandTrees at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ht
    rw [hv] at hv'
    rcases mem_leafVertexTrees hv' with rfl | ⟨w, hw, hw₁, hw₂, rfl⟩
    · exact hhub th U cz hs
    · obtain ⟨hlt, hk⟩ := hroots w hw hw₁ hw₂
      have hsh : r'.graph.shore.getD (r.graph.leafRank d w.1) false = r.graph.shore.getD w.1 false := by
        rw [hg]
        exact (DartCode.restrict_getD r.graph (r.graph.leafKeep d) (r.graph.leafLeft d) r.graph.R hlt hk).2.2.1
      simp only [hsh]
      rw [tree_eq w.2 (mem_trees_of_vertex hw)]
      exact letters_mapLegs ltr σ hσ _ (hold _ (strand_of_vertex hw))
  · obtain ⟨s, hs', ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
    rw [hst] at hs'
    rcases mem_leafStretch_tree hs' ht₀ with ⟨i, -, -, hi⟩ | hi
    · simp only
      rw [tree_eq t₀.2 (mem_trees_of_stretchAt hi)]
      exact letters_mapLegs ltr σ hσ _ (hold _ (strand_of_stretchAt hi))
    · simp only
      unfold Record.leafInterval at hi
      rcases List.mem_append.mp hi with hi | hi
      · rw [tree_eq t₀.2 (mem_trees_of_stretchAt hi)]
        exact letters_mapLegs ltr σ hσ _ (hold _ (strand_of_stretchAt hi))
      rcases List.mem_cons.mp hi with rfl | hi
      · -- the tree of the leaf, now a hanging tree
        obtain ⟨w, hw, hw₁, hw₂⟩ := hleaf
        simp only
        rw [← hw₂, tree_eq w.2 (mem_trees_of_vertex hw)]
        have := hold _ (strand_of_vertex (nm := nm) hw)
        rw [hw₁] at this
        exact letters_mapLegs ltr σ hσ _ this
      · rw [tree_eq t₀.2 (mem_trees_of_stretchAt hi)]
        exact letters_mapLegs ltr σ hσ _ (hold _ (strand_of_stretchAt hi))

mutual
theorem RTree.readoutLeaves_spec {b : ℕ} : ∀ t : RTree, t.NodesBelow b →
    ∀ o ∈ t.readoutLeaves, o.1 ∈ t.keys ∧ o.2.2.1 < b
  | .equality cs, h, o, ho => by
    simp only [RTree.readoutLeaves, RTree.keys, RTree.NodesBelow] at ho h ⊢
    exact RForest.readoutLeaves_spec cs h o ho
  | .crossing key p _ c, h, o, ho => by
    simp only [RTree.readoutLeaves, RTree.keys, RTree.NodesBelow] at ho h ⊢
    have := RTree.readoutLeaves_spec c h.2 o ho
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | .readout key k p d, h, o, ho => by
    simp only [RTree.readoutLeaves, RTree.keys, RTree.NodesBelow, List.mem_singleton] at ho h ⊢
    subst ho
    exact ⟨rfl, h⟩
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readoutLeaves_spec {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b →
    ∀ o ∈ cs.readoutLeaves, o.1 ∈ cs.keys ∧ o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, RForest.keys, RForest.NodesBelow, List.mem_append] at ho h ⊢
    rcases ho with ho | ho
    · have := RTree.readoutLeaves_spec t h.1 o ho
      exact ⟨.inl this.1, this.2⟩
    · have := RForest.readoutLeaves_spec rest h.2 o ho
      exact ⟨.inr this.1, this.2⟩
end

/-- **The readout leaves of an old tree read their strings after the move.** -/
theorem readoutWords_old {r : Record} {more : WordProgram} {nm : Naming} {n : List ℕ} {σ : ℕ → ℕ}
    {ltr : ℕ → Letter} (hσ : ∀ x, ltr (σ x) = ltr x) {t : RTree} (ht : t ∈ r.trees)
    (hb : t.NodesBelow r.program.length)
    (hold : ∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map ltr =
      r.program.word o.2.2.1) :
    ∀ o ∈ t.readoutLeaves, (names (leafNaming nm r.freshKey n σ) o.1 readSide 0
      ((r.program ++ more).word o.2.2.1).length).map ltr = (r.program ++ more).word o.2.2.1 := by
  intro o ho
  obtain ⟨hk, hp⟩ := RTree.readoutLeaves_spec t hb o ho
  have hne : o.1 ≠ r.freshKey := fun e => freshKey_not_mem r ht (e ▸ hk)
  rw [WordProgram.word_append _ _ hp]
  have e : names (leafNaming nm r.freshKey n σ) o.1 readSide 0 (r.program.word o.2.2.1).length =
      (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map σ := by
    simp [names, leafNaming, hne]
  rw [e, List.map_map, show ltr ∘ σ = ltr from funext hσ]
  exact hold o ho

/-- **The readout leaves after the move read their strings**, given those before, a renaming that keeps the
letters, and the readout leaves of the new tree of the hub. -/
theorem wlp_readoutWords {K : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt' letters' bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ} (h : wlpStep ops lk r d = some r')
    {nm : Naming} (n : List ℕ) (σ : ℕ → ℕ) (ltr : ℕ → Letter) (hσ : ∀ x, ltr (σ x) = ltr x)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hold : ∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
      (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map ltr = r.program.word o.2.2.1)
    (hhub : ∀ th : RForest, ∀ U cz, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) →
      ∀ o ∈ (hubAfter (wlpReadout lk r d) th).readoutLeaves,
        (names (leafNaming nm r.freshKey n σ) o.1 readSide 0 (r'.program.word o.2.2.1).length).map ltr =
          r'.program.word o.2.2.1)
    (hleaf : ∃ w ∈ r.vertexTrees, w.1 = d ∧ w.2 = r.vertexTreeAt d) :
    ∀ t ∈ r'.rtrees, ∀ o ∈ t.readoutLeaves,
      (names (leafNaming nm r.freshKey n σ) o.1 readSide 0 (r'.program.word o.2.2.1).length).map ltr =
        r'.program.word o.2.2.1 := by
  obtain ⟨U, cz, th, hs, -, hv, hst, ⟨more, hp⟩, -⟩ := wlpStep_fields h
  have old : ∀ t ∈ r.trees, ∀ o ∈ t.readoutLeaves,
      (names (leafNaming nm r.freshKey n σ) o.1 readSide 0 (r'.program.word o.2.2.1).length).map ltr =
        r'.program.word o.2.2.1 := fun t ht => by
    rw [hp, List.append_assoc]
    exact readoutWords_old hσ ht (hbelow t ht) (hold t ht)
  intro t ht
  unfold Record.rtrees at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ht
    rw [hv] at hv'
    rcases mem_leafVertexTrees hv' with rfl | ⟨w, hw, -, -, rfl⟩
    · exact hhub th U cz hs
    · exact old w.2 (mem_trees_of_vertex hw)
  · obtain ⟨s, hs', ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
    rw [hst] at hs'
    rcases mem_leafStretch_tree hs' ht₀ with ⟨i, -, -, hi⟩ | hi
    · exact old t₀.2 (mem_trees_of_stretchAt hi)
    · unfold Record.leafInterval at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact old t₀.2 (mem_trees_of_stretchAt hi)
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨w, hw, -, hw₂⟩ := hleaf
        simp only
        rw [← hw₂]
        exact old w.2 (mem_trees_of_vertex hw)
      · exact old t₀.2 (mem_trees_of_stretchAt hi)

end SymPlGH.Paper.Section14Record
