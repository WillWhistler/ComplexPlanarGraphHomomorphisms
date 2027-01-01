module

public import SymPlGH.Paper.Section14RecordMoveM2InvItemsMain3
public import SymPlGH.Paper.Section14RecordMoveM2Trees

/-!
# The items of the merged tree after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

When the re-rooted trees of the two neighbours are in normal form or legs that end nowhere, the normal form of the
merged tree acts only at the crossing by the string of the pieces over the tree of `x` (`m2Raw_norm_items`); with no
piece the two trees stand side by side, with no step (`side_norm_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem ritems_ofTrees' : ∀ ts : List RTree, (RForest.ofTrees ts).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.ritems, ritems_ofTrees' ts]

theorem RTree.ritems_collapse' (ts : List RTree) : (RTree.collapse ts).ritems = ts.flatMap RTree.ritems := by
  match ts with
  | [] => rfl
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => simp only [RTree.collapse, RTree.ritems]; exact ritems_ofTrees' _

theorem RTree.ritems_spliceOne' (t : RTree) : t.spliceOne.flatMap RTree.ritems = t.ritems := by
  cases t with
  | equality cs =>
    simp only [RTree.spliceOne, RTree.ritems]
    rw [← ritems_ofTrees', RForest.ofTrees_of_trees]
  | _ => simp [RTree.spliceOne]

/-- The normal form of a tree in normal form or a leg that ends nowhere leaves it as it is. -/
theorem norm_of_vnormal {t : RTree} (h : t.Normal ∨ t = .equality .nil) (s : WordProgram × ℕ) :
    t.norm s = (t, s, []) := by
  rcases h with h | rfl
  · exact RTree.norm_of_normal t s h
  · rfl

/-- **The normal form of the merged tree with a string**: the items and the steps of the crossing over the tree of
`x`, then the items of the tree of `x'`. -/
theorem m2Raw_norm_items (K₀ Y : ℕ) {tx tx' : RTree} (h₁ : tx.Normal ∨ tx = .equality .nil)
    (h₂ : tx'.Normal ∨ tx' = .equality .nil) (s : WordProgram × ℕ) :
    ((m2Raw K₀ Y tx tx').norm s).1.ritems = (RTree.crossOn K₀ Y false tx s).1.ritems ++ tx'.ritems ∧
      ((m2Raw K₀ Y tx tx').norm s).2.2 = (RTree.crossOn K₀ Y false tx s).2.2 := by
  simp only [m2Raw, RTree.norm, RForest.norm, norm_of_vnormal h₁ s, List.append_nil, List.nil_append]
  rw [norm_of_vnormal h₂]
  simp only [List.append_nil]
  refine ⟨?_, trivial⟩
  rw [RTree.ritems_collapse', List.flatMap_append, RTree.ritems_spliceOne', RTree.ritems_spliceOne']

/-- **The normal form of the two trees side by side**: their items, and no step. -/
theorem side_norm_items {tx tx' : RTree} (h₁ : tx.Normal ∨ tx = .equality .nil)
    (h₂ : tx'.Normal ∨ tx' = .equality .nil) (s : WordProgram × ℕ) :
    ((RTree.equality (.cons tx (.cons tx' .nil))).norm s).1.ritems = tx.ritems ++ tx'.ritems ∧
      ((RTree.equality (.cons tx (.cons tx' .nil))).norm s).2.2 = [] := by
  simp only [RTree.norm, RForest.norm, norm_of_vnormal h₁ s, List.append_nil]
  rw [norm_of_vnormal h₂]
  simp only [List.append_nil]
  refine ⟨?_, trivial⟩
  rw [RTree.ritems_collapse', List.flatMap_append, RTree.ritems_spliceOne', RTree.ritems_spliceOne']

variable {r : Record} {d : ℕ}

/-- **The steps for the items after the contraction**: none, a removal, a merge or an absorption writing the fresh key
`2B + 1`. -/
theorem m2St_cases (h₁ : (r.m2Tx d).Normal ∨ r.m2Tx d = .equality .nil)
    (h₂ : (r.m2Tx' d).Normal ∨ r.m2Tx' d = .equality .nil) :
    r.m2St d = [] ∨ (∃ k p i, r.m2St d = [.stub k p i]) ∨
      (∃ k₂ n₁ n₂ P, r.m2St d = [.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂ n₁ n₂ P]) ∨
      (∃ kr n m P, r.m2St d = [.absorb (2 * r.keyBound + 1) (2 * r.keyBound) kr n m P]) := by
  unfold Record.m2St m2Steps Record.m2Nf m2Merge
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · simp only [hps, ↓reduceIte, (side_norm_items h₁ h₂ _).2]
    exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · simp only [hps, ↓reduceIte, (m2Raw_norm_items _ _ h₁ h₂ _).2]
    match hx : r.m2Tx d with
    | .equality .nil => exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
    | .equality (.cons t rest) => exact Or.inl rfl
    | .corner c => exact Or.inl rfl
    | .crossing k₂ p₂ inv₂ c₂ => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))
    | .readout kr k z dd => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))

mutual
/-- **The items of a tree name its crossings and its readout leaves.** -/
theorem RTree.ritems_kind : ∀ (t : RTree), ∀ it ∈ t.ritems,
    (it.side.isSome → it.key ∈ t.crossingKeys) ∧ (it.side = none → it.key ∈ t.readoutKeys)
  | .equality cs, it, h => RForest.ritems_kind cs it h
  | .crossing key p _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.crossingKeys]
    · obtain ⟨h1, h2⟩ := RTree.ritems_kind c it h
      exact ⟨fun hs => by simp [RTree.crossingKeys, h1 hs], fun hs => by simpa [RTree.readoutKeys] using h2 hs⟩
    · simp [RTree.crossingKeys]
  | .readout key _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.readoutKeys]
  | .corner _, it, h => by simp [RTree.ritems] at h

/-- The items of a forest name its crossings and its readout leaves. -/
theorem RForest.ritems_kind : ∀ (cs : RForest), ∀ it ∈ cs.ritems,
    (it.side.isSome → it.key ∈ cs.crossingKeys) ∧ (it.side = none → it.key ∈ cs.readoutKeys)
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := RTree.ritems_kind t it h
      exact ⟨fun hs => by simp [RForest.crossingKeys, h1 hs], fun hs => by simp [RForest.readoutKeys, h2 hs]⟩
    · obtain ⟨h1, h2⟩ := RForest.ritems_kind rest it h
      exact ⟨fun hs => by simp [RForest.crossingKeys, h1 hs], fun hs => by simp [RForest.readoutKeys, h2 hs]⟩
end

/-- **The items are keyed** when they are distinct and items of the trees. -/
theorem itemsKeyed_of {R : Record} (hnd : (R.allItems.map RItem.kside).Nodup)
    (hit : ∀ it ∈ R.allItems, it ∈ R.rtrees.flatMap RTree.ritems) : R.ItemsKeyed := by
  refine ⟨hnd, fun it hi => ?_⟩
  obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hit it hi)
  obtain ⟨h1, h2⟩ := RTree.ritems_kind t it hti
  exact ⟨fun hs => List.mem_flatMap.mpr ⟨t, ht, h1 hs⟩, fun hs => List.mem_flatMap.mpr ⟨t, ht, h2 hs⟩⟩

end SymPlGH.Paper.Section14Record
