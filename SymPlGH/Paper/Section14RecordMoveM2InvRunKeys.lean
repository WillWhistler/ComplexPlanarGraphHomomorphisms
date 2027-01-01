module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunStart

/-!
# The keys of the trees after the contraction are distinct (Lemma 14.8 on records, proof of Lemma 14.23)

The keys of the trees other than the merged tree after the move are counted at most as often as among the old trees
(`m2_others_count`): the other vertex trees, the hanging trees of the surviving darts and those of the moved interval,
whose trees are the hanging trees of `R z` and `L z` and the tree of `z`. They are below the bound and no keys of the
trees of the two neighbours. The keys of the merged tree are keys of the two neighbours, shifted keys of them, the
key of the new crossing or fresh keys, all distinct (`m2Nf_keys`). So the keys after the move are distinct
(`m2Core_keysNodup`).

The facts used: the trees at `z`, `ra` and `R (L z)` are distinct entries (`hdist`, `hxx`), the tree at `z` is an entry
(`hz`), the other vertex trees are none of the three (`hrest`), and `R z ≠ L z` (`hbc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## Counting in lists -/

theorem count_flatMap_cons {α : Type} (f : α → List ℕ) (x : α) (l : List α) (κ : ℕ) :
    ((x :: l).flatMap f).count κ = (f x).count κ + (l.flatMap f).count κ := by
  simp [List.flatMap_cons, List.count_append]

theorem count_le_flatMap {α : Type} (f : α → List ℕ) {x : α} : ∀ {l : List α}, x ∈ l → ∀ κ,
    (f x).count κ ≤ (l.flatMap f).count κ
  | [], h, _ => by simp at h
  | y :: l, h, κ => by
    rw [count_flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := count_le_flatMap f h κ; omega

theorem count_flatMap_filter {α : Type} (f : α → List ℕ) (p : α → Bool) : ∀ (l : List α) (κ : ℕ),
    (l.flatMap f).count κ = ((l.filter p).flatMap f).count κ + ((l.filter fun x => !p x).flatMap f).count κ
  | [], _ => by simp
  | y :: l, κ => by
    have ih := count_flatMap_filter f p l κ
    by_cases hy : p y = true
    · simp only [List.filter_cons, hy, ↓reduceIte, Bool.not_true, Bool.false_eq_true, count_flatMap_cons]; omega
    · simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_false, count_flatMap_cons]; omega

theorem count_flatMap_le {α : Type} {f g : α → List ℕ} (κ : ℕ) : ∀ (l : List α),
    (∀ x ∈ l, (f x).count κ ≤ (g x).count κ) → (l.flatMap f).count κ ≤ (l.flatMap g).count κ
  | [], _ => by simp
  | y :: l, h => by
    rw [count_flatMap_cons, count_flatMap_cons]
    have := h y List.mem_cons_self
    have := count_flatMap_le κ l fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-- The keys of a list of hanging trees. -/
def kf (l : List (Bool × RTree)) : List ℕ := l.flatMap fun t => t.2.keys

theorem kf_append (a b : List (Bool × RTree)) : kf (a ++ b) = kf a ++ kf b := by simp [kf]

/-- **The hanging trees at distinct darts are distinct entries**: their keys, counted, are at most those of all the
hanging trees. -/
theorem count_lookup_le (κ : ℕ) : ∀ (S : List (ℕ × List (Bool × RTree))), (S.map Prod.fst).Nodup →
    ∀ M : List ℕ, M.Nodup →
      (M.flatMap fun i => kf ((S.lookup i).getD [])).count κ ≤ (S.flatMap fun s => kf s.2).count κ
  | [], _, M, _ => by
    simp only [List.lookup_nil, Option.getD_none, kf, List.flatMap_nil]
    have : (M.flatMap fun _ => ([] : List ℕ)) = [] := by simp
    rw [this]
  | (k, l) :: S, hS, M, hM => by
    simp only [List.map_cons, List.nodup_cons] at hS
    have hg : ∀ i ∈ M, i ≠ k → (((k, l) :: S).lookup i).getD [] = (S.lookup i).getD [] := by
      intro i _ hik
      have : (i == k) = false := beq_false_of_ne hik
      rw [List.lookup_cons, this]
    rw [List.flatMap_cons, List.count_append]
    by_cases hk : k ∈ M
    · have hp : M.Perm (k :: M.erase k) := List.perm_cons_erase hk
      rw [(hp.flatMap_right _).count_eq, count_flatMap_cons]
      have e1 : (((k, l) :: S).lookup k).getD [] = l := by simp
      have hM' : (M.erase k).Nodup := hM.erase k
      have hnk : ∀ i ∈ M.erase k, i ≠ k := fun i hi e => by
        subst e; exact (List.Nodup.not_mem_erase hM) hi
      have e2 : ((M.erase k).flatMap fun i => kf ((((k, l) :: S).lookup i).getD [])) =
          (M.erase k).flatMap fun i => kf ((S.lookup i).getD []) :=
        List.flatMap_congr fun i hi => by rw [hg i (List.mem_of_mem_erase hi) (hnk i hi)]
      rw [e1, e2]
      have := count_lookup_le κ S hS.2 (M.erase k) hM'
      dsimp only
      omega
    · have e2 : (M.flatMap fun i => kf ((((k, l) :: S).lookup i).getD [])) =
          M.flatMap fun i => kf ((S.lookup i).getD []) :=
        List.flatMap_congr fun i hi => by rw [hg i hi (fun e => hk (e ▸ hi))]
      rw [e2]
      have := count_lookup_le κ S hS.2 M hM
      omega

/-! ## The keys of the merged tree -/

/-- The keys of a re-rooted tree, split. -/
theorem rerootAt_keys_split (B j : ℕ) : ∃ l₁ l₂ : List ℕ, (r.treeAt j).2.keys.Perm (l₁ ++ l₂) ∧
    List.Subperm (r.rerootAt B j).keys (l₁ ++ l₂.map (B + ·)) := by
  unfold Record.rerootAt
  split
  · exact ⟨(r.treeAt j).2.keys, [], by rw [List.append_nil], by simpa using List.Subperm.refl _⟩
  · obtain ⟨l₁, l₂, h₁, h₂⟩ := RTree.keys_rerootIn_subperm B (r.graph.cornerNames.getD j 0) (r.treeAt j).2
      (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0))
    exact ⟨l₁, l₂, h₁, by simpa [RTree.keys] using h₂⟩

/-- The keys of the tree at a dart are distinct. -/
theorem treeAt_keys_nodup (hI : RunInvCore K r) (j : ℕ) : (r.treeAt j).2.keys.Nodup := by
  by_cases hm : r.treeAt j ∈ r.vertexTrees
  · have hn := hI.keysNodup
    simp only [Record.rtrees, List.flatMap_append, List.nodup_append] at hn
    exact (List.nodup_flatMap.mp hn.1).1 _ (List.mem_map_of_mem hm)
  · unfold Record.treeAt at hm ⊢
    cases hf : r.vertexTrees.find? (fun v => r.atVertex v.1 j) with
    | none => simp [RTree.keys, RForest.keys]
    | some v => simp only [hf, Option.getD_some] at hm; exact absurd (List.mem_of_find?_eq_some hf) hm

/-- **The keys of a re-rooted tree**: distinct, each a key of the tree or `B` plus one. -/
theorem rerootAt_keys_facts (hI : RunInvCore K r) (j : ℕ) :
    (r.rerootAt r.keyBound j).keys.Nodup ∧ ∀ κ ∈ (r.rerootAt r.keyBound j).keys,
      (κ ∈ (r.treeAt j).2.keys ∧ κ < r.keyBound) ∨ ∃ κ' ∈ (r.treeAt j).2.keys, κ = r.keyBound + κ' := by
  obtain ⟨l₁, l₂, hp, hs⟩ := rerootAt_keys_split (r := r) r.keyBound j
  have hnd : (l₁ ++ l₂).Nodup := hp.nodup_iff.mp (treeAt_keys_nodup hI j)
  have hlt : ∀ κ ∈ l₁ ++ l₂, κ < r.keyBound := fun κ hκ => treeAt_keys_lt (hp.mem_iff.mpr hκ)
  refine ⟨nodup_of_subperm_nat hs ?_, fun κ hκ => ?_⟩
  · rw [List.nodup_append] at hnd ⊢
    refine ⟨hnd.1, hnd.2.1.map fun a b e => by omega, fun a ha b hb e => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have := hlt a (List.mem_append_left _ ha); omega
  · have hκ' := hs.subset hκ
    rcases List.mem_append.mp hκ' with h | h
    · exact Or.inl ⟨hp.mem_iff.mpr (List.mem_append_left _ h), hlt κ (List.mem_append_left _ h)⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨c, hp.mem_iff.mpr (List.mem_append_right _ hc), rfl⟩

/-- **The keys of the merged tree before its normal form** are distinct and below the next fresh key. -/
theorem m2Raw_keys (hI : RunInvCore K r) (hxx : r.treeAt (r.m2Ra d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d)))) :
    (m2Raw (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)).keys.Nodup ∧
      ∀ κ ∈ (m2Raw (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)).keys,
        κ = 2 * r.keyBound ∨ ((κ ∈ (r.treeAt (r.m2Ra d)).2.keys ∨ κ ∈ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys)
          ∧ κ < r.keyBound) ∨ (r.keyBound ≤ κ ∧ κ < 2 * r.keyBound) := by
  obtain ⟨n₁, k₁⟩ := rerootAt_keys_facts hI (r.m2Ra d)
  obtain ⟨n₂, k₂⟩ := rerootAt_keys_facts hI (r.graph.R (r.graph.L (r.m2z d)))
  have e : (m2Raw (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)).keys =
      2 * r.keyBound :: ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) := by
    simp [m2Raw, RTree.keys, RForest.keys]
  have lt2 : ∀ κ' ∈ (r.treeAt (r.m2Ra d)).2.keys ++ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys,
      κ' < r.keyBound := by
    intro κ' h
    rcases List.mem_append.mp h with h | h <;> exact treeAt_keys_lt h
  rw [e]
  refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨n₁, n₂, fun a ha b hb hab => ?_⟩⟩, fun κ hκ => ?_⟩
  · rcases List.mem_append.mp hm with h | h
    · rcases k₁ _ h with ⟨-, h'⟩ | ⟨κ', h', e'⟩
      · omega
      · have := treeAt_keys_lt h'; omega
    · rcases k₂ _ h with ⟨-, h'⟩ | ⟨κ', h', e'⟩
      · omega
      · have := treeAt_keys_lt h'; omega
  · subst hab
    rcases k₁ a ha with ⟨h1, l1⟩ | ⟨κ₁, h1, e1⟩ <;> rcases k₂ a hb with ⟨h2, l2⟩ | ⟨κ₂, h2, e2⟩
    · exact keys_treeAt_apart hI hxx h1 h2
    · have := treeAt_keys_lt h2; omega
    · have := treeAt_keys_lt h1; omega
    · exact keys_treeAt_apart hI hxx h1 (by have : κ₁ = κ₂ := by omega
                                            exact this ▸ h2)
  · rcases List.mem_cons.mp hκ with h | h
    · exact Or.inl h
    · right
      rcases List.mem_append.mp h with h | h
      · rcases k₁ κ h with ⟨h1, l1⟩ | ⟨κ₁, h1, e1⟩
        · exact Or.inl ⟨Or.inl h1, l1⟩
        · have := treeAt_keys_lt h1; exact Or.inr ⟨by omega, by omega⟩
      · rcases k₂ κ h with ⟨h1, l1⟩ | ⟨κ₁, h1, e1⟩
        · exact Or.inl ⟨Or.inr h1, l1⟩
        · have := treeAt_keys_lt h1; exact Or.inr ⟨by omega, by omega⟩

theorem m2Raw_keys_eq : (m2Raw (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)).keys =
    2 * r.keyBound :: ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) := by
  simp [m2Raw, RTree.keys, RForest.keys]

/-- **The keys of the merged tree before its normal form**, either form. -/
theorem m2Mg_keys (hI : RunInvCore K r) (hxx : r.treeAt (r.m2Ra d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d)))) :
    (r.m2Mg d).keys.Nodup ∧ ∀ κ ∈ (r.m2Mg d).keys,
        κ = 2 * r.keyBound ∨ ((κ ∈ (r.treeAt (r.m2Ra d)).2.keys ∨ κ ∈ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys)
          ∧ κ < r.keyBound) ∨ (r.keyBound ≤ κ ∧ κ < 2 * r.keyBound) := by
  obtain ⟨hn, hk⟩ := m2Raw_keys (d := d) hI hxx
  rw [m2Raw_keys_eq] at hn hk
  unfold Record.m2Mg m2Merge
  split
  · have e2 : (RTree.equality (.cons (r.m2Tx d) (.cons (r.m2Tx' d) .nil))).keys = (r.m2Tx d).keys ++ (r.m2Tx' d).keys := by
      simp [RTree.keys, RForest.keys]
    rw [e2]
    exact ⟨(List.nodup_cons.mp hn).2, fun κ h => hk κ (List.mem_cons_of_mem _ h)⟩
  · rw [m2Raw_keys_eq]; exact ⟨hn, hk⟩

/-- **The keys of the merged tree** are distinct: keys of the two neighbours below the bound, or keys from the bound
on. -/
theorem m2Nf_keys (hI : RunInvCore K r) (hxx : r.treeAt (r.m2Ra d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d)))) :
    (r.m2Nf d).1.keys.Nodup ∧ ∀ κ ∈ (r.m2Nf d).1.keys,
      ((κ ∈ (r.treeAt (r.m2Ra d)).2.keys ∨ κ ∈ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys) ∧
        κ < r.keyBound) ∨ r.keyBound ≤ κ := by
  obtain ⟨hn, hk⟩ := m2Mg_keys (d := d) hI hxx
  have hlt : ∀ κ ∈ (r.m2Mg d).keys, κ < ((r.m2Wy d).1, 2 * r.keyBound + 1).2 := by
    intro κ hκ
    rcases hk κ hκ with h | ⟨-, h⟩ | ⟨-, h⟩ <;> simp only <;> omega
  obtain ⟨n₁, n₂, -⟩ := RTree.norm_keys _ ((r.m2Wy d).1, 2 * r.keyBound + 1) hn hlt
  refine ⟨n₁, fun κ hκ => ?_⟩
  rcases n₂ κ hκ with h | ⟨h, -⟩
  · rcases hk κ h with h' | h' | ⟨h', -⟩
    · right; omega
    · exact Or.inl h'
    · exact Or.inr h'
  · right; simp only at h; omega

end SymPlGH.Paper.Section14Record
