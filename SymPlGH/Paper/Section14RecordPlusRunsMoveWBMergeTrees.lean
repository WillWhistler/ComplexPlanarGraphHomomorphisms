module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReading
public import SymPlGH.Paper.Section14RecordPlusRunsWhole
public import SymPlGH.Paper.Section14RecordNormRec

/-!
# The trees of the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merge of the unshaded bigon drops from the trees of the two vertices of the bigon the chains of the deleted
corners (`RTree.dropAt`): a corner leaf, bare or under its one crossing. On the crossings and readout leaves of the
trees:

* dropping a chain keeps a sublist of the crossings, and removes only the crossing of the chain, whose key is
  `RTree.pKey` (`RTree.dropAt_crossingsKN`, `RTree.dropAt_crossingsKI`); it keeps the readout leaves
  (`RTree.dropAt_readoutsKND`) and removes from the keys only that key (`RTree.dropAt_keys`);
* after the merge (`Record.mgBase`, the stretches on the deleted darts being empty) the crossings are a sublist of
  those before, and a crossing goes only when its key is that of a dropped chain (`Record.MgGone`); the readout leaves
  stay (`readoutItems_mgBase`). With the keys of the trees distinct, no crossing of a dropped key is left
  (`mgGone_absent`), and the orientation of every other crossing stays (`lookup_crossingInvs_mgBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped List

/-! ## Dropping a chain -/

theorem RTree.dropEq_cases (k : ℕ) (t : RTree) :
    (t.dropEq k = t ∧ t.bodyChainKey k = none) ∨
    (∃ κ p i rest, t = .equality (.cons (.crossing κ p i (.corner k)) rest) ∧ t.dropEq k = rest.collapseR ∧
      t.bodyChainKey k = some κ) ∨
    (∃ rest, t = .equality (.cons (.corner k) rest) ∧ t.dropEq k = rest.collapseR) ∨
    (∃ κ p i, t = .crossing κ p i (.corner k) ∧ t.dropEq k = .equality .nil ∧ t.bodyChainKey k = some κ) ∨
    (t = .corner k ∧ t.dropEq k = .equality .nil) := by
  match t with
  | .equality (.cons a rest) =>
    by_cases h : a.chainTo k = true
    · rcases RTree.chainTo_shape h with rfl | ⟨κ, p, i, rfl⟩
      · exact .inr (.inr (.inl ⟨rest, rfl, by simp [RTree.dropEq, h]⟩))
      · exact .inr (.inl ⟨κ, p, i, rest, rfl, by simp [RTree.dropEq, h],
          by simp [RTree.bodyChainKey, RTree.chainKeyOf]⟩)
    · refine .inl ⟨by simp [RTree.dropEq, h], ?_⟩
      simp only [RTree.bodyChainKey]
      match a, h with
      | .crossing κ p i (.corner c), h =>
        simp only [RTree.chainTo, decide_eq_true_eq] at h
        simp [RTree.chainKeyOf, h]
      | .crossing _ _ _ (.equality _), _ => rfl
      | .crossing _ _ _ (.crossing _ _ _ _), _ => rfl
      | .crossing _ _ _ (.readout _ _ _ _), _ => rfl
      | .equality _, _ => rfl
      | .readout _ _ _ _, _ => rfl
      | .corner _, _ => rfl
  | .equality .nil => exact .inl ⟨by simp [RTree.dropEq, RTree.chainTo], rfl⟩
  | .crossing κ p i c =>
    by_cases h : (RTree.crossing κ p i c).chainTo k = true
    · rcases RTree.chainTo_shape h with h' | ⟨κ', p', i', h'⟩
      · cases h'
      · cases h'
        exact .inr (.inr (.inr (.inl ⟨κ, p, i, rfl, by simp [RTree.dropEq, h],
          by simp [RTree.bodyChainKey, RTree.chainKeyOf]⟩)))
    · refine .inl ⟨by simp [RTree.dropEq, h], ?_⟩
      simp only [RTree.bodyChainKey]
      match c, h with
      | .corner c', h =>
        simp only [RTree.chainTo, decide_eq_true_eq] at h
        simp [RTree.chainKeyOf, h]
      | .equality _, _ => rfl
      | .crossing _ _ _ _, _ => rfl
      | .readout _ _ _ _, _ => rfl
  | .readout _ _ _ _ => exact .inl ⟨by simp [RTree.dropEq, RTree.chainTo], rfl⟩
  | .corner c =>
    by_cases h : c = k
    · subst h; exact .inr (.inr (.inr (.inr ⟨rfl, by simp [RTree.dropEq, RTree.chainTo]⟩)))
    · exact .inl ⟨by simp [RTree.dropEq, RTree.chainTo, h], rfl⟩

theorem RForest.collapseR_lists (rest : RForest) :
    rest.collapseR.crossingsKN = rest.crossingsKN ∧ rest.collapseR.crossingsKI = rest.crossingsKI ∧
      rest.collapseR.readoutsKND = rest.readoutsKND ∧ rest.collapseR.keys = rest.keys := by
  match rest with
  | .nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | .cons t .nil =>
    simp [RForest.collapseR, RForest.crossingsKN, RForest.crossingsKI, RForest.readoutsKND, RForest.keys]
  | .cons t (.cons u rest) => exact ⟨rfl, rfl, rfl, rfl⟩

/-- A list function of the trees on which dropping a chain removes at most the crossing of the chain. -/
def ChainDrops {β : Type} (F : RTree → List β) (key : β → ℕ) : Prop :=
  ∀ (k : ℕ) (t : RTree), F (t.dropEq k) <+ F t ∧ ∀ x ∈ F t, x ∉ F (t.dropEq k) → t.bodyChainKey k = some (key x)

theorem chainDrops_crossingsKN : ChainDrops RTree.crossingsKN Prod.fst := by
  intro k t
  rcases RTree.dropEq_cases k t with ⟨h, -⟩ | ⟨κ, p, i, rest, rfl, h, hk⟩ | ⟨rest, rfl, h⟩ | ⟨κ, p, i, rfl, h, hk⟩ |
    ⟨rfl, h⟩
  · rw [h]; exact ⟨List.Sublist.refl _, fun x hx hn => absurd hx hn⟩
  · rw [h, (RForest.collapseR_lists rest).1, hk]
    simp only [RTree.crossingsKN, RForest.crossingsKN, List.cons_append, List.nil_append]
    refine ⟨List.sublist_cons_self _ _, fun x hx hn => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hx hn
  · rw [h, (RForest.collapseR_lists rest).1]
    simp only [RTree.crossingsKN, RForest.crossingsKN, List.nil_append]
    exact ⟨List.Sublist.refl _, fun x hx hn => absurd hx hn⟩
  · rw [h, hk]
    simp only [RTree.crossingsKN, RForest.crossingsKN]
    refine ⟨List.nil_sublist _, fun x hx _ => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · simp at hx
  · rw [h]; simp [RTree.crossingsKN, RForest.crossingsKN]

theorem chainDrops_crossingsKI : ChainDrops RTree.crossingsKI Prod.fst := by
  intro k t
  rcases RTree.dropEq_cases k t with ⟨h, -⟩ | ⟨κ, p, i, rest, rfl, h, hk⟩ | ⟨rest, rfl, h⟩ | ⟨κ, p, i, rfl, h, hk⟩ |
    ⟨rfl, h⟩
  · rw [h]; exact ⟨List.Sublist.refl _, fun x hx hn => absurd hx hn⟩
  · rw [h, (RForest.collapseR_lists rest).2.1, hk]
    simp only [RTree.crossingsKI, RForest.crossingsKI, List.cons_append, List.nil_append]
    refine ⟨List.sublist_cons_self _ _, fun x hx hn => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hx hn
  · rw [h, (RForest.collapseR_lists rest).2.1]
    simp only [RTree.crossingsKI, RForest.crossingsKI, List.nil_append]
    exact ⟨List.Sublist.refl _, fun x hx hn => absurd hx hn⟩
  · rw [h, hk]
    simp only [RTree.crossingsKI, RForest.crossingsKI]
    refine ⟨List.nil_sublist _, fun x hx _ => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · simp at hx
  · rw [h]; simp [RTree.crossingsKI, RForest.crossingsKI]

theorem chainDrops_keys : ChainDrops RTree.keys id := by
  intro k t
  rcases RTree.dropEq_cases k t with ⟨h, -⟩ | ⟨κ, p, i, rest, rfl, h, hk⟩ | ⟨rest, rfl, h⟩ | ⟨κ, p, i, rfl, h, hk⟩ |
    ⟨rfl, h⟩
  · rw [h]; exact ⟨List.Sublist.refl _, fun x hx hn => absurd hx hn⟩
  · rw [h, (RForest.collapseR_lists rest).2.2.2, hk]
    simp only [RTree.keys, RForest.keys, List.cons_append, List.nil_append]
    refine ⟨List.sublist_cons_self _ _, fun x hx hn => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hx hn
  · rw [h, (RForest.collapseR_lists rest).2.2.2]
    simp only [RTree.keys, RForest.keys, List.nil_append]
    exact ⟨List.Sublist.refl _, fun x hx hn => absurd hx hn⟩
  · rw [h, hk]
    simp only [RTree.keys, RForest.keys]
    refine ⟨List.nil_sublist _, fun x hx _ => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · simp at hx
  · rw [h]; simp [RTree.keys, RForest.keys]

theorem RTree.dropEq_readoutsKND (k : ℕ) (t : RTree) : (t.dropEq k).readoutsKND = t.readoutsKND := by
  rcases RTree.dropEq_cases k t with ⟨h, -⟩ | ⟨κ, p, i, rest, rfl, h, -⟩ | ⟨rest, rfl, h⟩ | ⟨κ, p, i, rfl, h, -⟩ |
    ⟨rfl, h⟩
  · rw [h]
  · rw [h, (RForest.collapseR_lists rest).2.2.1]; simp [RTree.readoutsKND, RForest.readoutsKND]
  · rw [h, (RForest.collapseR_lists rest).2.2.1]; simp [RTree.readoutsKND, RForest.readoutsKND]
  · rw [h]; simp [RTree.readoutsKND, RForest.readoutsKND]
  · rw [h]; simp [RTree.readoutsKND, RForest.readoutsKND]

/-- Dropping a chain below the root: the same, the key of the removed crossing being `RTree.pKey`. -/
theorem chainDrops_dropAt {β : Type} {F : RTree → List β} {key : β → ℕ} (hF : ChainDrops F key)
    (hcr : ∀ κ p i, ∃ y, key y = κ ∧ ∀ c, F (.crossing κ p i c) = y :: F c) (root : Bool) (k : ℕ) (t : RTree) :
    F (t.dropAt root k) <+ F t ∧ ∀ x ∈ F t, x ∉ F (t.dropAt root k) → t.pKey root k = some (key x) := by
  cases root with
  | false => exact hF k t
  | true =>
    cases t with
    | crossing κ p i c =>
      simp only [RTree.dropAt, RTree.pKey, ↓reduceIte]
      obtain ⟨y, -, hy⟩ := hcr κ p i
      obtain ⟨hs, hk⟩ := hF k c
      rw [hy, hy]
      refine ⟨hs.cons_cons y, fun x hx hn => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd List.mem_cons_self hn
      · exact hk x hx fun h => hn (List.mem_cons_of_mem _ h)
    | equality cs => simp only [RTree.dropAt, RTree.pKey, ↓reduceIte]; exact hF k _
    | readout a b c d => simp only [RTree.dropAt, RTree.pKey, ↓reduceIte]; exact hF k _
    | corner c => simp only [RTree.dropAt, RTree.pKey, ↓reduceIte]; exact hF k _

theorem RTree.dropAt_crossingsKN (root : Bool) (k : ℕ) (t : RTree) :
    (t.dropAt root k).crossingsKN <+ t.crossingsKN ∧
      ∀ x ∈ t.crossingsKN, x ∉ (t.dropAt root k).crossingsKN → t.pKey root k = some x.1 :=
  chainDrops_dropAt chainDrops_crossingsKN (fun κ p _ => ⟨(κ, p), rfl, fun _ => rfl⟩) root k t

theorem RTree.dropAt_crossingsKI (root : Bool) (k : ℕ) (t : RTree) :
    (t.dropAt root k).crossingsKI <+ t.crossingsKI ∧
      ∀ x ∈ t.crossingsKI, x ∉ (t.dropAt root k).crossingsKI → t.pKey root k = some x.1 :=
  chainDrops_dropAt chainDrops_crossingsKI (fun κ _ i => ⟨(κ, i), rfl, fun _ => rfl⟩) root k t

theorem RTree.dropAt_keys (root : Bool) (k : ℕ) (t : RTree) :
    (t.dropAt root k).keys <+ t.keys ∧ ∀ x ∈ t.keys, x ∉ (t.dropAt root k).keys → t.pKey root k = some x :=
  chainDrops_dropAt chainDrops_keys (fun κ _ _ => ⟨κ, rfl, fun _ => rfl⟩) root k t

theorem RTree.dropAt_readoutsKND (root : Bool) (k : ℕ) (t : RTree) :
    (t.dropAt root k).readoutsKND = t.readoutsKND := by
  cases root with
  | false => exact RTree.dropEq_readoutsKND k t
  | true =>
    cases t with
    | crossing κ p i c =>
      simp only [RTree.dropAt, ↓reduceIte, RTree.readoutsKND]; exact RTree.dropEq_readoutsKND k c
    | equality cs => simp only [RTree.dropAt, ↓reduceIte]; exact RTree.dropEq_readoutsKND k _
    | readout a b c d => simp only [RTree.dropAt, ↓reduceIte]; exact RTree.dropEq_readoutsKND k _
    | corner c => simp only [RTree.dropAt, ↓reduceIte]; exact RTree.dropEq_readoutsKND k _

mutual
theorem RTree.crossingsKN_keys : ∀ t : RTree, ∀ x ∈ t.crossingsKN, x.1 ∈ t.keys
  | .equality cs, x, hx => RForest.crossingsKN_keys cs x hx
  | .crossing κ p i c, x, hx => by
    simp only [RTree.crossingsKN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [RTree.keys]
    · simp only [RTree.keys, List.mem_cons]; exact .inr (RTree.crossingsKN_keys c x hx)
  | .readout _ _ _ _, x, hx => by simp [RTree.crossingsKN] at hx
  | .corner _, x, hx => by simp [RTree.crossingsKN] at hx
theorem RForest.crossingsKN_keys : ∀ cs : RForest, ∀ x ∈ cs.crossingsKN, x.1 ∈ cs.keys
  | .nil, x, hx => by simp [RForest.crossingsKN] at hx
  | .cons t rest, x, hx => by
    simp only [RForest.crossingsKN, List.mem_append] at hx
    simp only [RForest.keys, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (RTree.crossingsKN_keys t x hx)
    · exact .inr (RForest.crossingsKN_keys rest x hx)
end

mutual
theorem RTree.crossingsKI_keys : ∀ t : RTree, ∀ x ∈ t.crossingsKI, x.1 ∈ t.keys
  | .equality cs, x, hx => RForest.crossingsKI_keys cs x hx
  | .crossing κ p i c, x, hx => by
    simp only [RTree.crossingsKI, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [RTree.keys]
    · simp only [RTree.keys, List.mem_cons]; exact .inr (RTree.crossingsKI_keys c x hx)
  | .readout _ _ _ _, x, hx => by simp [RTree.crossingsKI] at hx
  | .corner _, x, hx => by simp [RTree.crossingsKI] at hx
theorem RForest.crossingsKI_keys : ∀ cs : RForest, ∀ x ∈ cs.crossingsKI, x.1 ∈ cs.keys
  | .nil, x, hx => by simp [RForest.crossingsKI] at hx
  | .cons t rest, x, hx => by
    simp only [RForest.crossingsKI, List.mem_append] at hx
    simp only [RForest.keys, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (RTree.crossingsKI_keys t x hx)
    · exact .inr (RForest.crossingsKI_keys rest x hx)
end

mutual
theorem RTree.readoutsKND_keys : ∀ t : RTree, ∀ x ∈ t.readoutsKND, x.1 ∈ t.keys
  | .equality cs, x, hx => RForest.readoutsKND_keys cs x hx
  | .crossing κ p i c, x, hx => by
    simp only [RTree.readoutsKND] at hx
    simp only [RTree.keys, List.mem_cons]; exact .inr (RTree.readoutsKND_keys c x hx)
  | .readout κ _ _ _, x, hx => by
    simp only [RTree.readoutsKND, List.mem_singleton] at hx; subst hx; simp [RTree.keys]
  | .corner _, x, hx => by simp [RTree.readoutsKND] at hx
theorem RForest.readoutsKND_keys : ∀ cs : RForest, ∀ x ∈ cs.readoutsKND, x.1 ∈ cs.keys
  | .nil, x, hx => by simp [RForest.readoutsKND] at hx
  | .cons t rest, x, hx => by
    simp only [RForest.readoutsKND, List.mem_append] at hx
    simp only [RForest.keys, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (RTree.readoutsKND_keys t x hx)
    · exact .inr (RForest.readoutsKND_keys rest x hx)
end

/-- **The key of a dropped chain leaves the keys once.** -/
theorem RTree.dropEq_keys_chain {k κ : ℕ} {t : RTree} (h : t.bodyChainKey k = some κ) :
    t.keys = κ :: (t.dropEq k).keys := by
  rcases RTree.dropEq_cases k t with ⟨-, h'⟩ | ⟨κ', p, i, rest, rfl, hd, hk⟩ | ⟨rest, rfl, hd⟩ |
    ⟨κ', p, i, rfl, hd, hk⟩ | ⟨rfl, hd⟩
  · rw [h'] at h; cases h
  · rw [hk] at h; cases h
    rw [hd, (RForest.collapseR_lists rest).2.2.2]; simp [RTree.keys, RForest.keys]
  · simp [RTree.bodyChainKey, RTree.chainKeyOf] at h
  · rw [hk] at h; cases h
    rw [hd]; simp [RTree.keys, RForest.keys]
  · simp [RTree.bodyChainKey, RTree.chainKeyOf] at h

theorem RTree.dropAt_keys_perm {root : Bool} {k κ : ℕ} {t : RTree} (h : t.pKey root k = some κ) :
    t.keys.Perm (κ :: (t.dropAt root k).keys) := by
  cases root with
  | false => rw [RTree.dropEq_keys_chain h]; rfl
  | true =>
    cases t with
    | crossing κ₀ p i c =>
      simp only [RTree.pKey, ↓reduceIte] at h
      simp only [RTree.dropAt, ↓reduceIte, RTree.keys]
      rw [RTree.dropEq_keys_chain h]
      exact List.Perm.swap _ _ _
    | equality cs =>
      simp only [RTree.pKey, ↓reduceIte] at h
      simp only [RTree.dropAt, ↓reduceIte]; rw [RTree.dropEq_keys_chain h]
    | readout a b c d =>
      simp only [RTree.pKey, ↓reduceIte] at h
      simp only [RTree.dropAt, ↓reduceIte]; rw [RTree.dropEq_keys_chain h]
    | corner c =>
      simp only [RTree.pKey, ↓reduceIte] at h
      simp only [RTree.dropAt, ↓reduceIte]; rw [RTree.dropEq_keys_chain h]

mutual
theorem RTree.crossingsKN_keys_sub : ∀ t : RTree, (t.crossingsKN.map Prod.fst).Sublist t.keys
  | .equality cs => RForest.crossingsKN_keys_sub cs
  | .crossing κ p i c => by
    simp only [RTree.crossingsKN, RTree.keys, List.map_cons]
    exact (RTree.crossingsKN_keys_sub c).cons_cons κ
  | .readout _ _ _ _ => by simp [RTree.crossingsKN]
  | .corner _ => by simp [RTree.crossingsKN]
theorem RForest.crossingsKN_keys_sub : ∀ cs : RForest, (cs.crossingsKN.map Prod.fst).Sublist cs.keys
  | .nil => by simp [RForest.crossingsKN]
  | .cons t rest => by
    simp only [RForest.crossingsKN, RForest.keys, List.map_append]
    exact (RTree.crossingsKN_keys_sub t).append (RForest.crossingsKN_keys_sub rest)
end

mutual
theorem RTree.crossingsKI_keys_sub : ∀ t : RTree, (t.crossingsKI.map Prod.fst).Sublist t.keys
  | .equality cs => RForest.crossingsKI_keys_sub cs
  | .crossing κ p i c => by
    simp only [RTree.crossingsKI, RTree.keys, List.map_cons]
    exact (RTree.crossingsKI_keys_sub c).cons_cons κ
  | .readout _ _ _ _ => by simp [RTree.crossingsKI]
  | .corner _ => by simp [RTree.crossingsKI]
theorem RForest.crossingsKI_keys_sub : ∀ cs : RForest, (cs.crossingsKI.map Prod.fst).Sublist cs.keys
  | .nil => by simp [RForest.crossingsKI]
  | .cons t rest => by
    simp only [RForest.crossingsKI, RForest.keys, List.map_append]
    exact (RTree.crossingsKI_keys_sub t).append (RForest.crossingsKI_keys_sub rest)
end

/-! ## Lists of vertices and lookups -/

theorem flatMap_sublist_of_forall {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, (f a).Sublist (g a)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- An element removed at one entry of a list of distinct keys is absent from the list after the removal. -/
theorem not_mem_flatMap_of_removed {α β : Type} {l : List α} {f g : α → List β} {S : List β}
    (hsub : ∀ a ∈ l, (g a).Sublist (f a)) (hnd : (l.flatMap f ++ S).Nodup) {a₀ : α} (ha₀ : a₀ ∈ l) {x : β}
    (hf : x ∈ f a₀) (hg : x ∉ g a₀) : x ∉ l.flatMap g ++ S := by
  induction l with
  | nil => cases ha₀
  | cons b l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at hnd
    have hd := List.nodup_append.mp hnd
    have hrest : (l.flatMap f ++ S).Nodup := hd.2.1
    simp only [List.flatMap_cons, List.append_assoc, List.mem_append]
    rintro (hx | hx | hx)
    · have hxb : x ∈ f b := (hsub b List.mem_cons_self).subset hx
      rcases List.mem_cons.mp ha₀ with rfl | ha
      · exact hg hx
      · exact hd.2.2 x hxb x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a₀, ha, hf⟩)) rfl
    · rcases List.mem_cons.mp ha₀ with rfl | ha
      · have hx' : x ∈ l.flatMap f := (flatMap_sublist_of_forall fun a ha => hsub a (List.mem_cons_of_mem _ ha)).subset hx
        exact hd.2.2 x hf x (List.mem_append_left _ hx') rfl
      · exact ih (fun a h => hsub a (List.mem_cons_of_mem _ h)) hrest ha (List.mem_append_left _ hx)
    · rcases List.mem_cons.mp ha₀ with rfl | ha
      · exact hd.2.2 x hf x (List.mem_append_right _ hx) rfl
      · exact ih (fun a h => hsub a (List.mem_cons_of_mem _ h)) hrest ha (List.mem_append_right _ hx)

theorem lookup_eq_some_iff {β : Type} {l : List (ℕ × β)} (hnd : (l.map Prod.fst).Nodup) {κ : ℕ} {b : β} :
    l.lookup κ = some b ↔ (κ, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup]
  | cons x l ih =>
    obtain ⟨k, c⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.lookup, List.mem_cons]
    by_cases hk : κ = k
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (rfl | h)
        · rfl
        · exact absurd ⟨(κ, b), h, rfl⟩ hnd.1
    · have : (κ == k) = false := by simp [hk]
      simp only [this, Prod.mk.injEq, hk, false_and, false_or]
      exact ih hnd.2

theorem lookup_eq_none_iff {β : Type} {l : List (ℕ × β)} {κ : ℕ} : l.lookup κ = none ↔ ∀ b, (κ, b) ∉ l := by
  induction l with
  | nil => simp [List.lookup]
  | cons x l ih =>
    obtain ⟨k, c⟩ := x
    simp only [List.lookup, List.mem_cons, Prod.mk.injEq, not_or]
    by_cases hk : κ = k
    · subst hk
      simp only [beq_self_eq_true]
      exact ⟨fun h => (nomatch h), fun h => absurd ⟨trivial, rfl⟩ (h c).1⟩
    · have : (κ == k) = false := by simp [hk]
      simp only [this, hk, false_and, not_false_eq_true, true_and]
      exact ih

theorem lookup_congr {β : Type} {l l' : List (ℕ × β)} (hnd : (l.map Prod.fst).Nodup) (hnd' : (l'.map Prod.fst).Nodup)
    {κ : ℕ} (h : ∀ b, (κ, b) ∈ l' ↔ (κ, b) ∈ l) : l'.lookup κ = l.lookup κ := by
  cases hl : l.lookup κ with
  | none => exact lookup_eq_none_iff.mpr fun b hb => lookup_eq_none_iff.mp hl b ((h b).mp hb)
  | some b => exact (lookup_eq_some_iff hnd').mpr ((h b).mpr ((lookup_eq_some_iff hnd).mp hl))

/-! ## The trees after the merge -/

namespace Record

variable (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))

/-- **The key `κ` is that of the crossing of a dropped chain**: of the deleted `P` at the vertex of `i`, or of the
deleted `Q` at the vertex of `F i`. -/
def MgGone (κ : ℕ) : Prop :=
  ∃ v ∈ r.vertexTrees, (v.1 = i ∧ v.2.pKey ρ.isSome (r.mgKzN i) = some κ) ∨
    (v.1 ≠ i ∧ v.1 = r.graph.F i ∧ v.2.pKey false (r.mgKbN i) = some κ)

theorem mgVertex_snd (v : ℕ × RTree) : (r.mgVertex i ρ v).2 =
    if v.1 = i then v.2.dropAt ρ.isSome (r.mgKzN i) else if v.1 = r.graph.F i then v.2.dropAt false (r.mgKbN i)
    else v.2 := by
  unfold Record.mgVertex; split_ifs <;> rfl

end Record

theorem flatMap_filter_dropped (keep : ℕ → Bool) (ren : ℕ → ℕ) :
    ∀ l : List (ℕ × List (Bool × RTree)), (∀ s ∈ l, keep s.1 = false → s.2 = []) →
      ((l.filter fun s => keep s.1).map fun s => (ren s.1, s.2)).flatMap (fun s => s.2.map Prod.snd) =
        l.flatMap (fun s => s.2.map Prod.snd)
  | [], _ => rfl
  | s :: l, h => by
    have ih := flatMap_filter_dropped keep ren l fun t ht => h t (List.mem_cons_of_mem _ ht)
    by_cases hk : keep s.1 = true
    · simp [hk, ih]
    · have hs : s.2 = [] := h s List.mem_cons_self (by simpa using hk)
      simp [hk, ih, hs]

theorem sublist_flatMap_of_mem' {α β : Type} {f : α → List β} {l : List α} {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

section MgBase

variable (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))
  (hS : ∀ s ∈ r.stretches, ubKeep r.graph i s.1 = false → s.2 = [])
include hS

omit hS in
theorem crossingInvs_keys_nodup {t : Record} (hk : (t.trees.flatMap RTree.keys).Nodup) :
    ((Record.crossingInvs t).map Prod.fst).Nodup := by
  unfold Record.crossingInvs
  rw [List.map_flatMap]
  exact hk.sublist (flatMap_sublist_of_forall fun t _ => RTree.crossingsKI_keys_sub t)

/-- **The trees after the merge**: the trees of the vertices with the chains dropped, and the same hanging trees. -/
theorem trees_mgBase :
    (r.mgBase i ρ).trees = r.vertexTrees.map (fun v => (r.mgVertex i ρ v).2) ++
      r.stretches.flatMap (fun s => s.2.map Prod.snd) := by
  unfold Record.trees Record.mgBase
  simp only [List.map_map]
  rw [flatMap_filter_dropped _ _ _ hS]
  rfl

theorem mgBase_lists {β : Type} {F : RTree → List β} {key : β → ℕ}
    (hF : ∀ b k t, (F (t.dropAt b k)).Sublist (F t) ∧ ∀ x ∈ F t, x ∉ F (t.dropAt b k) → t.pKey b k = some (key x)) :
    ((r.mgBase i ρ).trees.flatMap F).Sublist (r.trees.flatMap F) ∧
      ∀ x ∈ r.trees.flatMap F, x ∉ (r.mgBase i ρ).trees.flatMap F → r.MgGone i ρ (key x) := by
  rw [trees_mgBase r i ρ hS]
  unfold Record.trees
  simp only [List.flatMap_append, List.flatMap_map]
  have hv : ∀ v ∈ r.vertexTrees, (F (r.mgVertex i ρ v).2).Sublist (F v.2) := by
    intro v _
    rw [Record.mgVertex_snd]
    split_ifs
    · exact (hF _ _ _).1
    · exact (hF _ _ _).1
    · exact List.Sublist.refl _
  refine ⟨(flatMap_sublist_of_forall hv).append (List.Sublist.refl _), fun x hx hn => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨v, hvm, hxv⟩ := List.mem_flatMap.mp hx
    have hxn : x ∉ F (r.mgVertex i ρ v).2 := fun h =>
      hn (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hvm, h⟩))
    rw [Record.mgVertex_snd] at hxn
    refine ⟨v, hvm, ?_⟩
    split_ifs at hxn with h1 h2
    · exact .inl ⟨h1, (hF _ _ _).2 x hxv hxn⟩
    · exact .inr ⟨h1, h2, (hF _ _ _).2 x hxv hxn⟩
    · exact absurd hxv hxn
  · exact absurd (List.mem_append_right _ hx) hn

/-- **After the merge the crossings are among those before.** -/
theorem crossingItems_mgBase_sub {x : ℕ × ℕ} (h : x ∈ Record.crossingItems (r.mgBase i ρ)) :
    x ∈ Record.crossingItems r :=
  (mgBase_lists r i ρ hS (F := RTree.crossingsKN) (key := Prod.fst) RTree.dropAt_crossingsKN).1.subset h

/-- **A crossing whose key is not that of a dropped chain stays after the merge.** -/
theorem crossingItems_mgBase_kept {x : ℕ × ℕ} (h : x ∈ Record.crossingItems r) (hg : ¬ r.MgGone i ρ x.1) :
    x ∈ Record.crossingItems (r.mgBase i ρ) := by
  by_contra hn
  exact hg ((mgBase_lists r i ρ hS (F := RTree.crossingsKN) (key := Prod.fst) RTree.dropAt_crossingsKN).2 x h hn)

theorem crossingInvs_mgBase_sub {x : ℕ × Bool} (h : x ∈ Record.crossingInvs (r.mgBase i ρ)) :
    x ∈ Record.crossingInvs r :=
  (mgBase_lists r i ρ hS (F := RTree.crossingsKI) (key := Prod.fst) RTree.dropAt_crossingsKI).1.subset h

theorem crossingInvs_mgBase_kept {x : ℕ × Bool} (h : x ∈ Record.crossingInvs r) (hg : ¬ r.MgGone i ρ x.1) :
    x ∈ Record.crossingInvs (r.mgBase i ρ) := by
  by_contra hn
  exact hg ((mgBase_lists r i ρ hS (F := RTree.crossingsKI) (key := Prod.fst) RTree.dropAt_crossingsKI).2 x h hn)

/-- **After the merge the readout leaves are those before.** -/
theorem readoutItems_mgBase : Record.readoutItems (r.mgBase i ρ) = Record.readoutItems r := by
  unfold Record.readoutItems
  rw [trees_mgBase r i ρ hS]
  unfold Record.trees
  simp only [List.flatMap_append, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  rw [Record.mgVertex_snd]
  split_ifs
  · exact RTree.dropAt_readoutsKND _ _ _
  · exact RTree.dropAt_readoutsKND _ _ _
  · rfl

/-- **No key of a dropped chain is left after the merge**, the keys of the trees being distinct. -/
theorem mgGone_absent (hk : (r.trees.flatMap RTree.keys).Nodup) {κ : ℕ} (hg : r.MgGone i ρ κ) :
    κ ∉ (r.mgBase i ρ).trees.flatMap RTree.keys := by
  rw [trees_mgBase r i ρ hS]
  unfold Record.trees at hk
  simp only [List.flatMap_append, List.flatMap_map] at hk ⊢
  obtain ⟨v, hvm, hv⟩ := hg
  have hsub : ∀ w ∈ r.vertexTrees, ((r.mgVertex i ρ w).2.keys).Sublist w.2.keys := by
    intro w _
    rw [Record.mgVertex_snd]
    split_ifs
    · exact (RTree.dropAt_keys _ _ _).1
    · exact (RTree.dropAt_keys _ _ _).1
    · exact List.Sublist.refl _
  have hndv : v.2.keys.Nodup :=
    (List.nodup_append.mp hk).1.sublist (sublist_flatMap_of_mem' (f := fun w : ℕ × RTree => w.2.keys) hvm)
  have key : ∀ {b : Bool} {k : ℕ}, v.2.pKey b k = some κ → κ ∈ v.2.keys ∧ κ ∉ (v.2.dropAt b k).keys := by
    intro b k hp
    have hperm := RTree.dropAt_keys_perm hp
    exact ⟨hperm.symm.subset List.mem_cons_self, (List.nodup_cons.mp (hperm.nodup_iff.mp hndv)).1⟩
  rcases hv with ⟨h1, hp⟩ | ⟨h1, h2, hp⟩
  · obtain ⟨hin, hout⟩ := key hp
    refine not_mem_flatMap_of_removed (f := fun w : ℕ × RTree => w.2.keys) hsub hk hvm hin ?_
    rw [Record.mgVertex_snd]
    split_ifs
    exact hout
  · obtain ⟨hin, hout⟩ := key hp
    refine not_mem_flatMap_of_removed (f := fun w : ℕ × RTree => w.2.keys) hsub hk hvm hin ?_
    rw [Record.mgVertex_snd]
    split_ifs with ha
    · exact absurd ha h1
    · exact hout

/-- **The orientation of a crossing whose key is not that of a dropped chain stays after the merge.** -/
theorem lookup_crossingInvs_mgBase (hk : (r.trees.flatMap RTree.keys).Nodup) {κ : ℕ} (hg : ¬ r.MgGone i ρ κ) :
    (Record.crossingInvs (r.mgBase i ρ)).lookup κ = (Record.crossingInvs r).lookup κ := by
  have hk' : ((r.mgBase i ρ).trees.flatMap RTree.keys).Nodup := by
    refine hk.sublist ?_
    exact (mgBase_lists r i ρ hS (F := RTree.keys) (key := id) RTree.dropAt_keys).1
  exact lookup_congr (crossingInvs_keys_nodup hk) (crossingInvs_keys_nodup hk') fun b =>
    ⟨crossingInvs_mgBase_sub r i ρ hS, fun h => crossingInvs_mgBase_kept r i ρ hS h hg⟩

theorem sideDual_mgBase (hk : (r.trees.flatMap RTree.keys).Nodup) {κ : ℕ} (hg : ¬ r.MgGone i ρ κ) (c : ℕ) :
    Record.sideDual (r.mgBase i ρ) κ c = Record.sideDual r κ c := by
  unfold Record.sideDual
  rw [lookup_crossingInvs_mgBase r i ρ hS hk hg]

end MgBase

end SymPlGH.Paper.Section14Record
