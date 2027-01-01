module

public import SymPlGH.Paper.Section14RecordNormRuns
public import SymPlGH.Paper.Section14RecordNormItems
public import SymPlGH.Paper.Section14RecordMoveShadedFacesRuns

/-!
# The items of a tree under its normal form (proof of Lemma 14.23, `Trees`)

* The keys that the steps of the normal form give to their new crossings and readout leaves (`writtenKeys`) increase
  along the steps and lie between the fresh key before the normal form and the fresh key after it
  (`RTree.norm_written`). So the steps keep the keys and sides of a list of items distinct when no item has one of
  these keys (`applyAll_keySide_nodup`).
* An item of a tree goes under the steps of its normal form to items of the normal form (`RTree.norm_ritems`): the
  item lies in a run of the contour, which the steps make into a run of the contour of the normal form
  (`RTree.norm_runs`).
* An item of a tree re-rooted at a corner leaf is an item of the old tree, re-keyed on the path
  (`RTree.ritems_rerootIn_mem`); the items of a tree with a tree in place of a corner leaf are those of both
  (`RTree.ritems_sbSubstCorner`, `RTree.ritems_sbSubstCorner_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The keys written by the steps -/

/-- The key that a step writes: that of the merged crossing or of the new readout leaf. -/
def NormStep.writes : NormStep → Option ℕ
  | .stub _ _ _ => none
  | .merge key _ _ _ _ _ => some key
  | .absorb key _ _ _ _ _ => some key

/-- The keys that the steps write, in order. -/
def writtenKeys (steps : List NormStep) : List ℕ := steps.filterMap NormStep.writes

theorem writtenKeys_append (a b : List NormStep) : writtenKeys (a ++ b) = writtenKeys a ++ writtenKeys b := by
  simp [writtenKeys, List.filterMap_append]

/-- Keys increasing along a list, between two bounds. -/
def KeysIn (l : List ℕ) (lo hi : ℕ) : Prop := l.Pairwise (· < ·) ∧ ∀ κ ∈ l, lo ≤ κ ∧ κ < hi

theorem KeysIn.append {a b : List ℕ} {lo mid hi : ℕ} (ha : KeysIn a lo mid) (hb : KeysIn b mid hi) (hm : lo ≤ mid)
    (hm' : mid ≤ hi) : KeysIn (a ++ b) lo hi := by
  refine ⟨List.pairwise_append.mpr ⟨ha.1, hb.1, fun x hx y hy => ?_⟩, fun κ hκ => ?_⟩
  · have := (ha.2 x hx).2; have := (hb.2 y hy).1; omega
  · rcases List.mem_append.mp hκ with h | h
    · have := ha.2 κ h; omega
    · have := hb.2 κ h; omega

theorem KeysIn.nil (lo hi : ℕ) : KeysIn [] lo hi := ⟨List.Pairwise.nil, by simp⟩

theorem RTree.crossOn_written (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    KeysIn (writtenKeys (RTree.crossOn key p inv c s).2.2) s.2 (RTree.crossOn key p inv c s).2.1.2 ∧
      s.2 ≤ (RTree.crossOn key p inv c s).2.1.2 := by
  match c with
  | .equality .nil => exact ⟨by simp [RTree.crossOn, writtenKeys, List.filterMap_cons, NormStep.writes, KeysIn.nil], le_refl _⟩
  | .crossing k₂ p₂ inv₂ c₂ =>
    simp [RTree.crossOn, writtenKeys, NormStep.writes, KeysIn]
  | .readout kr k z d =>
    simp [RTree.crossOn, writtenKeys, NormStep.writes, KeysIn]
  | .equality (.cons t rest) => simp [RTree.crossOn, writtenKeys, KeysIn.nil]
  | .corner c => simp [RTree.crossOn, writtenKeys, KeysIn.nil]

mutual
/-- **The keys that the steps of the normal form write** increase and lie between the fresh keys before and after. -/
theorem RTree.norm_written : ∀ (t : RTree) (s : WordProgram × ℕ),
    KeysIn (writtenKeys (t.norm s).2.2) s.2 (t.norm s).2.1.2 ∧ s.2 ≤ (t.norm s).2.1.2
  | .equality cs, s => by
    simpa [RTree.norm] using RForest.norm_written cs s
  | .crossing key p inv c, s => by
    obtain ⟨h₁, m₁⟩ := RTree.norm_written c s
    obtain ⟨h₂, m₂⟩ := RTree.crossOn_written key p inv (c.norm s).1 (c.norm s).2.1
    simp only [RTree.norm, writtenKeys_append]
    exact ⟨h₁.append h₂ m₁ m₂, le_trans m₁ m₂⟩
  | .readout _ _ _ _, s => by simp [RTree.norm, writtenKeys, KeysIn.nil]
  | .corner _, s => by simp [RTree.norm, writtenKeys, KeysIn.nil]

/-- The keys that the steps of the normal form of a forest write. -/
theorem RForest.norm_written : ∀ (cs : RForest) (s : WordProgram × ℕ),
    KeysIn (writtenKeys (cs.norm s).2.2) s.2 (cs.norm s).2.1.2 ∧ s.2 ≤ (cs.norm s).2.1.2
  | .nil, s => by simp [RForest.norm, writtenKeys, KeysIn.nil]
  | .cons t rest, s => by
    obtain ⟨h₁, m₁⟩ := RTree.norm_written t s
    obtain ⟨h₂, m₂⟩ := RForest.norm_written rest (t.norm s).2.1
    simp only [RForest.norm, writtenKeys_append]
    exact ⟨h₁.append h₂ m₁ m₂, le_trans m₁ m₂⟩
end

/-- **The steps keep the keys and sides of items distinct** when the keys they write increase and no item has one of
them. -/
theorem applyAll_keySide_nodup : ∀ (steps : List NormStep) (l : List RItem), (l.map RItem.keySide).Nodup →
    (∀ it ∈ l, it.key ∉ writtenKeys steps) → (writtenKeys steps).Pairwise (· < ·) →
    ((NormStep.applyAll steps l).map RItem.keySide).Nodup
  | [], l, h, _, _ => h
  | x :: rest, l, h, hf, hp => by
    have hw : writtenKeys (x :: rest) = x.writes.toList ++ writtenKeys rest := by
      simp only [writtenKeys, List.filterMap_cons]
      cases x.writes <;> rfl
    rw [hw] at hf hp
    show ((NormStep.applyAll rest (x.applyItems l)).map RItem.keySide).Nodup
    have hnew : ∀ κ, x.writes = some κ → κ = x.newKey := by
      intro κ hκ; cases x <;> simp_all [NormStep.writes, NormStep.newKey]
    refine applyAll_keySide_nodup rest _ (NormStep.nodup_applyItems x l h fun it hit => ?_) (fun it hit => ?_)
      (List.pairwise_append.mp hp).2.1
    · cases x with
      | stub => exact Or.inr trivial
      | merge key =>
        left; intro e
        exact hf it hit (List.mem_append_left _ (by simp [NormStep.writes, e, NormStep.newKey]))
      | absorb key =>
        left; intro e
        exact hf it hit (List.mem_append_left _ (by simp [NormStep.writes, e, NormStep.newKey]))
    · rcases NormStep.mem_applyItems hit with ⟨hm, -⟩ | ⟨hk, hs⟩
      · exact fun h' => hf it hm (List.mem_append_right _ h')
      · intro h'
        have hx : x.writes = some x.newKey := by
          cases x with
          | stub => exact absurd trivial hs
          | merge => rfl
          | absorb => rfl
        have := (List.pairwise_append.mp hp).2.2 x.newKey (by simp [hx]) it.key h'
        omega

/-! ## Items under the normal form -/

theorem filterMap_left_runs {α β : Type} : ∀ L : List (α ⊕ β), L.filterMap Sum.getLeft? = (contourRuns L).flatten
  | [] => by simp [contourRuns]
  | .inl a :: L => by
    have ih := filterMap_left_runs L
    simp only [List.filterMap_cons, Sum.getLeft?_inl, contourRuns]
    split
    · next h => rw [ih, h]; rfl
    · next g gs h => rw [ih, h]; rfl
  | .inr c :: L => by
    simp only [List.filterMap_cons, Sum.getLeft?_inr, contourRuns, List.flatten_cons, List.nil_append]
    exact filterMap_left_runs L

theorem forall₂_exists_right_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ a ∈ l, ∃ b ∈ m, R a b
  | [], [], .nil, _, h => by simp at h
  | a :: _, b :: _, .cons h₁ h₂, a', ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h₁⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_exists_right_mem h₂ a' ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- A kit used only to read the runs of a normal form, which do not depend on it. -/
def normRunsKit : OpenKit := ⟨0, fun _ => 0, fun _ _ _ _ _ _ => 0, fun _ _ => [], fun _ _ _ _ => 0, 0⟩

/-- **An item of a tree goes under the steps of its normal form to items of the normal form.** -/
theorem RTree.norm_ritems (t : RTree) (s : WordProgram × ℕ) (hB : Backward s.1) (hb : t.NodesBelow s.1.length)
    (hk : ∀ κ ∈ t.keys, κ < s.2) (hf : t.ReadoutsFit s.1) (hnd : t.keys.Nodup) :
    ∀ it ∈ t.ritems, ∀ it' ∈ NormStep.applyAll (t.norm s).2.2 [it], it' ∈ (t.norm s).1.ritems := by
  intro it hit it' hit'
  have hF := RTree.norm_runs normRunsKit t s hB hb hk hf hnd (fun _ _ _ => 0)
  rw [RTree.ritems_eq, filterMap_left_runs] at hit
  obtain ⟨G, hG, hitG⟩ := List.mem_flatten.mp hit
  obtain ⟨G', hG', G₀, -, hGG', -⟩ := forall₂_exists_right_mem hF G hG
  rw [RTree.ritems_eq, filterMap_left_runs]
  refine List.mem_flatten.mpr ⟨G', hG', ?_⟩
  rw [← hGG', NormStep.applyAll_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨it, hitG, hit'⟩

/-! ## Items of re-rooted and grafted trees -/

/-- **An item of a tree re-rooted at a corner leaf** is an item of the old tree, re-keyed on the path; the items of the
tree attached at the old root are items of it too. -/
theorem RTree.ritems_rerootIn_mem (b k : ℕ) (t H : RTree) (hk : k ∈ t.cornerNames) (hnd : t.keys.Nodup) :
    (∀ it ∈ t.ritems, it.reroot b (t.sbPathKeys k) ∈ (t.rerootIn b k H).ritems) ∧
      ∀ it ∈ H.ritems, it ∈ (t.rerootIn b k H).ritems := by
  obtain ⟨P, Q, e₁, e₂⟩ := RTree.citems_rerootIn b k t H hk hnd
  have hmap : ∀ (M : List (RItem ⊕ ℕ)) (it : RItem), Sum.inl it ∈ M →
      Sum.inl (it.reroot b (t.sbPathKeys k)) ∈ M.map (citemReroot b (t.sbPathKeys k)) :=
    fun M it h => List.mem_map.mpr ⟨_, h, rfl⟩
  have hL : ∀ (M : List (RItem ⊕ ℕ)) (it : RItem), it ∈ M.filterMap Sum.getLeft? ↔ Sum.inl it ∈ M := by
    intro M it
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, he⟩
      cases x with
      | inl a => simp at he; rw [← he]; exact hx
      | inr _ => simp at he
    · intro h; exact ⟨_, h, rfl⟩
  refine ⟨fun it hit => ?_, fun it hit => ?_⟩
  · rw [RTree.ritems_eq, hL, e₁] at hit
    rw [RTree.ritems_eq, hL, e₂]
    simp only [List.mem_append, List.mem_cons] at hit ⊢
    rcases hit with h | h | h
    · exact Or.inr (hmap P it h)
    · cases h
    · exact Or.inl (Or.inl (hmap Q it h))
  · rw [RTree.ritems_eq, hL] at hit
    rw [RTree.ritems_eq, hL, e₂]
    simp only [List.mem_append]
    exact Or.inl (Or.inr hit)

mutual
/-- The items of a tree are items of it with a tree in place of a corner leaf. -/
theorem RTree.ritems_sbSubstCorner (k : ℕ) (s : RTree) : ∀ t : RTree, ∀ it ∈ t.ritems,
    it ∈ (RTree.sbSubstCorner k s t).ritems
  | .equality cs, it, h => RForest.ritems_sbSubstCorner k s cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.sbSubstCorner, RTree.ritems, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (RTree.ritems_sbSubstCorner k s c it h))
    · exact Or.inr (Or.inr h)
  | .readout _ _ _ _, it, h => h
  | .corner _, it, h => by simp [RTree.ritems] at h

/-- The items of a forest are items of it with a tree in place of a corner leaf. -/
theorem RForest.ritems_sbSubstCorner (k : ℕ) (s : RTree) : ∀ cs : RForest, ∀ it ∈ cs.ritems,
    it ∈ (cs.sbSubstCorner k s).ritems
  | .nil, it, h => h
  | .cons t rest, it, h => by
    simp only [RForest.sbSubstCorner, RForest.ritems, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.ritems_sbSubstCorner k s t it h)
    · exact Or.inr (RForest.ritems_sbSubstCorner k s rest it h)
end

mutual
/-- The items of the tree put in place of a corner leaf of a tree are items of the result. -/
theorem RTree.ritems_sbSubstCorner_new (k : ℕ) (s : RTree) : ∀ t : RTree, k ∈ t.cornerNames → ∀ it ∈ s.ritems,
    it ∈ (RTree.sbSubstCorner k s t).ritems
  | .equality cs, hk, it, h => RForest.ritems_sbSubstCorner_new k s cs hk it h
  | .crossing key p inv c, hk, it, h => by
    simp only [RTree.sbSubstCorner, RTree.ritems, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (RTree.ritems_sbSubstCorner_new k s c hk it h))
  | .readout _ _ _ _, hk, it, h => by simp [RTree.cornerNames] at hk
  | .corner c, hk, it, h => by
    simp only [RTree.cornerNames, List.mem_singleton] at hk
    subst hk
    simpa [RTree.sbSubstCorner] using h

/-- The items of the tree put in place of a corner leaf of a forest are items of the result. -/
theorem RForest.ritems_sbSubstCorner_new (k : ℕ) (s : RTree) : ∀ cs : RForest, k ∈ cs.cornerNames →
    ∀ it ∈ s.ritems, it ∈ (cs.sbSubstCorner k s).ritems
  | .nil, hk, _, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, hk, it, h => by
    simp only [RForest.cornerNames, List.mem_append] at hk
    simp only [RForest.sbSubstCorner, RForest.ritems, List.mem_append]
    rcases hk with hk | hk
    · exact Or.inl (RTree.ritems_sbSubstCorner_new k s t hk it h)
    · exact Or.inr (RForest.ritems_sbSubstCorner_new k s rest hk it h)
end

end SymPlGH.Paper.Section14Record
