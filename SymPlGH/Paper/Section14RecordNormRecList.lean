module

public import SymPlGH.Paper.Section14RecordNormRecTrees

/-!
# The normal form of the trees of a record, one tree after another (proof of Lemma 14.23, `Trees`)

The trees of a record are brought to normal form one after another (`normList`), the program and the next fresh
key carried from one tree to the next. Every tree and its normal form are a pair of the normal form (`NormPair`):
the trees of the diagram agree and keep the structure against the state, the contour is coarsened, the normal form
refers to the final program below the final fresh key and is in normal form when the tree has a leaf, and the leaves
are kept (`normList_spec`). The program grows by at most three nodes for each crossing removed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The normal forms of a list of trees**, one after another, from the program and the next fresh key: the trees,
the program and the next fresh key after them, and the steps made, in order. -/
def normList : List RTree → WordProgram × ℕ → List RTree × (WordProgram × ℕ) × List NormStep
  | [], s => ([], s, [])
  | t :: ts, s =>
    ((t.norm s).1 :: (normList ts (t.norm s).2.1).1, (normList ts (t.norm s).2.1).2.1,
      (t.norm s).2.2 ++ (normList ts (t.norm s).2.1).2.2)

mutual
theorem RTree.clearStubs_of_stubFree : ∀ t : RTree, t.StubFree → t.clearStubs = t
  | .equality cs, h => by simp only [RTree.clearStubs, RForest.clearStubs_of_stubFree cs h]
  | .crossing key p inv c, h => by
    simp only [RTree.clearStubs, Nat.ne_of_gt h.1, if_false, RTree.clearStubs_of_stubFree c h.2]
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.clearStubs_of_stubFree : ∀ cs : RForest, cs.StubFree → cs.clearStubs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.clearStubs, RTree.clearStubs_of_stubFree t h.1, RForest.clearStubs_of_stubFree rest h.2]
end

/-- **A tree and its normal form**, from the program `ws` and the next fresh key `b`, the program and fresh key
after all steps being `S` and the steps `steps`. -/
structure NormPair (Kt : OpenKit) (ws : WordProgram) (b : ℕ) (S : WordProgram × ℕ) (steps : List NormStep)
    (t t' : RTree) : Prop where
  agrees : ∀ (nm : Naming) (sd : Bool),
    CTree.Agrees Kt sd (t'.toCTree S.1 (normNaming steps nm)) (t.toCTree ws nm)
  merged : ∀ (nm : Naming) (T : CTree), CTree.Merged (t.toCTree ws nm) T → CTree.StripsFull T →
    CTree.Merged (t'.toCTree S.1 (normNaming steps nm)) (CTree.clearDead T).clean
  coarse : ∀ nm : Naming, Coarse steps ws nm S.1 (normNaming steps nm) t.citems t'.citems
  below : t'.NodesBelow S.1.length
  keysLt : ∀ κ ∈ t'.keys, κ < S.2
  keysFrom : ∀ κ ∈ t'.keys, κ ∈ t.keys ∨ b ≤ κ
  fit : t'.ReadoutsFit S.1
  normal : 0 < t.leaves → t'.Normal
  leaves : t'.leaves = t.leaves
  corners : t'.corners = t.corners
  readouts : t'.readoutKeys.length = t.readoutKeys.length
  dead : t = .equality .nil → t' = .equality .nil

/-- The conditions on a list of trees for their normal forms. -/
structure NormReady (s : WordProgram × ℕ) (ts : List RTree) : Prop where
  backward : Backward s.1
  below : ∀ t ∈ ts, t.NodesBelow s.1.length
  keysLt : ∀ t ∈ ts, ∀ κ ∈ t.keys, κ < s.2
  fit : ∀ t ∈ ts, t.ReadoutsFit s.1
  stubFree : ∀ t ∈ ts, t.StubFree
  nodup : (ts.flatMap RTree.keys).Nodup

/-- What the normal forms of a list of trees give. -/
structure NormListOK (Kt : OpenKit) (s : WordProgram × ℕ) (ts : List RTree) : Prop where
  ok : NormOK s (normList ts s).2.1 (normList ts s).2.2
  pairs : List.Forall₂ (NormPair Kt s.1 s.2 (normList ts s).2.1 (normList ts s).2.2) ts (normList ts s).1
  nodup : ((normList ts s).1.flatMap RTree.keys).Nodup
  reads : ∀ x ∈ (normList ts s).2.2, ∀ κ ∈ x.reads, κ ∈ ts.flatMap RTree.keys ∨ s.2 ≤ κ
  potential : (normList ts s).2.1.1.length + 3 * ((normList ts s).1.map RTree.crossings).sum ≤
    s.1.length + 3 * (ts.map RTree.crossings).sum

/-- **A pair of the normal form carried past later steps** that leave the normal form alone. -/
theorem NormPair.append {Kt : OpenKit} {ws : WordProgram} {b : ℕ} {S S' : WordProgram × ℕ}
    {s₁ s₂ : List NormStep} {t t' : RTree} (h : NormPair Kt ws b S s₁ t t') (hBS : Backward S.1)
    (hok : NormOK S S' s₂) (hfree : ∀ x ∈ s₂, ∀ κ ∈ t'.keys, κ ∉ x.reads) : NormPair Kt ws b S' (s₁ ++ s₂) t t' := by
  have eT : ∀ nm, t'.toCTree S'.1 (normNaming (s₁ ++ s₂) nm) = t'.toCTree S.1 (normNaming s₁ nm) := fun nm => by
    rw [normNaming_append]
    exact hok.toCTree hBS h.below h.keysLt _
  refine ⟨fun nm sd => by rw [eT]; exact h.agrees nm sd, fun nm T hm hT => by rw [eT]; exact h.merged nm T hm hT,
    fun nm => ?_, RTree.nodesBelow_le hok.length_le _ h.below,
    fun κ hκ => lt_of_lt_of_le (h.keysLt κ hκ) hok.keys, h.keysFrom, hok.fit hBS h.below h.fit, h.normal, h.leaves,
    h.corners, h.readouts, h.dead⟩
  rw [normNaming_append]
  refine Coarse.trans (h.coarse nm) (Coarse.id fun y hy => ?_)
  cases y with
  | inr c => exact ⟨rfl, rfl⟩
  | inl it =>
    obtain ⟨hkey, hnode⟩ := RTree.citems_facts _ h.below it hy
    exact ⟨liftSteps_free fun x hx => hfree x hx _ hkey, (cexp_keep hok.grow hnode fun side i => by
      rw [hok.naming _ it.key (.inl (h.keysLt _ hkey))]).symm⟩

/-- **A pair of the normal form after earlier steps** that leave the tree alone. -/
theorem NormPair.prepend {Kt : OpenKit} {s s₁ : WordProgram × ℕ} {S : WordProgram × ℕ}
    {l₁ l₂ : List NormStep} {t t' : RTree} (h : NormPair Kt s₁.1 s₁.2 S l₂ t t') (hB : Backward s.1)
    (hok : NormOK s s₁ l₁) (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2)
    (hfree : ∀ x ∈ l₁, ∀ κ ∈ t.keys, κ ∉ x.reads) : NormPair Kt s.1 s.2 S (l₁ ++ l₂) t t' := by
  have eT : ∀ nm, t.toCTree s₁.1 (normNaming l₁ nm) = t.toCTree s.1 nm := fun nm => hok.toCTree hB hb hk nm
  refine ⟨fun nm sd => by rw [normNaming_append, ← eT]; exact h.agrees _ sd,
    fun nm T hm hT => by rw [normNaming_append]; exact h.merged _ T (by rw [eT]; exact hm) hT,
    fun nm => ?_, h.below, h.keysLt, fun κ hκ => (h.keysFrom κ hκ).imp id fun e => le_trans hok.keys e, h.fit,
    h.normal, h.leaves, h.corners, h.readouts, h.dead⟩
  rw [normNaming_append]
  refine Coarse.trans (Coarse.id fun y hy => ?_) (h.coarse (normNaming l₁ nm))
  cases y with
  | inr c => exact ⟨rfl, rfl⟩
  | inl it =>
    obtain ⟨hkey, hnode⟩ := RTree.citems_facts _ hb it hy
    exact ⟨liftSteps_free fun x hx => hfree x hx _ hkey, (cexp_keep hok.grow hnode fun side i => by
      rw [hok.naming _ it.key (.inl (hk _ hkey))]).symm⟩

theorem forall₂_imp_mem_norm {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, a ∈ l → R a b → S a b) → List.Forall₂ S l l'
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hab h, f =>
    .cons (f _ _ List.mem_cons_self hab) (forall₂_imp_mem_norm h fun a b ha => f a b (List.mem_cons_of_mem _ ha))

/-- The keys of the normal forms of a list of trees: keys of the trees, or fresh keys. -/
theorem NormPair.keys_flatMap {Kt : OpenKit} {ws : WordProgram} {b : ℕ} {S : WordProgram × ℕ}
    {steps : List NormStep} : ∀ {ts ts' : List RTree}, List.Forall₂ (NormPair Kt ws b S steps) ts ts' →
      ∀ κ ∈ ts'.flatMap RTree.keys, κ ∈ ts.flatMap RTree.keys ∨ b ≤ κ
  | [], [], .nil => by simp
  | t :: ts, t' :: ts', .cons hp h => by
    intro κ hκ
    simp only [List.flatMap_cons, List.mem_append] at hκ ⊢
    rcases hκ with hκ | hκ
    · exact (hp.keysFrom κ hκ).imp Or.inl id
    · exact (NormPair.keys_flatMap h κ hκ).imp Or.inr id

/-- **One tree and its normal form.** -/
theorem norm_pair (Kt : OpenKit) (t : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2) (hf : t.ReadoutsFit s.1) (hnd : t.keys.Nodup)
    (hs : t.StubFree) : NormPair Kt s.1 s.2 (t.norm s).2.1 (t.norm s).2.2 t (t.norm s).1 := by
  obtain ⟨hok, hb', hk', hf', hag⟩ := RTree.norm_spec Kt false t s hB hb hk hf
  obtain ⟨-, kmem, -⟩ := RTree.norm_keys t s hnd hk
  obtain ⟨-, -, -, -, -, hc, hr⟩ := RTree.norm_counts t s
  refine ⟨fun nm sd => ?_, fun nm T hm hT => RTree.norm_merged Kt t s hB hb hk hf nm T hm hT,
    fun nm => RTree.norm_coarse Kt t s hB hb hk hf hnd hs nm, hb', hk', fun κ hκ => (kmem κ hκ).imp id And.left,
    hf', RTree.norm_normal t s, RTree.norm_leaves t s, hc, hr, fun e => by subst e; rfl⟩
  obtain ⟨-, -, -, -, h⟩ := RTree.norm_spec Kt sd t s hB hb hk hf
  have := h nm
  rwa [RTree.clearStubs_of_stubFree t hs] at this

/-- **The normal forms of a list of trees.** -/
theorem normList_spec (Kt : OpenKit) : ∀ (ts : List RTree) (s : WordProgram × ℕ), NormReady s ts →
    NormListOK Kt s ts
  | [], s, h => ⟨NormOK.refl h.backward, .nil, by simp [normList], by simp [normList], by simp [normList]⟩
  | t :: ts, s, h => by
    have ht : t ∈ t :: ts := List.mem_cons_self
    have hnd := h.nodup
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false t s h.backward (h.below t ht) (h.keysLt t ht) (h.fit t ht)
    obtain ⟨knd, kmem, -⟩ := RTree.norm_keys t s hnd.1 (h.keysLt t ht)
    obtain ⟨cpot, -, -, -, -, -, -⟩ := RTree.norm_counts t s
    have pt := norm_pair Kt t s h.backward (h.below t ht) (h.keysLt t ht) (h.fit t ht) hnd.1 (h.stubFree t ht)
    have hts : NormReady (t.norm s).2.1 ts :=
      ⟨hok.backward, fun u hu => RTree.nodesBelow_le hok.length_le _ (h.below u (List.mem_cons_of_mem _ hu)),
        fun u hu κ hκ => lt_of_lt_of_le (h.keysLt u (List.mem_cons_of_mem _ hu) κ hκ) hok.keys,
        fun u hu => hok.fit h.backward (h.below u (List.mem_cons_of_mem _ hu)) (h.fit u (List.mem_cons_of_mem _ hu)),
        fun u hu => h.stubFree u (List.mem_cons_of_mem _ hu), hnd.2.1⟩
    have ih := normList_spec Kt ts (t.norm s).2.1 hts
    -- the keys of the rest lie below the fresh key, away from `t`
    have restKeys : ∀ κ ∈ ts.flatMap RTree.keys, κ < s.2 ∧ κ ∉ t.keys := fun κ hκ => by
      obtain ⟨u, hu, hκu⟩ := List.mem_flatMap.mp hκ
      exact ⟨h.keysLt u (List.mem_cons_of_mem _ hu) κ hκu, fun h' => hnd.2.2 κ h' κ hκ rfl⟩
    have readsT : ∀ x ∈ (t.norm s).2.2, ∀ κ ∈ x.reads, κ ∈ t.keys ∨ s.2 ≤ κ :=
      RTree.norm_reads t s hnd.1 (h.keysLt t ht)
    refine ⟨hok.trans ih.ok, .cons ?_ ?_, ?_, ?_, ?_⟩
    · refine pt.append hok.backward ih.ok fun x hx κ hκ hm => ?_
      have hlt := hk' κ hκ
      rcases ih.reads x hx κ hm with h₁ | h₁
      · rcases kmem κ hκ with h₂ | h₂
        · exact (restKeys κ h₁).2 h₂
        · have := (restKeys κ h₁).1; omega
      · omega
    · refine forall₂_imp_mem_norm ih.pairs fun u u' hu hp => ?_
      have hu' : u ∈ t :: ts := List.mem_cons_of_mem _ hu
      refine hp.prepend h.backward hok (h.below u hu') (h.keysLt u hu') fun x hx κ hκ hm => ?_
      have hκ' : κ ∈ ts.flatMap RTree.keys := List.mem_flatMap.mpr ⟨u, hu, hκ⟩
      rcases readsT x hx κ hm with h₁ | h₁
      · exact (restKeys κ hκ').2 h₁
      · have := (restKeys κ hκ').1; omega
    · simp only [normList, List.flatMap_cons, List.nodup_append]
      refine ⟨knd, ih.nodup, fun a ha c hc hac => ?_⟩
      subst hac
      have hlt := hk' a ha
      rcases NormPair.keys_flatMap ih.pairs a hc with h₁ | h₁
      · rcases kmem a ha with h₂ | h₂
        · exact (restKeys a h₁).2 h₂
        · have := (restKeys a h₁).1; omega
      · omega
    · intro x hx κ hκ
      simp only [normList, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases readsT x hx κ hκ with h₁ | h₁
        · exact .inl (by simp [h₁])
        · exact .inr h₁
      · rcases ih.reads x hx κ hκ with h₁ | h₁
        · exact .inl (by simp [h₁])
        · exact .inr (le_trans hok.keys h₁)
    · have := ih.potential
      simp only [normList, List.map_cons, List.sum_cons, RTree.crossings] at this cpot ⊢
      omega

end SymPlGH.Paper.Section14Record
