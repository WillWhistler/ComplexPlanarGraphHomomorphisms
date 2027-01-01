module

public import SymPlGH.Paper.Section14RecordNormRecList

/-!
# The words of the normal form (proof of Lemma 14.23, `Trees`)

The nodes that the normal form writes are concatenations and duals of earlier nodes, so a property of words that
holds for concatenations and duals holds for every node of the program after it (`ProgOn`, `normList_progOn`): the
words are nonempty, and they are words of the listed letters. The letters of the legs of a tree
(`RTree.Letters`: the near side of a crossing reads the dual of its string, the far side its string, a readout leaf
its string) are kept by the normal form (`RTree.norm_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Properties of every node of the program -/

/-- **Every node of the program has a word with the property `Q`.** -/
def NProgOn (Q : Word → Prop) (ws : WordProgram) : Prop := ∀ p < ws.length, Q (ws.word p)

/-- A property of words kept by concatenations and duals. -/
structure WordClosed (Q : Word → Prop) : Prop where
  append : ∀ W W' : Word, Q W → Q W' → Q (W ++ W')
  dual : ∀ W : Word, Q W → Q (WordNode.dualWord W)

section NProgOn

variable {Q : Word → Prop}

theorem NProgOn.snoc {ws : WordProgram} (h : NProgOn Q ws) {n : WordNode ℕ ℕ} (hn : Q (n.read ws.word)) :
    NProgOn Q (ws ++ [n]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
  · rw [WordProgram.word_append ws _ hp]; exact h p hp
  · rw [word_snoc]; exact hn

theorem NProgOn.snoc_cat (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws) {a b : ℕ} (ha : a < ws.length)
    (hb : b < ws.length) : NProgOn Q (ws ++ [.cat a b]) :=
  h.snoc (hQ.append _ _ (h a ha) (h b hb))

theorem NProgOn.snoc_dual (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws) {a : ℕ} (ha : a < ws.length) :
    NProgOn Q (ws ++ [.dual a]) :=
  h.snoc (hQ.dual _ (h a ha))

theorem NProgOn.merge_nodes (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws) {p₁ p₂ : ℕ} (inv₁ inv₂ : Bool)
    (h₁ : p₁ < ws.length) (h₂ : p₂ < ws.length) : NProgOn Q (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 := by
  unfold mergeNodes
  split
  · unfold mergeNode
    split
    · exact h.snoc_cat hQ h₁ h₂
    · exact h.snoc_cat hQ h₂ h₁
  · split
    · rw [show ws ++ [WordNode.dual p₁, WordNode.cat p₂ ws.length] = (ws ++ [.dual p₁]) ++ [.cat p₂ ws.length] by simp]
      exact (h.snoc_dual hQ h₁).snoc_cat hQ (by simp; omega) (by simp)
    · rw [show ws ++ [WordNode.dual p₂, WordNode.cat ws.length p₁] = (ws ++ [.dual p₂]) ++ [.cat ws.length p₁] by simp]
      exact (h.snoc_dual hQ h₂).snoc_cat hQ (by simp) (by simp; omega)

theorem NProgOn.absorb_nodes (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws) {p z : ℕ} (inv : Bool)
    (hp : p < ws.length) (hz : z < ws.length) : NProgOn Q (ws ++ absorbNodes ws p z inv) := by
  unfold absorbNodes
  split
  · rw [show ws ++ [WordNode.dual p, WordNode.cat p z, WordNode.cat (ws.length + 1) ws.length] =
      ((ws ++ [.dual p]) ++ [.cat p z]) ++ [.cat (ws.length + 1) ws.length] by simp]
    exact ((h.snoc_dual hQ hp).snoc_cat hQ (by simp; omega) (by simp; omega)).snoc_cat hQ (by simp) (by simp)
  · rw [show ws ++ [WordNode.dual p, WordNode.cat ws.length z, WordNode.cat (ws.length + 1) p] =
      ((ws ++ [.dual p]) ++ [.cat ws.length z]) ++ [.cat (ws.length + 1) p] by simp]
    exact ((h.snoc_dual hQ hp).snoc_cat hQ (by simp) (by simp; omega)).snoc_cat hQ (by simp) (by simp; omega)

theorem RTree.crossOn_progOn (hQ : WordClosed Q) (key p : ℕ) (inv : Bool) (c' : RTree) (s : WordProgram × ℕ)
    (h : NProgOn Q s.1) (hp : p < s.1.length) (hb : c'.NodesBelow s.1.length) :
    NProgOn Q (RTree.crossOn key p inv c' s).2.1.1 := by
  match c' with
  | .equality .nil => exact h
  | .equality (.cons _ _) => exact h
  | .corner _ => exact h
  | .crossing k₂ p₂ inv₂ c₂ => exact h.merge_nodes hQ inv inv₂ hp hb.1
  | .readout kr k z d => exact h.absorb_nodes hQ inv hp hb

mutual
theorem RTree.norm_progOn (Kt : OpenKit) (hQ : WordClosed Q) : ∀ (t : RTree) (s : WordProgram × ℕ),
    Backward s.1 → t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → NProgOn Q s.1 →
    NProgOn Q (t.norm s).2.1.1
  | .equality cs, s, hB, hb, hk, hf, h => by
    simp only [RTree.norm]; exact RForest.norm_progOn Kt hQ cs s hB hb hk hf h
  | .crossing key p inv c, s, hB, hb, hk, hf, h => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', -, -, -⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
    have ih := RTree.norm_progOn Kt hQ c s hB hb.2 hk.2 hf h
    simp only [RTree.norm]
    exact RTree.crossOn_progOn hQ key p inv _ _ ih (lt_of_lt_of_le hb.1 hok.length_le) hb'
  | .readout _ _ _ _, s, _, _, _, _, h => h
  | .corner _, s, _, _, _, _, h => h

theorem RForest.norm_progOn (Kt : OpenKit) (hQ : WordClosed Q) : ∀ (cs : RForest) (s : WordProgram × ℕ),
    Backward s.1 → cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    NProgOn Q s.1 → NProgOn Q (cs.norm s).2.1.1
  | .nil, s, _, _, _, _, h => h
  | .cons t rest, s, hB, hb, hk, hf, h => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    obtain ⟨hok, -, -, -, -⟩ := RTree.norm_spec Kt false t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁
    have ih := RTree.norm_progOn Kt hQ t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁ h
    simp only [RForest.norm]
    exact RForest.norm_progOn Kt hQ rest _ hok.backward (RForest.nodesBelow_le hok.length_le rest hb.2)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hB hb.2 hf₂) ih
end

theorem normList_progOn (Kt : OpenKit) (hQ : WordClosed Q) :
    ∀ (ts : List RTree) (s : WordProgram × ℕ), NormReady s ts → NProgOn Q s.1 → NProgOn Q (normList ts s).2.1.1
  | [], s, _, h => h
  | t :: ts, s, hr, h => by
    have ht : t ∈ t :: ts := List.mem_cons_self
    obtain ⟨hok, -, -, -, -⟩ := RTree.norm_spec Kt false t s hr.backward (hr.below t ht) (hr.keysLt t ht) (hr.fit t ht)
    have hnd := hr.nodup
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    have hts : NormReady (t.norm s).2.1 ts :=
      ⟨hok.backward, fun u hu => RTree.nodesBelow_le hok.length_le _ (hr.below u (List.mem_cons_of_mem _ hu)),
        fun u hu κ hκ => lt_of_lt_of_le (hr.keysLt u (List.mem_cons_of_mem _ hu) κ hκ) hok.keys,
        fun u hu => hok.fit hr.backward (hr.below u (List.mem_cons_of_mem _ hu)) (hr.fit u (List.mem_cons_of_mem _ hu)),
        fun u hu => hr.stubFree u (List.mem_cons_of_mem _ hu), hnd.2.1⟩
    exact normList_progOn Kt hQ ts _ hts
      (RTree.norm_progOn Kt hQ t s hr.backward (hr.below t ht) (hr.keysLt t ht) (hr.fit t ht) h)

end NProgOn

/-- Nonempty words are kept by concatenations and duals. -/
theorem wordClosed_ne : WordClosed fun W : Word => W ≠ [] :=
  ⟨fun W W' h _ => by simp [h], fun W h => by simp [WordNode.dualWord, h]⟩

/-- Words of the listed letters are kept by concatenations and duals. -/
theorem wordClosed_onWord (letters : List ℕ) : WordClosed (MagicBlocks.OnWord letters) :=
  ⟨fun W W' h h' a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact h a ha
    · exact h' a ha,
   fun W h a ha => by
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨⟨b, f⟩, hb, rfl⟩ := ha
    exact h (b, f) hb⟩

/-! ## The letters of the legs -/

mutual
/-- **The letters of the legs of a tree**: the near side of a crossing reads the dual of its string, the far side its
string, and a readout leaf its string. -/
def RTree.Letters (ltr : ℕ → Letter) (ws : WordProgram) (nm : Naming) : RTree → Prop
  | .equality cs => RForest.Letters ltr ws nm cs
  | .crossing key p inv c =>
    (names nm key nearSide 0 (crossWord ws p inv).length).map ltr = WordNode.dualWord (crossWord ws p inv) ∧
      (names nm key farSide 0 (crossWord ws p inv).length).map ltr = crossWord ws p inv ∧
      RTree.Letters ltr ws nm c
  | .readout key _ p _ => (names nm key readSide 0 (ws.word p).length).map ltr = ws.word p
  | .corner _ => True

/-- The letters of the legs of a forest. -/
def RForest.Letters (ltr : ℕ → Letter) (ws : WordProgram) (nm : Naming) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.Letters ltr ws nm t ∧ RForest.Letters ltr ws nm rest
end

variable (ltr : ℕ → Letter)

mutual
theorem RTree.letters_keep {ws more : WordProgram} {nm nm' : Naming} : ∀ t : RTree, t.NodesBelow ws.length →
    (∀ κ ∈ t.keys, nm' κ = nm κ) → t.Letters ltr ws nm → t.Letters ltr (ws ++ more) nm'
  | .equality cs, hb, hk, h => RForest.letters_keep cs hb hk h
  | .crossing key p inv c, hb, hk, h => by
    have e := hk key (by simp [RTree.keys])
    simp only [RTree.Letters, crossWord_append' hb.1 inv] at h ⊢
    rw [names_congr nm nm' key nearSide 0 _ (fun i => by rw [e]),
      names_congr nm nm' key farSide 0 _ (fun i => by rw [e])]
    exact ⟨h.1, h.2.1, RTree.letters_keep c hb.2 (fun κ h' => hk κ (by simp [RTree.keys, h'])) h.2.2⟩
  | .readout key _ p _, hb, hk, h => by
    have e := hk key (by simp [RTree.keys])
    simp only [RTree.Letters, WordProgram.word_append ws more hb] at h ⊢
    rw [names_congr nm nm' key readSide 0 _ (fun i => by rw [e])]
    exact h
  | .corner _, _, _, h => h

theorem RForest.letters_keep {ws more : WordProgram} {nm nm' : Naming} : ∀ cs : RForest, cs.NodesBelow ws.length →
    (∀ κ ∈ cs.keys, nm' κ = nm κ) → cs.Letters ltr ws nm → cs.Letters ltr (ws ++ more) nm'
  | .nil, _, _, h => h
  | .cons t rest, hb, hk, h =>
    ⟨RTree.letters_keep t hb.1 (fun κ h' => hk κ (by simp [RForest.keys, h'])) h.1,
      RForest.letters_keep rest hb.2 (fun κ h' => hk κ (by simp [RForest.keys, h'])) h.2⟩
end

theorem NormOK.letters {s s' : WordProgram × ℕ} {steps : List NormStep} (h : NormOK s s' steps) {t : RTree}
    (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2) {nm : Naming} (hl : t.Letters ltr s.1 nm) :
    t.Letters ltr s'.1 (normNaming steps nm) := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  exact RTree.letters_keep ltr t hb (fun κ hκ => h.naming nm κ (.inl (hk κ hκ))) hl

theorem NormOK.lettersF {s s' : WordProgram × ℕ} {steps : List NormStep} (h : NormOK s s' steps) {cs : RForest}
    (hb : cs.NodesBelow s.1.length) (hk : ∀ κ ∈ cs.keys, κ < s.2) {nm : Naming} (hl : cs.Letters ltr s.1 nm) :
    cs.Letters ltr s'.1 (normNaming steps nm) := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  exact RForest.letters_keep ltr cs hb (fun κ hκ => h.naming nm κ (.inl (hk κ hκ))) hl

theorem RForest.letters_ofTrees {ws : WordProgram} {nm : Naming} :
    ∀ ts : List RTree, (∀ u ∈ ts, u.Letters ltr ws nm) → (RForest.ofTrees ts).Letters ltr ws nm
  | [], _ => trivial
  | u :: ts, h => ⟨h u List.mem_cons_self, RForest.letters_ofTrees ts fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

theorem RForest.letters_trees {ws : WordProgram} {nm : Naming} :
    ∀ cs : RForest, cs.Letters ltr ws nm → ∀ u ∈ cs.trees, u.Letters ltr ws nm
  | .nil, _ => by simp [RForest.trees]
  | .cons t rest, h => by
    intro u hu
    simp only [RForest.trees, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h.1
    · exact RForest.letters_trees rest h.2 u hu

theorem RTree.letters_collapse {ws : WordProgram} {nm : Naming} (ts : List RTree)
    (h : ∀ u ∈ ts, u.Letters ltr ws nm) : (RTree.collapse ts).Letters ltr ws nm := by
  match ts with
  | [] => trivial
  | [u] => exact h u (by simp)
  | u :: v :: ts => exact RForest.letters_ofTrees ltr _ h

theorem RTree.letters_spliceOne {ws : WordProgram} {nm : Naming} (t : RTree) (h : t.Letters ltr ws nm) :
    ∀ u ∈ t.spliceOne, u.Letters ltr ws nm := by
  cases t with
  | equality cs => exact RForest.letters_trees ltr cs h
  | _ => intro u hu; simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact h

theorem RTree.crossOn_letters (key p : ℕ) (inv : Bool) (c' : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hp : p < s.1.length) (hkey : key < s.2) (hb : c'.NodesBelow s.1.length) (hk : ∀ κ ∈ c'.keys, κ < s.2)
    (nm : Naming) (h : (RTree.crossing key p inv c').Letters ltr s.1 nm) :
    (RTree.crossOn key p inv c' s).1.Letters ltr (RTree.crossOn key p inv c' s).2.1.1
      (normNaming (RTree.crossOn key p inv c' s).2.2 nm) := by
  have hlegs := RTree.crossOn_legs key p inv c' s hB hp hkey hb hk nm
  match c', hlegs, h with
  | .equality .nil, _, _ => trivial
  | .equality (.cons _ _), _, h => exact h
  | .corner _, _, h => exact h
  | .crossing k₂ p₂ inv₂ c₂, hlegs, h =>
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp] at hb hk
    simp only [RTree.crossOn, List.mem_singleton, forall_eq] at hlegs ⊢
    obtain ⟨-, -, -, -, hP, hnear, hfar⟩ := hlegs
    obtain ⟨⟨more, e⟩, -, -, hcw, -⟩ := mergeNodes_spec hB inv inv₂ hp hb.1
    simp only [normNaming_single, NormStep.naming] at hP hnear hfar ⊢
    rw [names_mergeNaming_ne nm (Nat.ne_of_lt hkey), names_mergeNaming_ne nm (Nat.ne_of_lt hk.1)] at hnear hfar
    obtain ⟨n₁, f₁, k₂l⟩ := h
    obtain ⟨n₂, f₂, c₂l⟩ := k₂l
    have hl : (crossWord (mergeNodes s.1 p inv p₂ inv₂).2.2 (mergeNodes s.1 p inv p₂ inv₂).1
        (mergeNodes s.1 p inv p₂ inv₂).2.1).length = (crossWord s.1 p inv).length + (crossWord s.1 p₂ inv₂).length := by
      rw [hcw, List.length_append, Nat.add_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [hl, hnear, hcw, List.map_append, n₁, n₂, WordNode.dualWord_append]
    · rw [hl, Nat.add_comm, hfar, hcw, List.map_append, f₁, f₂]
    · rw [e]
      exact RTree.letters_keep ltr c₂ hb.2 (fun κ hκ => mergeNaming_ne nm _ _ _ _ (by
        have := hk.2 κ hκ; omega)) c₂l
  | .readout kr k z d, hlegs, h =>
    simp only [RTree.NodesBelow, RTree.keys, List.mem_singleton, forall_eq] at hb hk
    simp only [RTree.crossOn, List.mem_singleton, forall_eq] at hlegs ⊢
    obtain ⟨-, -, -, -, hP, hread⟩ := hlegs
    simp only [normNaming_single, NormStep.naming] at hP hread ⊢
    rw [names_absorbNaming_ne nm (Nat.ne_of_lt hkey), names_absorbNaming_ne nm (Nat.ne_of_lt hk),
      names_absorbNaming_ne nm (Nat.ne_of_lt hkey)] at hread
    obtain ⟨n₁, f₁, rl⟩ := h
    simp only [RTree.Letters] at rl ⊢
    rw [hP, hread, List.map_append, List.map_append, n₁, rl, f₁, word_absorbNodes s.1 p z inv hp hb]

mutual
/-- **The normal form keeps the letters of the legs.** -/
theorem RTree.norm_letters (Kt : OpenKit) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → ∀ nm : Naming,
    t.Letters ltr s.1 nm → (t.norm s).1.Letters ltr (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm)
  | .equality cs, s, hB, hb, hk, hf, nm, h => by
    simp only [RTree.norm]
    exact RTree.letters_collapse ltr _ (RForest.norm_letters Kt cs s hB hb hk hf nm h)
  | .crossing key p inv c, s, hB, hb, hk, hf, nm, h => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
    have ih := RTree.norm_letters Kt c s hB hb.2 hk.2 hf nm h.2.2
    obtain ⟨more, e⟩ := hok.grow
    have hw : crossWord (c.norm s).2.1.1 p inv = crossWord s.1 p inv := by rw [e]; exact crossWord_append' hb.1 inv
    have hn : normNaming (c.norm s).2.2 nm key = nm key := hok.naming nm key (.inl hk.1)
    have hc : (RTree.crossing key p inv (c.norm s).1).Letters ltr (c.norm s).2.1.1 (normNaming (c.norm s).2.2 nm) := by
      simp only [RTree.Letters, hw]
      rw [names_congr nm _ key nearSide 0 _ (fun i => by rw [hn]),
        names_congr nm _ key farSide 0 _ (fun i => by rw [hn])]
      exact ⟨h.1, h.2.1, ih⟩
    have := RTree.crossOn_letters ltr key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      (lt_of_lt_of_le hb.1 hok.length_le) (lt_of_lt_of_le hk.1 hok.keys) hb' hk' _ hc
    simp only [RTree.norm, normNaming_append]
    exact this
  | .readout _ _ _ _, s, _, _, _, _, nm, h => h
  | .corner _, s, _, _, _, _, nm, h => h

theorem RForest.norm_letters (Kt : OpenKit) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    ∀ nm : Naming, cs.Letters ltr s.1 nm →
    ∀ u ∈ (cs.norm s).1, u.Letters ltr (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm)
  | .nil, s, _, _, _, _, nm, _ => by simp [RForest.norm]
  | .cons t rest, s, hB, hb, hk, hf, nm, h => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    have hk₁ : ∀ κ ∈ t.keys, κ < s.2 := fun κ h => hk κ (.inl h)
    obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false t s hB hb.1 hk₁ hf₁
    have hb₂ := RForest.nodesBelow_le hok.length_le rest hb.2
    have hk₂ : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys
    have hf₂' := hok.fitF hB hb.2 hf₂
    obtain ⟨hok₂, -⟩ := RForest.norm_spec Kt false rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂'
    have iht := RTree.norm_letters Kt t s hB hb.1 hk₁ hf₁ nm h.1
    have hr := hok.lettersF ltr hb.2 (fun κ h => hk κ (.inr h)) h.2
    have ihr := RForest.norm_letters Kt rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂' _ hr
    intro u hu
    simp only [RForest.norm, List.mem_append, normNaming_append] at hu ⊢
    rcases hu with hu | hu
    · have hfacts := RTree.spliceOne_facts hu
      have hu' := RTree.letters_spliceOne ltr _ iht u hu
      exact hok₂.letters ltr (hfacts.1 _ hb') (fun κ hκ => hk' κ (hfacts.2.1 κ hκ)) hu'
    · exact ihr u hu
end

theorem normList_letters (Kt : OpenKit) : ∀ (ts : List RTree) (s : WordProgram × ℕ), NormReady s ts →
    ∀ nm : Naming, (∀ t ∈ ts, t.Letters ltr s.1 nm) →
    ∀ t' ∈ (normList ts s).1, t'.Letters ltr (normList ts s).2.1.1 (normNaming (normList ts s).2.2 nm)
  | [], s, _, nm, _ => by simp [normList]
  | t :: ts, s, hr, nm, h => by
    have ht : t ∈ t :: ts := List.mem_cons_self
    obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false t s hr.backward (hr.below t ht) (hr.keysLt t ht) (hr.fit t ht)
    have hnd := hr.nodup
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    have hts : NormReady (t.norm s).2.1 ts :=
      ⟨hok.backward, fun u hu => RTree.nodesBelow_le hok.length_le _ (hr.below u (List.mem_cons_of_mem _ hu)),
        fun u hu κ hκ => lt_of_lt_of_le (hr.keysLt u (List.mem_cons_of_mem _ hu) κ hκ) hok.keys,
        fun u hu => hok.fit hr.backward (hr.below u (List.mem_cons_of_mem _ hu)) (hr.fit u (List.mem_cons_of_mem _ hu)),
        fun u hu => hr.stubFree u (List.mem_cons_of_mem _ hu), hnd.2.1⟩
    have ihr := normList_letters Kt ts _ hts (normNaming (t.norm s).2.2 nm) fun u hu =>
      hok.letters ltr (hr.below u (List.mem_cons_of_mem _ hu)) (hr.keysLt u (List.mem_cons_of_mem _ hu))
        (h u (List.mem_cons_of_mem _ hu))
    have hok₂ := (normList_spec Kt ts _ hts).ok
    intro t' ht'
    simp only [normList, List.mem_cons, normNaming_append] at ht' ⊢
    rcases ht' with rfl | ht'
    · exact hok₂.letters ltr hb' hk'
        (RTree.norm_letters ltr Kt t s hr.backward (hr.below t ht) (hr.keysLt t ht) (hr.fit t ht) nm (h t ht))
    · exact ihr t' ht'

end SymPlGH.Paper.Section14Record
