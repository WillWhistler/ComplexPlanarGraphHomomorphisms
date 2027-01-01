module

public import SymPlGH.Even.Direct.RetireState

/-!
# The letters of the words written by the retirement

Lemma 14.23 (the word program), Lemmas 14.36 and 14.37 (the island probes). The retirement of a
root tree appends to the word program the letters of the current of the vacuum and words concatenated from the words
of the ribbons of the tree. Every word at a new address has letters of those words or the letter of the current
(`word_append_letters`, `islandProgram_new_letters`): letters of old letters and of the strand of the shore of the
tree. So an island probe that read the empty word at an address past the old program reads, after the retirement, a
word of old letters and physical letters, and stays an island probe (`ReplayTable.islandRecipe_retire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A word read by a node written after the program `ws`: a new address, or an address of `ws` whose word has letters
with the property `P`. -/
def RefLetters (ws : WordProgram) (P : ℕ → Prop) (i : ℕ) : Prop := ws.length ≤ i ∨ ∀ a ∈ ws.word i, P a.1

/-- A node written after the program `ws` that is a letter with the property `P` or reads words of `RefLetters`. -/
def NodeLetters (ws : WordProgram) (P : ℕ → Prop) : WordNode ℕ ℕ → Prop
  | .empty => True
  | .letter a _ => P a
  | .cat x y => RefLetters ws P x ∧ RefLetters ws P y
  | .dual x => RefLetters ws P x

/-- Reading words of nodes whose letters satisfy `P` gives words whose letters satisfy `P`. -/
theorem readsFrom_letters (ws : WordProgram) (P : ℕ → Prop) :
    ∀ (more : WordProgram) (acc : List Word), (∀ n ∈ more, NodeLetters ws P n) →
      (∃ rest, acc = ws.reads ++ rest) → (∀ i, ws.length ≤ i → ∀ a ∈ acc.getD i [], P a.1) →
      ∀ i, ws.length ≤ i → ∀ a ∈ (WordProgram.readsFrom acc more).getD i [], P a.1
  | [], _, _, _, inv => inv
  | n :: rest, acc, ok, ⟨r,hr⟩, inv => by
      have refOK : ∀ x, RefLetters ws P x → ∀ a ∈ acc.getD x [], P a.1 := by
        intro x hx a ha
        by_cases hle : ws.length ≤ x
        · exact inv x hle a ha
        · rcases hx with hx | hx
          · exact absurd hx hle
          · have hlen : x < ws.reads.length := by
              rw [WordProgram.reads,WordProgram.length_readsFrom]
              simp only [List.length_nil,Nat.zero_add]
              omega
            have e : acc.getD x [] = ws.word x := by
              rw [hr,List.getD_append _ _ _ _ hlen]
              rfl
            rw [e] at ha
            exact hx a ha
      have newOK : ∀ a ∈ n.read (fun i => acc.getD i []), P a.1 := by
        have hn := ok n List.mem_cons_self
        cases n with
        | empty =>
            intro a ha
            simp [WordNode.read] at ha
        | letter b o =>
            intro a ha
            simp only [WordNode.read,List.mem_singleton] at ha
            subst ha
            exact hn
        | cat x y =>
            intro a ha
            simp only [WordNode.read,List.mem_append] at ha
            rcases ha with ha | ha
            · exact refOK x hn.1 a ha
            · exact refOK y hn.2 a ha
        | dual x => exact forall_dualWord_fst (refOK x hn)
      refine readsFrom_letters ws P rest _ (fun n' hn' => ok n' (List.mem_cons_of_mem _ hn'))
        ⟨r ++ [n.read fun i => acc.getD i []],by rw [hr,List.append_assoc]⟩ ?_
      intro i hi a ha
      by_cases hlt : i < acc.length
      · rw [List.getD_append _ _ _ _ hlt] at ha
        exact inv i hi a ha
      · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt hlt)] at ha
        cases h : i - acc.length with
        | zero =>
            rw [h] at ha
            exact newOK a ha
        | succ k =>
            rw [h] at ha
            simp at ha

/-- **The letters of the words written after a program** (for Lemma 14.13): when every new node is a letter with the
property `P` or reads only new words and words of the program with letters with `P`, every word at a new address has
letters with `P`. -/
theorem word_append_letters (ws more : WordProgram) (P : ℕ → Prop) (ok : ∀ n ∈ more, NodeLetters ws P n) :
    ∀ i, ws.length ≤ i → ∀ a ∈ (ws ++ more).word i, P a.1 := by
  intro i hi a ha
  unfold WordProgram.word WordProgram.reads at ha
  rw [WordProgram.readsFrom_append] at ha
  refine readsFrom_letters ws P more _ ok ⟨[],by simp [WordProgram.reads]⟩ ?_ i hi a ha
  intro j hj b hb
  have hlen : (WordProgram.readsFrom [] ws).length ≤ j := by
    rw [WordProgram.length_readsFrom]
    simpa using hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen] at hb
  simp at hb

/-- The crossing nodes of references whose letters satisfy `P` have letters in `P`. -/
theorem crossNodes_letters (ws : WordProgram) (P : ℕ → Prop) (addr : ℕ → ℕ) :
    ∀ (ξ : List (ℕ × Bool)), (∀ e ∈ ξ.map Prod.fst, RefLetters ws P (addr e)) →
      ∀ n, ws.length ≤ n → ∀ node ∈ crossNodes addr n ξ, NodeLetters ws P node
  | [], _, n, _, node, hn => by
      simp only [crossNodes,List.mem_singleton] at hn
      subst hn
      trivial
  | (e,b) :: ξ, hξ, n, hle, node, hn => by
      have he : RefLetters ws P (addr e) := hξ e List.mem_cons_self
      have ih := crossNodes_letters ws P addr ξ fun e' he' => hξ e' (List.mem_cons_of_mem _ he')
      cases b
      · simp only [crossNodes,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_singleton] at hn
        rcases hn with hn | rfl
        · exact ih n hle node hn
        · have := crossNodes_ne_nil addr n ξ
          exact ⟨he,Or.inl (by omega)⟩
      · simp only [crossNodes,↓reduceIte,List.cons_append,List.mem_cons,List.mem_append,List.mem_singleton,
          List.not_mem_nil,or_false] at hn
        rcases hn with rfl | hn | rfl
        · exact he
        · exact ih (n + 1) (by omega) node hn
        · exact ⟨Or.inl hle,Or.inl (by omega)⟩

/-- The crossing node sequence of references whose letters satisfy `P` has letters in `P`. -/
theorem crossNodesSeq_letters (ws : WordProgram) (P : ℕ → Prop) (addr : ℕ → ℕ) :
    ∀ (ξs : List (List (ℕ × Bool))), (∀ ξ ∈ ξs, ∀ e ∈ ξ.map Prod.fst, RefLetters ws P (addr e)) →
      ∀ n, ws.length ≤ n → ∀ node ∈ crossNodesSeq addr n ξs, NodeLetters ws P node
  | [], _, _, _, node, hn => absurd hn List.not_mem_nil
  | ξ :: ξs, hξ, n, hle, node, hn => by
      simp only [crossNodesSeq,List.mem_append] at hn
      rcases hn with hn | hn
      · exact crossNodes_letters ws P addr ξ (hξ ξ List.mem_cons_self) n hle node hn
      · exact crossNodesSeq_letters ws P addr ξs (fun ξ' hξ' => hξ ξ' (List.mem_cons_of_mem _ hξ'))
          _ (by omega) node hn

/-- **The words written by the retirement** have letters of the words of the ribbons of the islands lists and the
letter of the current. -/
theorem islandProgram_new_letters (ws : WordProgram) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree) (P : ℕ → Prop)
    (hN : P N) (hξ : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, RefLetters ws P (addr e)) :
    ∀ i, ws.length ≤ i → ∀ a ∈ (ws ++ islandProgram addr ws.length N ℓ t).word i, P a.1 := by
  refine word_append_letters ws _ P ?_
  intro node hn
  simp only [islandProgram,List.cons_append,List.nil_append,List.mem_cons,List.mem_append,List.mem_singleton,
    List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | hn | rfl
  · exact hN
  · exact Or.inl le_rfl
  · exact crossNodesSeq_letters ws P addr _ hξ _ (by omega) node hn
  · have h3 : 3 < (islandLists ℓ t).length := by
      simp [islandLists,baseLists]
    exact ⟨Or.inl le_rfl,Or.inl (by
      have := (crossSeqAddress_lt addr (ws.length + 2) (islandLists ℓ t) 3 h3).1
      omega)⟩

/-- **The words written by the retirement** with the enlarged owner have letters of the words of the ribbons of the
island lists and of the enlarged lists, and the letter of the current. -/
theorem islandProgramE_new_letters (ws : WordProgram) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree) (P : ℕ → Prop)
    (hN : P N) (hξ : ∀ ξ ∈ islandLists ℓ t ++ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, RefLetters ws P (addr e)) :
    ∀ i, ws.length ≤ i → ∀ a ∈ (ws ++ islandProgramE addr ws.length N ℓ t).word i, P a.1 := by
  have plain := islandProgram_new_letters ws addr N ℓ t P hN fun ξ hξ' => hξ ξ (List.mem_append_left _ hξ')
  have ref₁ : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst,
      RefLetters (ws ++ islandProgram addr ws.length N ℓ t) P (addr e) := by
    intro ξ hξ' e he
    by_cases h₁ : (ws ++ islandProgram addr ws.length N ℓ t).length ≤ addr e
    · exact Or.inl h₁
    · refine Or.inr fun a ha => ?_
      by_cases h₀ : ws.length ≤ addr e
      · exact plain (addr e) h₀ a ha
      · rcases hξ ξ (List.mem_append_right _ hξ') e he with h | h
        · exact absurd h h₀
        · rw [WordProgram.word_append _ _ (Nat.lt_of_not_le h₀)] at ha
          exact h a ha
  intro i hi a ha
  rw [islandProgramE_eq] at ha
  by_cases hlt : i < (ws ++ islandProgram addr ws.length N ℓ t).length
  · rw [WordProgram.word_append _ _ hlt] at ha
    exact plain i hi a ha
  · exact word_append_letters _ _ P (crossNodesSeq_letters _ P addr _ ref₁ _ le_rfl) i (Nat.le_of_not_lt hlt) a ha

section Probes

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ribbons read by the words of the owner of a root tree: the leg `ℓ` and ports of the nodes of the tree. -/
theorem islandLists_ribbons (t : RootTree) {word : ℕ → Word} (good : t.Good T word) (ℓ : ℕ) :
    ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, e = ℓ ∨ e ∈ portList (t.nodes T) := by
  have ports_in : ∀ p ∈ t.ports, p.1 ∈ portList (t.nodes T) := fun p hp => (good.port_old T hp).2
  have legsIn : ∀ e ∈ t.legs, e ∈ portList (t.nodes T) := fun e he =>
    List.count_pos_iff.mp (by rw [good.count_inner T (List.mem_append_left _ he)]; omega)
  intro ξ hξ e he
  simp only [islandLists,baseLists,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap] at hξ
  rcases hξ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨g,hg,hξ⟩
  · simp at he
  · simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
    exact Or.inl he
  · simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
    exact Or.inl he
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact Or.inl rfl
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact Or.inr (ports_in p hp)
  · simp only [List.map_cons,List.map_append,List.mem_cons,List.mem_append,ReplayTable.negCross_fst,
      List.map_reverse,List.mem_reverse] at he
    rcases he with rfl | he | rfl | he
    · exact Or.inl rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact Or.inr (ports_in p hp)
    · exact Or.inl rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact Or.inr (ports_in p hp)
  · simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact Or.inr (ports_in p hp)
    · exact Or.inl rfl
  · simp only [List.map_cons,List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inl rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact Or.inr (ports_in p hp)
  · simp only [List.map_cons,List.map_append,List.map_nil,List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | he | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact Or.inr (ports_in p hp)
    · exact Or.inl rfl
  · simp only [List.map_map,List.mem_map,Function.comp_apply] at he
    obtain ⟨e',he',rfl⟩ := he
    exact Or.inr (legsIn e' he')
  · simp only [branchLists,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hξ
    have mg := mem_portList_graft T g
    rcases hξ with ⟨l,hl,hξ⟩ | rfl | rfl
    · simp only [stripLists,List.mem_cons,List.not_mem_nil,or_false] at hξ
      rcases hξ with rfl | rfl | rfl | rfl <;>
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he <;>
        rcases he with rfl | rfl | rfl | rfl <;>
        first
          | exact Or.inl rfl
          | exact Or.inr (RootTree.portList_graft T hg (mg.2 l hl).1)
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr (RootTree.portList_graft T hg mg.1)
      · exact Or.inl rfl
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
      rw [he]
      exact Or.inr (RootTree.portList_graft T hg mg.1)

/-- The ribbons read by the words of the enlarged ports of the owner of a root tree: the leg `ℓ` and ports of the
nodes of the tree. -/
theorem enlargedLists_ribbons (t : RootTree) (ℓ : ℕ) :
    ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, e = ℓ ∨ e ∈ portList (t.nodes T) := by
  intro ξ hξ e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  simp only [enlargedLists,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at hξ
  rcases hξ with (rfl | rfl) | ⟨g,hg,hξ⟩
  · simp only [enlargedLegPorts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact Or.inl rfl
  · simp only [enlargedLegPorts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact Or.inl rfl
  · have mg := mem_portList_graft T g
    simp only [enlargedBranchLists,List.mem_append,List.mem_map,List.mem_singleton] at hξ
    rcases hξ with ⟨l,hl,rfl⟩ | rfl
    · simp only [enlargedLegPorts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | (rfl | rfl | rfl) | rfl
      · exact Or.inr (RootTree.portList_graft T hg (mg.2 l hl).1)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (RootTree.portList_graft T hg (mg.2 l hl).1)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (RootTree.portList_graft T hg mg.1)
      · exact Or.inl rfl

end Probes

end SymPlGH.Record.Direct
