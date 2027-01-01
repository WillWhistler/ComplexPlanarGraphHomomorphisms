module

public import SymPlGH.Paper.Section14RecordNormRecStubsKept
public import SymPlGH.Paper.Section14RecordNormRecWords
public import SymPlGH.Paper.Section14RecordMoveShadedExtends

/-!
# Letters for the legs of the grafted trees (proof of Lemma 14.23, `Boxes`)

Naming the legs of an item by its key, its side and the place of the letter (`pairNaming`), and reading at a name the
letter of a given string of the key and the side (`wordLetters`), the legs of a tree read the strings of its items
whenever those strings are the strings of the crossings and readout leaves of the tree (`RTree.letters_of_wordsBy`).
For the two grafted trees of the shaded bigon before their normal forms, the strings of the merged reading
(`Record.sbV`) are such strings (`Record.sb_x_letters`, `Record.sb_y_letters`), and so are, after the normal forms,
the strings of the trees of the normal forms (`Record.sb_nx_letters`, `Record.sb_ny_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The naming of the legs by key, side and place. -/
def pairNaming : Naming := fun κ s i => Nat.pair κ (Nat.pair s i)

/-- The letter at a name: the letter at its place of the string `F` gives its key and side. -/
def wordLetters (F : ℕ → ℕ → Word) : ℕ → Letter := fun n =>
  (F (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1).getD (Nat.unpair (Nat.unpair n).2).2 (0, false)

theorem names_wordLetters (F : ℕ → ℕ → Word) (κ s L : ℕ) (h : (F κ s).length = L) :
    (names pairNaming κ s 0 L).map (wordLetters F) = F κ s := by
  subst h
  apply List.ext_getElem
  · simp [names]
  · intro i h₁ h₂
    simp [names, pairNaming, wordLetters, Nat.unpair_pair, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

mutual
/-- **The strings `F` are those of the crossings and readout leaves of a tree.** -/
def RTree.WordsBy (F : ℕ → ℕ → Word) (ws : WordProgram) : RTree → Prop
  | .equality cs => RForest.WordsBy F ws cs
  | .crossing key p inv c => F key nearSide = WordNode.dualWord (crossWord ws p inv) ∧
      F key farSide = crossWord ws p inv ∧ RTree.WordsBy F ws c
  | .readout key _ p _ => F key readSide = ws.word p
  | .corner _ => True

/-- The strings `F` are those of the crossings and readout leaves of a forest. -/
def RForest.WordsBy (F : ℕ → ℕ → Word) (ws : WordProgram) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.WordsBy F ws t ∧ RForest.WordsBy F ws rest
end

mutual
/-- **The legs of a tree read the strings of its items** by the letters of the strings `F`. -/
theorem RTree.letters_of_wordsBy {F : ℕ → ℕ → Word} {ws : WordProgram} :
    ∀ t : RTree, t.WordsBy F ws → t.Letters (wordLetters F) ws pairNaming
  | .equality cs, h => by
    simp only [RTree.WordsBy, RTree.Letters] at h ⊢
    exact RForest.letters_of_wordsBy cs h
  | .crossing key p inv c, h => by
    simp only [RTree.WordsBy] at h
    simp only [RTree.Letters]
    refine ⟨?_, ?_, RTree.letters_of_wordsBy c h.2.2⟩
    · rw [names_wordLetters F _ _ _ (by rw [h.1, dualWord_length]), h.1]
    · rw [names_wordLetters F _ _ _ (by rw [h.2.1]), h.2.1]
  | .readout key k p dd, h => by
    simp only [RTree.WordsBy] at h
    simp only [RTree.Letters]
    rw [names_wordLetters F _ _ _ (by rw [h]), h]
  | .corner _, _ => by simp [RTree.Letters]

theorem RForest.letters_of_wordsBy {F : ℕ → ℕ → Word} {ws : WordProgram} :
    ∀ cs : RForest, cs.WordsBy F ws → cs.Letters (wordLetters F) ws pairNaming
  | .nil, _ => by simp [RForest.Letters]
  | .cons t rest, h => by
    simp only [RForest.WordsBy] at h
    simp only [RForest.Letters]
    exact ⟨RTree.letters_of_wordsBy t h.1, RForest.letters_of_wordsBy rest h.2⟩
end

/-! ## The nodes of the keys -/

/-- The side of an item from the code of its side. -/
def sideOfCode (s : ℕ) : Option Bool :=
  if s = nearSide then some false else if s = farSide then some true else none

theorem sideOfCode_near : sideOfCode nearSide = some false := by simp [sideOfCode]
theorem sideOfCode_far : sideOfCode farSide = some true := by simp [sideOfCode, nearSide, farSide]
theorem sideOfCode_read : sideOfCode readSide = none := by simp [sideOfCode, nearSide, farSide, readSide]

/-- The node of the first item with a key in a list. -/
def nodeOfKey (U : List RItem) (κ : ℕ) : ℕ := ((U.find? fun it => decide (it.key = κ)).map RItem.node).getD 0

theorem nodeOfKey_eq {U : List RItem} (hU : ∀ a ∈ U, ∀ b ∈ U, a.key = b.key → a.node = b.node) {it : RItem}
    (hit : it ∈ U) : nodeOfKey U it.key = it.node := by
  unfold nodeOfKey
  cases h : U.find? (fun a => decide (a.key = it.key)) with
  | none =>
    have := List.find?_eq_none.mp h it hit
    simp at this
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have hk := List.find?_some h
    simp only [decide_eq_true_eq] at hk
    simp only [Option.map_some, Option.getD_some]
    exact hU a ha it hit hk

mutual
/-- **The items of a tree with distinct keys have one node for each key.** -/
theorem RTree.ritems_node_unique : ∀ t : RTree, t.keys.Nodup →
    ∀ a ∈ t.ritems, ∀ b ∈ t.ritems, a.key = b.key → a.node = b.node
  | .equality cs, hnd, a, ha, b, hb, e => RForest.ritems_node_unique cs hnd a ha b hb e
  | .crossing key p inv c, hnd, a, ha, b, hb, e => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
    have side : ∀ x, (x = ⟨key, some false, p⟩ ∨ x ∈ c.ritems ∨ x = ⟨key, some true, p⟩) →
        (x.key = key → x.node = p) := by
      intro x hx hk
      rcases hx with rfl | hx | rfl
      · rfl
      · exact absurd (hk ▸ RTree.key_mem_of_ritems_norm c x hx) hnd.1
      · rfl
    by_cases hak : a.key = key
    · rw [side a ha hak, side b hb (e ▸ hak)]
    · rcases ha with rfl | ha | rfl
      · exact absurd rfl hak
      · rcases hb with rfl | hb | rfl
        · exact absurd e hak
        · exact RTree.ritems_node_unique c hnd.2 a ha b hb e
        · exact absurd e hak
      · exact absurd rfl hak
  | .readout key k p dd, _, a, ha, b, hb, _ => by
    simp only [RTree.ritems, List.mem_singleton] at ha hb
    rw [ha, hb]
  | .corner _, _, a, ha, _, _, _ => by simp [RTree.ritems] at ha

theorem RForest.ritems_node_unique : ∀ cs : RForest, cs.keys.Nodup →
    ∀ a ∈ cs.ritems, ∀ b ∈ cs.ritems, a.key = b.key → a.node = b.node
  | .nil, _, a, ha, _, _, _ => by simp [RForest.ritems] at ha
  | .cons t rest, hnd, a, ha, b, hb, e => by
    simp only [RForest.keys, List.nodup_append] at hnd
    simp only [RForest.ritems, List.mem_append] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact RTree.ritems_node_unique t hnd.1 a ha b hb e
    · exact absurd e (hnd.2.2 _ (RTree.key_mem_of_ritems_norm t a ha) _
        (RForest.key_mem_of_ritems_norm rest b hb))
    · exact absurd e.symm (hnd.2.2 _ (RTree.key_mem_of_ritems_norm t b hb) _
        (RForest.key_mem_of_ritems_norm rest a ha))
    · exact RForest.ritems_node_unique rest hnd.2.1 a ha b hb e
end

/-- Items of two trees with distinct keys altogether have one node for each key. -/
theorem ritems_node_unique₂ {t u : RTree} (hnd : (t.keys ++ u.keys).Nodup) :
    ∀ a ∈ t.ritems ++ u.ritems, ∀ b ∈ t.ritems ++ u.ritems, a.key = b.key → a.node = b.node := by
  have h := List.nodup_append.mp hnd
  intro a ha b hb e
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact RTree.ritems_node_unique t h.1 a ha b hb e
  · exact absurd e (h.2.2 _ (RTree.key_mem_of_ritems_norm t a ha) _ (RTree.key_mem_of_ritems_norm u b hb))
  · exact absurd e.symm (h.2.2 _ (RTree.key_mem_of_ritems_norm t b hb) _ (RTree.key_mem_of_ritems_norm u a ha))
  · exact RTree.ritems_node_unique u h.2.1 a ha b hb e

/-! ## Strings by passages and nodes -/

/-- **The strings of the keys**: by the passages `inv`, on the program `ws`, at the nodes of the items `U`. -/
def keyWords (ws : WordProgram) (inv : ℕ → Bool) (U : List RItem) : ℕ → ℕ → Word := fun κ s =>
  itemWordBy ws inv ⟨κ, sideOfCode s, nodeOfKey U κ⟩

mutual
/-- **The strings by passages and nodes are those of a tree** whose crossings have the passages, whose items have the
nodes, on a program extended by the one of the strings. -/
theorem RTree.wordsBy_keyWords {ws ws₀ more : WordProgram} (hw : ws = ws₀ ++ more) {inv : ℕ → Bool}
    {U : List RItem} : ∀ t : RTree, t.PassBy inv → (∀ it ∈ t.ritems, nodeOfKey U it.key = it.node) →
    t.NodesBelow ws₀.length → t.WordsBy (keyWords ws inv U) ws₀
  | .equality cs, hp, hn, hb => by
    simp only [RTree.PassBy, RTree.ritems, RTree.NodesBelow, RTree.WordsBy] at hp hn hb ⊢
    exact RForest.wordsBy_keyWords hw cs hp hn hb
  | .crossing key p inv' c, hp, hn, hb => by
    simp only [RTree.PassBy] at hp
    simp only [RTree.NodesBelow] at hb
    have hn₀ : nodeOfKey U key = p := hn ⟨key, some false, p⟩ (by simp [RTree.ritems])
    have hcw : crossWord ws p inv' = crossWord ws₀ p inv' := by
      unfold crossWord; rw [hw, WordProgram.word_append _ _ hb.1]
    simp only [RTree.WordsBy, keyWords, sideOfCode_near, sideOfCode_far, itemWordBy, hn₀, hp.1, hcw]
    exact ⟨trivial, trivial, RTree.wordsBy_keyWords hw c hp.2
      (fun it hit => hn it (by simp [RTree.ritems, hit])) hb.2⟩
  | .readout key k p dd, _, hn, hb => by
    simp only [RTree.NodesBelow] at hb
    have hn₀ : nodeOfKey U key = p := hn ⟨key, none, p⟩ (by simp [RTree.ritems])
    simp only [RTree.WordsBy, keyWords, sideOfCode_read, itemWordBy, hn₀]
    rw [hw, WordProgram.word_append _ _ hb]
  | .corner _, _, _, _ => by simp [RTree.WordsBy]

theorem RForest.wordsBy_keyWords {ws ws₀ more : WordProgram} (hw : ws = ws₀ ++ more) {inv : ℕ → Bool}
    {U : List RItem} : ∀ cs : RForest, cs.PassBy inv → (∀ it ∈ cs.ritems, nodeOfKey U it.key = it.node) →
    cs.NodesBelow ws₀.length → cs.WordsBy (keyWords ws inv U) ws₀
  | .nil, _, _, _ => by simp [RForest.WordsBy]
  | .cons t rest, hp, hn, hb => by
    simp only [RForest.PassBy, RForest.ritems, RForest.NodesBelow, RForest.WordsBy] at hp hn hb ⊢
    exact ⟨RTree.wordsBy_keyWords hw t hp.1 (fun it h => hn it (List.mem_append_left _ h)) hb.1,
      RForest.wordsBy_keyWords hw rest hp.2 (fun it h => hn it (List.mem_append_right _ h)) hb.2⟩
end

/-! ## The grafted trees of the shaded bigon -/

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)

/-- The items of the two grafted trees before their normal forms. -/
def sbPreItems (r : Record) (d : ℕ) : List RItem :=
  (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).ritems ++
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).ritems

/-- **The strings of the keys of the merged reading**: by the passages of the merged reading, on the program of the
move, at the nodes of the items of the grafted trees. -/
def sbWords (r : Record) (d : ℕ) : ℕ → ℕ → Word := keyWords (r.sb d).program r.sbInv (r.sbPreItems d)

/-- The letters of the legs of the merged reading. -/
def sbLetters (r : Record) (d : ℕ) : ℕ → Letter := wordLetters (r.sbWords d)

include hI h

theorem sb_preItems_node : ∀ it ∈ r.sbPreItems d, nodeOfKey (r.sbPreItems d) it.key = it.node :=
  fun _ hit => nodeOfKey_eq (ritems_node_unique₂ (sb_pre_keys_nodup hI d h)) hit

/-- **The legs of the grafted tree of `x` read its strings** before its normal form. -/
theorem sb_x_letters : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).Letters (r.sbLetters d) (r.sbParts d).sLL.2 pairNaming := by
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  refine RTree.letters_of_wordsBy _ (RTree.wordsBy_keyWords hmore _ (sb_x_passBy hI d) (fun it hit => ?_)
    (Record.sb_pre_x hI d).1)
  exact sb_preItems_node hI d h it (List.mem_append_left _ hit)

/-- **The legs of the grafted tree of `y` read its strings** before its normal form, at the naming after the normal
form of `x`. -/
theorem sb_y_letters : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).Letters (r.sbLetters d) (r.sbParts d).nx.2.1.1
    (normNaming (r.sbParts d).nx.2.2 pairNaming) := by
  obtain ⟨more, hmore⟩ := Record.sb_program_grow_nx hI d
  have h₀ : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).Letters (r.sbLetters d) (r.sbParts d).nx.2.1.1 pairNaming :=
    RTree.letters_of_wordsBy _ (RTree.wordsBy_keyWords hmore _ (sb_y_passBy hI d) (fun it hit =>
      sb_preItems_node hI d h it (List.mem_append_right _ hit)) (Record.sb_pre_y hI d).1)
  have hk := sb_pre_y_keys hI h
  have := RTree.letters_keep (r.sbLetters d) (more := []) (nm' := normNaming (r.sbParts d).nx.2.2 pairNaming) _
    (Record.sb_pre_y hI d).1 (fun κ hκ => ?_) h₀
  · simpa using this
  · refine (Record.sb_norm_x hI d shadedKit₀ false).naming pairNaming κ (.inl ?_)
    obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
    have lt : ∀ y, y ∈ (r.sbY d).keys ∨ y ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → y < r.sbKeyBound := by
      intro y hy
      refine hlt y ?_
      simp only [List.mem_append]
      tauto
    rcases hk.2 κ hκ with h₁ | h₁ | h₁ | h₁
    · have := lt κ (.inl h₁); omega
    · have := lt _ (.inl h₁.2); omega
    · omega
    · have := lt κ (.inr h₁); omega

/-- **The legs of the normal form at `x` read its strings.** -/
theorem sb_nx_letters : (r.sbParts d).nx.1.Letters (r.sbLetters d) (r.sbParts d).nx.2.1.1
    (normNaming (r.sbParts d).nx.2.2 pairNaming) := by
  have hf := Record.sb_pre_x hI d
  exact RTree.norm_letters (r.sbLetters d) shadedKit₀ _ _ (Record.sb_sLL_spec hI d).2.1 hf.1 hf.2.1 hf.2.2 _
    (sb_x_letters hI d h)

/-- **The legs of the normal form at `y` read its strings.** -/
theorem sb_ny_letters : (r.sbParts d).ny.1.Letters (r.sbLetters d) (r.sbParts d).ny.2.1.1
    (normNaming (r.sbParts d).ny.2.2 (normNaming (r.sbParts d).nx.2.2 pairNaming)) := by
  have hf := Record.sb_pre_y hI d
  exact RTree.norm_letters (r.sbLetters d) shadedKit₀ _ _ (Record.sb_norm_x hI d shadedKit₀ false).backward hf.1
    hf.2.1 hf.2.2 _ (sb_y_letters hI d h)


omit hI h in
theorem sideOfCode_sideCode (it : RItem) : sideOfCode it.sideCode = it.side := by
  rcases it with ⟨k, _ | _ | _, n⟩ <;> simp [RItem.sideCode, sideOfCode_near, sideOfCode_far, sideOfCode_read]

/-- **The legs of an item of the grafted trees read its string in the merged reading.** -/
theorem sb_pre_legs {it : RItem} (hit : it ∈ r.sbPreItems d) {ws : WordProgram}
    (hl : (ws.word it.node).length = ((r.sb d).program.word it.node).length) :
    (it.legs ws pairNaming).map (r.sbLetters d) = r.sbV d it := by
  have hn := sb_preItems_node hI d h it hit
  have e : r.sbWords d it.key it.sideCode = r.sbV d it := by
    show itemWordBy (r.sb d).program r.sbInv ⟨it.key, sideOfCode it.sideCode, nodeOfKey (r.sbPreItems d) it.key⟩ =
      itemWordBy (r.sb d).program r.sbInv it
    rw [sideOfCode_sideCode, hn]
  unfold RItem.legs Record.sbLetters
  rw [names_wordLetters _ _ _ _ (by rw [hl, e]; exact SymPlGH.Paper.Section14Record.itemWordBy_length _ _ _), e]

end Record

end SymPlGH.Paper.Section14Record
