module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBf

/-!
# The sides that take part in the cleared diagram (Theorem 14.10, Lemma 14.23, Lemma 14.39)

A side that takes part in the cleared diagram is a letter of an item of its trees (`reg_side_item`). On an item of the
chains its atoms give it an old letter (`cvRegSide`, first case); on an item of the other trees it is no image of an
old letter of the tree of the vertex (second case). There the two maps back agree (`cvBackSide'_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram)

theorem locateA_some : ∀ (S : List CAtom), (∀ b ∈ S, ∃ it inv, b = .old it inv) →
    ∀ m < atomsFlen Cat W S, ∃ v, locateA Cat W S m = some v
  | [], _, m, hm => by simp [atomsFlen_nil] at hm
  | a :: S, h, m, hm => by
    rw [atomsFlen_cons] at hm
    unfold locateA
    split_ifs with h₁
    · obtain ⟨it, inv, rfl⟩ := h a List.mem_cons_self
      exact ⟨_, rfl⟩
    · exact locateA_some S (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ (by omega)

/-- An atom whose letters all go back to old letters. -/
def PAtom.Good (a : PAtom) : Prop :=
  (∃ it inv, a = .old it inv) ∨ ∃ P S, (a = .cupA P S ∨ a = .cupB P S) ∧
    atomsWord W S = WordNode.dualWord (W.word P) ∧ ∀ b ∈ S, ∃ it inv, b = .old it inv

theorem backL_some : ∀ (A : List PAtom), (∀ a ∈ A, a.Good W) → ∀ k < patomsFlen Cat W A, ∃ v, backL Cat W A k = some v
  | [], _, k, hk => by simp [patomsFlen_nil] at hk
  | a :: A, h, k, hk => by
    rw [patomsFlen_cons] at hk
    unfold backL
    split_ifs with h₁
    · rcases h a List.mem_cons_self with ⟨it, inv, rfl⟩ | ⟨P, S, hPS | hPS, wS, hS⟩
      · exact ⟨_, rfl⟩
      · subst hPS
        have hn : atomsFlen Cat W S = (Cat.flatW (W.word P)).length := by
          rw [atomsFlen, wS, flatW_dualWord_length]
        have : k < (Cat.flatW (W.word P)).length := by
          simpa [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word] using h₁
        exact locateA_some Cat W S hS _ (by omega)
      · subst hPS
        have hn : atomsFlen Cat W S = (Cat.flatW (W.word P)).length := by
          rw [atomsFlen, wS, flatW_dualWord_length]
        have : k < (Cat.flatW (W.word P)).length := by
          simpa [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, flatW_dualWord_length] using h₁
        exact locateA_some Cat W S hS _ (by omega)
    · exact backL_some A (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ (by omega)

theorem readingSlot_item {r : Record} {f j : ℕ} {t : ℕ × ℕ × ℕ} (hf : f < r.faces.length)
    (h : (Record.readingSlots Cat r f)[j]? = some t) :
    ∃ it ∈ r.allItems, it.key = t.1 ∧ it.sideCode = t.2.1 ∧ t.2.2 < Record.itemLen Cat r it.node := by
  have hm := List.mem_of_getElem? h
  unfold Record.readingSlots at hm
  obtain ⟨it, hit, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  refine ⟨it, ?_, rfl, rfl, List.mem_range.mp hk⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some] at hit
  unfold Record.faceReading at hit
  obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, List.mem_flatten.mpr ⟨its, List.mem_reverse.mp hits, hit⟩⟩

theorem crossing_item {r : Record} {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r) (sd : Bool) :
    (⟨κ, some sd, p⟩ : RItem) ∈ r.rtrees.flatMap RTree.ritems := by
  unfold Record.crossingItems at h
  obtain ⟨T, hT, h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨T, hT, ?_⟩
  cases sd
  · exact (RTree.near_mem_ritems_iff T κ p).mpr h
  · exact (RTree.far_mem_ritems_iff T κ p).mpr h

theorem readout_item {r : Record} {κ p d : ℕ} (h : (κ, p, d) ∈ Record.readoutItems r) :
    (⟨κ, none, p⟩ : RItem) ∈ r.rtrees.flatMap RTree.ritems := by
  unfold Record.readoutItems at h
  obtain ⟨T, hT, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨T, hT, (RTree.readout_mem_ritems T κ p).mpr ⟨d, h⟩⟩

/-- **A side that takes part in a diagram is a letter of an item of its trees.** -/
theorem reg_side_item (K : RecordKit) {letters : List ℕ} {r : Record} (hS : StageInv K letters r) {κ c k : ℕ}
    (hreg : Record.WRegular Cat K r (.side κ c k)) :
    ∃ it ∈ r.rtrees.flatMap RTree.ritems, it.key = κ ∧ it.sideCode = c ∧ k < Record.itemLen Cat r it.node := by
  have hcr : ∀ p c k, (κ, p) ∈ Record.crossingItems r → c < 2 → k < Record.itemLen Cat r p →
      ∃ it ∈ r.rtrees.flatMap RTree.ritems, it.key = κ ∧ it.sideCode = c ∧ k < Record.itemLen Cat r it.node := by
    intro p c k hp hc hk
    rcases c with _ | _ | c
    · exact ⟨_, crossing_item hp false, rfl, rfl, hk⟩
    · exact ⟨_, crossing_item hp true, rfl, rfl, hk⟩
    · omega
  have hro : ∀ p d k, (κ, p, d) ∈ Record.readoutItems r → k < Record.itemLen Cat r p →
      ∃ it ∈ r.rtrees.flatMap RTree.ritems, it.key = κ ∧ it.sideCode = 2 ∧ k < Record.itemLen Cat r it.node :=
    fun p d k hp hk => ⟨_, readout_item hp, rfl, rfl, hk⟩
  rcases hreg with h | h | ⟨v, h⟩ | ⟨v, h⟩
  · rcases h with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, rfl, hk⟩
    · exact hcr p c k hp hc hk
    · exact hro p d k hp hk
  · obtain ⟨p, d, hp, rfl, hk, -⟩ := h
    exact hro p d k hp hk
  · cases v with
    | content => exact absurd h (by simp [Record.WJoin])
    | side κ' c' k' =>
      obtain ⟨-, ⟨p, hp, rfl, -, hk, -⟩ | ⟨p, d, hp, rfl, -, hpr⟩⟩ := h
      · exact hcr p 0 k hp (by omega) hk
      · exact hro p d k hp (by have := readoutPairs_lt Cat r hS.backward d p 0 _ hpr; simpa using this.2.1)
  · cases v with
    | content f y =>
      obtain ⟨hf, j, b, -, hj⟩ := h
      obtain ⟨it, hit, h1, h2, h3⟩ := readingSlot_item Cat hf hj
      exact ⟨it, hS.itemsOfTrees it hit, h1, h2, h3⟩
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, -, rfl, hk, rfl⟩ | ⟨p, d, hp, -, rfl, hpr⟩⟩ := h
      · exact hcr p 1 _ hp (by omega) (by omega)
      · exact hro p d k hp (by have := readoutPairs_lt Cat r hS.backward d p 0 _ hpr; simpa using this.2.2.2)

section Hub

variable (K : RecordKit) {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **The atoms of an item of the chains all go back to old letters.** -/
theorem hubTok_good {it : RItem} {Ch : List PAtom} (h : (CTok.item it, Ch) ∈ r.hubTok x) : ∀ a ∈ Ch, a.Good ws := by
  intro a ha
  have hl := (hubTok_words hs hS hd _ h it rfl).2 a ha
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  obtain ⟨-, -, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  have hm : a ∈ (r.cvTree x).midP [] none r.cvState := by
    rw [← hubTok_atoms hs hS hd]
    exact List.mem_flatMap.mpr ⟨_, h, ha⟩
  cases a with
  | old it' inv => exact .inl ⟨it', inv, rfl⟩
  | cupA P S =>
    have := RTree.midP_cups (r.cvTree x) none r.cvState ((r.cvTree x).bare none r.cvState).2.1 [] hS.backward hn
      (fun _ h => by cases h) ⟨[], by simp⟩ (by simp [atomsWord, accWord, WordNode.dualWord]) _ hm P S rfl
    refine .inr ⟨P, S, .inl rfl, by rw [hws]; exact this.1, fun b hb => ?_⟩
    rcases this.2 b hb with h | h
    · simp at h
    · obtain ⟨-, hnr⟩ := h
      cases b with
      | old it'' inv'' => exact ⟨_, _, rfl⟩
      | _ => simp [CAtom.IsNear] at hnr
  | cupB P S =>
    have := RTree.midP_cups (r.cvTree x) none r.cvState ((r.cvTree x).bare none r.cvState).2.1 [] hS.backward hn
      (fun _ h => by cases h) ⟨[], by simp⟩ (by simp [atomsWord, accWord, WordNode.dualWord]) _ hm P S rfl
    refine .inr ⟨P, S, .inr rfl, by rw [hws]; exact this.1, fun b hb => ?_⟩
    rcases this.2 b hb with h | h
    · simp at h
    · obtain ⟨-, hnr⟩ := h
      cases b with
      | old it'' inv'' => exact ⟨_, _, rfl⟩
      | _ => simp [CAtom.IsNear] at hnr
  | gapM g => simp [PAtom.erase, CAtom.IsLetter] at hl
  | corner c => simp [PAtom.erase, CAtom.IsLetter] at hl

/-- The letters of an item of the chains are as many as its atoms spell. -/
theorem hubTok_flen {it : RItem} {Ch : List PAtom} (h : (CTok.item it, Ch) ∈ r.hubTok x) :
    patomsFlen Cat ws Ch = Record.itemLen Cat (r.clearVertex x) it.node := by
  have hw := (hubTok_words hs hS hd _ h it rfl).1
  rw [patomsFlen, hw, Record.itemLen, Record.clearVertex_program hd]
  unfold itemWordS
  split <;> simp [crossWord, flatW_dualWord_length]

/-- The keys of the other trees are no keys of the chains. -/
theorem other_chain_keys {κ : ℕ} (h₁ : κ ∈ (r.otherTrees x).flatMap RTree.keys) (h₂ : κ ∈ ch.flatMap RTree.keys) :
    False := by
  have hnd := clearBase_keysNodup hs hS hd
  have hp := ((clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).flatMap_right RTree.keys)
  rw [hp.nodup_iff, List.flatMap_append, List.flatMap_cons, RTree.keys_collapse, List.nodup_append] at hnd
  obtain ⟨-, -, hdis⟩ := hnd
  apply hdis κ h₁ κ _ rfl
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.mp h₂
  rcases (takeWhile_dropWhile_mem (fun t => t.cornerNames.isEmpty) ch c).mp hc with hc | hc
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hk⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hk⟩)

omit hd in
/-- The keys of the other trees are no keys of the tree of the vertex. -/
theorem other_hub_keys {κ : ℕ} (h₁ : κ ∈ (r.otherTrees x).flatMap RTree.keys) (h₂ : κ ∈ (r.hubTree x).keys) :
    False := by
  have hnd := ((rtrees_perm_hub hs.hub_lt).flatMap_right RTree.keys).nodup_iff.mp hS.keysNodup
  rw [List.flatMap_cons, List.nodup_append] at hnd
  exact hnd.2.2 κ h₂ κ h₁ rfl

/-- **A side that takes part in the cleared diagram**: a letter of an item of the chains, with an old letter, or a
letter of an item of the other trees, no image of an old letter of the tree of the vertex. -/
theorem cvRegSide (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k)) :
    (∃ it Ch a, (CTok.item it, Ch) ∈ r.hubTok x ∧ it.key = κ ∧ it.sideCode = c ∧
      r.cvChunk x κ (codeSide c) = some Ch ∧ backL Cat ws Ch k = some a) ∨
    (r.cvChunk x κ (codeSide c) = none ∧ (¬ ∃ d, CvAtomAt r x κ c d) ∧
      ∃ it ∈ (r.otherTrees x).flatMap RTree.ritems, it.key = κ ∧ it.sideCode = c ∧
        k < Record.itemLen Cat (r.clearVertex x) it.node) := by
  obtain ⟨it, hit, hk, hc, hlt⟩ := reg_side_item Cat K hS' hreg
  rw [Record.clearVertex_rtrees hd] at hit
  have hp := ((clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).flatMap_right RTree.ritems)
  rw [hp.mem_iff, List.flatMap_append, List.flatMap_cons, RTree.ritems_collapse, List.mem_append,
    List.mem_append] at hit
  by_cases hch : it ∈ ch.flatMap RTree.ritems
  · obtain ⟨Ch, hCh⟩ := (hubTok_item_iff K hs hS hd).mp hch
    have hcc := cvChunk_eq hs hS hd hCh
    have hside : it.side = codeSide c := by rw [← hc, codeSide_sideCode]
    rw [hside, hk] at hcc
    obtain ⟨a, ha⟩ := backL_some Cat ws Ch (hubTok_good K hs hS hd hCh) k
      (by rw [hubTok_flen Cat K hs hS hd hCh]; exact hlt)
    exact Or.inl ⟨it, Ch, a, hCh, hk, hc, hcc, ha⟩
  rcases hit with hit | hit | hit
  · -- an item of the other trees
    have hκo : κ ∈ (r.otherTrees x).flatMap RTree.keys := by
      obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
      exact List.mem_flatMap.mpr ⟨T, hT, hk ▸ RTree.ritems_keys T it hiT⟩
    refine .inr ⟨?_, ?_, it, hit, hk, hc, hlt⟩
    · cases hcc : r.cvChunk x κ (codeSide c) with
      | none => rfl
      | some Ch' =>
        exfalso
        obtain ⟨it'', hit'', hk'', -⟩ := find?_mem_hub hcc
        have hc'' := (hubTok_item_iff K hs hS hd).mpr ⟨_, hit''⟩
        obtain ⟨c₀, hc₀, hi₀⟩ := List.mem_flatMap.mp hc''
        exact other_chain_keys K hs hS hd hκo (List.mem_flatMap.mpr ⟨c₀, hc₀, hk'' ▸ RTree.ritems_keys c₀ _ hi₀⟩)
    · rintro ⟨d, hd₁, hd₂, -⟩
      obtain ⟨-, -, -, -, hkb⟩ := cvTree_facts hs hS
      have hT := mem_cvTree_of_tok hs hS hd hd₁
      have hkey := hkb _ (RTree.ritems_keys _ _ hT)
      rw [← unren_key_eq, hd₂] at hkey
      exact other_hub_keys K hs hS hκo hkey
  · exact absurd (List.mem_flatMap.mpr (by
      obtain ⟨c₀, hc₀, h⟩ := List.mem_flatMap.mp hit
      exact ⟨c₀, (List.dropWhile_sublist _).subset hc₀, h⟩)) hch
  · exact absurd (List.mem_flatMap.mpr (by
      obtain ⟨c₀, hc₀, h⟩ := List.mem_flatMap.mp hit
      exact ⟨c₀, (List.takeWhile_sublist _).subset hc₀, h⟩)) hch

/-- **On the sides that take part in the cleared diagram the two maps back agree.** -/
theorem cvBackSide'_eq (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k)) :
    r.cvBackSide' Cat x ws κ c k = r.cvBackSide Cat x ws κ c k := by
  rcases cvRegSide Cat K hs hS hd hS' hreg with ⟨it, Ch, a, -, -, -, hcc, ha⟩ | ⟨hcc, hat, -⟩
  · simp [Record.cvBackSide', Record.cvBackSide, hcc, ha]
  · simp [Record.cvBackSide', Record.cvBackSide, hcc, hat]

end Hub

end SymPlGH.Paper.Section14Record
