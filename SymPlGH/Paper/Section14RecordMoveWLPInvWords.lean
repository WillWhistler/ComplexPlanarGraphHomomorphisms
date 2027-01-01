module

public import SymPlGH.Paper.Section14RecordMoveWLPInvLegs
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvWords

/-!
# Items, strings and extensions for the content of the face beyond (proof of Lemma 14.23)

Facts used to read the items of the content of the face beyond after the move at an unshaded doubled leaf: the items
of a node survive appending nodes to the program and the expressions (`legsAt_extend`); the string of an item of a
reading has the length of the word of its node (`itemWord_length_eq`); items whose words have the lengths of the strings
of a reading, and that together spell the strings of the reading, spell them one by one (`forall₂_words`); and the
two sides of `U` read its string and its dual (`itemWord_far`, `itemWord_near`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit}

theorem Item.inProgram_append {ws : WordProgram} (more : WordProgram) {it : Item} (h : it.InProgram ws) :
    it.InProgram (ws ++ more) := by
  cases it with
  | node i b => show i < (ws ++ more).length; have : i < ws.length := h; simp; omega
  | wire a => trivial

/-- **The items of a node survive appending nodes.** -/
theorem legsAt_extend {r R : Record} (hO : OldExprs K r) (h : r.Extends R) {i : ℕ} {src tgt : List Item}
    (hl : r.LegsAt K i src tgt) : R.LegsAt K i src tgt := by
  obtain ⟨he, hs, ht, hon⟩ := hl
  have hi := exprLegs_lt_of_some he
  obtain ⟨more, hm⟩ := h.program
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exprLegs_extend hO.detached h hO.backward hO.below (itemsOn_of_wellTyped hO.typed) i hi, he]
  · rw [nodeValue_extend hO.detached h hO.backward hO.below i hi, hm,
      itemsWord_append_prog _ _ _ (fun it hit => hon it (List.mem_append_left _ hit))]; exact hs
  · rw [nodeValue_extend hO.detached h hO.backward hO.below i hi, hm,
      itemsWord_append_prog _ _ _ (fun it hit => hon it (List.mem_append_right _ hit))]; exact ht
  · intro it hit; rw [hm]; exact Item.inProgram_append _ (hon it hit)

/-- The items of a node of a well-typed record. -/
theorem legsAt_of_typed {r : Record} (hT : r.WellTyped K) {i : ℕ} {src tgt : List Item}
    (he : r.exprLegs K i = some (src, tgt)) : r.LegsAt K i src tgt := by
  obtain ⟨s', t', he', hs, ht, hon⟩ := hT i (exprLegs_lt_of_some he)
  rw [he] at he'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
  exact ⟨he, hs, ht, hon⟩

theorem dualWord_length (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

theorem dualWord_dual (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

theorem crossWord_length_eq (ws : WordProgram) (p : ℕ) (inv : Bool) : (crossWord ws p inv).length = (ws.word p).length := by
  cases inv <;> simp [crossWord, dualWord_length]

/-- **The string of an item has the length of the word of its node.** -/
theorem itemWord_length_eq (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord
  rcases it with ⟨key, side, node⟩
  rcases side with _ | (_ | _) <;> simp [dualWord_length, crossWord_length_eq]

theorem itemsString_length (ws : WordProgram) (r : Record) :
    ∀ l : List RItem, (itemsString ws (l.map r.wlpItemPair)).length = itemsLetters ws l
  | [] => rfl
  | it :: l => by
    have ih := itemsString_length ws r l
    simp only [itemsString, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, crossWord_length_eq]
    simp [itemsLetters, Record.wlpItemPair]

theorem itemsLetters_eq_itemWord (r : Record) (l : List RItem) :
    itemsLetters r.program l = (l.flatMap r.itemWord).length := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [itemsLetters, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, itemWord_length_eq]

/-- **Items spell the strings of a reading one by one** when their words have the lengths of the strings and
together spell all of them. -/
theorem forall₂_words (ws : WordProgram) (g : RItem → Word) :
    ∀ {rd : List RItem} {its : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (g it).length) rd its →
      itemsWord ws its.flatten = rd.flatMap g →
      List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord ws l = g it) rd its
  | [], [], List.Forall₂.nil, _ => List.Forall₂.nil
  | it :: rd, l :: its, List.Forall₂.cons h hs, e => by
    rw [List.flatten_cons, itemsWord_append', List.flatMap_cons] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e h
    exact List.Forall₂.cons e₁ (forall₂_words ws g hs e₂)

theorem forall₂_flatten_words (ws : WordProgram) (g : RItem → Word) :
    ∀ {rd : List RItem} {its : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord ws l = g it) rd its →
      itemsWord ws its.flatten = rd.flatMap g
  | [], [], List.Forall₂.nil => rfl
  | it :: rd, l :: its, List.Forall₂.cons h hs => by
    rw [List.flatten_cons, itemsWord_append', List.flatMap_cons, h, forall₂_flatten_words ws g hs]

/-- The orientation of a key read on trees with distinct keys, one of which has the crossing. -/
theorem invOf_headD_of_mem {l : List RTree} (hnd : (l.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ l) {κ : ℕ}
    {b : Bool} (hb : t.invOf κ = some b) : ((l.map (RTree.invOf κ)).reduceOption).headD false = b := by
  have hlen := reduceOption_invOf_length κ l hnd
  have hmem : b ∈ (l.map (RTree.invOf κ)).reduceOption := by
    rw [List.reduceOption_mem_iff, List.mem_map]; exact ⟨t, ht, hb⟩
  rcases hl : (l.map (RTree.invOf κ)).reduceOption with _ | ⟨a, _ | ⟨a', m⟩⟩
  · rw [hl] at hmem; simp at hmem
  · rw [hl] at hmem; simp at hmem; simp [hmem]
  · rw [hl] at hlen; simp at hlen

variable {letters : List ℕ} {r : Record} {d : ℕ}

/-- The tree of the hub has the crossing by `U` with its orientation. -/
theorem hub_invOf {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest} {t : RTree}
    (hs : hubSplit t = some (U, cz, th)) {k p : ℕ} {inv : Bool} (hU : U = some (k, p, inv)) : t.invOf k = some inv := by
  rcases leafHub_cases hs with ⟨k', p', inv', hU', (rfl | ⟨rfl, rfl⟩)⟩ | ⟨hU', -⟩
  · rw [hU] at hU'; simp only [Option.some.injEq, Prod.mk.injEq] at hU'; obtain ⟨rfl, rfl, rfl⟩ := hU'
    simp [RTree.invOf, RForest.invOf]
  · rw [hU] at hU'; simp only [Option.some.injEq, Prod.mk.injEq] at hU'; obtain ⟨rfl, rfl, rfl⟩ := hU'
    simp [RTree.invOf]
  · rw [hU] at hU'; cases hU'

/-- The tree of the hub is a tree of the record. -/
theorem hub_mem {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest} {i : ℕ}
    (hs : hubSplit (r.vertexTreeAt i) = some (U, cz, th)) : r.vertexTreeAt i ∈ r.rtrees := by
  unfold Record.vertexTreeAt at hs ⊢
  rcases hl : r.vertexTrees.lookup i with _ | t
  · rw [hl] at hs; simp [hubSplit] at hs
  · rw [Option.getD_some]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(i, t), lookup_mem_of_some hl, rfl⟩)

/-- **The two sides of `U` read its string and its dual.** -/
theorem itemWord_sides (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest} {i : ℕ}
    (hs : hubSplit (r.vertexTreeAt i) = some (U, cz, th)) {k p : ℕ} {inv : Bool} (hU : U = some (k, p, inv))
    (s : Record) (hst : s.rtrees = r.rtrees) :
    s.itemWord ⟨k, some true, p⟩ = crossWord s.program p inv ∧
      s.itemWord ⟨k, some false, p⟩ = WordNode.dualWord (crossWord s.program p inv) := by
  have hb := invOf_headD_of_mem hI.keysNodup (hub_mem hs) (hub_invOf hs hU)
  unfold Record.itemWord
  simp only [hst, hb, crossWord]
  cases inv <;> simp

theorem closeWord_eq (ws : WordProgram) (p : ℕ) (inv : Bool) :
    wlpCloseWord ws p inv = WordNode.dualWord (crossWord ws p inv) := by
  cases inv <;> simp [wlpCloseWord, crossWord, dualWord_dual]

end SymPlGH.Paper.Section14Record
