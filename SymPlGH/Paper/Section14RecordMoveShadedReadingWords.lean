module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsWords
public import SymPlGH.Paper.Section14RecordMoveShadedFacesItems
public import SymPlGH.Paper.Section14RecordMoveShadedFacesRuns
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvItemWords
public import SymPlGH.Paper.Section14RecordNormRecItems

/-!
# The strings of the items of the merged reading (proof of Lemma 14.23, `Boxes`)

The items of the merged reading of the shaded bigon before the normal forms read strings on the program of the move
(`Record.sbV`): an old item its old string, re-keyed or not (`Record.sbV_rr`); the crossings of the two grafts, by
the inverse passage, the strings of their nodes (`Record.sbInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The string an item reads, by given passages of the crossings. -/
def itemWordBy (ws : WordProgram) (inv : ℕ → Bool) (it : RItem) : Word :=
  match it.side with
  | some false => WordNode.dualWord (crossWord ws it.node (inv it.key))
  | some true => crossWord ws it.node (inv it.key)
  | none => ws.word it.node

/-- The passage of the crossing with a key, among the trees of a record. -/
def Record.passOf (r : Record) (key : ℕ) : Bool := (r.rtrees.map (RTree.invOf key)).reduceOption.headD false

theorem Record.itemWord_by (r : Record) (it : RItem) : r.itemWord it = itemWordBy r.program r.passOf it := by
  unfold Record.itemWord itemWordBy Record.passOf
  rcases it with ⟨key, _ | _ | _, node⟩ <;> rfl

namespace Record

variable (r : Record) (d : ℕ)

/-- **The passages of the crossings of the merged reading**: of an old crossing its old passage; of a crossing
re-keyed on a path to a new root the other passage; the crossings of the grafts the inverse passage. -/
def sbInv (k : ℕ) : Bool :=
  if k < r.sbKeyBound then r.passOf k else if k < 2 * r.sbKeyBound then !r.passOf (k - r.sbKeyBound) else true

/-- **The string of an item of the merged reading**, on the program of the move. -/
def sbV : RItem → Word := itemWordBy (r.sb d).program r.sbInv

end Record

theorem dualWord_dualWord_sb (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

theorem key_lt_of_allItems' {r : Record} {it : RItem} (h : it ∈ r.allItems) : it.key < r.sbKeyBound := by
  have := le_foldr_max_sh ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)) it.key
    (List.mem_append_right _ (List.mem_map_of_mem h))
  unfold Record.sbKeyBound
  omega

/-! ## The strings of the items of a tree -/

theorem itemWordBy_eq_with (ws : WordProgram) (inv : ℕ → Bool) : itemWordBy ws inv = itemWordWith ws inv := by
  funext it; rfl

mutual
theorem RTree.pieces_eq_contour : ∀ t : RTree, t.pieces = t.contour
  | .equality cs => RForest.pieces_eq_contour cs
  | .crossing _ p inv c => by simp only [RTree.pieces, RTree.contour, RTree.pieces_eq_contour c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.pieces_eq_contour : ∀ cs : RForest, cs.pieces = cs.contour
  | .nil => rfl
  | .cons t rest => by simp only [RForest.pieces, RForest.contour, RTree.pieces_eq_contour t,
      RForest.pieces_eq_contour rest]
end

/-- **The items of a tree of a record read the strings of its contour.** -/
theorem Record.ritems_itemWord {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {t : RTree}
    (ht : t ∈ r.rtrees) : t.ritems.map r.itemWord = cupWords r.program t.contour := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hndt : (r.rtrees[i]).keys.Nodup := (List.nodup_flatMap.mp hnd).1 _ ht
  have hcons : ∀ key b, (r.rtrees[i]).invOf key = some b → r.passOf key = b := by
    intro key b hkb
    have hk : key ∈ (r.rtrees[i]).keys := RTree.crossingKeys_sub_keys _ _ (RTree.invOf_some_mem key _ hkb)
    unfold Record.passOf
    rw [reduceOption_headD_of_unique false _ i (by simpa using hi)]
    · simp [hkb]
    · intro j hj hne
      simp only [List.getElem_map]
      exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hk)
  have e : r.itemWord = itemWordBy r.program r.passOf := funext fun it => Record.itemWord_by r it
  rw [e, itemWordBy_eq_with, RTree.ritems_words _ _ _ hndt hcons, RTree.pieces_eq_contour]
  rfl

/-- A hanging tree of a stretch is a tree of the record. -/
theorem Record.mem_rtrees_of_lookup (r : Record) (e : ℕ) :
    ∀ f ∈ (r.stretches.lookup e).getD [], f.2 ∈ r.rtrees := by
  intro f hf
  cases h : r.stretches.lookup e with
  | none => simp [h] at hf
  | some l =>
    rw [h] at hf
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(e, l), mem_of_lookup' h, List.mem_map.mpr ⟨f, hf, rfl⟩⟩)

mutual
theorem RTree.ritems_node_eq : ∀ t : RTree, t.ritems.map (·.node) = t.contour.map (·.1)
  | .equality cs => RForest.ritems_node_eq cs
  | .crossing key p inv c => by
    simp only [RTree.ritems, RTree.contour, List.map_cons, List.map_append, RTree.ritems_node_eq c]
    rfl
  | .readout _ _ p _ => rfl
  | .corner _ => rfl
theorem RForest.ritems_node_eq : ∀ cs : RForest, cs.ritems.map (·.node) = cs.contour.map (·.1)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.ritems, RForest.contour, List.map_append, RTree.ritems_node_eq t, RForest.ritems_node_eq rest]
end

section Old

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **An old item reads its old string after the move**, re-keyed or not. -/
theorem Record.sbV_rr {it : RItem} (hit : it ∈ r.allItems) : r.sbV d (r.sbRR d it) = r.itemWord it := by
  have hk := key_lt_of_allItems' hit
  have hn := Record.item_node_lt hI hit
  obtain ⟨hx, hy⟩ := sb_pathKeys_lt hI d
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hw : ∀ i, crossWord (r.sb d).program it.node i = crossWord r.program it.node i := fun i => by
    unfold crossWord; rw [hmore, WordProgram.word_append _ _ hn]
  have hw' : (r.sb d).program.word it.node = r.program.word it.node := by rw [hmore, WordProgram.word_append _ _ hn]
  rw [Record.itemWord_by]
  -- the key re-rooted at most once
  have hstep : ∀ (keys : List ℕ), (∀ κ ∈ keys, κ < r.sbKeyBound) → (it.reroot r.sbKeyBound keys = it ∨
      ∃ s, it.side = some s ∧ it.reroot r.sbKeyBound keys = ⟨r.sbKeyBound + it.key, some (!s), it.node⟩) := by
    intro keys hkeys
    unfold RItem.reroot
    split
    · rcases hs : it.side with _ | s
      · exact .inl rfl
      · exact .inr ⟨s, rfl, rfl⟩
    · exact .inl rfl
  have hfix : ∀ (keys : List ℕ), (∀ κ ∈ keys, κ < r.sbKeyBound) → ∀ s, (⟨r.sbKeyBound + it.key, some s, it.node⟩ : RItem).reroot r.sbKeyBound keys =
      ⟨r.sbKeyBound + it.key, some s, it.node⟩ := fun keys hkeys s =>
    RItem.reroot_of_not_mem fun hm => by have := hkeys _ hm; simp at this
  have hold : r.sbV d it = itemWordBy r.program r.passOf it := by
    unfold Record.sbV itemWordBy Record.sbInv
    rw [if_pos hk]
    rcases it.side with _ | _ | _ <;> simp only [hw, hw']
  have hnew : ∀ s, it.side = some s → r.sbV d ⟨r.sbKeyBound + it.key, some (!s), it.node⟩ = itemWordBy r.program r.passOf it := by
    intro s hs
    unfold Record.sbV itemWordBy Record.sbInv
    dsimp only
    rw [if_neg (by omega), if_pos (by omega), show r.sbKeyBound + it.key - r.sbKeyBound = it.key by omega, hs]
    cases s <;> simp only [Bool.not_false, Bool.not_true, hw, crossWord_not, dualWord_dualWord_sb]
  unfold Record.sbRR
  rcases hstep _ hy with e₁ | ⟨s, hs, e₁⟩
  · rw [e₁]
    rcases hstep _ hx with e₂ | ⟨s, hs, e₂⟩
    · rw [e₂]; exact hold
    · rw [e₂]; exact hnew s hs
  · rw [e₁, hfix _ hx]; exact hnew s hs

/-- **An item of the record with an old key reads its old string.** -/
theorem Record.sbV_old {it : RItem} (hk : it.key < r.sbKeyBound) (hn : it.node < r.program.length) :
    r.sbV d it = r.itemWord it := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hw : ∀ i, crossWord (r.sb d).program it.node i = crossWord r.program it.node i := fun i => by
    unfold crossWord; rw [hmore, WordProgram.word_append _ _ hn]
  have hw' : (r.sb d).program.word it.node = r.program.word it.node := by rw [hmore, WordProgram.word_append _ _ hn]
  rw [Record.itemWord_by]
  unfold Record.sbV itemWordBy Record.sbInv
  rw [if_pos hk]
  rcases it.side with _ | _ | _ <;> simp only [hw, hw']

theorem Record.tree_key_lt {t : RTree} (ht : t ∈ r.rtrees) {κ : ℕ} (hκ : κ ∈ t.keys) : κ < r.sbKeyBound := by
  have := le_foldr_max_sh ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)) κ
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩))
  unfold Record.sbKeyBound
  omega

theorem cupWords_map_fst {ws more : WordProgram} {l : List (ℕ × Bool)} (h : ∀ x ∈ l, x.1 < ws.length) :
    cupWords (ws ++ more) l = cupWords ws l := cupWords_grow h

/-- **The items of a tree of the record read the strings of its contour on the program of the move.** -/
theorem Record.sbV_tree {t : RTree} (ht : t ∈ r.rtrees) :
    t.ritems.map (r.sbV d) = cupWords (r.sb d).program t.contour := by
  have hb := hI.treesBelow t ht
  have e : t.ritems.map (r.sbV d) = t.ritems.map r.itemWord := List.map_congr_left fun it hit => by
    obtain ⟨hk, hn⟩ := RTree.mem_ritems t hb it hit
    exact Record.sbV_old hI d (Record.tree_key_lt hI ht hk) hn
  rw [e, Record.ritems_itemWord hI.keysNodup ht]
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  rw [hmore, cupWords_grow]
  intro x hx
  have : x.1 ∈ t.ritems.map (·.node) := by rw [RTree.ritems_node_eq]; exact List.mem_map_of_mem hx
  obtain ⟨it, hit, e⟩ := List.mem_map.mp this
  rw [← e]; exact (RTree.mem_ritems t hb it hit).2

end Old

end SymPlGH.Paper.Section14Record
