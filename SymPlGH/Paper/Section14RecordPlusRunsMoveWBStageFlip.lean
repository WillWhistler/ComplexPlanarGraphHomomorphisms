module

public import SymPlGH.Paper.Section14RecordMoveWBClearFlipStem
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The crossing on the stem read by the passage keeps the invariant of the expansion (Theorem 14.10, Lemma 14.23)

The crossing `κ` by the inverse passage on the node `p` read by the passage on the node `p' = p^∨`
(`Record.flipCrossing`): the node `p'` is appended to the program (a growth, `plusInvCover_extend`), and the crossing
and its items name `p'` (`Record.renameKey`). The two sides of the crossing read the same letters as before (the near
side reads `p'^∨`, the far side `p'`), so the letters, the joins and the ends of the diagram stay; an old node occurs at
a side of `p'` read as `b` exactly where it occurs at the side of `p` read as `!b`, the program of the expansion
writing `p'` as the dual of `p` (`PlusCatalogue.FlatCat`); and the new node occurs only at the two sides of the
crossing, joined letter by letter. So the renaming is a renaming of the letters (`Record.RunIso`) with the identity map,
and it keeps the cover of the faces (`plusInvCover_flipCrossing`, `plusInvCover_flipStem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The crossings of the trees with a crossing read by the passage -/

/-- The crossing with the key `κ` naming the node `p'`. -/
def flipKN (κ p' : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 = κ then (κ, p') else x

/-- The crossing with the key `κ` by the passage. -/
def flipKI (κ : ℕ) (x : ℕ × Bool) : ℕ × Bool := if x.1 = κ then (κ, false) else x

mutual
theorem RTree.crossingsKN_flipKey (κ p' : ℕ) :
    ∀ t : RTree, (t.flipKey κ p').crossingsKN = t.crossingsKN.map (flipKN κ p')
  | .equality cs => by simp only [RTree.flipKey, RTree.crossingsKN, RForest.crossingsKN_flipKey κ p' cs]
  | .crossing k q b c => by
    unfold RTree.flipKey
    split
    · rename_i hk; subst hk; simp [RTree.crossingsKN, RTree.crossingsKN_flipKey k p' c, flipKN]
    · rename_i hk; simp [RTree.crossingsKN, RTree.crossingsKN_flipKey κ p' c, flipKN, hk]
  | .readout _ _ _ _ => by simp [RTree.flipKey, RTree.crossingsKN]
  | .corner _ => by simp [RTree.flipKey, RTree.crossingsKN]
theorem RForest.crossingsKN_flipKey (κ p' : ℕ) :
    ∀ cs : RForest, (cs.flipKey κ p').crossingsKN = cs.crossingsKN.map (flipKN κ p')
  | .nil => by simp [RForest.flipKey, RForest.crossingsKN]
  | .cons t rest => by
    simp [RForest.flipKey, RForest.crossingsKN, RTree.crossingsKN_flipKey κ p' t,
      RForest.crossingsKN_flipKey κ p' rest]
end

mutual
theorem RTree.crossingsKI_flipKey (κ p' : ℕ) :
    ∀ t : RTree, (t.flipKey κ p').crossingsKI = t.crossingsKI.map (flipKI κ)
  | .equality cs => by simp only [RTree.flipKey, RTree.crossingsKI, RForest.crossingsKI_flipKey κ p' cs]
  | .crossing k q b c => by
    unfold RTree.flipKey
    split
    · rename_i hk; subst hk; simp [RTree.crossingsKI, RTree.crossingsKI_flipKey k p' c, flipKI]
    · rename_i hk; simp [RTree.crossingsKI, RTree.crossingsKI_flipKey κ p' c, flipKI, hk]
  | .readout _ _ _ _ => by simp [RTree.flipKey, RTree.crossingsKI]
  | .corner _ => by simp [RTree.flipKey, RTree.crossingsKI]
theorem RForest.crossingsKI_flipKey (κ p' : ℕ) :
    ∀ cs : RForest, (cs.flipKey κ p').crossingsKI = cs.crossingsKI.map (flipKI κ)
  | .nil => by simp [RForest.flipKey, RForest.crossingsKI]
  | .cons t rest => by
    simp [RForest.flipKey, RForest.crossingsKI, RTree.crossingsKI_flipKey κ p' t,
      RForest.crossingsKI_flipKey κ p' rest]
end

mutual
theorem RTree.readoutsKND_flipKey (κ p' : ℕ) : ∀ t : RTree, (t.flipKey κ p').readoutsKND = t.readoutsKND
  | .equality cs => by simp only [RTree.flipKey, RTree.readoutsKND, RForest.readoutsKND_flipKey κ p' cs]
  | .crossing k q b c => by
    unfold RTree.flipKey
    split <;> simp [RTree.readoutsKND, RTree.readoutsKND_flipKey κ p' c]
  | .readout _ _ _ _ => by simp [RTree.flipKey, RTree.readoutsKND]
  | .corner _ => by simp [RTree.flipKey, RTree.readoutsKND]
theorem RForest.readoutsKND_flipKey (κ p' : ℕ) : ∀ cs : RForest, (cs.flipKey κ p').readoutsKND = cs.readoutsKND
  | .nil => by simp [RForest.flipKey, RForest.readoutsKND]
  | .cons t rest => by
    simp [RForest.flipKey, RForest.readoutsKND, RTree.readoutsKND_flipKey κ p' t,
      RForest.readoutsKND_flipKey κ p' rest]
end

mutual
theorem RTree.invOf_mem {κ : ℕ} {b : Bool} : ∀ {t : RTree}, t.invOf κ = some b →
    (κ, b) ∈ t.crossingsKI ∧ ∃ P, (κ, P) ∈ t.crossingsKN
  | .equality cs, h => RForest.invOf_mem (cs := cs) h
  | .crossing k q b' c, h => by
    simp only [RTree.invOf] at h
    split at h
    · rename_i hk; cases h; subst hk
      exact ⟨by simp [RTree.crossingsKI], q, by simp [RTree.crossingsKN]⟩
    · obtain ⟨h1, P, h2⟩ := RTree.invOf_mem h
      exact ⟨by simp [RTree.crossingsKI, h1], P, by simp [RTree.crossingsKN, h2]⟩
  | .readout _ _ _ _, h => by simp [RTree.invOf] at h
  | .corner _, h => by simp [RTree.invOf] at h
theorem RForest.invOf_mem {κ : ℕ} {b : Bool} : ∀ {cs : RForest}, cs.invOf κ = some b →
    (κ, b) ∈ cs.crossingsKI ∧ ∃ P, (κ, P) ∈ cs.crossingsKN
  | .nil, h => by simp [RForest.invOf] at h
  | .cons t rest, h => by
    simp only [RForest.invOf] at h
    cases ht : t.invOf κ with
    | none =>
      rw [ht] at h
      obtain ⟨h1, P, h2⟩ := RForest.invOf_mem h
      exact ⟨by simp [RForest.crossingsKI, h1], P, by simp [RForest.crossingsKN, h2]⟩
    | some b' =>
      rw [ht] at h; cases h
      obtain ⟨h1, P, h2⟩ := RTree.invOf_mem ht
      exact ⟨by simp [RForest.crossingsKI, h1], P, by simp [RForest.crossingsKN, h2]⟩
end

mutual
theorem RTree.KeyAt.kn {κ p : ℕ} : ∀ {t : RTree}, t.KeyAt κ p → ∀ x ∈ t.crossingsKN, x.1 = κ → x.2 = p
  | .equality cs, h => RForest.KeyAt.kn (cs := cs) h
  | .crossing k q b c, h => by
    intro x hx hk
    simp only [RTree.crossingsKN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (h.1 hk).1
    · exact RTree.KeyAt.kn h.2 x hx hk
  | .readout _ _ _ _, _ => by intro x hx; simp [RTree.crossingsKN] at hx
  | .corner _, _ => by intro x hx; simp [RTree.crossingsKN] at hx
theorem RForest.KeyAt.kn {κ p : ℕ} : ∀ {cs : RForest}, cs.KeyAt κ p → ∀ x ∈ cs.crossingsKN, x.1 = κ → x.2 = p
  | .nil, _ => by intro x hx; simp [RForest.crossingsKN] at hx
  | .cons t rest, h => by
    intro x hx hk
    simp only [RForest.crossingsKN, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.KeyAt.kn h.1 x hx hk
    · exact RForest.KeyAt.kn h.2 x hx hk
end

mutual
theorem RTree.KeyAt.ki {κ p : ℕ} : ∀ {t : RTree}, t.KeyAt κ p → ∀ x ∈ t.crossingsKI, x.1 = κ → x.2 = true
  | .equality cs, h => RForest.KeyAt.ki (cs := cs) h
  | .crossing k q b c, h => by
    intro x hx hk
    simp only [RTree.crossingsKI, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (h.1 hk).2
    · exact RTree.KeyAt.ki h.2 x hx hk
  | .readout _ _ _ _, _ => by intro x hx; simp [RTree.crossingsKI] at hx
  | .corner _, _ => by intro x hx; simp [RTree.crossingsKI] at hx
theorem RForest.KeyAt.ki {κ p : ℕ} : ∀ {cs : RForest}, cs.KeyAt κ p → ∀ x ∈ cs.crossingsKI, x.1 = κ → x.2 = true
  | .nil, _ => by intro x hx; simp [RForest.crossingsKI] at hx
  | .cons t rest, h => by
    intro x hx hk
    simp only [RForest.crossingsKI, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.KeyAt.ki h.1 x hx hk
    · exact RForest.KeyAt.ki h.2 x hx hk
end

theorem lookup_map_flipKI (κ k : ℕ) :
    ∀ l : List (ℕ × Bool), (l.map (flipKI κ)).lookup k = if k = κ then (l.lookup k).map (fun _ => false) else l.lookup k
  | [] => by simp [List.lookup]
  | (a, b) :: l => by
    have ih := lookup_map_flipKI κ k l
    by_cases ha : a = κ
    · subst ha
      by_cases hk : k = a
      · subst hk; simp [List.lookup, flipKI]
      · have h1 : (k == a) = false := by simpa using hk
        simp [List.lookup, flipKI, h1, hk, ih]
    · have hf : flipKI κ (a, b) = (a, b) := by simp [flipKI, ha]
      rw [List.map_cons, hf]
      by_cases hk : k = a
      · subst hk; simp [List.lookup, ha]
      · have h1 : (k == a) = false := by simpa using hk
        simp only [List.lookup, h1, ih]

theorem lookup_eq_true_of {κ : ℕ} : ∀ {l : List (ℕ × Bool)}, (∃ b, (κ, b) ∈ l) → (∀ x ∈ l, x.1 = κ → x.2 = true) →
    l.lookup κ = some true
  | [], ⟨_, h⟩, _ => absurd h List.not_mem_nil
  | (a, b) :: l, ⟨b', hb'⟩, h => by
    by_cases hk : κ = a
    · subst hk
      have : b = true := h (κ, b) List.mem_cons_self rfl
      simp [List.lookup, this]
    · have h1 : (κ == a) = false := by simpa using hk
      simp only [List.lookup, h1]
      rcases List.mem_cons.mp hb' with he | hm
      · cases he; exact absurd rfl hk
      · exact lookup_eq_true_of ⟨b', hm⟩ fun x hx => h x (List.mem_cons_of_mem _ hx)

namespace Record

variable {s : Record} {κ p p' : ℕ}

theorem crossingItems_renameKey : Record.crossingItems (s.renameKey κ p') = (Record.crossingItems s).map (flipKN κ p') := by
  unfold Record.crossingItems
  rw [Record.trees_renameKey]
  simp [List.flatMap_map, List.map_flatMap, RTree.crossingsKN_flipKey]

theorem crossingInvs_renameKey : Record.crossingInvs (s.renameKey κ p') = (Record.crossingInvs s).map (flipKI κ) := by
  unfold Record.crossingInvs
  rw [Record.trees_renameKey]
  simp [List.flatMap_map, List.map_flatMap, RTree.crossingsKI_flipKey]

theorem readoutItems_renameKey : Record.readoutItems (s.renameKey κ p') = Record.readoutItems s := by
  unfold Record.readoutItems
  rw [Record.trees_renameKey]
  simp [List.flatMap_map, RTree.readoutsKND_flipKey]

theorem program_renameKey : (s.renameKey κ p').program = s.program := rfl

theorem exprs_renameKey : (s.renameKey κ p').exprs = s.exprs := rfl

theorem faces_length_renameKey : (s.renameKey κ p').faces.length = s.faces.length := by
  simp [Record.renameKey]

theorem faceContent_renameKey (f : ℕ) : Record.faceContent (s.renameKey κ p') f = Record.faceContent s f := by
  unfold Record.faceContent
  simp only [Record.renameKey, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.faces[f]? <;> rfl

theorem sameContents_renameKey : Record.SameContents s (s.renameKey κ p') :=
  ⟨rfl, rfl, faces_length_renameKey, faceContent_renameKey, rfl⟩

end Record

/-! ## The hypotheses of the renaming -/

/-- **The crossing `κ` on the node `p` to be read by the passage on `p' = p^∨`**: the program refers backwards and
writes `p'` as the dual of `p`, after `p`; the keys of the trees are distinct; every crossing with the key `κ` is by the
inverse passage on `p`, one of them at least; and every item of a side of `κ` names `p`. -/
structure Record.FlipSpot (s : Record) (κ p p' : ℕ) : Prop where
  backward : Backward s.program
  node : s.program.getD p' .empty = .dual p
  word : s.program.word p' = WordNode.dualWord (s.program.word p)
  lt : p' < s.program.length
  plt : p < p'
  keys : (s.rtrees.flatMap RTree.keys).Nodup
  key : ∀ t ∈ s.rtrees, t.KeyAt κ p
  inv : ∃ t ∈ s.rtrees, t.invOf κ = some true
  items : ∀ it ∈ s.allItems, it.key = κ → it.side.isSome → it.node = p
  faceItems : ∀ f ∈ s.faces, ∀ it ∈ Record.faceReading f, it ∈ s.allItems

section Flip

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {s : Record} {κ p p' : ℕ}

namespace Record.FlipSpot

variable (H : s.FlipSpot κ p p')
include H

theorem cross_p : (κ, p) ∈ Record.crossingItems s := by
  obtain ⟨t, ht, hinv⟩ := H.inv
  obtain ⟨-, P, hP⟩ := RTree.invOf_mem hinv
  have := RTree.KeyAt.kn (H.key t ht) _ hP rfl
  simp only at this
  subst this
  exact List.mem_flatMap.mpr ⟨t, ht, hP⟩

theorem cross_node {k P : ℕ} (h : (k, P) ∈ Record.crossingItems s) (hk : k = κ) : P = p := by
  obtain ⟨t, ht, hP⟩ := List.mem_flatMap.mp h
  exact RTree.KeyAt.kn (H.key t ht) _ hP hk

theorem lookup_kappa : (Record.crossingInvs s).lookup κ = some true := by
  obtain ⟨t, ht, hinv⟩ := H.inv
  obtain ⟨h1, -⟩ := RTree.invOf_mem hinv
  refine lookup_eq_true_of ⟨true, List.mem_flatMap.mpr ⟨t, ht, h1⟩⟩ fun x hx hk => ?_
  obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx
  exact RTree.KeyAt.ki (H.key u hu) x hxu hk

theorem no_readout {P d : ℕ} (h : (κ, P, d) ∈ Record.readoutItems s) : False :=
  cross_read_disjoint H.keys H.cross_p h

theorem mem_cross {k P : ℕ} :
    (k, P) ∈ Record.crossingItems (s.renameKey κ p') ↔ (k ≠ κ ∧ (k, P) ∈ Record.crossingItems s) ∨ (k = κ ∧ P = p') := by
  rw [Record.crossingItems_renameKey, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hy, he⟩
    by_cases ha : a = κ
    · simp only [flipKN, ha, ite_true, Prod.mk.injEq] at he
      exact .inr ⟨he.1.symm, he.2.symm⟩
    · simp only [flipKN, ha, ite_false, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl ⟨ha, hy⟩
  · rintro (⟨hk, hm⟩ | ⟨hk, hP⟩)
    · exact ⟨(k, P), hm, by simp [flipKN, hk]⟩
    · subst hk hP; exact ⟨(k, p), H.cross_p, by simp [flipKN]⟩

theorem itemLen_new : Record.itemLen Cat s p' = Record.itemLen Cat s p := by
  unfold Record.itemLen
  rw [H.word, PlusCatalogue.flatW, Cat.flatMap_wl_dualWord]
  simp [PlusCatalogue.flatW, WordNode.dualWord]

theorem itemLen_rename : Record.itemLen Cat (s.renameKey κ p') = Record.itemLen Cat s := rfl

/-- **The crossings of the renamed record, with the number of letters of their nodes.** -/
theorem cross_len (k : ℕ) (Φ : ℕ → Prop) :
    (∃ P, (k, P) ∈ Record.crossingItems (s.renameKey κ p') ∧ Φ (Record.itemLen Cat s P)) ↔
      ∃ P, (k, P) ∈ Record.crossingItems s ∧ Φ (Record.itemLen Cat s P) := by
  constructor
  · rintro ⟨P, hP, hΦ⟩
    rcases H.mem_cross.mp hP with ⟨-, hm⟩ | ⟨rfl, rfl⟩
    · exact ⟨P, hm, hΦ⟩
    · exact ⟨p, H.cross_p, by rw [← H.itemLen_new (Cat := Cat)]; exact hΦ⟩
  · rintro ⟨P, hP, hΦ⟩
    by_cases hk : k = κ
    · subst hk
      have := H.cross_node hP rfl
      subst this
      exact ⟨p', H.mem_cross.mpr (.inr ⟨rfl, rfl⟩), by rw [H.itemLen_new (Cat := Cat)]; exact hΦ⟩
    · exact ⟨P, H.mem_cross.mpr (.inl ⟨hk, hP⟩), hΦ⟩

theorem sideDual_ne {k : ℕ} (hk : k ≠ κ) (c : ℕ) : Record.sideDual (s.renameKey κ p') k c = Record.sideDual s k c := by
  unfold Record.sideDual
  rw [Record.crossingInvs_renameKey, lookup_map_flipKI, if_neg hk]

theorem sideDual_kappa (c : ℕ) :
    Record.sideDual (s.renameKey κ p') κ c = (match c with | 0 => true | _ => false) ∧
      Record.sideDual s κ c = (match c with | 1 => true | _ => false) := by
  unfold Record.sideDual
  rw [Record.crossingInvs_renameKey, lookup_map_flipKI, if_pos rfl, H.lookup_kappa]
  rcases c with _ | _ | c <;> simp

theorem readoutPairs_rename : Record.readoutPairs Cat (s.renameKey κ p') = Record.readoutPairs Cat s := by
  funext q d off
  induction d generalizing q off with
  | zero => rfl
  | succ d ih => simp only [Record.readoutPairs, Record.program_renameKey, H.itemLen_rename, ih]

theorem readingSlots_rename (f : ℕ) : Record.readingSlots Cat (s.renameKey κ p') f = Record.readingSlots Cat s f := by
  unfold Record.readingSlots
  have hf : (s.renameKey κ p').faces.getD f ([], [], 0) =
      ((s.faces.getD f ([], [], 0)).1, (s.faces.getD f ([], [], 0)).2.1.map (List.map (renameItem κ p')),
        (s.faces.getD f ([], [], 0)).2.2) := by
    simp only [Record.renameKey, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s.faces[f]? <;> rfl
  rw [hf, Record.faceReading_renameKey, List.flatMap_map]
  refine List.flatMap_congr fun it hit => ?_
  have hmem : it ∈ s.allItems := by
    by_cases hlt : f < s.faces.length
    · refine H.faceItems _ (List.getElem_mem hlt) it ?_
      rw [List.getD_eq_getElem _ _ hlt] at hit; exact hit
    · rw [List.getD_eq_default _ _ (by omega)] at hit
      simp [Record.faceReading] at hit
  unfold renameItem
  split
  · rename_i hc
    have hn := H.items it hmem hc.1 hc.2
    simp only [RItem.sideCode, H.itemLen_rename, hn, H.itemLen_new (Cat := Cat)]
  · rfl

/-! ### The diagram of the renamed record -/

theorem tag (f : ℕ) : Record.nodeTagged Cat K (s.renameKey κ p') (Record.faceContent (s.renameKey κ p') f) =
    Record.nodeTagged Cat K s (Record.faceContent s f) :=
  contentTagged_of_same Record.sameContents_renameKey f

theorem wLetter_iff (x : WPos) : Record.WLetter Cat K (s.renameKey κ p') x ↔ Record.WLetter Cat K s x := by
  cases x with
  | content f y => simp only [Record.WLetter, Record.faces_length_renameKey, H.tag, Record.program_renameKey]
  | side k c j =>
    simp only [Record.WLetter, Record.readoutItems_renameKey, H.itemLen_rename]
    exact or_congr (H.cross_len k fun L => c < 2 ∧ j < L) Iff.rfl

theorem wJoin_iff (a b : WPos) : Record.WJoin Cat K (s.renameKey κ p') a b ↔ Record.WJoin Cat K s a b := by
  cases a with
  | content f y =>
    cases b with
    | content f' y' => simp only [Record.WJoin, Record.faces_length_renameKey, H.tag, Record.program_renameKey]
    | side k c j =>
      simp only [Record.WJoin, Record.faces_length_renameKey, H.tag, Record.program_renameKey, H.readingSlots_rename]
  | side k c j =>
    cases b with
    | content f' y' => simp only [Record.WJoin]
    | side k' c' j' =>
      simp only [Record.WJoin, Record.readoutItems_renameKey, H.itemLen_rename, H.readoutPairs_rename]
      exact and_congr Iff.rfl (or_congr (H.cross_len k fun L => c = 0 ∧ c' = 1 ∧ j < L ∧ j' = L - 1 - j) Iff.rfl)

theorem wJoin_eq : Record.WJoin Cat K (s.renameKey κ p') = Record.WJoin Cat K s :=
  funext fun a => funext fun b => propext (H.wJoin_iff a b)

theorem wLinked_eq : Record.WLinked Cat K (s.renameKey κ p') = Record.WLinked Cat K s := by
  unfold Record.WLinked; rw [H.wJoin_eq]

theorem wEnd_iff (x : WPos) : Record.WEnd Cat K (s.renameKey κ p') x ↔ Record.WEnd Cat K s x := by
  cases x with
  | content f y => simp only [Record.WEnd, Record.faces_length_renameKey, H.tag]
  | side k c j => simp only [Record.WEnd, Record.readoutItems_renameKey, H.itemLen_rename, H.readoutPairs_rename]

theorem wSideAux_iff (k j : ℕ) : Record.WSideAux Cat (s.renameKey κ p') k j ↔ Record.WSideAux Cat s k j := by
  simp only [Record.WSideAux, Record.readoutItems_renameKey, H.itemLen_rename, H.readoutPairs_rename, Record.program_renameKey]

theorem wSideStart_iff (k j : ℕ) : Record.WSideStart Cat (s.renameKey κ p') k j ↔ Record.WSideStart Cat s k j := by
  simp only [Record.WSideStart, Record.readoutItems_renameKey, H.itemLen_rename, H.readoutPairs_rename,
    Record.program_renameKey]

end Record.FlipSpot

/-- The occurrences at the sides of a key with one crossing and no readout leaf. -/
theorem sideOcc_unique {r : Record} {k P₀ q c : ℕ} {kd : ℕ × Bool} (hc : (k, P₀) ∈ Record.crossingItems r)
    (hu : ∀ P, (k, P) ∈ Record.crossingItems r → P = P₀) (hn : ∀ P d, (k, P, d) ∉ Record.readoutItems r) :
    Record.SideOcc Cat r q k c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P₀, Record.sideDual r k c) := by
  constructor
  · rintro ⟨h1, P, h2, h3⟩
    have hc2 : c < 2 := by
      rcases h1 with ⟨_, _, h⟩ | ⟨P', d, h, -⟩
      · exact h
      · exact absurd h (hn P' d)
    rcases h2 with h2 | ⟨d, h2⟩
    · rw [hu P h2] at h3; exact ⟨hc2, h3⟩
    · exact absurd h2 (hn P d)
  · rintro ⟨hc2, h3⟩
    exact ⟨.inl ⟨P₀, hc, hc2⟩, P₀, .inl hc, h3⟩

/-- Reflecting twice in a port of a fixed length. -/
theorem portOccs_reflect_twice (ws : WordProgram) (Q x : ℕ) (L : ℕ) (hL : (ws.word x).length = L) :
    ((portOccs ws Q (x, false)).map fun kd => (L - kd.1 - (ws.word Q).length, !kd.2)).map
      (fun kd => (L - kd.1 - (ws.word Q).length, !kd.2)) = portOccs ws Q (x, false) := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (portOccs ws Q (x, false))]
  refine List.map_congr_left fun kd hkd => ?_
  have := portOccs_inside Q (x, false) kd hkd
  simp only at this
  simp only [Function.comp_apply, id_eq, Bool.not_not]
  ext <;> simp <;> omega

namespace Record.FlipSpot

variable (H : s.FlipSpot κ p p')
include H

theorem flatLen_eq : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program p')).length =
    ((Cat.plusProgram s.program).word (Cat.flatAddr s.program p)).length := by
  rw [← itemLen_eq_qLen H.lt, ← itemLen_eq_qLen (H.plt.trans H.lt), H.itemLen_new]

/-- **An old node at a side of `p'` read as `b` is at the side of `p` read as `!b`.** -/
theorem portOccs_new (hF : Cat.FlatCat) {q : ℕ} (hq : q < s.program.length) (hqp : q ≠ p') (b : Bool) :
    portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program p', b) =
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program p, !b) := by
  have h₁ := (hF s.program H.backward p' H.lt q hq).2.1 p H.node
  rw [if_neg (Ne.symm hqp), List.nil_append] at h₁
  cases b with
  | false => exact h₁
  | true =>
    simp only [Bool.not_true]
    rw [portOccs_true_eq, h₁, portOccs_true_eq, H.flatLen_eq]
    exact portOccs_reflect_twice _ _ _ _ rfl

theorem portOccs_old_lt (hF : Cat.FlatCat) (b : Bool) :
    portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program p') (Cat.flatAddr s.program p, b) = [] := by
  have hlt := (hF s.program H.backward p (H.plt.trans H.lt) p' H.lt).2.2 H.plt
  simp [portOccs, subOcc_of_lt _ _ _ hlt]

theorem portOccs_self_false (hF : Cat.FlatCat) :
    portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program p') (Cat.flatAddr s.program p', false) =
      [(0, false)] := by
  have h₁ := (hF s.program H.backward p' H.lt p' H.lt).2.1 p H.node
  rw [h₁, if_pos rfl, H.portOccs_old_lt hF, List.append_nil]

theorem portOccs_self_true (hF : Cat.FlatCat) :
    portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program p') (Cat.flatAddr s.program p', true) =
      [(0, true)] := by
  rw [portOccs_true_eq, H.portOccs_self_false hF]
  simp

theorem cross_new : (κ, p') ∈ Record.crossingItems (s.renameKey κ p') := H.mem_cross.mpr (.inr ⟨rfl, rfl⟩)

theorem no_readout' {P d : ℕ} (h : (κ, P, d) ∈ Record.readoutItems (s.renameKey κ p')) : False := by
  rw [Record.readoutItems_renameKey] at h; exact H.no_readout h

theorem sideOcc_kappa' {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat (s.renameKey κ p') q κ c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram s.program)
      (Cat.flatAddr s.program q) (Cat.flatAddr s.program p', Record.sideDual (s.renameKey κ p') κ c) :=
  sideOcc_unique H.cross_new (fun P hP => by
      rcases H.mem_cross.mp hP with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd rfl h
      · exact h) fun P d h => H.no_readout' h

theorem sideOcc_kappa {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat s q κ c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram s.program)
      (Cat.flatAddr s.program q) (Cat.flatAddr s.program p, Record.sideDual s κ c) :=
  sideOcc_unique H.cross_p (fun P hP => H.cross_node hP rfl) fun P d h => H.no_readout h

theorem sideOcc_ne {q k c : ℕ} (hk : k ≠ κ) (kd : ℕ × Bool) :
    Record.SideOcc Cat (s.renameKey κ p') q k c kd ↔ Record.SideOcc Cat s q k c kd := by
  have hm : ∀ P, (k, P) ∈ Record.crossingItems (s.renameKey κ p') ↔ (k, P) ∈ Record.crossingItems s := by
    intro P
    rw [H.mem_cross]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hk
    · intro h; exact .inl ⟨hk, h⟩
  unfold Record.SideOcc
  simp only [hm, Record.readoutItems_renameKey, H.sideDual_ne hk, Record.program_renameKey]

/-- **An old node occurs at the same sides of the two records.** -/
theorem sideOcc_iff (hF : Cat.FlatCat) {q : ℕ} (hq : q < s.program.length) (hqp : q ≠ p') (k c : ℕ)
    (kd : ℕ × Bool) : Record.SideOcc Cat (s.renameKey κ p') q k c kd ↔ Record.SideOcc Cat s q k c kd := by
  by_cases hk : k = κ
  · subst hk
    rw [H.sideOcc_kappa', H.sideOcc_kappa]
    obtain ⟨d₁, d₂⟩ := H.sideDual_kappa c
    rw [d₁, d₂, H.portOccs_new hF hq hqp]
    rcases c with _ | _ | c
    · rfl
    · rfl
    · constructor <;> rintro ⟨h, -⟩ <;> omega
  · exact H.sideOcc_ne hk kd

/-- **The new node occurs only at the two sides of the crossing.** -/
theorem sideOcc_newNode (hF : Cat.FlatCat) (habs : ∀ B, ¬ Record.WBlockAt Cat K s p' B) {k c : ℕ} {kd : ℕ × Bool}
    (h : Record.SideOcc Cat (s.renameKey κ p') p' k c kd) :
    k = κ ∧ ((c = 0 ∧ kd = (0, true)) ∨ (c = 1 ∧ kd = (0, false))) := by
  by_cases hk : k = κ
  · subst hk
    refine ⟨rfl, ?_⟩
    obtain ⟨hc, hm⟩ := H.sideOcc_kappa'.mp h
    obtain ⟨d₁, -⟩ := H.sideDual_kappa c
    rw [d₁] at hm
    rcases c with _ | _ | c
    · have hm' : kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program p') (Cat.flatAddr s.program p', true) := hm
      rw [H.portOccs_self_true hF] at hm'; exact .inl ⟨rfl, List.mem_singleton.mp hm'⟩
    · have hm' : kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program p') (Cat.flatAddr s.program p', false) := hm
      rw [H.portOccs_self_false hF] at hm'; exact .inr ⟨rfl, List.mem_singleton.mp hm'⟩
    · omega
  · exact absurd ((H.sideOcc_ne hk kd).mp h) (habs (.side k c kd.1 kd.2))

theorem wOcc_content_iff (q pp f : ℕ) (y : ℕ × ℕ) :
    Record.WOcc Cat K (s.renameKey κ p') q pp (.content f y) ↔ Record.WOcc Cat K s q pp (.content f y) := by
  simp only [Record.WOcc, Record.faces_length_renameKey, H.tag, Record.program_renameKey]

theorem wBlock_content_iff (q f : ℕ) (X : OccBlock) :
    Record.WBlockAt Cat K (s.renameKey κ p') q (.content f X) ↔ Record.WBlockAt Cat K s q (.content f X) := by
  simp only [Record.WBlockAt, Record.faces_length_renameKey, H.tag, Record.program_renameKey]

theorem wOcc_iff (hF : Cat.FlatCat) {q : ℕ} (hq : q < s.program.length) (hqp : q ≠ p') (pp : ℕ) (x : WPos) :
    Record.WOcc Cat K (s.renameKey κ p') q pp x ↔ Record.WOcc Cat K s q pp x := by
  cases x with
  | content f y => exact H.wOcc_content_iff q pp f y
  | side k c j =>
    rw [wOcc_side_iff Cat K, wOcc_side_iff Cat K, H.itemLen_rename]
    constructor
    · rintro ⟨h1, kd, h2, h3⟩; exact ⟨h1, kd, (H.sideOcc_iff hF hq hqp k c kd).mp h2, h3⟩
    · rintro ⟨h1, kd, h2, h3⟩; exact ⟨h1, kd, (H.sideOcc_iff hF hq hqp k c kd).mpr h2, h3⟩

theorem wBlock_iff (hF : Cat.FlatCat) {q : ℕ} (hq : q < s.program.length) (hqp : q ≠ p') (B : WBlock) :
    Record.WBlockAt Cat K (s.renameKey κ p') q B ↔ Record.WBlockAt Cat K s q B := by
  cases B with
  | content f X => exact H.wBlock_content_iff q f X
  | side k c off rev => exact H.sideOcc_iff hF hq hqp k c (off, rev)

theorem wLetterB_eq : Record.wLetter Cat (s.renameKey κ p') = Record.wLetter Cat s := rfl

theorem wStep_iff (q : ℕ) (B B' : WBlock) :
    Record.WStep Cat K (s.renameKey κ p') q B B' ↔ Record.WStep Cat K s q B B' := by
  cases B <;> cases B' <;>
    simp only [Record.WStep, H.tag, Record.program_renameKey, H.itemLen_rename, H.wJoin_eq, H.wLetterB_eq]

/-! ### The nodes of the items -/

theorem itemNodes_new {P : ℕ} (h : P ∈ Record.itemNodes (s.renameKey κ p')) : P ∈ Record.itemNodes s ∨ P = p' := by
  unfold Record.itemNodes at h ⊢
  simp only [List.mem_append, List.mem_map] at h ⊢
  rcases h with (⟨it, hit, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · rw [Record.allItems_renameKey] at hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    unfold renameItem
    split
    · exact .inr rfl
    · exact .inl (.inl (.inl ⟨it₀, hit₀, rfl⟩))
  · obtain ⟨k, P⟩ := x
    rcases H.mem_cross.mp hx with ⟨-, hm⟩ | ⟨-, rfl⟩
    · exact .inl (.inl (.inr ⟨(k, P), hm, rfl⟩))
    · exact .inr rfl
  · rw [Record.readoutItems_renameKey] at hx
    exact .inl (.inr ⟨x, hx, rfl⟩)

theorem itemNodes_old {P : ℕ} (h : P ∈ Record.itemNodes s) : P ∈ Record.itemNodes (s.renameKey κ p') ∨ P = p := by
  unfold Record.itemNodes at h ⊢
  simp only [List.mem_append, List.mem_map] at h ⊢
  rcases h with (⟨it, hit, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · by_cases hc : it.key = κ ∧ it.side.isSome
    · exact .inr (H.items it hit hc.1 hc.2)
    · refine .inl (.inl (.inl ⟨it, ?_, rfl⟩))
      rw [Record.allItems_renameKey]
      exact List.mem_map.mpr ⟨it, hit, by simp [renameItem, hc]⟩
  · obtain ⟨k, P⟩ := x
    by_cases hk : k = κ
    · exact .inr (H.cross_node hx hk)
    · exact .inl (.inl (.inr ⟨(k, P), H.mem_cross.mpr (.inl ⟨hk, hx⟩), rfl⟩))
  · refine .inl (.inr ⟨x, ?_, rfl⟩)
    rw [Record.readoutItems_renameKey]; exact hx

theorem reach_new {q : ℕ} (h : ProgReach s.program p' q) : q = p' ∨ ProgReach s.program p q := by
  cases h with
  | refl => exact .inl rfl
  | catL hn _ => rw [H.node] at hn; cases hn
  | catR hn _ => rw [H.node] at hn; cases hn
  | dual hn hr => rw [H.node] at hn; cases hn; exact .inr hr

theorem shared_rename (q : ℕ) : Record.SharedLeaf K (s.renameKey κ p') q ↔ Record.SharedLeaf K s q := by
  have hpI : p ∈ Record.itemNodes s := by
    unfold Record.itemNodes; simp only [List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(κ, p), H.cross_p, rfl⟩)
  have hpI' : p' ∈ Record.itemNodes (s.renameKey κ p') := by
    unfold Record.itemNodes; simp only [List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(κ, p'), H.cross_new, rfl⟩)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun P hP hR => ?_⟩
    rcases H.itemNodes_old hP with hP' | rfl
    · exact h2 P hP' hR
    · exact h2 p' hpI' (ProgReach.dual H.node hR)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun P hP hR => ?_⟩
    rcases H.itemNodes_new hP with hP' | rfl
    · exact h2 P hP' hR
    · rcases H.reach_new hR with rfl | hR'
      · obtain ⟨c, o, hl, -⟩ := h1
        change s.program.getD q .empty = _ at hl
        rw [H.node] at hl; cases hl
      · exact h2 p hpI hR'

/-! ### The renaming of the letters -/

/-- **The crossing read by the passage is a renaming of the letters, by the identity.** -/
theorem runIso (hF : Cat.FlatCat) (habs : (∀ pp x, ¬ Record.WOcc Cat K s p' pp x) ∧ ∀ B, ¬ Record.WBlockAt Cat K s p' B) :
    Record.RunIso Cat K s (s.renameKey κ p') id (fun _ B => B) (fun _ B => B)
      (fun q => q < s.program.length ∧ q ≠ p') := by
  have hJ : ∀ (pp : ℕ), pp < Record.itemLen Cat s p' → Record.WJoin Cat K (s.renameKey κ p')
      (.side κ 0 (Record.itemLen Cat s p' - 1 - pp)) (.side κ 1 pp) := by
    intro pp hpp
    exact ⟨rfl, .inl ⟨p', H.cross_new, rfl, rfl, by rw [H.itemLen_rename]; omega, by rw [H.itemLen_rename]; omega⟩⟩
  have hocc : ∀ pp x, Record.WOcc Cat K (s.renameKey κ p') p' pp x →
      pp < Record.itemLen Cat s p' ∧
        (x = .side κ 0 (Record.itemLen Cat s p' - 1 - pp) ∨ x = .side κ 1 pp) := by
    intro pp x hx
    cases x with
    | content f y => exact absurd ((H.wOcc_content_iff p' pp f y).mp hx) (habs.1 pp _)
    | side k c j =>
      rw [wOcc_side_iff Cat K, H.itemLen_rename] at hx
      obtain ⟨hpp, kd, hs, rfl⟩ := hx
      obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := H.sideOcc_newNode hF habs.2 hs
      · refine ⟨hpp, .inl ?_⟩; simp [occPos]
      · refine ⟨hpp, .inr ?_⟩; simp [occPos]
  have hblk : ∀ B, Record.WBlockAt Cat K (s.renameKey κ p') p' B →
      B = .side κ 0 0 true ∨ B = .side κ 1 0 false := by
    intro B hB
    cases B with
    | content f X => exact absurd ((H.wBlock_content_iff p' f X).mp hB) (habs.2 _)
    | side k c off rev =>
      obtain ⟨rfl, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ := H.sideOcc_newNode hF habs.2 (kd := (off, rev)) hB
      · cases h; exact .inl rfl
      · cases h; exact .inr rfl
  refine ⟨Record.sameContents_renameKey, fun _ => rfl, fun _ _ => rfl, fun x hx => (H.wLetter_iff x).mp hx,
    fun a b h => Relation.EqvGen.rel _ _ ((H.wJoin_iff a b).mpr h),
    fun a b h => Relation.EqvGen.rel _ _ ((H.wJoin_iff a b).mp h),
    fun x hx => (H.wEnd_iff x).mpr hx, fun x hx => (H.wEnd_iff x).mp hx,
    fun q hq pp x hx => (H.wOcc_iff hF hq.1 hq.2 pp x).mpr hx,
    fun q hq pp x hx => (H.wOcc_iff hF hq.1 hq.2 pp x).mp hx, H.shared_rename,
    fun k j h => ⟨k, j, rfl, (H.wSideAux_iff k j).mp h⟩,
    fun k j h => ⟨k, j, rfl, (H.wSideStart_iff k j).mpr h⟩,
    fun k j h => ⟨k, j, rfl, (H.wSideStart_iff k j).mp h⟩,
    fun q hq B hB => (H.wBlock_iff hF hq.1 hq.2 B).mp hB,
    fun q hq B B' hB hB' hst => Relation.EqvGen.rel _ _
      ⟨(H.wBlock_iff hF hq.1 hq.2 B).mpr hB, (H.wBlock_iff hF hq.1 hq.2 B').mpr hB', (H.wStep_iff q B B').mpr hst⟩,
    fun q _ B _ => Relation.EqvGen.refl _, ?_, ?_, ?_⟩
  · intro q hq ⟨c, o, hl⟩
    change s.program.getD q .empty = _ at hl
    by_cases hlt : q < s.program.length
    · have hqp : q = p' := by
        by_contra hne; exact hq ⟨hlt, hne⟩
      subst q; rw [H.node] at hl; cases hl
    · rw [List.getD_eq_default _ _ (by omega)] at hl; cases hl
  · intro q hql hq pp x y hx hy
    have hqp : q = p' := by by_contra hne; exact hq ⟨hql, hne⟩
    subst q
    obtain ⟨hpp, hx'⟩ := hocc pp x hx
    obtain ⟨-, hy'⟩ := hocc pp y hy
    have hxy := hJ pp hpp
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hxy
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)
    · exact Relation.EqvGen.refl _
  · intro q hql hq B B' hB hB'
    have hqp : q = p' := by by_contra hne; exact hq ⟨hql, hne⟩
    subst q
    have hst : Record.WStep Cat K (s.renameKey κ p') p' (.side κ 0 0 true) (.side κ 1 0 false) := by
      intro pp hpp
      rw [H.itemLen_rename] at hpp
      have := hJ pp hpp
      simp only [Record.wLetter, ite_true, Bool.false_eq_true, ite_false, H.itemLen_rename]
      convert this using 2 <;> omega
    rcases hblk B hB with rfl | rfl <;> rcases hblk B' hB' with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨hB, hB', hst⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hB', hB, hst⟩)
    · exact Relation.EqvGen.refl _

/-- **The crossing read by the passage keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover (hF : Cat.FlatCat)
    (habs : (∀ pp x, ¬ Record.WOcc Cat K s p' pp x) ∧ ∀ B, ¬ Record.WBlockAt Cat K s p' B)
    (hP : PlusInv Cat K s ∧ FaceCover Cat K s) :
    PlusInv Cat K (s.renameKey κ p') ∧ FaceCover Cat K (s.renameKey κ p') := by
  refine ⟨plusInv_of_runIso (H.runIso hF habs) hP.1, ?_⟩
  refine faceCover_of_same Record.sameContents_renameKey id ?_ (fun f => by rw [H.readingSlots_rename, List.map_id])
    hP.2
  intro q hq _ k c sd hs
  refine ⟨k, c, sd, ?_, fun _ _ => rfl⟩
  by_cases hqp : q = p'
  · subst q; exact absurd hs (habs.2 (.side k c sd.1 sd.2))
  · exact (H.sideOcc_iff hF hq hqp k c sd).mpr hs

end Record.FlipSpot

/-! ## At the record -/

/-- **The crossing `κ` by the inverse passage on `p` read by the passage keeps the invariant of the expansion and the
cover of the faces.** -/
theorem plusInvCover_flipCrossing (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (hp : p < r.program.length)
    (hkey : ∀ t ∈ r.rtrees, t.KeyAt κ p) (hsome : ∃ t ∈ r.rtrees, t.invOf κ = some true)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.flipCrossing κ p) ∧ FaceCover Cat K (r.flipCrossing κ p) := by
  have hG : Record.ProgGrow r (r.pushWords ([.dual p] : WordProgram)) := ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hPs := plusInvCover_extend hCat hNew hK hS.growInv hG hP
  have E : Record.ExtOK Cat K r (r.pushWords ([.dual p] : WordProgram)) :=
    ⟨hCat, hNew, hK, hS.growInv, hP.1.covered, hG⟩
  have hlen : (r.pushWords ([.dual p] : WordProgram)).program.length = r.program.length + 1 := by
    simp [Record.pushWords]
  have habs := E.absent (q := r.program.length) le_rfl (by omega)
  have H : (r.pushWords ([.dual p] : WordProgram)).FlipSpot κ p r.program.length :=
    { backward := hS.backward.snoc_dual' hp
      node := by simp [Record.pushWords]
      word := Record.word_dual_new hp
      lt := by omega
      plt := hp
      keys := hS.keysNodup
      key := hkey
      inv := hsome
      items := fun it hit hk hsd => by
        obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
        exact RTree.KeyAt.ritems_node (hkey t ht) it hit' hk hsd
      faceItems := fun f hf it hit => by
        unfold Record.faceReading at hit
        exact List.mem_flatMap.mpr ⟨f, hf, (List.reverse_perm _).flatten.subset hit⟩ }
  rw [Record.flipCrossing_eq]
  exact H.plusInvCover hF habs hPs

/-- **The crossing on the stem at the root `j` read by the passage keeps the invariant of the expansion and the cover
of the faces.** -/
theorem plusInvCover_flipStem (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (j : ℕ)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.flipStem j) ∧ FaceCover Cat K (r.flipStem j) := by
  cases hx : r.stemInv j with
  | none =>
    have hf : r.flipStem j = r := by simp [Record.flipStem, hx]
    rw [hf]; exact hP
  | some x =>
    obtain ⟨κ, p⟩ := x
    have hf : r.flipStem j = r.flipCrossing κ p := by simp [Record.flipStem, hx]
    rw [hf]
    obtain ⟨c, hst⟩ : ∃ c, r.stemAt j = .crossing κ p true c := by
      unfold Record.stemInv at hx
      split at hx
      · rename_i κ' p' c' h'; cases hx; exact ⟨c', h'⟩
      · cases hx
    have hWst : ∃ W ∈ r.rtrees, (W = .crossing κ p true c ∨ ∃ rest, W = .equality (.cons (.crossing κ p true c) rest)) := by
      unfold Record.stemAt at hst
      rcases Record.wbTreeAt_mem_or r j with h | ⟨w, hw, -, h⟩
      · rw [h] at hst; cases hst
      · refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
        rw [h] at hst
        rcases hw2 : w.2 with cs | ⟨k, q, b, c'⟩ | _ | _ <;> rw [hw2] at hst
        · cases cs with
          | nil => cases hst
          | cons T rest => exact .inr ⟨rest, by simp only at hst; rw [hst]⟩
        · exact .inl hst
        · cases hst
        · cases hst
    obtain ⟨W, hW, hWs⟩ := hWst
    have hndW : W.keys.Nodup := (List.nodup_flatMap.mp hS.keysNodup).1 W hW
    have hb := hS.treesBelow W hW
    have hκ : κ ∈ W.keys := by rcases hWs with rfl | ⟨rest, rfl⟩ <;> simp [RTree.keys, RForest.keys]
    have hp : p < r.program.length := by
      rcases hWs with rfl | ⟨rest, rfl⟩
      · exact hb.1
      · exact hb.1.1
    have hWk : W.KeyAt κ p := by
      rcases hWs with rfl | ⟨rest, rfl⟩
      · simp only [RTree.keys, List.nodup_cons] at hndW
        exact ⟨fun _ => ⟨rfl, rfl⟩, RTree.keyAt_of_not_mem hndW.1⟩
      · simp only [RTree.keys, RForest.keys, List.nodup_append, List.nodup_cons] at hndW
        refine ⟨⟨fun _ => ⟨rfl, rfl⟩, RTree.keyAt_of_not_mem hndW.1.1⟩, RForest.keyAt_of_not_mem fun h => ?_⟩
        exact hndW.2.2 κ List.mem_cons_self κ h rfl
    have hsome : ∃ t ∈ r.rtrees, t.invOf κ = some true := by
      refine ⟨W, hW, ?_⟩
      rcases hWs with rfl | ⟨rest, rfl⟩ <;> simp [RTree.invOf, RForest.invOf]
    exact plusInvCover_flipCrossing hF hCat hNew hK hS hp (Record.keyAt_of_unique hS.keysNodup hW hκ hWk) hsome hP

end Flip

end SymPlGH.Paper.Section14Record
