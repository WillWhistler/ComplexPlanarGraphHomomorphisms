module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShared

/-!
# The runs through the crossing of the deleted `P` (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merge closes the far side `S` of the crossing of the deleted `P`, read in the face beyond, against its near side
`c`, read in the disk. Before the merge a run passes there from the content of the face beyond, across the crossing,
to the content of the disk:

* a letter of the reading of a face is the letter `k` of one item, at the place of the letters of the items before
  it (`itemSlots_getElem?_split`, `itemSlots_getElem?_of_split`);
* the letters of the contents of two faces read at the two sides of one crossing, at mirror letters, lie on one run
  (`crossing_linked`);
* so the letter of the content of the face beyond at the letter `|W| - 1 - k` of `S` and the letter of the content of
  the disk at the letter `k` of `c` lie on one run (`cut_linked`), and no other letter of a reading is a letter of a
  side of the crossing of `P` (`slot_pKey_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The letters of a list of items -/

theorem length_itemSlots_cons (r : Record) (it : RItem) (l : List RItem) :
    (Record.itemSlots Cat r (it :: l)).length = Record.itemLen Cat r it.node + (Record.itemSlots Cat r l).length := by
  simp [Record.itemSlots]

theorem itemSlots_getElem?_of_split (r : Record) (l₁ : List RItem) (it : RItem) (l₂ : List RItem) {k : ℕ}
    (hk : k < Record.itemLen Cat r it.node) :
    (Record.itemSlots Cat r (l₁ ++ it :: l₂))[(Record.itemSlots Cat r l₁).length + k]? =
      some (it.key, it.sideCode, k) := by
  rw [itemSlots_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [Record.itemSlots, List.flatMap_cons]
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [hk]

/-- **A letter of the letters of a list of items is the letter `k` of one item.** -/
theorem itemSlots_getElem?_split (r : Record) :
    ∀ (l : List RItem) {j : ℕ} {s : ℕ × ℕ × ℕ}, (Record.itemSlots Cat r l)[j]? = some s →
      ∃ l₁ it l₂, l = l₁ ++ it :: l₂ ∧ it.key = s.1 ∧ it.sideCode = s.2.1 ∧
        s.2.2 < Record.itemLen Cat r it.node ∧ j = (Record.itemSlots Cat r l₁).length + s.2.2
  | [], j, s, h => by simp [Record.itemSlots] at h
  | it :: l, j, s, h => by
    have e : Record.itemSlots Cat r (it :: l) =
        (List.range (Record.itemLen Cat r it.node)).map (fun k => (it.key, it.sideCode, k)) ++
          Record.itemSlots Cat r l := by simp [Record.itemSlots]
    rw [e] at h
    by_cases hj : j < Record.itemLen Cat r it.node
    · rw [List.getElem?_append_left (by simpa using hj)] at h
      simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨[], it, l, rfl, rfl, rfl, hj, by simp [Record.itemSlots]⟩
    · rw [List.getElem?_append_right (by simpa using hj)] at h
      simp only [List.length_map, List.length_range] at h
      obtain ⟨l₁, it', l₂, rfl, h1, h2, h3, h4⟩ := itemSlots_getElem?_split r l h
      refine ⟨it :: l₁, it', l₂, rfl, h1, h2, h3, ?_⟩
      rw [length_itemSlots_cons]; omega

/-! ## The runs across a crossing -/

/-- **The letters of the contents of two faces read at the two sides of a crossing, at mirror letters, lie on one
run.** -/
theorem crossing_linked {r : Record} {κ p k : ℕ} (hc : (κ, p) ∈ Record.crossingItems r)
    (hk : k < Record.itemLen Cat r p) {f f₁ j j₁ : ℕ} {x y : ℕ × ℕ} {b b₁ : Bool}
    (hf : f < r.faces.length) (hf₁ : f₁ < r.faces.length)
    (hx : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[j]? = some (x, b))
    (hsx : (Record.readingSlots Cat r f)[j]? = some (κ, 0, k))
    (hy : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f₁)) 0)[j₁]? =
      some (y, b₁))
    (hsy : (Record.readingSlots Cat r f₁)[j₁]? = some (κ, 1, Record.itemLen Cat r p - 1 - k)) :
    Record.WLinked Cat K r (.content f x) (.content f₁ y) := by
  have h1 : Record.WJoin Cat K r (.content f x) (.side κ 0 k) := ⟨hf, j, b, hx, hsx⟩
  have h2 : Record.WJoin Cat K r (.side κ 0 k) (.side κ 1 (Record.itemLen Cat r p - 1 - k)) :=
    ⟨rfl, .inl ⟨p, hc, rfl, rfl, hk, rfl⟩⟩
  have h3 : Record.WJoin Cat K r (.content f₁ y) (.side κ 1 (Record.itemLen Cat r p - 1 - k)) :=
    ⟨hf₁, j₁, b₁, hy, hsy⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2) (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h3)))

/-! ## Distinct keys -/

theorem flatMap_perm_of {α β : Type} {f g : α → List β} (h : ∀ a, (f a).Perm (g a)) :
    ∀ l : List α, (l.flatMap f).Perm (l.flatMap g)
  | [] => List.Perm.refl _
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (flatMap_perm_of h l)

theorem flatten_reverse_perm_of {α : Type} : ∀ l : List (List α), l.reverse.flatten.Perm l.flatten
  | [] => List.Perm.refl _
  | a :: l => by
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ((flatten_reverse_perm_of l).append_right a).trans List.perm_append_comm

/-- The items of a list at one place, read through a map with distinct values, are determined by the value. -/
theorem split_unique_map {α β : Type} (g : α → β) :
    ∀ (A C : List α) {x y : α} {B D : List α}, ((A ++ x :: B).map g).Nodup → A ++ x :: B = C ++ y :: D →
      g x = g y → A = C ∧ x = y
  | [], [], _, _, _, _, _, he, _ => by simp at he; exact ⟨rfl, he.1⟩
  | [], c :: C, x, y, B, D, hn, he, hg => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.nil_append, List.map_cons, List.nodup_cons, List.mem_map, List.mem_append, List.mem_cons] at hn
    exact absurd ⟨y, .inr (.inl rfl), hg.symm⟩ hn.1
  | a :: A, [], x, y, B, D, hn, he, hg => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.mem_map, List.mem_append,
      List.mem_cons] at hn
    exact absurd ⟨x, .inr (.inl rfl), hg⟩ hn.1
  | a :: A, c :: C, x, y, B, D, hn, he, hg => by
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2⟩ := split_unique_map g A C hn.2 he hg
    exact ⟨by rw [h1], h2⟩

mutual
theorem RTree.keys_perm_cross_read : ∀ t : RTree, t.keys.Perm (t.crossingKeys ++ t.readoutKeys)
  | .equality cs => RForest.keys_perm_cross_read cs
  | .crossing κ p i c => by
    simp only [RTree.keys, RTree.crossingKeys, RTree.readoutKeys, List.cons_append]
    exact (RTree.keys_perm_cross_read c).cons κ
  | .readout κ _ _ _ => by simp [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]
  | .corner _ => by simp [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]
theorem RForest.keys_perm_cross_read : ∀ cs : RForest, cs.keys.Perm (cs.crossingKeys ++ cs.readoutKeys)
  | .nil => by simp [RForest.keys, RForest.crossingKeys, RForest.readoutKeys]
  | .cons t rest => by
    simp only [RForest.keys, RForest.crossingKeys, RForest.readoutKeys]
    refine ((RTree.keys_perm_cross_read t).append (RForest.keys_perm_cross_read rest)).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm.trans (by
      rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm))
end

theorem flatMap_append_perm_of {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g)
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((List.Perm.append_left _ (flatMap_append_perm_of f g l)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-! ## The cut at the crossing of the deleted `P` -/

section Cut

variable {Cat} {letters : List ℕ} {r : Record} {i : ℕ} {vis : Bool} (hI : StageInv K letters r)
  (hM : MergeContentShape r i vis)
include hI hM

/-- **The far side of the crossing of `P` and its near side in the disk**: `S = [⟨κ, far, p⟩]` and the disk reads
`DP c post` with `c = ⟨κ, near, p⟩`, the crossing `(κ, p)` among the crossings. -/
theorem mg_far_shape {s : RItem} (hs : r.mgS i vis = [s]) :
    ∃ κ p post, r.mgPKey i vis = some κ ∧ s = ⟨κ, some true, p⟩ ∧
      Record.faceReading (r.mgFD i) = r.mgDiskPre i vis ++ ⟨κ, some false, p⟩ :: post ∧
      (r.mgDiskPre i vis ++ post).Perm (rootItems (r.mgRoot i vis)) ∧ (κ, p) ∈ Record.crossingItems r := by
  obtain ⟨κ, p, hκ, rfl, post, hrd, hperm⟩ := hM.far s hs
  have hsI : (⟨κ, some true, p⟩ : RItem) ∈ r.allItems := by
    have : (⟨κ, some true, p⟩ : RItem) ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis := by rw [hs]; simp
    rw [← Record.faceReading_mgFB] at this
    exact mem_allItems_of_faceReading this
  obtain ⟨t, ht, hst⟩ := List.mem_flatMap.mp (hI.itemsOfTrees _ hsI)
  exact ⟨κ, p, post, hκ, rfl, hrd, hperm, List.mem_flatMap.mpr ⟨t, ht, RTree.far_mem_crossingsKN t hst⟩⟩

/-- **The runs through the crossing of `P`**: the letter of the content of the face beyond at the letter
`|W| - 1 - k` of `S` and the letter of the content of the disk at the letter `k` of `c` lie on one run. -/
theorem cut_linked {s : RItem} (hs : r.mgS i vis = [s]) {k : ℕ} (hk : k < Record.itemLen Cat r s.node)
    {x y : ℕ × ℕ} {b b₁ : Bool}
    (hx : (runTgt (Cat.plusProgram r.program)
        (Record.nodeTagged Cat K r (Record.faceContent r (r.faceIdx (r.graph.mgKz i)))) 0)[
          (Record.itemSlots Cat r (r.mgU i)).length + (Record.itemLen Cat r s.node - 1 - k)]? = some (x, b))
    (hy : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r (r.faceIdx i))) 0)[
          (Record.itemSlots Cat r (r.mgDiskPre i vis)).length + k]? = some (y, b₁)) :
    Record.WLinked Cat K r (.content (r.faceIdx (r.graph.mgKz i)) x) (.content (r.faceIdx i) y) := by
  obtain ⟨κ, p, post, -, rfl, hrd, -, hc⟩ := mg_far_shape K hI hM hs
  have hk' : k < Record.itemLen Cat r p := hk
  simp only at hx
  have hsx : (Record.readingSlots Cat r (r.faceIdx (r.graph.mgKz i)))[
      (Record.itemSlots Cat r (r.mgU i)).length + (Record.itemLen Cat r p - 1 - k)]? =
      some (κ, 1, Record.itemLen Cat r p - 1 - k) := by
    rw [readingSlots_eq_itemSlots, show r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0) = r.mgFB i from rfl,
      Record.faceReading_mgFB r i vis, hs, List.append_assoc, List.singleton_append]
    exact itemSlots_getElem?_of_split Cat r (r.mgU i) ⟨κ, some true, p⟩ (r.mgV i vis) (by show _ < Record.itemLen Cat r p; omega)
  have hsy : (Record.readingSlots Cat r (r.faceIdx i))[(Record.itemSlots Cat r (r.mgDiskPre i vis)).length + k]? =
      some (κ, 0, k) := by
    rw [readingSlots_eq_itemSlots, show r.faces.getD (r.faceIdx i) ([], [], 0) = r.mgFD i from rfl, hrd]
    exact itemSlots_getElem?_of_split Cat r _ ⟨κ, some false, p⟩ post hk'
  exact Relation.EqvGen.symm _ _ (crossing_linked Cat K hc hk' hM.fD_lt hM.fB_lt hy hsy hx hsx)

omit hM in
/-- No key is that of both a crossing and a readout leaf. -/
theorem keys_disjoint_cr {κ : ℕ} (hc : κ ∈ r.crossingKeys) (hr : κ ∈ r.readoutKeys) : False := by
  have hk : (r.trees.flatMap RTree.keys).Nodup := hI.keysNodup
  have hp : (r.trees.flatMap RTree.keys).Perm (r.crossingKeys ++ r.readoutKeys) := by
    unfold Record.crossingKeys Record.readoutKeys
    exact (flatMap_perm_of (fun t => RTree.keys_perm_cross_read t) _).trans (flatMap_append_perm_of _ _ _)
  exact List.disjoint_of_nodup_append (hp.nodup_iff.mp hk) hc hr

omit hM in
/-- The keyed items of the readings of two faces are distinct, and so are those of one reading. -/
theorem reading_keys_nodup {f : ℕ} (hf : f < r.faces.length) :
    ((Record.faceReading (r.faces.getD f ([], [], 0))).map fun it => (it.key, it.side)).Nodup := by
  have hn := hI.keyed.1
  unfold Record.allItems at hn
  rw [List.map_flatMap] at hn
  have hmem : r.faces.getD f ([], [], 0) ∈ r.faces := by
    rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
  have h1 := (List.nodup_flatMap.mp hn).1 _ hmem
  unfold Record.faceReading
  exact (List.Perm.nodup_iff ((flatten_reverse_perm_of _).symm.map _)).mp h1

omit hM in
/-- The keyed items of the readings of two different faces are different. -/
theorem reading_keys_disjoint {f g : ℕ} (hf : f < r.faces.length) (hg : g < r.faces.length) (hfg : f ≠ g)
    {a b : RItem} (ha : a ∈ Record.faceReading (r.faces.getD f ([], [], 0)))
    (hb : b ∈ Record.faceReading (r.faces.getD g ([], [], 0))) (he : (a.key, a.side) = (b.key, b.side)) : False := by
  have hn := hI.keyed.1
  unfold Record.allItems at hn
  rw [List.map_flatMap] at hn
  rw [List.getD_eq_getElem _ _ hf] at ha
  rw [List.getD_eq_getElem _ _ hg] at hb
  have hpw := (List.nodup_flatMap.mp hn).2
  have hmemF : ∀ (F : List ℕ × List (List RItem) × ℕ) (c : RItem), c ∈ Record.faceReading F →
      (c.key, c.side) ∈ F.2.1.flatten.map (fun it => (it.key, it.side)) := by
    intro F c hc
    unfold Record.faceReading at hc
    exact List.mem_map.mpr ⟨c, (flatten_reverse_perm_of _).subset hc, rfl⟩
  rcases Nat.lt_or_gt_of_ne hfg with hlt | hlt
  · have := List.pairwise_iff_getElem.mp hpw f g hf hg hlt
    exact this (hmemF _ a ha) (he ▸ hmemF _ b hb)
  · have := List.pairwise_iff_getElem.mp hpw g f hg hf hlt
    exact this (hmemF _ b hb) (he ▸ hmemF _ a ha)

/-- **No letter of a reading other than those of `S` and `c` is a letter of a side of the crossing of `P`**: a letter
`(κ, c, k)` of the reading of a face, `κ` the key of `P`, is the letter `k` of `S` in the face beyond (`c` the far
side) or of `c` in the disk (the near side). -/
theorem slot_pKey_cases {s : RItem} (hs : r.mgS i vis = [s]) {κ : ℕ} (hκ : r.mgPKey i vis = some κ) {f j c k : ℕ}
    (hf : f < r.faces.length) (h : (Record.readingSlots Cat r f)[j]? = some (κ, c, k)) :
    (f = r.faceIdx (r.graph.mgKz i) ∧ c = farSide ∧ j = (Record.itemSlots Cat r (r.mgU i)).length + k) ∨
      (f = r.faceIdx i ∧ c = nearSide ∧ j = (Record.itemSlots Cat r (r.mgDiskPre i vis)).length + k) := by
  obtain ⟨κ', p, post, hκ', rfl, hrd, -, -⟩ := mg_far_shape K hI hM hs
  rw [hκ] at hκ'; cases hκ'
  rw [readingSlots_eq_itemSlots] at h
  obtain ⟨l₁, it, l₂, hl, hk1, hk2, -, hj⟩ := itemSlots_getElem?_split Cat r _ h
  simp only at hk1 hk2 hj
  have hitR : it ∈ Record.faceReading (r.faces.getD f ([], [], 0)) := by rw [hl]; simp
  have hitA : it ∈ r.allItems := mem_allItems_of_faceReading hitR
  have hB : Record.faceReading (r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0)) =
      r.mgU i ++ ⟨κ, some true, p⟩ :: r.mgV i vis := by
    rw [show r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0) = r.mgFB i from rfl, Record.faceReading_mgFB r i vis,
      hs, List.append_assoc, List.singleton_append]
  have hD : Record.faceReading (r.faces.getD (r.faceIdx i) ([], [], 0)) =
      r.mgDiskPre i vis ++ ⟨κ, some false, p⟩ :: post := hrd
  have hsA : (⟨κ, some true, p⟩ : RItem) ∈ r.allItems := mem_allItems_of_faceReading (by rw [hB]; simp)
  cases hside : it.side with
  | none =>
    exfalso
    have hro := (hI.keyed.2 it hitA).2 hside
    have hcr := (hI.keyed.2 _ hsA).1 rfl
    rw [hk1] at hro
    exact keys_disjoint_cr K hI hcr hro
  | some b =>
    have hg : ∀ {F : ℕ} {L₁ L₂ : List RItem} {x : RItem}, F < r.faces.length →
        Record.faceReading (r.faces.getD F ([], [], 0)) = L₁ ++ x :: L₂ → x.key = κ → x.side = some b →
        f = F ∧ l₁ = L₁ := by
      intro F L₁ L₂ x hF hx hxk hxs
      have hxR : x ∈ Record.faceReading (r.faces.getD F ([], [], 0)) := by rw [hx]; simp
      by_cases hfF : f = F
      · subst hfF
        refine ⟨rfl, ?_⟩
        have hnd := reading_keys_nodup K hI hF
        rw [hl] at hnd
        exact (split_unique_map (fun it : RItem => (it.key, it.side)) l₁ L₁ hnd (hl.symm.trans hx)
          (by simp [hk1, hside, hxk, hxs])).1
      · exact absurd (reading_keys_disjoint K hI hf hF hfF hitR hxR (by simp [hk1, hside, hxk, hxs])) id
    cases b with
    | true =>
      obtain ⟨rfl, rfl⟩ := hg hM.fB_lt hB rfl rfl
      refine .inl ⟨rfl, ?_, hj⟩
      rw [← hk2]; unfold RItem.sideCode; rw [hside]
    | false =>
      obtain ⟨rfl, rfl⟩ := hg hM.fD_lt hD rfl rfl
      refine .inr ⟨rfl, ?_, hj⟩
      rw [← hk2]; unfold RItem.sideCode; rw [hside]

end Cut

end SymPlGH.Paper.Section14Record
