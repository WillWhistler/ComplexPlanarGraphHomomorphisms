module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxChains

/-!
# A tree of a record put into a box, as a record (Lemma 14.39(d), Lemma 14.22)

The record `Record.treeBoxed r i t kf c` puts the tree `t` at the vertex `i` into a box with the content `c`
(`SymPlGH.Paper.Section14Record.Record.treeBoxed`). It is a tree put into a box in the sense of `Record.TreeBox`
(`Record.treeBoxed_treeBox`) when:

* the keys of the trees of `r` are distinct;
* the readings of `r` read the items of `t` as items of `t`;
* the fresh keys are distinct and no keys of `r`;
* `c` is a tangle with no source whose places are paired as the map of `t` pairs them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

mutual
/-- The key of a crossing of a tree is a key of the tree. -/
theorem RTree.crossKey_mem : ∀ (t : RTree) (x : ℕ × ℕ), x ∈ t.crossingsKN → x.1 ∈ t.keys
  | .equality cs, x, h => RForest.crossKey_mem cs x h
  | .crossing k p _ c, x, h => by
    simp only [RTree.crossingsKN, List.mem_cons] at h
    simp only [RTree.keys, List.mem_cons]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (RTree.crossKey_mem c x h)
  | .readout _ _ _ _, x, h => by simp [RTree.crossingsKN] at h
  | .corner _, x, h => by simp [RTree.crossingsKN] at h

theorem RForest.crossKey_mem : ∀ (cs : RForest) (x : ℕ × ℕ), x ∈ cs.crossingsKN → x.1 ∈ cs.keys
  | .nil, x, h => by simp [RForest.crossingsKN] at h
  | .cons t rest, x, h => by
    simp only [RForest.crossingsKN, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact .inl (RTree.crossKey_mem t x h)
    · exact .inr (RForest.crossKey_mem rest x h)
end

mutual
/-- The key of a readout leaf of a tree is a key of the tree. -/
theorem RTree.readKey_mem : ∀ (t : RTree) (x : ℕ × ℕ × ℕ), x ∈ t.readoutsKND → x.1 ∈ t.keys
  | .equality cs, x, h => RForest.readKey_mem cs x h
  | .crossing k p _ c, x, h => by
    simp only [RTree.readoutsKND] at h
    simp only [RTree.keys, List.mem_cons]
    exact .inr (RTree.readKey_mem c x h)
  | .readout k _ _ _, x, h => by
    simp only [RTree.readoutsKND, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, x, h => by simp [RTree.readoutsKND] at h

theorem RForest.readKey_mem : ∀ (cs : RForest) (x : ℕ × ℕ × ℕ), x ∈ cs.readoutsKND → x.1 ∈ cs.keys
  | .nil, x, h => by simp [RForest.readoutsKND] at h
  | .cons t rest, x, h => by
    simp only [RForest.readoutsKND, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact .inl (RTree.readKey_mem t x h)
    · exact .inr (RForest.readKey_mem rest x h)
end

/-- A list with an entry at `i` splits around it. -/
theorem list_split_at {α : Type} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    ∃ A B, l = A ++ a :: B ∧ A.length = i := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take i, l.drop (i + 1), ?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi, he]

/-- A member of a list and the others have disjoint images, when the images have distinct entries all together. -/
theorem flatMap_nodup_disj {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup) {A B : List α} {a : α}
    (hl : l = A ++ a :: B) {b : α} (hb : b ∈ A ++ B) {y : β} (hya : y ∈ f a) (hyb : y ∈ f b) : False := by
  subst hl
  rw [List.flatMap_append, List.flatMap_cons] at h
  rcases List.mem_append.mp hb with hb | hb
  · have h1 := (List.nodup_append.mp h).2.2
    exact h1 y (List.mem_flatMap.mpr ⟨b, hb, hyb⟩) y (List.mem_append_left _ hya) rfl
  · have h2 := (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.2
    exact h2 y hya y (List.mem_flatMap.mpr ⟨b, hb, hyb⟩) rfl

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}

theorem treeBoxed_program : (r.treeBoxed i t kf c).program = r.program := rfl
theorem treeBoxed_exprs : (r.treeBoxed i t kf c).exprs = r.exprs := rfl

theorem treeBoxed_faces_length : (r.treeBoxed i t kf c).faces.length = r.faces.length + 1 := by
  simp [Record.treeBoxed]

theorem treeBoxed_getD_old {f : ℕ} (hf : f < r.faces.length) :
    (r.treeBoxed i t kf c).faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map (List.map (boxNear t kf)),
        (r.faces.getD f ([], [], 0)).2.2) := by
  show (_ ++ _ : List _).getD _ _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hf), List.getElem?_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  rfl

theorem treeBoxed_getD_box : (r.treeBoxed i t kf c).faces.getD r.faces.length ([], [], 0) =
    ([], [(List.range t.ritems.length).reverse.map fun j => ⟨kf j, some true, (tItem t j).node⟩], c) := by
  show (_ ++ _ : List _).getD _ _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

theorem faceReading_boxNear (F : List ℕ × List (List RItem) × ℕ) :
    Record.faceReading (F.1, F.2.1.map (List.map (boxNear t kf)), F.2.2) =
      (Record.faceReading F).map (boxNear t kf) := by
  unfold Record.faceReading
  simp [List.map_flatten, List.map_reverse]

/-- The trees of the boxed record: those of `r` with `t` emptied, then the fresh crossings. -/
theorem treeBoxed_trees {A B : List (ℕ × RTree)} (hl : r.vertexTrees = A ++ (root, t) :: B) (hA : A.length = i) :
    r.trees = A.map Prod.snd ++ t :: (B.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd) ∧
    (r.treeBoxed i t kf c).trees = A.map Prod.snd ++ RTree.equality .nil ::
      (B.map Prod.snd ++ ((r.freshTrees t kf t.ritems.length).map Prod.snd ++
        r.stretches.flatMap fun s => s.2.map Prod.snd)) := by
  have hg : r.vertexTrees.getD i (0, .equality .nil) = (root, t) := by
    rw [hl, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hA]; simp
  have hs : r.vertexTrees.set i (root, .equality .nil) = A ++ (root, .equality .nil) :: B := by
    rw [hl, List.set_append_right _ _ (by omega), hA]; simp
  constructor
  · unfold Record.trees; rw [hl]; simp
  · show (r.vertexTrees.set i ((r.vertexTrees.getD i (0, .equality .nil)).1, .equality .nil) ++
        r.freshTrees t kf t.ritems.length).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) = _
    rw [hg]; simp only; rw [hs]; simp

theorem freshTrees_crossings (n : ℕ) (κ p : ℕ) :
    (κ, p) ∈ ((r.freshTrees t kf n).map Prod.snd).flatMap RTree.crossingsKN ↔
      ∃ j, j < n ∧ κ = kf j ∧ p = (tItem t j).node := by
  simp only [Record.freshTrees, List.map_map, List.mem_flatMap, List.mem_map, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
    simp [RTree.crossingsKN, RForest.crossingsKN] at h
    exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
    simp [RTree.crossingsKN, RForest.crossingsKN, h1, h2]

theorem freshTrees_readouts (n : ℕ) (x : ℕ × ℕ × ℕ) :
    x ∉ ((r.freshTrees t kf n).map Prod.snd).flatMap RTree.readoutsKND := by
  simp [Record.freshTrees, RTree.readoutsKND, RForest.readoutsKND]

theorem freshTrees_invs (n : ℕ) :
    ((r.freshTrees t kf n).map Prod.snd).flatMap RTree.crossingsKI =
      (List.range n).map fun j => (kf j, !Record.sideDual r (tItem t j).key (tItem t j).sideCode) := by
  unfold Record.freshTrees
  rw [List.map_map, List.flatMap_map]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl

/-- **A tree put into a box, as a record, is a tree put into a box** (see the head of the file). -/
theorem treeBoxed_treeBox {π : TPt → TPt} (hi : r.vertexTrees[i]? = some (root, t))
    (hkeys : (r.trees.flatMap RTree.keys).Nodup) (hslot : SlotOK r t) (hback : Backward r.program)
    (hread : ∀ f, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode)
    (hinj : ∀ j j', j < t.ritems.length → j' < t.ritems.length → kf j = kf j' → j = j')
    (hfk : ∀ j, j < t.ritems.length → kf j ∉ r.trees.flatMap RTree.keys)
    (hfr : ∀ j, j < t.ritems.length → ∀ f, f < r.faces.length →
      ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ≠ kf j)
    (htangle : Tangle (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0 π)
    (hsrc : (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length = 0)
    (htgt : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length =
      mapTreeLen Cat r.program t)
    (hpair : ∀ j, j < mapTreeLen Cat r.program t → (match mapTreePart Cat r.program t j with
      | some j' => π (.t j) = .t j'
      | none => ∃ x, π (.t j) = .e x)) :
    Record.TreeBox Cat K r (r.treeBoxed i t kf c) t kf π := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  set S := r.stretches.flatMap fun s => s.2.map Prod.snd with hS
  have htag : Record.nodeTagged Cat K (r.treeBoxed i t kf c) = Record.nodeTagged Cat K r :=
    nodeTagged_congr (Cat := Cat) (K := K) rfl rfl
  have hcont : Record.faceContent (r.treeBoxed i t kf c) r.faces.length = c := by
    unfold Record.faceContent; rw [treeBoxed_getD_box]
  have hlen : ∀ q, Record.itemLen Cat (r.treeBoxed i t kf c) q = Record.itemLen Cat r q := fun q => rfl
  have hother : ∀ b ∈ A.map Prod.snd ++ (B.map Prod.snd ++ S), ∀ κ, κ ∈ b.keys → κ ∈ t.keys → False :=
    fun b hb κ hκb hκt => flatMap_nodup_disj hkeys hT hb hκt hκb
  have hmemT : t ∈ r.trees := by rw [hT]; simp
  have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems r ↔
      (κ, p) ∈ t.crossingsKN ∨ ∃ b ∈ A.map Prod.snd ++ (B.map Prod.snd ++ S), (κ, p) ∈ b.crossingsKN := by
    intro κ p
    unfold Record.crossingItems; rw [hT]
    simp only [List.mem_flatMap, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨b, hb, hbx⟩
      rcases hb with hb | rfl | hb | hb
      · exact .inr ⟨b, .inl hb, hbx⟩
      · exact .inl hbx
      · exact .inr ⟨b, .inr (.inl hb), hbx⟩
      · exact .inr ⟨b, .inr (.inr hb), hbx⟩
    · rintro (hx | ⟨b, hb, hbx⟩)
      · exact ⟨t, .inr (.inl rfl), hx⟩
      · rcases hb with hb | hb | hb
        · exact ⟨b, .inl hb, hbx⟩
        · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
        · exact ⟨b, .inr (.inr (.inr hb)), hbx⟩
  have hread' : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r ↔
      (κ, p, d) ∈ t.readoutsKND ∨ ∃ b ∈ A.map Prod.snd ++ (B.map Prod.snd ++ S), (κ, p, d) ∈ b.readoutsKND := by
    intro κ p d
    unfold Record.readoutItems; rw [hT]
    simp only [List.mem_flatMap, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨b, hb, hbx⟩
      rcases hb with hb | rfl | hb | hb
      · exact .inr ⟨b, .inl hb, hbx⟩
      · exact .inl hbx
      · exact .inr ⟨b, .inr (.inl hb), hbx⟩
      · exact .inr ⟨b, .inr (.inr hb), hbx⟩
    · rintro (hx | ⟨b, hb, hbx⟩)
      · exact ⟨t, .inr (.inl rfl), hx⟩
      · rcases hb with hb | hb | hb
        · exact ⟨b, .inl hb, hbx⟩
        · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
        · exact ⟨b, .inr (.inr (.inr hb)), hbx⟩
  have hcross' : ∀ κ p, (κ, p) ∈ Record.crossingItems (r.treeBoxed i t kf c) ↔
      (∃ b ∈ A.map Prod.snd ++ (B.map Prod.snd ++ S), (κ, p) ∈ b.crossingsKN) ∨
        ∃ j, j < t.ritems.length ∧ κ = kf j ∧ p = (tItem t j).node := by
    intro κ p
    unfold Record.crossingItems; rw [hT', ← freshTrees_crossings (r := r) (t := t) (kf := kf)]
    simp only [List.mem_flatMap, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨b, hb, hbx⟩
      rcases hb with hb | rfl | hb | hb | hb
      · exact .inl ⟨b, .inl hb, hbx⟩
      · simp [RTree.crossingsKN, RForest.crossingsKN] at hbx
      · exact .inl ⟨b, .inr (.inl hb), hbx⟩
      · exact .inr ⟨b, hb, hbx⟩
      · exact .inl ⟨b, .inr (.inr hb), hbx⟩
    · rintro (⟨b, hb, hbx⟩ | ⟨b, hb, hbx⟩)
      · rcases hb with hb | hb | hb
        · exact ⟨b, .inl hb, hbx⟩
        · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
        · exact ⟨b, .inr (.inr (.inr (.inr hb))), hbx⟩
      · exact ⟨b, .inr (.inr (.inr (.inl hb))), hbx⟩
  have hreadN : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems (r.treeBoxed i t kf c) ↔
      ∃ b ∈ A.map Prod.snd ++ (B.map Prod.snd ++ S), (κ, p, d) ∈ b.readoutsKND := by
    intro κ p d
    unfold Record.readoutItems; rw [hT']
    have hF := freshTrees_readouts (r := r) (t := t) (kf := kf) t.ritems.length (κ, p, d)
    simp only [List.mem_flatMap, List.mem_append, List.mem_cons] at hF ⊢
    constructor
    · rintro ⟨b, hb, hbx⟩
      rcases hb with hb | rfl | hb | hb | hb
      · exact ⟨b, .inl hb, hbx⟩
      · simp [RTree.readoutsKND, RForest.readoutsKND] at hbx
      · exact ⟨b, .inr (.inl hb), hbx⟩
      · exact absurd ⟨b, hb, hbx⟩ hF
      · exact ⟨b, .inr (.inr hb), hbx⟩
    · rintro ⟨b, hb, hbx⟩
      rcases hb with hb | hb | hb
      · exact ⟨b, .inl hb, hbx⟩
      · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
      · exact ⟨b, .inr (.inr (.inr (.inr hb))), hbx⟩
  have hkeyOf : ∀ b ∈ r.trees, ∀ κ ∈ b.keys, κ ∈ r.trees.flatMap RTree.keys := fun b hb κ hκ =>
    List.mem_flatMap.mpr ⟨b, hb, hκ⟩
  refine
    { prog := rfl
      exprs := rfl
      flen := treeBoxed_faces_length
      content := fun f hf => by unfold Record.faceContent; rw [treeBoxed_getD_old hf]
      tmem := hmemT
      tkeys := (List.nodup_flatMap.mp hkeys).1 t hmemT
      slotOK := hslot
      back := hback
      ownC := fun κ p h hκ => by
        rcases (hcross κ p).mp h with h | ⟨b, hb, hbx⟩
        · exact h
        · exact (hother b hb κ (RTree.crossKey_mem b _ hbx) hκ).elim
      ownR := fun κ p d h hκ => by
        rcases (hread' κ p d).mp h with h | ⟨b, hb, hbx⟩
        · exact h
        · exact (hother b hb κ (RTree.readKey_mem b _ hbx) hκ).elim
      crossNew := fun κ p => by
        rw [hcross']
        constructor
        · rintro (⟨b, hb, hbx⟩ | h)
          · exact .inl ⟨(hcross κ p).mpr (.inr ⟨b, hb, hbx⟩),
              fun hκ => hother b hb κ (RTree.crossKey_mem b _ hbx) hκ⟩
          · exact .inr h
        · rintro (⟨h, hκ⟩ | h)
          · rcases (hcross κ p).mp h with h' | h'
            · exact absurd (RTree.crossKey_mem t _ h') hκ
            · exact .inl h'
          · exact .inr h
      readNew := fun κ p d => by
        rw [hreadN]
        constructor
        · rintro ⟨b, hb, hbx⟩
          exact ⟨(hread' κ p d).mpr (.inr ⟨b, hb, hbx⟩), fun hκ => hother b hb κ (RTree.readKey_mem b _ hbx) hκ⟩
        · rintro ⟨h, hκ⟩
          rcases (hread' κ p d).mp h with h' | h'
          · exact absurd (RTree.readKey_mem t _ h') hκ
          · exact h'
      freshInj := hinj
      freshC := fun j p hj h => by
        unfold Record.crossingItems at h
        obtain ⟨b, hb, hbx⟩ := List.mem_flatMap.mp h
        exact hfk j hj (hkeyOf b hb _ (RTree.crossKey_mem b _ hbx))
      freshR := fun j p d hj h => by
        unfold Record.readoutItems at h
        obtain ⟨b, hb, hbx⟩ := List.mem_flatMap.mp h
        exact hfk j hj (hkeyOf b hb _ (RTree.readKey_mem b _ hbx))
      readT := fun f hf s hs hk => by
        unfold Record.readingSlots at hs
        obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
        obtain ⟨it', hit', h1, h2⟩ := hread f hf it hit hk
        obtain ⟨j, hj, rfl⟩ := idx_of_mem hit'
        exact ⟨j, hj, h1, h2⟩
      readFresh := fun f hf s hs j hj => by
        unfold Record.readingSlots at hs
        obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
        exact hfr j hj f hf it hit
      slotsOld := fun f hf => by
        unfold Record.readingSlots
        rw [treeBoxed_getD_old hf, faceReading_boxNear, List.flatMap_map, List.map_flatMap]
        refine List.flatMap_congr fun it _ => ?_
        rw [hlen, List.map_map]
        unfold boxNear nearSlot
        by_cases h : it.key ∈ t.keys
        · simp [h, RItem.sideCode, nearSide]
        · simp [h]
      slotsBox := by
        unfold Record.readingSlots
        rw [treeBoxed_getD_box, faceReading_single, boxSlots, List.flatMap_map]
        refine List.flatMap_congr fun j _ => ?_
        simp [RItem.sideCode, farSide, hlen]
      tangle := by rw [htag, hcont]; exact htangle
      src := by rw [htag, hcont]; exact hsrc
      tgt := by rw [htag, hcont]; exact htgt
      pair := hpair }

end Record

end SymPlGH.Paper.Section14Record
