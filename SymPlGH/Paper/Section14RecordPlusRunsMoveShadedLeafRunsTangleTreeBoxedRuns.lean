module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxed

/-!
# A tree of a record put into a box keeps the runs (Lemma 14.40, (R3); Lemma 14.39(d), Lemma 14.22)

The passages of the boxed record (`Record.treeBoxed`): a fresh crossing has the passage under which its near side reads
what its item read (`Record.treeBoxed_lookup_fresh`), and every other key keeps its passage
(`Record.treeBoxed_lookup_old`). With the chains through the box, the boxed record keeps the runs of the diagram
(`Record.treeBoxed_runLink`, from `Record.TreeBox.tbRunTransferL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- A lookup in a concatenation: in the first part, else in the second. -/
theorem lookup_append_or_tb {β : Type} (k : ℕ) : ∀ (l₁ l₂ : List (ℕ × β)),
    (l₁ ++ l₂).lookup k = (l₁.lookup k).or (l₂.lookup k)
  | [], l₂ => by simp [List.lookup]
  | (a, b) :: l₁, l₂ => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append_or_tb k l₁ l₂

theorem lookup_none_tb {β : Type} {k : ℕ} : ∀ {l : List (ℕ × β)}, k ∉ l.map Prod.fst → l.lookup k = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == a) = false := by simpa using h.1
    simp only [List.lookup, this]
    exact lookup_none_tb h.2

theorem lookup_range_inj {β : Type} {kf : ℕ → ℕ} {g : ℕ → β} {n j : ℕ} (hj : j < n)
    (hinj : ∀ a b, a < n → b < n → kf a = kf b → a = b) :
    ((List.range n).map fun a => (kf a, g a)).lookup (kf j) = some (g j) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, lookup_append_or_tb]
    by_cases hjm : j < m
    · rw [ih hjm (fun a b ha hb => hinj a b (by omega) (by omega))]; rfl
    · have : j = m := by omega
      subst this
      have hnone : ((List.range j).map fun a => (kf a, g a)).lookup (kf j) = none := by
        apply lookup_none_tb
        simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
        intro a ha he
        exact absurd (hinj a j (by omega) (by omega) he) (by omega)
      rw [hnone]; simp [List.lookup]

mutual
/-- The items of a tree whose nodes lie on the program have their nodes on the program. -/
theorem slotOK_ritems_lt {r : Record} : ∀ t : RTree, SlotOK r t → ∀ it ∈ t.ritems, it.node < r.program.length
  | .equality cs, h => slotOKF_ritems_lt cs h
  | .crossing _ p _ c, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact slotOK_ritems_lt c h.2 it hit
    · exact h.1
  | .readout _ _ p _, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h.1
  | .corner _, _ => by intro it hit; simp [RTree.ritems] at hit

theorem slotOKF_ritems_lt {r : Record} : ∀ cs : RForest, SlotOKF r cs →
    ∀ it ∈ (RTree.equality cs).ritems, it.node < r.program.length
  | .nil, _ => by intro it hit; simp [RTree.ritems, RForest.ritems] at hit
  | .cons t rest, h => by
    intro it hit
    simp only [RTree.ritems, RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact slotOK_ritems_lt t h.1 it hit
    · exact slotOKF_ritems_lt rest h.2 it (by simpa [RTree.ritems] using hit)
end

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}

theorem crossKI_key_mem {b : RTree} {κ : ℕ} (h : κ ∈ b.crossingsKI.map Prod.fst) : κ ∈ b.keys := by
  rw [← RTree.keys_crossings] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact RTree.crossKey_mem b x hx

theorem flatMap_KI_lookup_none {L : List RTree} {κ : ℕ} (h : ∀ b ∈ L, κ ∉ b.keys) :
    (L.flatMap RTree.crossingsKI).lookup κ = none := by
  apply lookup_none_tb
  intro hm
  simp only [List.map_flatMap, List.mem_flatMap] at hm
  obtain ⟨b, hb, hm⟩ := hm
  exact h b hb (crossKI_key_mem hm)

/-- **The passage of a fresh crossing**: its near side reads what its item read. -/
theorem treeBoxed_lookup_fresh (hi : r.vertexTrees[i]? = some (root, t))
    (hinj : ∀ j j', j < t.ritems.length → j' < t.ritems.length → kf j = kf j' → j = j')
    (hfk : ∀ j, j < t.ritems.length → kf j ∉ r.trees.flatMap RTree.keys) {j : ℕ} (hj : j < t.ritems.length) :
    (Record.crossingInvs (r.treeBoxed i t kf c)).lookup (kf j) =
      some (!Record.sideDual r (tItem t j).key (tItem t j).sideCode) := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  unfold Record.crossingInvs
  rw [hT']
  have hnot : ∀ b ∈ r.trees, kf j ∉ b.keys := fun b hb hk => hfk j hj (List.mem_flatMap.mpr ⟨b, hb, hk⟩)
  simp only [List.flatMap_append, List.flatMap_cons, lookup_append_or_tb]
  rw [flatMap_KI_lookup_none (fun b hb => hnot b (by rw [hT]; simp [hb])),
    flatMap_KI_lookup_none (fun b hb => hnot b (by rw [hT]; simp [hb])), freshTrees_invs,
    lookup_range_inj hj hinj]
  simp [RTree.crossingsKI, RForest.crossingsKI, List.lookup]

/-- **The passage of a key off `t` and off the fresh ones stays.** -/
theorem treeBoxed_lookup_old (hi : r.vertexTrees[i]? = some (root, t)) {κ : ℕ} (hκ : κ ∉ t.keys)
    (hf : ∀ j, j < t.ritems.length → κ ≠ kf j) :
    (Record.crossingInvs (r.treeBoxed i t kf c)).lookup κ = (Record.crossingInvs r).lookup κ := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  unfold Record.crossingInvs
  rw [hT', hT]
  have h1 : (t.crossingsKI).lookup κ = none := lookup_none_tb fun hm => hκ (crossKI_key_mem hm)
  have h2 : (((r.freshTrees t kf t.ritems.length).map Prod.snd).flatMap RTree.crossingsKI).lookup κ = none := by
    rw [freshTrees_invs]
    apply lookup_none_tb
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
    intro j hj he; exact hf j hj he.symm
  simp only [List.flatMap_append, List.flatMap_cons, lookup_append_or_tb, h1, h2]
  simp [RTree.crossingsKI, RForest.crossingsKI, List.lookup]

/-- **A tree put into a box, as a record, keeps the runs of the diagram**, the nodes below `n₀` and the letters being
old, given the chains through the box. -/
theorem treeBoxed_runLink {π : TPt → TPt} (hi : r.vertexTrees[i]? = some (root, t))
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
      | none => ∃ x, π (.t j) = .e x))
    (hla : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r)
    {ta : List Item} (hlm : (r.treeBoxed i t kf c).exprLegs K c = some ([], ta))
    (hw : itemsWord r.program ta = mapTreeWord r.program t)
    (hnodes : ∀ p, p ∈ Record.itemNodes (r.treeBoxed i t kf c) ↔ p ∈ Record.itemNodes r)
    (codes : PlusRunInvW Cat K r → ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c)
        (Record.faceContent (r.treeBoxed i t kf c) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c) (Record.faceContent (r.treeBoxed i t kf c) f')) →
      f < (r.treeBoxed i t kf c).faces.length → f' < (r.treeBoxed i t kf c).faces.length → e.2.1 = e'.2.1 →
      f = f' ∧ e = e')
    {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hB : PlusRunInvW Cat K r → Record.TreeBox Cat K r (r.treeBoxed i t kf c) t kf π →
      Record.TreeBoxBlocks Cat K r (r.treeBoxed i t kf c) t kf n₀)
    (newLetters : ∀ q, n₀ ≤ q → (∃ c o, r.program.getD q .empty = .letter c o) →
      ∀ p x, ¬ Record.WOcc Cat K (r.treeBoxed i t kf c) q p x) :
    Record.RunLink Cat K r (r.treeBoxed i t kf c) := by
  have H := treeBoxed_treeBox (Cat := Cat) (K := K) (c := c) hi hkeys hslot hback hread hinj hfk hfr htangle hsrc htgt
    hpair
  have hcont : Record.faceContent (r.treeBoxed i t kf c) r.faces.length = c := by
    unfold Record.faceContent; rw [treeBoxed_getD_box]
  have hnd : ∀ j, j < t.ritems.length → (tItem t j).node < r.program.length := fun j hj =>
    slotOK_ritems_lt t hslot _ (tItem_mem hj)
  have hE' : Record.ExpOK Cat K (r.treeBoxed i t kf c) := ⟨hE.listed, hE.old, hE.typed,
    by unfold Record.Covered; exact hE.cov⟩
  refine Record.RunLink.transfer fun hr => ⟨_, _, _, _, H.tbRunTransferL
    (fun j hj => treeBoxed_lookup_fresh hi hinj hfk hj)
    (fun κ hκ hf => treeBoxed_lookup_old hi hκ hf) hnd hla htr hE' (by rw [hcont]; exact hlm) hw hnodes (codes hr) hn₀
    (hB hr H) hr (fun q hq hl p x => newLetters q hq hl p x)⟩

end Record

end SymPlGH.Paper.Section14Record
