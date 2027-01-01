module

public import SymPlGH.Paper.Section14RecordMoveWLPContentSteps
public import SymPlGH.Paper.Section14RecordMoveWLPRecFacts
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondLegs

/-!
# Facts of the faces of a record between the stages (Lemma 14.11)

The content of a face is a node of the expressions (`content_lt_wlp`) whose string has as many letters as the legs of its
reading (`content_tgt_length_wlp`); the strings of a list of items have as many letters as its legs
(`itemsString_length_legs`, `itemsLetters_eq_legs`); the items of a face are keyed (`face_keySide_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r : Record}

theorem exprLegs_none_of_ge {i : ℕ} (hi : r.exprs.length ≤ i) : r.exprLegs K i = none := by
  unfold Record.exprLegs
  rw [legsFrom_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_foldApp]; exact hi)]
  rfl

/-- **The content of a face is a node of the expressions.** -/
theorem content_lt_wlp (hc : r.ContentItems K) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    f.2.2 < r.exprs.length := by
  obtain ⟨its, h, -⟩ := hc f hf
  by_contra hn
  rw [exprLegs_none_of_ge (by omega)] at h
  exact absurd h (by simp)

theorem readingLegs_length_wlp (ws : WordProgram) (nm : Naming) :
    ∀ l : List RItem, (readingLegs ws nm l).length = itemsLetters ws l
  | [] => rfl
  | it :: l => by
    rw [show it :: l = [it] ++ l from rfl, readingLegs_app, List.length_append, readingLegs_length_wlp ws nm l]
    simp [readingLegs, RItem.legs, itemsLetters, length_names]

theorem itemsLetters_eq_legs (ws : WordProgram) (nm : Naming) (l : List RItem) :
    itemsLetters ws l = (readingLegs ws nm l).length := (readingLegs_length_wlp ws nm l).symm

/-- The string of the items of a list of items, each through the passage of its side, has as many letters as its
legs. -/
theorem itemsString_length_legs (ws : WordProgram) (nm : Naming) :
    ∀ l : List RItem, (itemsString ws (l.map r.wlpItemPair)).length = (readingLegs ws nm l).length
  | [] => rfl
  | it :: l => by
    rw [show it :: l = [it] ++ l from rfl, readingLegs_app, List.length_append,
      ← itemsString_length_legs ws nm l]
    simp [itemsString, readingLegs, RItem.legs, length_names, length_crossWord, Record.wlpItemPair]

/-- **The string of the content of a face** has as many letters as the legs of its reading. -/
theorem content_tgt_length_wlp (hw : r.WellTyped K) (hc : r.ContentItems K) (nm : Naming)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    (nodeValue K r f.2.2).tgt.length = (readingLegs r.program nm (Record.faceReading f)).length := by
  obtain ⟨its, h, hfa⟩ := hc f hf
  obtain ⟨src, tgt, h', -, htgt, -⟩ := hw f.2.2 (content_lt_wlp hc hf)
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨-, rfl⟩ := h'
  rw [← htgt, readingLegs_length_wlp]
  clear h htgt
  generalize Record.faceReading f = rd at hfa ⊢
  induction hfa with
  | nil => rfl
  | cons hit _ ih =>
    simp only [List.flatten_cons, itemsWord, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]
    simp only [itemsLetters, List.map_cons, List.sum_cons]
    rw [← hit]
    rfl

/-- **The items of a face are keyed.** -/
theorem face_keySide_nodup (hk : r.ItemsKeyed) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    (f.2.1.flatten.map RItem.keySide).Nodup := by
  have h := hk.1
  have hsub : List.Sublist f.2.1.flatten r.allItems := by
    unfold Record.allItems
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hf
    rw [hl, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  exact (h.sublist (hsub.map _))

theorem readingLegs_sub (ws : WordProgram) (nm : Naming) {l its : List RItem} (h : ∀ it ∈ l, it ∈ its) {x : ℕ}
    (hx : x ∈ readingLegs ws nm l) : x ∈ readingLegs ws nm its := by
  obtain ⟨it, hit, hx'⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨it, h it hit, hx'⟩

/-- The length of the legs of a list of items does not depend on the naming. -/
theorem readingLegs_length_naming (ws : WordProgram) (nm nm' : Naming) (l : List RItem) :
    (readingLegs ws nm l).length = (readingLegs ws nm' l).length := by
  rw [readingLegs_length_wlp, readingLegs_length_wlp]

/-- **The entry of `P_z` in the face beyond**: the items of its stretch, the far side of `U`, the rest. -/
theorem beyond_entry_shape (hnd : (r.faces.flatMap Prod.fst).Nodup) (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length)
    (hES : r.EntriesStart) {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hk : r.graph.leafKi d ∈ f.1) :
    ∃ (hi : f.1.idxOf (r.graph.leafKi d) < f.2.1.length) (rest : List RItem),
      f.2.1[f.1.idxOf (r.graph.leafKi d)] = r.stretchItems (r.graph.R (r.graph.leafKi d)) ++ leafFar U ++ rest := by
  have hfw := faceWith_eq hnd hf hk
  obtain ⟨e₀, rest, he, hdrop⟩ := hF.farItem
  rw [hfw] at he
  have hi₁ : f.1.idxOf (r.graph.leafKi d) < f.1.length := List.idxOf_lt_length_iff.mpr hk
  have hi : f.1.idxOf (r.graph.leafKi d) < f.2.1.length := by rw [hlen f hf]; exact hi₁
  have he' : f.2.1[f.1.idxOf (r.graph.leafKi d)] = e₀ := by
    have := List.getElem?_eq_getElem hi
    simp only [Record.leafIdx, hfw] at he
    rw [he] at this; exact (Option.some.inj this).symm
  have hmem : (r.graph.leafKi d, e₀) ∈ f.1.zip f.2.1 := by
    rw [List.mem_iff_getElem]
    refine ⟨f.1.idxOf (r.graph.leafKi d), by rw [List.length_zip]; omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_idxOf hi₁, he']
  have hpre := hES f hf _ hmem
  refine ⟨hi, rest, ?_⟩
  rw [he']
  obtain ⟨t, ht⟩ := hpre
  change r.stretchItems (r.graph.right.getD (r.graph.leafKi d) 0) ++ t = e₀ at ht
  have hS : r.stretchItems (r.graph.right.getD (r.graph.leafKi d) 0) = r.stretchItems (r.graph.R (r.graph.leafKi d)) := rfl
  rw [hS] at ht
  rw [← ht, List.append_assoc]
  congr 1
  rw [← ht, Record.leafMF, List.drop_left] at hdrop
  exact hdrop

/-- **The reading of the face beyond**: the items before the far side of `U`, the far side, the items after it. -/
theorem faceReading_beyond_split {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {f : List ℕ × List (List RItem) × ℕ}
    (hfw : r.faceWith (r.graph.leafKi d) = f) (hi : f.1.idxOf (r.graph.leafKi d) < f.2.1.length)
    {rest : List RItem}
    (hX : f.2.1[f.1.idxOf (r.graph.leafKi d)] = r.stretchItems (r.graph.R (r.graph.leafKi d)) ++ leafFar U ++ rest) :
    Record.faceReading f = r.wlpPre d ++ leafFar U ++ r.wlpSuf d U := by
  set i := f.1.idxOf (r.graph.leafKi d)
  set S := r.stretchItems (r.graph.R (r.graph.leafKi d))
  have hsplit : f.2.1 = f.2.1.take i ++ f.2.1[i] :: f.2.1.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i f.2.1]
    rw [List.drop_eq_getElem_cons hi]
  have hgetD : f.2.1.getD i [] = S ++ leafFar U ++ rest := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hX]
  have hrest : ((S ++ leafFar U ++ rest).drop S.length).drop (wlpUSide U) = rest := by
    rw [List.append_assoc, List.drop_left]
    rcases U with _ | u <;> simp [leafFar, wlpUSide]
  unfold Record.wlpPre Record.wlpSuf
  rw [hfw, hgetD, hrest]
  unfold Record.faceReading
  conv_lhs => rw [hsplit]
  rw [hX]
  simp only [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rfl

/-- The legs of old items do not change when nodes are appended to the program. -/
theorem readingLegs_progExt (ws more : WordProgram) (nm : Naming) :
    ∀ l : List RItem, (∀ it ∈ l, it.node < ws.length) → readingLegs (ws ++ more) nm l = readingLegs ws nm l
  | [], _ => rfl
  | it :: l, h => by
    rw [show it :: l = [it] ++ l from rfl, readingLegs_app, readingLegs_app,
      readingLegs_progExt ws more nm l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    congr 1
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact RItem.legs_append ws more nm nm it (h it List.mem_cons_self) fun _ _ => rfl

mutual
theorem RTree.key_of_ritems : ∀ (t : RTree) (it : RItem), it ∈ t.ritems → it.key ∈ t.keys
  | .equality cs, it, h => RForest.key_of_ritems cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    simp only [RTree.keys, List.mem_cons]
    rcases h with rfl | h | rfl
    · exact Or.inl rfl
    · exact Or.inr (RTree.key_of_ritems c it h)
    · exact Or.inl rfl
  | .readout key k p dd, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.key_of_ritems : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems → it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact Or.inl (RTree.key_of_ritems t it h)
    · exact Or.inr (RForest.key_of_ritems rest it h)
end

end SymPlGH.Paper.Section14Record
