module

public import SymPlGH.Paper.Section14RecordNodesCertWBCore
public import SymPlGH.Paper.Section14RecordNodesWBMerge

/-!
# The host visit and the merge of the unshaded bigon write every node for consecutive items (Lemma 14.39 (b))

The host visit writes only duals of single nodes, each read by an item of a reading of the record it starts from, or
the node of the crossing on the stem of the deleted `Q` (`visitStage_nodeWritten`). The merge reads the face beyond as
`U S V` (`Record.mg_reading`) and the disk from its start; every node it writes reads the dual of an interval of one
of these, a single far side of `S`, or the root crossing (`mergeStage_nodeWritten`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- An item standing in an entry of a face reads its node in a round. -/
theorem Record.readsNode_of_entry {s : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ s.faces)
    {e : List RItem} (he : e ∈ f.2.1) {it : RItem} (hit : it ∈ e) : s.ReadsNode it.node :=
  ⟨f, hf, it, (infix_faceReading_of_mem he).subset hit, rfl⟩

/-! ## The host visit -/

section Visit

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The host visit writes every node for consecutive items** of the record it starts from, given that, when the
string of `Q` is carried, the node of the crossing on its stem is read in a round of a record of `Ls`. -/
theorem visitStage_nodeWritten
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (v : Record) (i : ℕ) {Ls : List Record} (hv : v ∈ Ls)
    (hQ : v.hasQ i = true → ∃ t ∈ Ls, t.ReadsNode (v.wbVisitKeys i).PQ) :
    StageWritten K Ls v (Record.visitRec ops v i) := by
  by_cases h : v.hasQ i = true
  · obtain ⟨-, hn⟩ := visitRec_nodes (ops := ops) v i (N := v.program.length)
    refine StageWritten.of_nodesFrom hn fun L _ hL => ?_
    rcases hL with ⟨f, hf, it, hit, p, e, rfl⟩ | rfl
    · refine ⟨v, hv, ?_⟩
      have : it.node = p := by
        unfold Record.itemOf at e; split at e <;> (simp only [Item.node.injEq] at e; exact e.1)
      rw [← this]
      exact Record.itemsConsecutive_single hf hit true
    · obtain ⟨t, ht, hr⟩ := hQ h
      exact ⟨t, ht, hr.single true⟩
  · have e : Record.visitRec ops v i = v := by unfold Record.visitRec; simp [h]
    rw [e]
    intro q h₁ h₂; exact absurd h₂ (by omega)

end Visit

/-! ## The merge -/

theorem wbFlattenRevSplit {α : Type} (es : List (List α)) (J : ℕ) :
    es.reverse.flatten = (es.drop (J + 1)).reverse.flatten ++ es.getD J [] ++ (es.take J).reverse.flatten := by
  by_cases hJ : J < es.length
  · have e : es = es.take J ++ es[J] :: es.drop (J + 1) := by
      rw [← List.drop_eq_getElem_cons hJ, List.take_append_drop]
    rw [List.getD_eq_getElem _ _ hJ]
    conv_lhs => rw [e]
    simp only [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_assoc, List.append_nil]
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega), List.take_of_length_le (by omega)]
    simp

theorem wbSplit3 {α : Type} (E T : List α) (n m : ℕ) :
    E ++ T = E.take n ++ ((E.drop n).take m ++ ((E.drop n).drop m ++ T)) := by
  conv_lhs => rw [← List.take_append_drop n E, ← List.take_append_drop m (List.drop n E)]
  simp only [List.append_assoc]

namespace Record

variable (r : Record) (i : ℕ)

/-- **The reading of the face beyond is `U S V`.** -/
theorem mg_reading (vis : Bool) : Record.faceReading (r.mgFB i) = r.mgU i ++ r.mgS i vis ++ r.mgV i vis := by
  unfold Record.faceReading Record.mgU Record.mgS Record.mgV Record.mgEntry
  rw [wbFlattenRevSplit (r.mgFB i).2.1 (r.mgJ i)]
  simp only [List.append_assoc]
  congr 1
  exact wbSplit3 _ _ _ _

theorem mgDiskPre_infix (vis : Bool) : r.mgDiskPre i vis <:+: Record.faceReading (r.mgFD i) := by
  unfold Record.mgDiskPre
  split
  · exact (List.takeWhile_prefix _).isInfix
  · exact List.nil_infix

end Record

section Merge

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The merge with the dead root closed writes every node for consecutive items** of the record it starts from,
given that the node of the root crossing, when it is closed, is read in a round of a record of `Ls`. -/
theorem mergeStage_nodeWritten (ops : KitFormOps K Kt letters bank Gen) (w : Record) (i : ℕ) (vis : Bool)
    {Ls : List Record} (hw : w ∈ Ls) (hroot : ∀ ρ, w.mgRoot i vis = some ρ → ∃ t ∈ Ls, t.ReadsNode ρ.2.1) :
    StageWritten K Ls w (w.mergeCloseRoot ops i vis) := by
  obtain ⟨-, hn⟩ := w.mergeCloseRoot_nodes ops i vis (N := w.program.length) le_rfl
  have hR := w.mg_reading i vis
  refine StageWritten.of_nodesFrom hn fun L hne hL => ?_
  simp only [MergeNodesTgt, Record.itemPair_eq_wlpItemPair] at hL
  rcases hL with (h | h | ⟨it, hit, rfl⟩ | h) | ⟨ρ, hρ, rfl⟩
  · refine ⟨w, hw, Record.itemsConsecutive_getD (k := w.faceIdx (w.graph.mgKz i)) ?_ hne (.inr h)⟩
    show _ <:+: Record.faceReading (w.mgFB i)
    rw [hR]; exact ⟨[], w.mgV i vis, by simp⟩
  · exact ⟨w, hw, Record.itemsConsecutive_getD (k := w.faceIdx i) (w.mgDiskPre_infix i vis) hne (.inr h)⟩
  · refine ⟨w, hw, ?_⟩
    have hm : it ∈ Record.faceReading (w.mgFB i) := by rw [hR]; simp [hit]
    have hf := Record.faces_getD_mem_of_reading (s := w) (k := w.faceIdx (w.graph.mgKz i))
      (List.ne_nil_of_mem hm)
    exact Record.itemsConsecutive_single hf hm true
  · refine ⟨w, hw, Record.itemsConsecutive_getD (k := w.faceIdx (w.graph.mgKz i)) ?_ hne (.inr h)⟩
    show _ <:+: Record.faceReading (w.mgFB i)
    rw [hR]; exact ⟨w.mgU i ++ w.mgS i vis, [], by simp⟩
  · obtain ⟨t, ht, hr⟩ := hroot ρ hρ
    exact ⟨t, ht, hr.single true⟩

end Merge

/-! ## The crossings whose node the stages close against are read -/

/-- Every far side of every crossing of a tree of the record stands in an entry of a reading. -/
def Record.FarSidesRead (s : Record) : Prop :=
  ∀ t ∈ s.rtrees, ∀ c ∈ t.crossT, ∃ f ∈ s.faces, ∃ e ∈ f.2.1, (⟨c.1, some true, c.2.1⟩ : RItem) ∈ e

theorem Record.FarSidesRead.readsNode {s : Record} (h : s.FarSidesRead) {t : RTree} (ht : t ∈ s.rtrees)
    {c : ℕ × ℕ × Bool} (hc : c ∈ t.crossT) : s.ReadsNode c.2.1 := by
  obtain ⟨f, hf, e, he, hm⟩ := h t ht c hc
  exact Record.readsNode_of_entry hf he hm

theorem find_snd_mem_rtrees {s : Record} {x : ℕ} {T : RTree}
    (h : ((s.vertexTrees.find? fun w => decide (w.1 = x)).map Prod.snd) = some T) : T ∈ s.rtrees := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hv))

/-- **The node of the crossing on the stem of the deleted `Q` is read** when far sides are read. -/
theorem Record.visitPQ_readsNode {v : Record} (h : v.FarSidesRead) (i : ℕ) (hQ : v.hasQ i = true) :
    v.ReadsNode (v.wbVisitKeys i).PQ := by
  unfold Record.hasQ at hQ
  unfold Record.wbVisitKeys Record.stemQ
  unfold Record.wbTreeAt at hQ ⊢
  rcases hf : ((v.vertexTrees.find? fun w => decide (w.1 = v.graph.F i)).map Prod.snd) with _ | T
  · simp [hf] at hQ
  · have hT := find_snd_mem_rtrees hf
    simp only [hf, Option.getD_some] at hQ ⊢
    rcases T with cs | ⟨k, p, inv, c⟩ | _ | _
    · rcases cs with _ | ⟨T', rest⟩
      · simp at hQ
      · rcases T' with _ | ⟨k, p, inv, c⟩ | _ | _
        · simp at hQ
        · exact h.readsNode hT (c := (k, p, inv)) (by simp [RTree.crossT, RForest.crossT])
        · simp at hQ
        · simp at hQ
    · exact h.readsNode hT (c := (k, p, inv)) (by simp [RTree.crossT])
    · simp at hQ
    · simp at hQ

/-- **The node of the root crossing is read** when far sides are read. -/
theorem Record.mgRoot_readsNode {w : Record} (h : w.FarSidesRead) (i : ℕ) (vis : Bool) :
    ∀ ρ, w.mgRoot i vis = some ρ → w.ReadsNode ρ.2.1 := by
  intro ρ hρ
  unfold Record.mgRoot at hρ
  split at hρ
  · unfold Record.mgTreeX at hρ
    rcases hf : ((w.vertexTrees.find? fun v => decide (v.1 = i)).map Prod.snd) with _ | T
    · simp [hf, RTree.rootCross?] at hρ
    · rw [hf, Option.getD_some] at hρ
      have hT := find_snd_mem_rtrees hf
      unfold RTree.rootCross? at hρ
      split at hρ
      · next k p inv c =>
        cases hρ
        exact h.readsNode hT (c := (k, p, inv)) (by simp [RTree.crossT])
      · simp at hρ
  · simp at hρ

end SymPlGH.Paper.Section14Record
