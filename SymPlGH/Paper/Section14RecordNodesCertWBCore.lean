module

public import SymPlGH.Paper.Section14RecordWiringNodesItems

/-!
# Nodes read in a round of a stage record (Lemma 14.39 (b))

Every list a node reads is nonempty (`WReads.ne_nil`). A nonempty list whose items, or whose dual, stand as an interval
of the reading of a face of a record, each read as its node with its orientation, is consecutive in a round of the
record (`Record.itemsConsecutive_getD`); a single node is consecutive in a round as soon as an item of a reading reads
it, whatever its orientation (`Record.itemsConsecutive_single`). A stage of a move writes every node for consecutive
items when every node it writes is (`StageWritten`), and this follows from what its nodes read
(`StageWritten.of_nodesFrom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem WReads.ne_nil {ws : WordProgram} {N q : ℕ} {L : List (ℕ × Bool)} (h : WReads ws N q L) : L ≠ [] := by
  induction h with
  | atom q => simp
  | cat _ _ _ _ iha _ => simp [iha]
  | dual _ _ _ iha => simpa [wlpDualPairs] using iha

theorem WUnfolds.ne_nil {ws : WordProgram} {N q : ℕ} {L : List (ℕ × Bool)} (h : WUnfolds ws N q L) : L ≠ [] := by
  rcases h with ⟨a, b, La, Lb, -, ha, -, rfl⟩ | ⟨a, La, -, ha, rfl⟩
  · simp [ha.ne_nil]
  · simpa [wlpDualPairs] using ha.ne_nil

theorem Record.faces_getD_mem_of_reading {s : Record} {k : ℕ}
    (h : Record.faceReading (s.faces.getD k ([], [], 0)) ≠ []) : s.faces.getD k ([], [], 0) ∈ s.faces := by
  by_cases hk : k < s.faces.length
  · rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  · exfalso; apply h
    rw [List.getD_eq_default _ _ (by omega)]; rfl

/-- **A nonempty interval of the reading of a face, read as nodes, is consecutive in a round.** -/
theorem Record.itemsConsecutive_getD {s : Record} {k : ℕ} {g : List RItem}
    (hg : g <:+: Record.faceReading (s.faces.getD k ([], [], 0))) {L : List (ℕ × Bool)} (hne : L ≠ [])
    (hL : L <:+: g.map s.wlpItemPair ∨ wlpDualPairs L <:+: g.map s.wlpItemPair) : s.ItemsConsecutive L := by
  have hgne : g ≠ [] := by
    rintro rfl
    rcases hL with h | h
    · exact hne (List.eq_nil_of_infix_nil h)
    · have := List.eq_nil_of_infix_nil h; simp [wlpDualPairs] at this; exact hne this
  have hr : Record.faceReading (s.faces.getD k ([], [], 0)) ≠ [] := by
    intro h; rw [h] at hg; exact hgne (List.eq_nil_of_infix_nil hg)
  exact Record.itemsConsecutive_of_infix (Record.faces_getD_mem_of_reading hr) hg hL

/-- **A single node read by an item of a reading is consecutive in a round**, in either orientation. -/
theorem Record.itemsConsecutive_single {s : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ s.faces)
    {it : RItem} (hit : it ∈ Record.faceReading f) (b : Bool) : s.ItemsConsecutive [(it.node, b)] := by
  have hinf : [it] <:+: Record.faceReading f := by
    obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hit
    exact ⟨l₁, l₂, by rw [e]; simp⟩
  refine Record.itemsConsecutive_of_infix hf hinf ?_
  simp only [List.map_cons, List.map_nil]
  have e : s.wlpItemPair it = (it.node, (s.wlpItemPair it).2) := rfl
  rw [e]
  rcases Bool.eq_or_eq_not b (s.wlpItemPair it).2 with h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [wlpDualPairs_single, h, Bool.not_not])

/-- A single node read by an item of a reading of some face of the record. -/
def Record.ReadsNode (s : Record) (p : ℕ) : Prop := ∃ f ∈ s.faces, ∃ it ∈ Record.faceReading f, it.node = p

theorem Record.ReadsNode.single {s : Record} {p : ℕ} (h : s.ReadsNode p) (b : Bool) :
    s.ItemsConsecutive [(p, b)] := by
  obtain ⟨f, hf, it, hit, rfl⟩ := h
  exact Record.itemsConsecutive_single hf hit b

/-- **A stage from `s` to `s'` writes every node for consecutive items** of a record of `Ls`. -/
def StageWritten (K : RecordKit) (Ls : List Record) (s s' : Record) : Prop :=
  ∀ q, s.program.length ≤ q → q < s'.program.length → IsCatOrDual s'.program q →
    NodeWrittenFor K Ls s'.program s.program.length q

/-- **From what the nodes of a stage read**: when every list that a node written reads (nonempty) is consecutive in a
round of a record of `Ls`, the stage writes every node for consecutive items. -/
theorem StageWritten.of_nodesFrom {K : RecordKit} {Ls : List Record} {s s' : Record}
    {P : List (ℕ × Bool) → Prop}
    (h : NodesFrom s'.program s.program.length s.program.length s'.program.length P)
    (hP : ∀ L, L ≠ [] → P L → ∃ t ∈ Ls, t.ItemsConsecutive L) : StageWritten K Ls s s' := by
  intro q h₁ h₂ h₃
  obtain ⟨L, hU, hL⟩ := h q h₁ h₂ h₃
  obtain ⟨t, ht, hc⟩ := hP L hU.ne_nil hL
  exact .inl ⟨L, hU, .inl ⟨t, ht, .inl hc⟩⟩

/-- **Stages compose**: two stages, the second from a later bound, in a longer program. -/
theorem StageWritten.trans {K : RecordKit} {Ls : List Record} {s s' s'' : Record} (hp : s'.program <+: s''.program)
    (hle : s.program.length ≤ s'.program.length) (h₁ : StageWritten K Ls s s') (h₂ : StageWritten K Ls s' s'') :
    StageWritten K Ls s s'' := by
  intro q hq hq' hcd
  by_cases hlt : q < s'.program.length
  · exact (h₁ q hq hlt (hcd.of_prefix hp hlt)).mono (List.Sublist.refl _) hp le_rfl
  · exact (h₂ q (by omega) hq' hcd).mono (List.Sublist.refl _) (List.prefix_refl _) hle

/-- **More records, a later program, an earlier bound.** -/
theorem StageWritten.mono {K : RecordKit} {Ls Ls' : List Record} {s s' : Record} (hL : Ls.Sublist Ls')
    (h : StageWritten K Ls s s') : StageWritten K Ls' s s' := fun q h₁ h₂ h₃ =>
  (h q h₁ h₂ h₃).mono hL (List.prefix_refl _) le_rfl

end SymPlGH.Paper.Section14Record
