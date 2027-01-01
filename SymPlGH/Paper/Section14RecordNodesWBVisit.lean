module

public import SymPlGH.Paper.Section14RecordNodesWLPStep
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp

/-!
# The nodes written by the host visit of the unshaded bigon (Lemma 14.39 (b))

The host visit changes the trees and the readings without writing to the program; the contents of the faces are
rotated item by item (`Record.rotItemFace`), each rotation writing at most the dual of the node of its item, and the
cups placed write no node. So every node the visit writes is the dual of the node of one item of an old reading, read
against its orientation, or the dual of the node of `Q` (`visitRec_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.rotFace_program (r : Record) (fi p k : ℕ) : (r.rotFace ops fi p k).program = r.program := by
  unfold Record.rotFace
  split
  · rfl
  · simp [Record.setForm, Record.setContent, Record.pushExprs_program]

theorem Record.cupsAt_program (P fi : ℕ) : ∀ (ps : List ℕ) (r : Record), (Record.cupsAt P fi ps r).program = r.program
  | [], _ => rfl
  | pos :: ps, r => by rw [Record.cupsAt, Record.cupsAt_program P fi ps, Record.cupFace_program]

/-- **A rotation by one item** writes at most the dual of its node, when the item reads its node forwards. -/
theorem Record.rotItemFace_nodes (r : Record) (fi : ℕ) (it : Item) {N : ℕ} :
    r.program <+: (r.rotItemFace ops fi it).program ∧
      NodesFrom (r.rotItemFace ops fi it).program N r.program.length (r.rotItemFace ops fi it).program.length
        (fun L => ∃ p, it = .node p false ∧ L = [(p, true)]) := by
  rcases it with ⟨p, _ | _⟩ | a
  · simp only [Record.rotItemFace, Record.rotFace_program, Record.pushWord]
    refine ⟨List.prefix_append _ _, fun q hq hq' _ => ?_⟩
    have : q = r.program.length := by simp at hq'; omega
    subst this
    refine ⟨[(p, true)], .inr ⟨p, [(p, false)], by simp [List.getD_eq_getElem?_getD], .atom p,
      by rw [wlpDualPairs_single]; rfl⟩, p, rfl, rfl⟩
  · simp only [Record.rotItemFace, Record.rotFace_program]
    exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  · simp only [Record.rotItemFace, Record.rotFace_program, Record.pushWord]
    refine ⟨List.prefix_append _ _, nodesFrom_letters _ fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **A rotation by a list of items** writes at most the duals of the nodes of the items read forwards. -/
theorem Record.rotItems_nodes (fi : ℕ) {N : ℕ} :
    ∀ (its : List Item) (r : Record), r.program <+: (Record.rotItems ops fi its r).program ∧
      NodesFrom (Record.rotItems ops fi its r).program N r.program.length (Record.rotItems ops fi its r).program.length
        (fun L => ∃ p, Item.node p false ∈ its ∧ L = [(p, true)])
  | [], r => ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  | it :: its, r => by
    obtain ⟨p₁, n₁⟩ := r.rotItemFace_nodes ops fi it (N := N)
    obtain ⟨p₂, n₂⟩ := Record.rotItems_nodes fi its (r.rotItemFace ops fi it)
    simp only [Record.rotItems]
    refine ⟨p₁.trans p₂, NodesFrom.append ((n₁.mono fun L h => ?_).of_prefix p₂ le_rfl) (n₂.mono fun L h => ?_)⟩
    · obtain ⟨p, rfl, rfl⟩ := h; exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

namespace WBVisitKeys

variable (V : WBVisitKeys)

/-- **The content of one face after the visit** writes at most the duals of the nodes of items of its old reading,
read forwards, and the dual of the node of `Q`. -/
theorem contentStep_nodes (r : Record) (fi : ℕ) (s : Record) {N : ℕ} :
    s.program <+: (V.contentStep r ops fi s).program ∧
      NodesFrom (V.contentStep r ops fi s).program N s.program.length (V.contentStep r ops fi s).program.length
        (fun L => (∃ it ∈ Record.faceReading (r.faces.getD fi ([], [], 0)), ∃ p, r.itemOf it = .node p false ∧
          L = [(p, true)]) ∨ L = [(V.PQ, true)]) := by
  unfold WBVisitKeys.contentStep
  simp only
  set f := r.faces.getD fi ([], [], 0)
  set O := Record.faceReading f
  set its := (O.take (V.shift r (V.faceCups r f) O (Record.faceReading (V.faceAfter r f)))).map r.itemOf
  obtain ⟨p₁, n₁⟩ := Record.rotItems_nodes ops fi its s (N := N)
  have n₁' := n₁.mono (P' := fun L => (∃ it ∈ O, ∃ p, r.itemOf it = .node p false ∧ L = [(p, true)]) ∨
      L = [(V.PQ, true)]) fun L h => by
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨it, hit, e⟩ := List.mem_map.mp hp
    exact .inl ⟨it, List.mem_of_mem_take hit, p, e, rfl⟩
  have hc := Record.cupsAt_program V.PQ fi
    (WBVisitKeys.cupPositions r (V.faceCups r f) (WBVisitKeys.startReading (V.faceCups r f)
      (Record.faceReading (V.faceAfter r f)))) (Record.rotItems ops fi its s)
  split
  · obtain ⟨p₂, n₂⟩ := Record.rotItemFace_nodes ops (Record.cupsAt V.PQ fi
      (WBVisitKeys.cupPositions r (V.faceCups r f) (WBVisitKeys.startReading (V.faceCups r f)
        (Record.faceReading (V.faceAfter r f)))) (Record.rotItems ops fi its s)) fi (.node V.PQ false) (N := N)
    rw [hc] at p₂ n₂
    refine ⟨p₁.trans p₂, NodesFrom.append (n₁'.of_prefix p₂ le_rfl) (n₂.mono fun L h => ?_)⟩
    obtain ⟨p, e, rfl⟩ := h
    cases e
    exact .inr rfl
  · rw [hc]
    exact ⟨p₁, n₁'⟩

/-- **The record after the visit** writes at most the duals of the nodes of items of the old readings, read
forwards, and the dual of the node of `Q`. -/
theorem visitRecord_nodes (r : Record) {N : ℕ} :
    r.program <+: (V.visitRecord r ops).program ∧
      NodesFrom (V.visitRecord r ops).program N r.program.length (V.visitRecord r ops).program.length
        (fun L => (∃ f ∈ r.faces, ∃ it ∈ Record.faceReading f, ∃ p, r.itemOf it = .node p false ∧
          L = [(p, true)]) ∨ L = [(V.PQ, true)]) := by
  unfold WBVisitKeys.visitRecord
  have key : ∀ (l : List ℕ) (s : Record), (∀ fi ∈ l, fi < r.faces.length) →
      s.program <+: (l.foldl (fun s fi => V.contentStep r ops fi s) s).program ∧
      NodesFrom (l.foldl (fun s fi => V.contentStep r ops fi s) s).program N s.program.length
        (l.foldl (fun s fi => V.contentStep r ops fi s) s).program.length
        (fun L => (∃ f ∈ r.faces, ∃ it ∈ Record.faceReading f, ∃ p, r.itemOf it = .node p false ∧
          L = [(p, true)]) ∨ L = [(V.PQ, true)]) := by
    intro l
    induction l with
    | nil => intro s _; exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
    | cons fi l ih =>
      intro s hl
      obtain ⟨p₁, n₁⟩ := V.contentStep_nodes ops r fi s (N := N)
      obtain ⟨p₂, n₂⟩ := ih (V.contentStep r ops fi s) fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons]
      refine ⟨p₁.trans p₂, NodesFrom.append ((n₁.mono fun L h => ?_).of_prefix p₂ le_rfl) n₂⟩
      rcases h with ⟨it, hit, p, e, rfl⟩ | h
      · have hfi := hl fi List.mem_cons_self
        exact .inl ⟨_, List.getD_eq_getElem _ _ hfi ▸ List.getElem_mem hfi, it, hit, p, e, rfl⟩
      · exact .inr h
  exact key (List.range r.faces.length) ⟨r.graph, r.vertexTrees.map (V.vertexTree r),
    r.stretches.map (V.stretchAfter r), r.faces.map (V.faceAfter r), r.program, r.exprs, r.forms, r.q⟩
    (fun fi hfi => List.mem_range.mp hfi)

end WBVisitKeys

/-- **The host visit** writes at most the duals of the nodes of items of the old readings, read forwards, and the dual
of the node of `Q`. -/
theorem visitRec_nodes {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
    (r : Record) (i : ℕ) {N : ℕ} :
    r.program <+: (Record.visitRec ops r i).program ∧
      NodesFrom (Record.visitRec ops r i).program N r.program.length (Record.visitRec ops r i).program.length
        (fun L => (∃ f ∈ r.faces, ∃ it ∈ Record.faceReading f, ∃ p, r.itemOf it = .node p false ∧
          L = [(p, true)]) ∨ L = [((r.wbVisitKeys i).PQ, true)]) := by
  unfold Record.visitRec
  split
  · exact (r.wbVisitKeys i).visitRecord_nodes ops r
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩

end SymPlGH.Paper.Section14Record
