module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShared
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent
public import SymPlGH.Paper.Section14RecordMoveShadedTreesRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvCounts

/-!
# The far side of `P` is paid for after the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The first step of the content of the merged face rotates the content of the face beyond by the letters of `U S`,
across a node of the program written for the dual of their string, and that node is a port of the rotation
(`rotSideNode`). It lies above the node of every item of `U S` (`pushAll_reach_items`), and it stays a port through
the later steps, the expressions and the program only growing. So the node of the far side `S` of the crossing of the
deleted `P` lies below a port of the expressions after the merge (`mergeOp_pay`), and with the shape of the trees
(`MergeTreeShape`) a leaf of the old program is shared after the merge exactly when it was shared before
(`sharedLeaf_mergeOp_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The node written for a string of items lies above the node of every item.** -/
theorem pushAll_reach_items {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → ∀ P, (pushAll ws l).1 = some P →
      ∀ x ∈ l, ProgReach (pushAll ws l).2 P x.1
  | [], _, P, hP, _, _ => by simp [pushAll] at hP
  | x :: xs, hl, P, hP, y, hy => by
    obtain ⟨⟨more, hm⟩, hB', hacc, -, -⟩ := pushAll_spec hB xs fun z hz => hl z (List.mem_cons_of_mem _ hz)
    set ws' := (pushAll ws xs).2 with hws'
    have ih : ∀ P', (pushAll ws xs).1 = some P' → ∀ z ∈ xs, ProgReach ws' P' z.1 :=
      fun P' hP' z hz => pushAll_reach_items hB xs (fun w hw => hl w (List.mem_cons_of_mem _ hw)) P' hP' z hz
    simp only [pushAll, Option.some.injEq] at hP ⊢
    rw [← hws'] at hP ⊢
    obtain ⟨p, inv⟩ := x
    cases hacc' : (pushAll ws xs).1 with
    | none =>
      have hxs : xs = [] := pushAll_none_iff ws xs hacc'
      subst hxs
      have hyx : y = (p, inv) := by simpa using hy
      subst hyx
      cases inv with
      | false => simp only [pushNodeS, hacc'] at hP ⊢; subst hP; exact .refl _
      | true => simp only [pushNodeS, hacc'] at hP ⊢; subst hP; exact .dual getD_snoc_self (.refl _)
    | some P' =>
      have hP'l : P' < ws'.length := hacc P' hacc'
      rcases List.mem_cons.mp hy with rfl | hy
      · cases inv with
        | false => simp only [pushNodeS, hacc'] at hP ⊢; subst hP; exact .catL getD_snoc_self (.refl _)
        | true =>
          simp only [pushNodeS, hacc'] at hP ⊢; subst hP
          have hg : (ws' ++ [WordNode.dual p, WordNode.cat ws'.length P']).getD (ws'.length + 1) .empty =
              .cat ws'.length P' := by simp [List.getD_eq_getElem?_getD]
          have hg' : (ws' ++ [WordNode.dual p, WordNode.cat ws'.length P']).getD ws'.length .empty = .dual p := by
            simp [List.getD_eq_getElem?_getD]
          exact .catL hg (.dual hg' (.refl _))
      · have hr := ih P' hacc' y hy
        cases inv with
        | false =>
          simp only [pushNodeS, hacc'] at hP ⊢; subst hP
          exact .catR getD_snoc_self ((progReach_append hB' _ hP'l).mpr hr)
        | true =>
          simp only [pushNodeS, hacc'] at hP ⊢; subst hP
          have hg : (ws' ++ [WordNode.dual p, WordNode.cat ws'.length P']).getD (ws'.length + 1) .empty =
              .cat ws'.length P' := by simp [List.getD_eq_getElem?_getD]
          exact .catR hg ((progReach_append hB' _ hP'l).mpr hr)

section Grow

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

theorem exprs_prefix_rotBy (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) : s.exprs <+: (s.rotBy ops fi l).exprs := by
  unfold Record.rotBy
  split
  · rcases rotFace_exprs_cases ops { s with program := _ } fi _ _ with he | ⟨fm, he⟩
    · rw [he]
    · rw [he]; exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem exprs_prefix_mgJuxt (s : Record) (fB fD : ℕ) : s.exprs <+: (s.mgJuxt ops fB fD).exprs := by
  rcases mgJuxt_cases ops s fB fD with ⟨-, he⟩ | ⟨wl, es, -, he, -⟩
  · rw [he]
  · rw [he]; exact List.prefix_append _ _

theorem exprs_prefix_mgClose (s : Record) (fi pos p : ℕ) (inv : Bool) : s.exprs <+: (s.mgClose fi pos p inv).exprs := by
  rcases mgClose_cases s fi pos p inv with ⟨-, he⟩ | ⟨es, -, he, -⟩
  · rw [he]
  · rw [he]; exact List.prefix_append _ _

/-- **After the first rotation of the content of the merged face, the expressions and the program only grow.** -/
theorem mgContent_after_first (r : Record) (i : ℕ) (vis : Bool) :
    let r₁ := r.rotBy ops (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair)
    r₁.exprs <+: (r.mgContent i vis ops).exprs ∧ M2RotAgree r₁ (r.mgContent i vis ops) := by
  intro r₁
  unfold Record.mgContent
  simp only
  have e2 := exprs_prefix_rotBy ops r₁ (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
  have a2 := rotBy_agree ops r₁ (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
  set r₂ := r₁.rotBy ops (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
  have e3 := (e2.trans (exprs_prefix_mgJuxt ops r₂ (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)))
  have a3 := a2.trans (mgJuxt_agree ops r₂ (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i))
  set r₃ := r₂.mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)
  split
  · exact ⟨(e3.trans (exprs_prefix_mgClose _ _ _ _ _)).trans (exprs_prefix_rotBy ops _ _ _),
      (a3.trans (mgClose_agree _ _ _ _ _)).trans (rotBy_agree ops _ _ _)⟩
  · exact ⟨e3.trans (exprs_prefix_rotBy ops _ _ _), a3.trans (rotBy_agree ops _ _ _)⟩

/-- **The node of the far side of the crossing of `P` lies below a port of the expressions after the merge**, the
content of the face beyond having a stored form. -/
theorem mergeOp_pay {letters' : List ℕ} {r : Record} (hI : StageInv K letters' r) (i : ℕ) (vis : Bool)
    {fm : BVForm} (hform : r.formOfNode (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some fm) :
    ∀ it ∈ r.mgS i vis, ∃ p₀ ∈ (r.mergeOp i vis ops).exprs.flatMap ENode.portRoots,
      ProgReach (r.mergeOp i vis ops).program p₀ it.node := by
  intro it hit
  set l₁ := (r.mgU i ++ r.mgS i vis).map r.itemPair with hl₁
  have hitems : ∀ x ∈ l₁, x.1 < r.program.length := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have : y ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis := by simp only [List.mem_append] at hy ⊢; tauto
    rw [← Record.faceReading_mgFB] at this
    exact allItems_node_lt_mg hI y (mem_allItems_of_faceReading this)
  have hdl : ∀ x ∈ Record.dualPairs l₁, x.1 < r.program.length := by
    intro x hx
    unfold Record.dualPairs at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hitems y (List.mem_reverse.mp hy)
  have hne : Record.dualPairs l₁ ≠ [] := by
    intro h
    have h' : l₁ = [] := by simpa [Record.dualPairs] using h
    rw [hl₁] at h'
    simp only [List.map_eq_nil_iff, List.append_eq_nil_iff] at h'
    rw [h'.2] at hit; cases hit
  obtain ⟨P, hP⟩ := pushAll_some r.program hne
  obtain ⟨⟨more, hm⟩, hBw, hPl, -, -⟩ := pushAll_spec hI.backward (Record.dualPairs l₁) hdl
  set ws := (pushAll r.program (Record.dualPairs l₁)).2 with hws
  have hpush : pushAll r.program (Record.dualPairs l₁) = (some P, ws) := by
    rw [hws, ← hP]
  have hreach : ProgReach ws P it.node := by
    have hx : (it.node, !(r.itemPair it).2) ∈ Record.dualPairs l₁ := by
      unfold Record.dualPairs
      exact List.mem_map.mpr ⟨r.itemPair it, List.mem_reverse.mpr (List.mem_map.mpr ⟨it, by simp [hit], rfl⟩), rfl⟩
    exact pushAll_reach_items hI.backward _ hdl P hP _ hx
  -- the first rotation writes the port `P`
  set t : Record := { r with program := ws } with ht
  have hr₁ : r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁ =
      t.rotFace ops (r.faceIdx (r.graph.mgKz i)) P (itemsString r.program l₁).length := by
    unfold Record.rotBy; rw [hpush]
  have hform' : t.formOfNode (t.contentOf (r.faceIdx (r.graph.mgKz i))) = some fm := hform
  have he₁ : (t.rotFace ops (r.faceIdx (r.graph.mgKz i)) P (itemsString r.program l₁).length).exprs =
      r.exprs ++ rotateNodes ops t fm P (itemsString r.program l₁).length := by
    unfold Record.rotFace; rw [hform']
    simp only [Record.setForm, Record.setContent, Record.pushExprs_exprs]
    rfl
  have hPport : P ∈ (r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁).exprs.flatMap ENode.portRoots := by
    rw [hr₁, he₁, List.flatMap_append]
    refine List.mem_append_right _ ?_
    unfold rotateNodes
    cases fm.right <;> simp [rotSideNode, ENode.portRoots]
  have hprog₁ : (r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁).program = ws := by
    rw [hr₁]; exact rotFace_program ops _ _ _ _
  obtain ⟨hpre, hagree⟩ := mgContent_after_first ops r i vis
  obtain ⟨more', hm'⟩ := hagree.program
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨es, hes⟩ := hpre
    show P ∈ (r.mgContent i vis ops).exprs.flatMap ENode.portRoots
    rw [← hes, List.flatMap_append]; exact List.mem_append_left _ hPport
  · show ProgReach (r.mgContent i vis ops).program P it.node
    rw [hm', hprog₁]
    exact (progReach_append hBw more' (hPl P hP)).mpr hreach

end Grow

/-! ## The shared leaves, from the shapes of the merge -/

theorem mg_hQ {r : Record} {i : ℕ} {vis : Bool} (hT : MergeTreeShape r i vis) :
    ∀ v ∈ r.vertexTrees, v.1 ≠ i → v.1 = r.graph.F i → v.2.pKey false (r.mgKbN i) = none := by
  intro v hv _ hvF
  obtain ⟨body, rest, hw, hb⟩ := hT.treeY v hv hvF
  rw [hw]
  rcases hb with rfl | rfl <;> rfl

section Shared

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {Kt : SymPlGH.Decision.Even.Open.OpenKit}
  {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **A leaf of the old program is shared after the merge exactly when it was shared before**, at a record of the
stage with sound forms, the shapes of the two faces and of the two trees of the merge. -/
theorem sharedLeaf_mergeOp_shape {letters' : List ℕ} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {r : Record}
    {i : ℕ} {vis : Bool} (hI : StageInv K letters' r) (hF : r.FormsSound K Kt') (hM : MergeContentShape r i vis)
    (hT : MergeTreeShape r i vis) {q : ℕ} (hq : q < r.program.length) :
    Record.SharedLeaf K (r.mergeOp i vis ops) q ↔ Record.SharedLeaf K r q := by
  obtain ⟨fm, hfr⟩ := faceRot_of_stage (Kt := Kt') hI hF hM.fB_lt
  exact sharedLeaf_mergeOp K ops r i vis hI hM hT.dropped hT.roots_nodup (mg_hQ hT)
    (mergeOp_pay ops hI i vis hfr.form) hq

end Shared

end SymPlGH.Paper.Section14Record
