module

public import SymPlGH.Paper.Section14RecordMoveSizeLeafSteps
public import SymPlGH.Paper.Section14RecordMoveSizeNorm
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensCoreMain

/-!
# The numbers written by the move at an unshaded doubled leaf (proof of Lemma 14.23)

The move for the term at an unshaded doubled leaf (`wlpStep`):

* writes the remaining graph `leafGraph`, whose five lists have one entry for each dart (`leafGraph_width`) and whose
  entries are entries of the old dart code or ranks below them (`leafGraph_le`);
* keeps the old trees, but the tree of the hub, which becomes `hubAfter` of its further legs and the readout of (B2)
  (`wlpStep_trees_mem`, `hubAfter_payload`), with at most seven more tokens of trees (`wlpStep_treesCode`); the
  stretches dropped by `wlpDead` keep these bounds (`wlpDead_trees_mem`, `wlpDead_treesCode`);
* has at most as many faces and one form more (`wlpStep_faces_length`, `wlpStep_forms_length`), and its program and
  expressions are those of the content of the face beyond (`wlpStep_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The dart code -/

theorem getD_le_of_forall {l : List ℕ} {Y : ℕ} (h : ∀ x ∈ l, x ≤ Y) (i : ℕ) : l.getD i 0 ≤ Y := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : l[i]? with _ | x
  · simp
  · simpa using h x (List.mem_of_getElem? e)

theorem DartCode.leafGraph_width (c : DartCode) (d : ℕ) : (c.leafGraph d).width = 5 * (c.leafGraph d).count := by
  simp [DartCode.leafGraph, DartCode.restrict, DartCode.width]; omega

theorem DartCode.leafGraph_le (c : DartCode) (d : ℕ) {Y : ℕ} (hl : ∀ x ∈ c.left, x ≤ Y) (hr : ∀ x ∈ c.right, x ≤ Y)
    (hn : ∀ x ∈ c.cornerNames, x ≤ Y) :
    (∀ x ∈ (c.leafGraph d).left, x ≤ Y) ∧ (∀ x ∈ (c.leafGraph d).right, x ≤ Y) ∧
      ∀ x ∈ (c.leafGraph d).cornerNames, x ≤ Y := by
  have hL : ∀ i, c.L i ≤ Y := getD_le_of_forall hl
  have hR : ∀ i, c.R i ≤ Y := getD_le_of_forall hr
  have hN : ∀ i, c.cornerNames.getD i 0 ≤ Y := getD_le_of_forall hn
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [DartCode.leafGraph, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    refine (rankBelow_le _ _).trans ?_
    unfold DartCode.leafLeft; split <;> exact hL _
  · simp only [DartCode.leafGraph, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (rankBelow_le _ _).trans (hR _)
  · simp only [DartCode.leafGraph, DartCode.restrict] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hN i
    · exact hN _

/-! ## The trees -/

theorem hubSplit_payload {P : ℕ} {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) (ht : t.Payload P) : th.Payload P ∧ th.code.length + 2 ≤ t.code.length := by
  unfold hubSplit at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨-, -, rfl⟩ := h
    exact ⟨ht.2, by simp [RTree.code, RForest.code]⟩
  · obtain ⟨-, -, rfl⟩ := h
    exact ⟨ht.2, by simp [RTree.code, RForest.code]⟩
  · obtain ⟨-, -, rfl⟩ := h
    exact ⟨trivial, by simp [RTree.code, RForest.code]⟩
  · obtain ⟨-, -, rfl⟩ := h
    exact ⟨trivial, by simp [RTree.code, RForest.code]⟩

theorem hubAfter_payload {P : ℕ} (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) (hth : th.Payload P)
    (hro : ∀ x ∈ ro, x.1 ≤ P ∧ x.2.1 ≤ P ∧ x.2.2 ≤ P) : (hubAfter ro th).Payload P := by
  rcases ro with _ | ⟨key, k, p⟩
  · rcases th with _ | ⟨t, _ | ⟨u, rest⟩⟩
    · exact trivial
    · exact hth.1
    · exact hth
  · obtain ⟨h₁, h₂, h₃⟩ := hro _ rfl
    rcases th with _ | ⟨t, rest⟩
    · exact ⟨h₁, h₂, h₃, Nat.zero_le _⟩
    · exact ⟨⟨h₁, h₂, h₃, Nat.zero_le _⟩, hth⟩

theorem hubAfter_code_length_le (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).code.length ≤ th.code.length + 7 := by
  rcases ro with _ | ⟨key, k, p⟩
  · rcases th with _ | ⟨t, _ | ⟨u, rest⟩⟩ <;> simp [hubAfter, RTree.code, RForest.code]
  · rcases th with _ | ⟨t, rest⟩ <;> simp [hubAfter, RTree.code, RForest.code]

theorem vertexTreeAt_mem_rtrees (r : Record) (i : ℕ) : r.vertexTreeAt i ∈ r.rtrees ∨ r.vertexTreeAt i = .equality .nil := by
  unfold Record.vertexTreeAt
  rcases h : r.vertexTrees.lookup i with _ | t
  · exact .inr rfl
  · exact .inl (List.mem_append_left _ (List.mem_map.2 ⟨(i, t), mem_of_lookup_eq_some h, rfl⟩))

theorem stretchAt_mem_rtrees (r : Record) (i : ℕ) {t : Bool × RTree} (h : t ∈ r.stretchAt i) : t.2 ∈ r.rtrees := by
  unfold Record.stretchAt at h
  rcases e : r.stretches.lookup i with _ | ss
  · rw [e] at h; simp at h
  · rw [e, Option.getD_some] at h
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(i, ss), mem_of_lookup_eq_some e, List.mem_map_of_mem h⟩)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The trees after the move**: the new tree of the hub, the old trees and empty equality tensors. -/
theorem wlpStep_trees_mem (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    ∀ t ∈ r'.rtrees, t = hubAfter (r.leafReadout lk d) th ∨ t ∈ r.rtrees ∨ t = .equality .nil := by
  intro t ht
  rw [wlpStep_rtrees h hs, leafStretches_trees] at ht
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨v, ⟨hv, -⟩, rfl⟩ | ⟨u, ⟨i, -, hu⟩, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl (List.mem_append_left _ (List.mem_map_of_mem hv)))
  · split at hu
    · rcases List.mem_append.1 hu with hu | hu
      · exact .inr (.inl (stretchAt_mem_rtrees r _ hu))
      · unfold Record.leafInterval at hu
        rcases List.mem_append.1 hu with hu | hu
        · exact .inr (.inl (stretchAt_mem_rtrees r _ hu))
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact .inr (vertexTreeAt_mem_rtrees r d)
          · exact .inr (.inl (stretchAt_mem_rtrees r _ hu))
    · exact .inr (.inl (stretchAt_mem_rtrees r _ hu))

theorem treesCode_perm {l l' : List RTree} (h : l.Perm l') : treesCode l = treesCode l' :=
  (h.map _).sum_eq

/-- **The tokens of the trees after the move** grow by at most seven. -/
theorem wlpStep_treesCode (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    treesCode r'.trees ≤ treesCode r.trees + 7 := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hp := hS.trees.perm hI h hs
  have e₁ : r'.trees = r'.rtrees := rfl
  have e₂ : r.trees = r.rtrees := rfl
  rw [e₁, e₂, treesCode_perm hp, wlpStep_rtrees h hs, treesCode_cons, treesCode_cons]
  have := hubAfter_code_length_le (r.leafReadout lk d) th
  have := (hubSplit_payload hs (payload_of_code _ fun y hy => le_foldr_max_nat hy)).2
  omega

/-- **The trees after the move with the stretches of a dead leaf dropped** are trees after the move. -/
theorem wlpDead_trees (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    (∀ t ∈ (wlpDead r d r').rtrees, t ∈ r'.rtrees) ∧ treesCode (wlpDead r d r').trees ≤ treesCode r'.trees := by
  by_cases hnil : r.vertexTreeAt d = .equality .nil
  · obtain ⟨l₁, l₂, e₁, e₂⟩ := wlpStep_rtrees_split h hS hnil
    have f₁ : (wlpDead r d r').trees = l₁ ++ l₂ := e₂
    have f₂ : r'.trees = l₁ ++ .equality .nil :: l₂ := e₁
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [e₂] at ht; rw [e₁]
      rcases List.mem_append.1 ht with ht | ht
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
    · rw [f₁, f₂]; simp [treesCode]
  · rw [wlpDead_live hnil]
    exact ⟨fun t ht => ht, le_rfl⟩

/-! ## The faces, the forms and the content -/

/-- **The move writes the program and the expressions of the content of the face beyond.** -/
theorem wlpStep_content (h : wlpStep ops lk r d = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      r'.program = (wlpContent ops lk r d U ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++
        readoutItems (r.leafReadout lk d))).1.program ∧
      r'.exprs = (wlpContent ops lk r d U ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++
        readoutItems (r.leafReadout lk d))).1.exprs ∧
      r'.faces.length ≤ r.faces.length ∧ r'.forms.length ≤ r.forms.length + 1 ∧ r'.q = r.q ∧
      r'.graph = r.graph.leafGraph d := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    refine ⟨U, cz, th, rfl, rfl, rfl, List.length_filterMap_le _ _, ?_, rfl, rfl⟩
    simp only [List.length_append, List.length_singleton]
    have := List.length_filter_le (fun h : BVForm => !(decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2) ||
      decide (h.node = (r.faceWith d).2.2))) r.forms
    omega

end SymPlGH.Paper.Section14Record
