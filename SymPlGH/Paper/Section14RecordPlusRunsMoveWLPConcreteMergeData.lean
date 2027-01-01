module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeCounts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassTail

/-!
# The data of the merge of the bigon into the face beyond (Lemma 14.11, proof of Lemma 14.23)

The contents of the bigon and of the face beyond in the record with the emitted vector are the nodes that the move
juxtaposes (`Record.wlpRunBigonNode_eq`, `Record.wlpRunBeyondNode_eq`); a node with its legs has its expansion
(`Record.expAt_of_legs`); the record after the move extends the content of the face beyond
(`wlpStep_wlpExt_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {letters : List ℕ} {Kt : OpenKit}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ}
  {dT : Bool → ℕ → ℕ}

/-- **A node with its legs has its expansion**, the expansion with markers of the node. -/
theorem Record.expAt_of_legs {R : Record} (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hwt : R.WellTyped K) (hcov : R.Covered Cat K) {c : ℕ} {t : List Item} (hl : R.exprLegs K c = some ([], t)) :
    Record.ExpAt Cat K R c (Record.nodeTagged Cat K R c) t := by
  obtain ⟨X, hX⟩ := Record.plusFrom_some hWL hOW hwt hcov hl
  refine ⟨?_, hl⟩
  unfold Record.plusAt Record.nodeTagged
  rw [hX]; rfl

/-- **The content of the bigon in the record with the emitted vector** is the node of the run of the emission. -/
theorem Record.wlpRunBigonNode_eq (r : Record) (d : ℕ) :
    r.wlpRunBigonNode ops cT d = (r.leafRun ops cT d).2.node := by
  unfold Record.wlpRunBigonNode
  split
  · rename_i h
    unfold Record.wlpMovedLen at h
    unfold Record.leafRun
    rw [List.length_eq_zero_iff.mp h]
    rfl
  · rfl

/-- **The content of the face beyond in the record with the emitted vector** is the node of the rotation of the old
content. -/
theorem Record.wlpRunBeyondNode_eq (r : Record) (d : ℕ) :
    r.wlpRunBeyondNode ops cT dT d = (r.wlpCX₁ ops (leafEmission ops cT dT) d).2.node := by
  unfold Record.wlpRunBeyondNode
  split
  · rename_i h
    unfold Record.wlpCX₁
    rw [h, List.map_nil, wlpRotStep_nil]
    show _ = (Record.wlpCρ r d).node
    unfold Record.wlpCρ
    cases hf : r.forms.find? (fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)) with
    | none => rfl
    | some fm => have := List.find?_some hf; simp only [decide_eq_true_eq] at this; simp [this]
  · rfl

/-- **The record after the move extends the content of the face beyond.** -/
theorem wlpStep_wlpExt_content {r R : Record} {d : ℕ} {lk : LeafEmission} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ}
    {th : RForest} (hR : wlpStep ops lk r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    WlpExt (wlpContent ops lk r d U (r.leafNew lk d)).1 R := by
  obtain ⟨-, hp, he⟩ := wlpStep_faces hR hs
  exact ⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨[], by rw [he, List.append_nil]⟩⟩

/-! ## The crossings of a record with distinct keys -/

section Keys

variable {s : Record}

/-- The keys of the crossings of the trees of a record with distinct keys are distinct. -/
theorem crossingItems_keys_nodup (hk : (s.trees.flatMap RTree.keys).Nodup) :
    ((Record.crossingItems s).map Prod.fst).Nodup := by
  unfold Record.crossingItems
  rw [List.map_flatMap]
  exact hk.sublist (flatMap_sublist_of_forall fun t _ => RTree.crossingsKN_keys_sub t)

/-- **A crossing has its orientation.** -/
theorem crossing_inv_lookup {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems s) :
    ∃ v, (Record.crossingInvs s).lookup κ = some v := by
  unfold Record.crossingItems at h
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
  have hk : κ ∈ t.crossingsKI.map Prod.fst := by
    rw [RTree.crossingsKI_map_fst]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
  obtain ⟨⟨κ', v⟩, hv, e⟩ := List.mem_map.mp hk
  simp only at e
  subst e
  have hmem : (κ', v) ∈ Record.crossingInvs s := List.mem_flatMap.mpr ⟨t, ht, hv⟩
  cases hl : (Record.crossingInvs s).lookup κ' with
  | none => exact absurd hl (lookup_ne_none_of_mem hmem)
  | some w => exact ⟨w, rfl⟩

end Keys

/-! ## The nodes written by the strings -/

/-- A list of nodes with no letter. -/
def NoLetterFrom (ws : WordProgram) (n : ℕ) : Prop := ∀ q, n ≤ q → q < ws.length → ∀ c o, ws.getD q .empty ≠ .letter c o

theorem NoLetterFrom.append {ws : WordProgram} {n : ℕ} (h : NoLetterFrom ws n)
    (more : WordProgram) (hm : ∀ x ∈ more, ∀ c o, x ≠ .letter c o) : NoLetterFrom (ws ++ more) n := by
  intro q hq hql c o he
  by_cases hq' : q < ws.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq', ← List.getD_eq_getElem?_getD] at he
    exact h q hq hq' c o he
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)] at he
    have hlt : q - ws.length < more.length := by simp at hql; omega
    rw [List.getElem?_eq_getElem hlt] at he
    exact hm _ (List.getElem_mem hlt) c o he

theorem noLetterFrom_self (ws : WordProgram) : NoLetterFrom ws ws.length := fun q hq hql => by omega

/-- **The strings written for items have no letter nodes.** -/
theorem pushAll_noLetter (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more ∧
    ∀ x ∈ more, ∀ c o, x ≠ .letter c o
  | [] => ⟨[], by simp [pushAll], by simp⟩
  | x :: l => by
    obtain ⟨m, hm, hml⟩ := pushAll_noLetter ws l
    simp only [pushAll]
    rcases x with ⟨q, b⟩
    rcases ha : (pushAll ws l).1 with _ | P <;> cases b <;>
      simp only [pushNodeS, hm] <;>
      first
      | exact ⟨m, rfl, hml⟩
      | exact ⟨m ++ _, by rw [List.append_assoc], by
          intro y hy c o; rcases List.mem_append.mp hy with h | h
          · exact hml y h c o
          · simp at h; rcases h with rfl | rfl <;> simp⟩

theorem wlpRotStep_noLetter (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) :
    ∃ more, (wlpRotStep ops s fm l).1.program = s.program ++ more ∧ ∀ x ∈ more, ∀ c o, x ≠ .letter c o := by
  cases l with
  | nil => exact ⟨[], by simp [wlpRotStep], by simp⟩
  | cons y l =>
    obtain ⟨m, hm, hml⟩ := pushAll_noLetter s.program (wlpDualPairs (y :: l))
    refine ⟨m, ?_, hml⟩
    show (Record.pushExprs _ _).program = _
    rw [Record.pushExprs_program']
    exact hm

/-! ## The legs of records with the same program and expressions -/

/-- **The legs of the markers** of records with the same program and expressions agree. -/
theorem Record.legs_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    Record.markerLeaf Cat r' = Record.markerLeaf Cat r ∧ Record.markerAux Cat K r' = Record.markerAux Cat K r ∧
      Record.runStarts Cat K r' = Record.runStarts Cat K r := by
  have e2 : Record.legWords Cat K r' = Record.legWords Cat K r := by
    funext i j; unfold Record.legWords; rw [hp, he]
  refine ⟨?_, ?_, ?_⟩
  · funext e; unfold Record.markerLeaf Record.legLeaf; rw [hp, he]
  · funext e; unfold Record.markerAux Record.legAux Record.legLetter; rw [e2]
  · funext i j o; unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [e2]

/-! ## Two faces of a record with keyed items -/

/-- **The readings of two faces of a record with keyed items** have no item in common. -/
theorem faces_two_readings_nodup {s : Record} (hk : (s.allItems.map RItem.vacPair).Nodup) {i j : ℕ}
    (hi : i < s.faces.length) (hj : j < s.faces.length) (hij : i ≠ j) :
    ((Record.faceReading (s.faces.getD i ([], [], 0)) ++ Record.faceReading (s.faces.getD j ([], [], 0))).map
      RItem.vacPair).Nodup := by
  rw [Record.allItems_eq, List.map_flatMap, List.nodup_flatMap] at hk
  obtain ⟨hall, hpw⟩ := hk
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  have hpi := (faceReading_perm (s.faces[i])).map RItem.vacPair
  have hpj := (faceReading_perm (s.faces[j])).map RItem.vacPair
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hpi.nodup_iff.mpr (hall _ (List.getElem_mem hi)),
    hpj.nodup_iff.mpr (hall _ (List.getElem_mem hj)), fun a ha b hb hab => ?_⟩
  subst hab
  have ha' := hpi.subset ha
  have hb' := hpj.subset hb
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (List.pairwise_iff_getElem.mp hpw i j hi hj h) ha' hb'
  · exact (List.pairwise_iff_getElem.mp hpw j i hj hi h) hb' ha'

end SymPlGH.Paper.Section14Record
