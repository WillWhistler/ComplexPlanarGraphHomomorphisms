module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvReadings

/-!
# The unshaded bigon on records: the inputs of the vacuum step (Theorem 14.10, `The content`)

From the invariants between the stages, the sound forms and the facts at the bigon: the program refers backwards,
the crossing above the leaf is by an earlier node, the disk and the face beyond have stored forms, sound, with bank
wires and generated maps (`vac_inputs`); and the face beyond reads `Y₁ Y₂`, the two parts of `Record.vacSplit`,
on listed letters, which is the target of its content and of the map of its form (`vac_split_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem vac_formOfNode_of {c : ℕ} (h : ∃ g ∈ r.forms, g.node = c) :
    ∃ fm, r.formOfNode c = some fm ∧ fm ∈ r.forms ∧ fm.node = c := by
  obtain ⟨g, hg, hgc⟩ := h
  unfold Record.formOfNode
  cases hf : r.forms.find? (fun fm => decide (fm.node = c)) with
  | none => exact absurd (List.find?_eq_none.mp hf g hg) (by simp [hgc])
  | some fm => exact ⟨fm, rfl, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- The map of a stored form has the target of its node. -/
theorem vac_mapTgt (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {fm : BVForm} (hfm : fm ∈ r.forms) :
    (nodeValue K r fm.map).tgt = (nodeValue K r fm.node).tgt := by
  obtain ⟨src, tgt, h₁, h₂⟩ := hS.formItems fm hfm
  obtain ⟨a, b, e₁, -, t₁, -⟩ := hS.typed fm.node (hF.1 fm hfm).1
  obtain ⟨c, d, e₂, -, t₂, -⟩ := hS.typed fm.map (hF.1 fm hfm).2.1
  rw [h₁] at e₁; rw [h₂] at e₂; cases e₁; cases e₂
  rw [← t₁, ← t₂]

theorem vac_formParts (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {fm : BVForm} (hfm : fm ∈ r.forms) :
    r.FormSoundAt K Kt fm ∧ OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left ∧ K.gen (nodeValue K r fm.map).src
        (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f :=
  ⟨(formsSound_iff K Kt r).mp hF |>.1 fm hfm, fun N hN => (hS.formsInBanks fm hfm).1 N hN,
    fun N hN => (hS.formsInBanks fm hfm).2 N hN, hS.formsGen fm hfm⟩

mutual
theorem RTree.node_lt_of_ritems_vi {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.node_lt_of_ritems_vi cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.node_lt_of_ritems_vi c h.2 it hit
    · exact h.1
  | .readout key k p dd, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.node_lt_of_ritems_vi {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.node_lt_of_ritems_vi t h.1 it hit
    · exact RForest.node_lt_of_ritems_vi rest h.2 it hit
end

theorem vac_item_node_lt (hS : StageInv K letters r) {it : RItem} (hit : it ∈ r.allItems) :
    it.node < r.program.length := by
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
  exact RTree.node_lt_of_ritems_vi t (hS.treesBelow t ht) it hit'

theorem onWord_itemWord (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) {it : RItem}
    (hit : it.node < r.program.length) : MagicBlocks.OnWord letters (r.itemWord it) := by
  have hc : ∀ inv, MagicBlocks.OnWord letters (crossWord r.program it.node inv) := fun inv => by
    unfold crossWord; split
    · exact MapClosure.onWord_dual (hon _ hit)
    · exact hon _ hit
  unfold Record.itemWord
  split
  · exact MapClosure.onWord_dual (hc _)
  · exact hc _
  · exact hon _ hit

theorem onWord_flatMap_itemWord (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {Y : List RItem} (hY : ∀ it ∈ Y, it.node < r.program.length) : MagicBlocks.OnWord letters (Y.flatMap r.itemWord) := by
  intro a ha
  obtain ⟨it, hit, ha⟩ := List.mem_flatMap.mp ha
  exact onWord_itemWord hon (hY it hit) a ha

/-- **The inputs of the vacuum step at the disk and at the face beyond.** -/
theorem vac_inputs (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) :
    VacProg r ∧ (∀ x ∈ r.vacCross i, x.2.1 < r.program.length) ∧
    (∃ fm, r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm ∧ fm ∈ r.forms ∧
      fm.node = (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2) ∧
    (∃ fm₂, r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂ ∧
      fm₂ ∈ r.forms ∧ fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) := by
  have hS := C.stage
  refine ⟨⟨hS.backward, hS.exprsBelow⟩, fun x hx => ?_, vac_formOfNode_of (hF.2 _ ?_), vac_formOfNode_of (hF.2 _ ?_)⟩
  · exact RTree.crossAt_lt (hS.treesBelow _ (wbTreeAt_mem_trees C.root C.roots)) hx
  · rw [List.getD_eq_getElem _ _ C.site.fi_lt]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ C.site.fj_lt]; exact List.getElem_mem _

/-- **The inputs of the vacuum step at the face beyond**: its reading `Y₁ Y₂`. -/
theorem vac_split_inputs (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (M : Letter) {fm₂ : BVForm}
    (hm₂ : fm₂ ∈ r.forms) (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    (∀ it ∈ (r.vacSplit i M).1 ++ (r.vacSplit i M).2, it.node < r.program.length) ∧
    MagicBlocks.OnWord letters ((r.vacSplit i M).1.flatMap r.itemWord) ∧
    MagicBlocks.OnWord letters ((r.vacSplit i M).2.flatMap r.itemWord) ∧
    (nodeValue K r fm₂.node).tgt = (r.vacSplit i M).1.flatMap r.itemWord ++ (r.vacSplit i M).2.flatMap r.itemWord ∧
    (nodeValue K r fm₂.map).tgt = (r.vacSplit i M).1.flatMap r.itemWord ++ (r.vacSplit i M).2.flatMap r.itemWord := by
  have hS := C.stage
  obtain ⟨-, -, -, -, ⟨B, hB₂, hrd, -, -⟩⟩ := vac_readings C M
  have hfj := C.site.fj_lt
  have hmem : r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0) ∈ r.faces := by
    rw [List.getD_eq_getElem _ _ hfj]; exact List.getElem_mem _
  have hY : (r.vacSplit i M).1 ++ (r.vacSplit i M).2 =
      Record.faceReading (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) := by
    rw [hrd, hB₂, List.append_assoc]
  have hYn : ∀ it ∈ (r.vacSplit i M).1 ++ (r.vacSplit i M).2, it.node < r.program.length := fun it hit =>
    vac_item_node_lt hS (vac_mem_allItems_of_face hmem (hY ▸ hit))
  have hv : (nodeValue K r fm₂.node).tgt =
      (r.vacSplit i M).1.flatMap r.itemWord ++ (r.vacSplit i M).2.flatMap r.itemWord := by
    rw [hn₂, hS.contentWord _ hmem, ← hY, List.flatMap_append]
  refine ⟨hYn, onWord_flatMap_itemWord hS.programOn fun it h => hYn it (List.mem_append_left _ h),
    onWord_flatMap_itemWord hS.programOn fun it h => hYn it (List.mem_append_right _ h), hv, ?_⟩
  rw [vac_mapTgt hS hF hm₂, hv]

end SymPlGH.Paper.Section14Record
