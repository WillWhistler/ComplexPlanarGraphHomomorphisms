module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteNodes
public import SymPlGH.Paper.Section14RecordPlusRunsLinks

/-!
# The rotations along the move for one term at an unshaded doubled leaf (Lemma 14.11, Lemma 14.40)

Along the records of the move for one term (`Section14RecordPlusRunsMoveWLPConcreteTrack`) the content of the bigon
is rotated to its aligned form (`Record.wlpTrackAlign_link`): a content rotated in its face, which keeps the runs of
the diagram and the facts of the row (`Record.rotWrap_link`). A record has the same diagram as itself
(`Record.sameDiagram_self`), so a rotation by no items is a link as well.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **A record has the same diagram as itself.** -/
theorem Record.sameDiagram_self (r : Record) : Record.SameDiagram Cat K r r :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ h => h⟩

/-- The stored form of the content of a face has that content as its node. -/
theorem Record.bigonForm_node (r : Record) (d : ℕ) : (r.bigonForm d).node = (r.faceWith d).2.2 := by
  unfold Record.bigonForm
  cases h : r.forms.find? (fun h => decide (h.node = (r.faceWith d).2.2)) with
  | none => rfl
  | some fm => simpa using List.find?_some h

theorem Record.wlpFormBeyond_node (r : Record) (d : ℕ) :
    (r.wlpFormBeyond d).node = (r.faceWith (r.graph.leafKi d)).2.2 := by
  unfold Record.wlpFormBeyond
  cases h : r.forms.find? (fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)) with
  | none => rfl
  | some fm => simpa using List.find?_some h

section Faces

variable {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)}

theorem LeafFaces.bigon_lt (h : LeafFaces r d U) : r.wlpBigonIdx d < r.faces.length :=
  faceWith_idx_lt r d ⟨_, h.bigon.1, h.bigon.2⟩

theorem LeafFaces.bigon_eq (h : LeafFaces r d U) : r.faces.getD (r.wlpBigonIdx d) ([], [], 0) = r.faceWith d :=
  (faceWith_eq_getD r d ⟨_, h.bigon.1, h.bigon.2⟩).symm

theorem LeafFaces.beyond_lt (h : LeafFaces r d U) : r.wlpBeyondIdx d < r.faces.length :=
  faceWith_idx_lt r _ ⟨_, h.beyond.1, h.beyond.2.1⟩

theorem LeafFaces.beyond_eq (h : LeafFaces r d U) :
    r.faces.getD (r.wlpBeyondIdx d) ([], [], 0) = r.faceWith (r.graph.leafKi d) :=
  (faceWith_eq_getD r _ ⟨_, h.beyond.1, h.beyond.2.1⟩).symm

theorem LeafFaces.bigon_ne_beyond (h : LeafFaces r d U) : r.wlpBigonIdx d ≠ r.wlpBeyondIdx d := by
  intro he
  have h1 := h.bigon_eq
  rw [he, h.beyond_eq] at h1
  exact h.beyond.2.2 (by rw [h1]; exact h.bigon.2)

end Faces

section Align

variable {K' : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The items before the string `U` are the first items of the reading of the bigon. -/
theorem Record.bigonPre_eq_take {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    r.bigonPre d = (r.wlpBigonReading d).take (r.bigonPre d).length := by
  unfold Record.wlpBigonReading
  rw [hF.bigon_eq]
  unfold Record.bigonPre
  split
  · rfl
  · rw [List.length_take, ← List.take_take, List.take_length]

/-- **The bigon rotated to its aligned form keeps the runs of the diagram and the facts of the row.** -/
theorem Record.wlpTrackAlign_link {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {letters' : List ℕ}
    (W : Record.WrapFacts Cat K (r.withPEOf F)) (hWL : Cat.WordsListed F.program) (hOW : Cat.OldWords F.program)
    (hS : StageInv K letters' r) (hF : LeafFaces r d U) (hx : WlpExt (r.leafAligned ops d).1 F) :
    Record.RunLink Cat K (r.withPEOf F) (r.wlpTrackAlign ops d F) ∧
      Record.WrapFacts Cat K (r.wlpTrackAlign ops d F) := by
  unfold Record.wlpTrackAlign
  split
  · exact ⟨.same (Record.sameDiagram_self _), W⟩
  rename_i hne
  set s := r.withPEOf F with hs
  set A := r.wlpBigonReading d with hA
  set m := (r.bigonPre d).length with hm
  have hfi : r.wlpBigonIdx d < s.faces.length := hF.bigon_lt
  have hgs : s.faces.getD (r.wlpBigonIdx d) ([], [], 0) = r.faceWith d := hF.bigon_eq
  have hr : Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)) = A.take m ++ A.drop m := by
    rw [List.take_append_drop]; rfl
  obtain ⟨x, l, hxl⟩ : ∃ x l, (r.bigonPre d).map r.wlpItemPair = x :: l := by
    cases h : (r.bigonPre d).map r.wlpItemPair with
    | nil => exact absurd (List.map_eq_nil_iff.mp h) hne
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops r (r.bigonForm d) x l
  have hnode' : (r.leafAligned ops d).2.node = r.exprs.length + 4 := by
    unfold Record.leafAligned; rw [hxl]; exact hnode
  have hc : Record.faceContent s (r.wlpBigonIdx d) = (r.faceWith d).2.2 := by
    unfold Record.faceContent; rw [hgs]
  have hcl : (r.faceWith d).2.2 < r.exprs.length := by
    rcases stageInv_faceContent_lt hS (r.wlpBigonIdx d) with h | h
    · unfold Record.faceContent at h; rwa [hF.bigon_eq] at h
    · exact absurd h (List.ne_nil_of_length_pos (by have := hF.bigon_lt; omega))
  -- the nodes of the items of the bigon
  have hitems : ∀ it ∈ r.bigonPre d, it.node < r.program.length := by
    intro it hit
    apply vac_item_node_lt hS
    have hit' : it ∈ Record.faceReading (r.faceWith d) := by
      rw [Record.bigonPre_eq_take hF] at hit
      exact List.mem_of_mem_take (by unfold Record.wlpBigonReading at hit; rwa [hF.bigon_eq] at hit)
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, (faceReading_mem_iff _ _).mp hit'⟩
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hx
  obtain ⟨⟨mp₀, hmp₀⟩, ⟨me₀, hme₀⟩⟩ := leafAligned_wlpExt ops r d
  have hrot : s.exprs[r.exprs.length + 4]? =
      some (.rotate (Record.faceContent s (r.wlpBigonIdx d)) ((A.take m).flatMap s.itemWord).length) := by
    show F.exprs[_]? = _
    have hlt4 : r.exprs.length + 4 < (r.leafAligned ops d).1.exprs.length := by
      have := (List.getElem?_eq_some_iff.mp (show (wlpRotStep ops r (r.bigonForm d) (x :: l)).1.exprs[r.exprs.length + 4]? = _ from hget)).1
      unfold Record.leafAligned; rw [hxl]; exact this
    rw [getElem?_of_append hme hlt4]
    unfold Record.leafAligned; rw [hxl, hget, hc, Record.bigonForm_node]
    congr 2
    rw [← Record.bigonPre_eq_take hF, flatMap_itemWord (r := s), ← hxl]
    show (itemsString r.program _).length = (itemsString F.program _).length
    have hF' : F.program = r.program ++ (mp₀ ++ mp) := by rw [hmp, hmp₀, List.append_assoc]
    rw [hF', itemsString_grow]
    · rfl
    · intro y hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact hitems it hit
  have hlt : Record.faceContent s (r.wlpBigonIdx d) < r.exprs.length + 4 := by rw [hc]; omega
  have hWLs : Cat.WordsListed s.program := hWL
  have hOWs : Cat.OldWords s.program := hOW
  obtain ⟨hL, hW', -⟩ := Record.rotWrap_link W hWLs hOWs hfi hr (c'' := r.exprs.length + 4) hrot hlt rfl
  rw [hnode']
  exact ⟨hL, hW'⟩

end Align

section Pre

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

theorem Record.rotWrap_getD_ne (s : Record) {fi f : ℕ} (R : List RItem) (c'' : ℕ) (h : f ≠ fi) :
    (s.rotWrap fi R c'').faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
  show (s.faces.set fi _).getD f _ = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm h)]

/-- The record with the aligned bigon keeps the faces other than the bigon, the program, the expressions and the
trees of the record with the program and the expressions of `F`. -/
theorem Record.wlpTrackAlign_fields (r F : Record) (d : ℕ) :
    (r.wlpTrackAlign ops d F).program = F.program ∧ (r.wlpTrackAlign ops d F).exprs = F.exprs ∧
      (r.wlpTrackAlign ops d F).vertexTrees = r.vertexTrees ∧ (r.wlpTrackAlign ops d F).stretches = r.stretches ∧
      (r.wlpTrackAlign ops d F).faces.length = r.faces.length ∧
      ∀ f, f ≠ r.wlpBigonIdx d → (r.wlpTrackAlign ops d F).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
  unfold Record.wlpTrackAlign
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨rfl, rfl, rfl, rfl, List.length_set .., fun f hf => Record.rotWrap_getD_ne _ _ _ hf⟩

/-- **The face beyond rotated to start at the far side of `U` keeps the runs of the diagram and the facts of the
row.** -/
theorem Record.wlpTrackPre_link {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {letters' : List ℕ}
    (W : Record.WrapFacts Cat K (r.wlpTrackAlign ops d F)) (hWL : Cat.WordsListed F.program)
    (hOW : Cat.OldWords F.program) (hS : StageInv K letters' r) (hF : LeafFaces r d U)
    (hpre : r.wlpPre d = (r.wlpBeyondReading d).take (r.wlpPre d).length)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) ((r.wlpPre d).map r.wlpItemPair)).1 F) :
    Record.RunLink Cat K (r.wlpTrackAlign ops d F) (r.wlpTrackPre ops cT dT d F) ∧
      Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F) := by
  unfold Record.wlpTrackPre
  split
  · exact ⟨.same (Record.sameDiagram_self _), W⟩
  rename_i hne
  set s := r.wlpTrackAlign ops d F with hs
  obtain ⟨hsp, hse, hsv, hss, hsl, hsf⟩ := Record.wlpTrackAlign_fields ops r F d
  set A := r.wlpBeyondReading d with hA
  set m := (r.wlpPre d).length with hm
  have hne' := hF.bigon_ne_beyond
  have hfi : r.wlpBeyondIdx d < s.faces.length := by rw [hsl]; exact hF.beyond_lt
  have hgs : s.faces.getD (r.wlpBeyondIdx d) ([], [], 0) = r.faceWith (r.graph.leafKi d) := by
    rw [hsf _ (Ne.symm hne'), hF.beyond_eq]
  have hr : Record.faceReading (s.faces.getD (r.wlpBeyondIdx d) ([], [], 0)) = A.take m ++ A.drop m := by
    rw [List.take_append_drop, hA]; unfold Record.wlpBeyondReading; rw [hgs, hF.beyond_eq]
  obtain ⟨x, l, hxl⟩ : ∃ x l, (r.wlpPre d).map r.wlpItemPair = x :: l := by
    cases h : (r.wlpPre d).map r.wlpItemPair with
    | nil => exact absurd (List.map_eq_nil_iff.mp h) hne
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) x l
  set n₀ := (r.wlpTrackS₀ ops cT dT d).exprs.length with hn₀
  have hnode' : r.wlpPreNode ops cT dT d = n₀ + 4 := by
    unfold Record.wlpPreNode; rw [hxl]; exact hnode
  have hc : Record.faceContent s (r.wlpBeyondIdx d) = (r.faceWith (r.graph.leafKi d)).2.2 := by
    unfold Record.faceContent; rw [hgs]
  have hcl : (r.faceWith (r.graph.leafKi d)).2.2 < r.exprs.length := by
    rcases stageInv_faceContent_lt hS (r.wlpBeyondIdx d) with h | h
    · unfold Record.faceContent at h; rwa [hF.beyond_eq] at h
    · exact absurd h (List.ne_nil_of_length_pos (by have := hF.beyond_lt; omega))
  have hle₀ : r.exprs.length ≤ n₀ := by
    rw [hn₀]; show r.exprs.length ≤ (r.exprs ++ _).length; simp
  have hitems : ∀ it ∈ r.wlpPre d, it.node < r.program.length := by
    intro it hit
    apply vac_item_node_lt hS
    have hit' : it ∈ Record.faceReading (r.faceWith (r.graph.leafKi d)) := by
      rw [hpre] at hit
      have h1 := List.mem_of_mem_take hit
      rw [hA] at h1
      unfold Record.wlpBeyondReading at h1
      rwa [hF.beyond_eq] at h1
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.beyond.1, (faceReading_mem_iff _ _).mp hit'⟩
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hx
  have hs₀p : (r.wlpTrackS₀ ops cT dT d).program = r.program ++ (leafEmission ops cT dT).prog r d := rfl
  obtain ⟨mp₀, hmp₀⟩ : ∃ mp₀, (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) (x :: l)).1.program =
      (r.wlpTrackS₀ ops cT dT d).program ++ mp₀ := (wlpRotStep_ext ops _ _ _).1
  have hrot : s.exprs[n₀ + 4]? =
      some (.rotate (Record.faceContent s (r.wlpBeyondIdx d)) ((A.take m).flatMap s.itemWord).length) := by
    rw [hse]
    have hlt4 : n₀ + 4 < (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) (x :: l)).1.exprs.length :=
      (List.getElem?_eq_some_iff.mp hget).1
    rw [← hxl] at hlt4 hmp₀
    rw [getElem?_of_append hme hlt4, hxl, hget, hc, Record.wlpFormBeyond_node]
    congr 2
    rw [← hpre, flatMap_itemWord (r := s), ← hxl]
    have hrt : s.wlpItemPair = r.wlpItemPair := by
      funext it; unfold Record.wlpItemPair Record.rtrees; rw [hsv, hss]
    rw [hrt]
    show (itemsString (r.wlpTrackS₀ ops cT dT d).program _).length = (itemsString s.program _).length
    have hF' : s.program = r.program ++ ((leafEmission ops cT dT).prog r d ++ mp₀ ++ mp) := by
      rw [hsp, hmp, hmp₀, hs₀p]; simp
    rw [hF', hs₀p, itemsString_grow, itemsString_grow]
    · intro y hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact hitems it hit
    · intro y hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact hitems it hit
  have hlt : Record.faceContent s (r.wlpBeyondIdx d) < n₀ + 4 := by rw [hc]; omega
  have hWLs : Cat.WordsListed s.program := by rw [hsp]; exact hWL
  have hOWs : Cat.OldWords s.program := by rw [hsp]; exact hOW
  obtain ⟨hL, hW', -⟩ := Record.rotWrap_link W hWLs hOWs hfi hr (c'' := n₀ + 4) hrot hlt rfl
  rw [hnode']
  exact ⟨hL, hW'⟩

end Pre

section Run

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The readout of (B2) on the tree of the hub keeps the orientations of the crossings.** -/
theorem RTree.invOf_hubAddReadout (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) (κ : ℕ) :
    RTree.invOf κ (hubAddReadout ro T) = RTree.invOf κ T := by
  rcases ro with _ | ⟨key, k, p⟩
  · rfl
  · rcases hs : hubSplit T with _ | ⟨U, cz, th⟩
    · simp [hubAddReadout, hs]
    · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
        simp [hubAddReadout, hubSplit, RTree.invOf, RForest.invOf]

/-- The record with the rotated face beyond keeps the program, the expressions, the trees and the number of faces
of `r` with the program and expressions of `F`. -/
theorem Record.wlpTrackPre_fields (r F : Record) (d : ℕ) :
    (r.wlpTrackPre ops cT dT d F).program = F.program ∧ (r.wlpTrackPre ops cT dT d F).exprs = F.exprs ∧
      (r.wlpTrackPre ops cT dT d F).vertexTrees = r.vertexTrees ∧
      (r.wlpTrackPre ops cT dT d F).stretches = r.stretches ∧
      (r.wlpTrackPre ops cT dT d F).faces.length = r.faces.length := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := Record.wlpTrackAlign_fields ops r F d
  unfold Record.wlpTrackPre
  split
  · exact ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨h1, h2, h3, h4, by rw [← h5]; exact List.length_set ..⟩

/-- **The items read by the aligned bigon start with the near side of `U`.** -/
theorem Record.wlpAligned_take {r : Record} {d : ℕ} (hF : LeafFaces r d (r.leafU d)) :
    (r.wlpAlignedReading d).take (leafNear (r.leafU d)).length = leafNear (r.leafU d) := by
  rcases hU : r.leafU d with _ | ⟨k, p, inv⟩
  · simp [leafNear]
  · simp only [leafNear, List.length_singleton]
    set A := r.wlpBigonReading d with hA
    set it : RItem := ⟨k, some false, p⟩ with hit
    have hmem : it ∈ A := by
      have h := hF.bigonItems
      rw [hU] at h
      have : it ∈ (r.faceWith d).2.1.flatten := h.symm.subset (by simp [leafNear, it])
      rw [hA]; unfold Record.wlpBigonReading; rw [hF.bigon_eq]; exact (faceReading_mem_iff _ _).mpr this
    have hpre : r.bigonPre d = A.take (A.findIdx (Record.sameItem it)) := by
      unfold Record.bigonPre; rw [hU]
      simp only [leafNear, List.cons_append, List.head?_cons]
      rw [hA]; unfold Record.wlpBigonReading; rw [hF.bigon_eq]
    have hlt : A.findIdx (Record.sameItem it) < A.length :=
      List.findIdx_lt_length_of_exists ⟨it, hmem, by simp [Record.sameItem]⟩
    have hlen : (r.bigonPre d).length = A.findIdx (Record.sameItem it) := by
      rw [hpre, List.length_take]; omega
    have hget := List.findIdx_getElem (w := hlt)
    have heq : A[A.findIdx (Record.sameItem it)] = it := by
      have h := hget
      simp only [Record.sameItem, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases hx : A[A.findIdx (Record.sameItem it)]
      rw [hx] at h1 h2 h3
      simp only [it] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    unfold Record.wlpAlignedReading
    rw [← hA, hlen, List.take_append_of_le_length (by simp; omega), List.take_one, List.head?_drop,
      List.getElem?_eq_getElem hlt, heq]
    rfl

/-- The emission writes its node below its expressions. -/
theorem emitStep_node_lt (side : Bool) (s : Record) (f : BVForm) (hf : f.node < s.exprs.length) :
    (emitStep ops cT side s f).2.node < (emitStep ops cT side s f).1.exprs.length := by
  unfold emitStep
  split
  · exact hf
  · rw [Record.pushExprs_exprs]
    cases h : f.sideWire !side <;> cases side <;> simp [emitForm, emitNodes, h]

/-- The record with the emitted vector reads the orientations of the crossings of `r`. -/
theorem Record.wlpTrackEmit_wlpItemPair (r F : Record) (d : ℕ) :
    (r.wlpTrackEmit ops cT dT d F).wlpItemPair = r.wlpItemPair := by
  obtain ⟨-, -, hv, hst, -⟩ := Record.wlpTrackPre_fields ops cT dT r F d
  funext it
  have h : ∀ k, (r.wlpTrackEmit ops cT dT d F).rtrees.map (RTree.invOf k) = r.rtrees.map (RTree.invOf k) := by
    intro k
    have hv' : (r.wlpTrackEmit ops cT dT d F).vertexTrees = (r.wlpTrackPre ops cT dT d F).vertexTrees.map fun v =>
        if v.1 = r.graph.leafR₂ d then (v.1, hubAddReadout (r.leafReadout (leafEmission ops cT dT) d) v.2) else v := rfl
    have hs' : (r.wlpTrackEmit ops cT dT d F).stretches = (r.wlpTrackPre ops cT dT d F).stretches := rfl
    unfold Record.rtrees
    rw [hv', hs', hv, hst]
    simp only [List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp]
    split
    · exact RTree.invOf_hubAddReadout _ _ k
    · rfl
  unfold Record.wlpItemPair
  rw [h]

/-- **The items that the last rotation of the emitted vector moves to the end** are the first items of the reading
of the bigon with the emitted vector. -/
theorem Record.wlpEmit_take {r : Record} {d : ℕ} (hF : LeafFaces r d (r.leafU d)) :
    ((r.wlpEmitReading ops cT dT d).take (r.wlpMovedLen ops d)).map r.wlpItemPair =
      r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
        ((r.leafAligned ops d).1.program.length + 1) := by
  have hA := Record.wlpAligned_take hF
  have hlen : (leafNear (r.leafU d)).length ≤ (r.wlpAlignedReading d).length := by
    have := congrArg List.length hA
    rw [List.length_take] at this
    omega
  unfold Record.wlpMovedLen Record.wlpEmitReading Record.emitMoved Record.leafReadout
  simp only [leafEmission]
  rcases hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m <;>
    rcases hs : r.hubSide d with _ | _ <;>
    simp only [Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some, Bool.and_false,
      Bool.and_true, Bool.false_and, Bool.true_and, ite_false, ite_true,
      _root_.SymPlGH.Paper.Section14Record.readoutItems, List.nil_append,
      List.append_nil, List.length_append, List.length_map, List.length_singleton, Bool.false_eq_true,
      if_true, if_false]
  · rw [hA]
  · rw [hA]
  · rw [List.take_append_of_le_length (by simpa using hlen), hA]
  · rw [List.singleton_append,
      show 1 + (leafNear (r.leafU d)).length = (leafNear (r.leafU d)).length + 1 from Nat.add_comm _ _,
      List.take_succ_cons, List.map_cons, hA]
    rfl

/-- **The emitted vector rotated by the items it moves to the end keeps the runs of the diagram and the facts of the
row.** -/
theorem Record.wlpTrackRun_link {r F : Record} {d : ℕ} {letters' : List ℕ}
    (W : Record.WrapFacts Cat K (r.wlpTrackEmit ops cT dT d F)) (hWL : Cat.WordsListed F.program)
    (hOW : Cat.OldWords F.program) (hS : StageInv K letters' r) (hF : LeafFaces r d (r.leafU d))
    (hx : WlpExt (r.leafRun ops cT d).1 F) :
    Record.RunLink Cat K (r.wlpTrackEmit ops cT dT d F) (r.wlpTrackRun ops cT dT d F) ∧
      Record.WrapFacts Cat K (r.wlpTrackRun ops cT dT d F) := by
  unfold Record.wlpTrackRun
  split
  · exact ⟨.same (Record.sameDiagram_self _), W⟩
  rename_i hm0
  set E := r.wlpTrackEmit ops cT dT d F with hE
  set fB := r.wlpBigonIdx d with hfB
  set R := r.wlpEmitReading ops cT dT d with hR
  set m := r.wlpMovedLen ops d with hm
  obtain ⟨hpp, hpe, -, -, hpl⟩ := Record.wlpTrackPre_fields ops cT dT r F d
  have hfi : fB < E.faces.length := by
    show fB < ((r.wlpTrackPre ops cT dT d F).faces.set _ _).length
    rw [List.length_set, hpl]; exact hF.bigon_lt
  have hgs : E.faces.getD fB ([], [], 0) =
      (((r.wlpTrackPre ops cT dT d F).faces.getD fB ([], [], 0)).1, [R], r.wlpEmitNode ops cT d) := by
    show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).getD fB _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hpl]; exact hF.bigon_lt)]; rfl
  have hr : Record.faceReading (E.faces.getD fB ([], [], 0)) = R.take m ++ R.drop m := by
    rw [hgs, faceReading_single, List.take_append_drop]
  set e := emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2 with he
  set mv := r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
    ((r.leafAligned ops d).1.program.length + 1) with hmv
  obtain ⟨x, l, hxl⟩ : ∃ x l, mv = x :: l := by
    cases h : mv with
    | nil => exact absurd (by rw [hm]; unfold Record.wlpMovedLen; rw [← hmv, h]; rfl) hm0
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops e.1 e.2 x l
  have hnode' : (r.leafRun ops cT d).2.node = e.1.exprs.length + 4 := by
    unfold Record.leafRun; rw [← he, ← hmv, hxl]; exact hnode
  have hc : Record.faceContent E fB = e.2.node := by
    unfold Record.faceContent; rw [hgs]; rfl
  -- the node of the aligned form, and of the emission
  have hal : (r.leafAligned ops d).2.node < (r.leafAligned ops d).1.exprs.length := by
    have hcl : (r.faceWith d).2.2 < r.exprs.length := by
      rcases stageInv_faceContent_lt hS (r.wlpBigonIdx d) with h | h
      · unfold Record.faceContent at h; rwa [hF.bigon_eq] at h
      · exact absurd h (List.ne_nil_of_length_pos (by have := hF.bigon_lt; omega))
    obtain ⟨-, ⟨me, hme⟩⟩ := leafAligned_wlpExt ops r d
    unfold Record.leafAligned
    cases h : (r.bigonPre d).map r.wlpItemPair with
    | nil =>
      simp only [wlpRotStep]
      rw [Record.bigonForm_node]; exact hcl
    | cons y l' =>
      rw [(wlpRotStep_rotate ops r (r.bigonForm d) y l').1]
      have := (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops r (r.bigonForm d) y l').2).1
      exact this
  have hlt₀ : e.2.node < e.1.exprs.length := emitStep_node_lt ops cT _ _ _ hal
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hx
  have hrun : (r.leafRun ops cT d).1 = (wlpRotStep ops e.1 e.2 (x :: l)).1 := by
    unfold Record.leafRun; rw [← he, ← hmv, hxl]
  obtain ⟨⟨mpe, hmpe⟩, -⟩ := emitStep_wlpExt ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  obtain ⟨⟨mpr, hmpr⟩, -⟩ := leafRun_wlpExt ops cT r d
  obtain ⟨⟨mpa, hmpa⟩, -⟩ := leafAligned_wlpExt ops r d
  -- the nodes of the moved items lie in the program of the emission
  have hmvlt : ∀ y ∈ mv, y.1 < e.1.program.length := by
    intro y hy
    rw [hmv] at hy
    unfold Record.emitMoved at hy
    rcases List.mem_append.mp hy with hy | hy
    · split at hy
      · rename_i hsm
        rw [List.mem_singleton] at hy
        subst hy
        obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hsm).2
        show (r.leafAligned ops d).1.program.length + 1 < e.1.program.length
        rw [he]; unfold emitStep; rw [hm']
        simp [Record.pushExprs_program', emitWords]
      · simp at hy
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      have : it.node < r.program.length := by
        unfold Record.leafU at hit
        rcases hsp : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
        · rw [hsp] at hit; simp [leafNear] at hit
        · rw [hsp] at hit
          apply vac_item_node_lt hS
          have hb := hF.bigonItems
          unfold Record.leafU at hb; rw [hsp] at hb
          have : it ∈ (r.faceWith d).2.1.flatten := hb.symm.subset (List.mem_append_right _ hit)
          rw [Record.allItems_eq]; exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, this⟩
      show it.node < e.1.program.length
      rw [hmpe, hmpa]; simp; omega
  have hrot : E.exprs[e.1.exprs.length + 4]? =
      some (.rotate (Record.faceContent E fB) ((R.take m).flatMap E.itemWord).length) := by
    show (r.wlpTrackPre ops cT dT d F).exprs[_]? = _
    rw [hpe]
    have hlt4 : e.1.exprs.length + 4 < (r.leafRun ops cT d).1.exprs.length := by
      rw [hrun]; exact (List.getElem?_eq_some_iff.mp hget).1
    rw [getElem?_of_append hme hlt4, hrun, hget, hc]
    congr 2
    rw [flatMap_itemWord (r := E), Record.wlpTrackEmit_wlpItemPair, Record.wlpEmit_take ops cT dT hF, ← hmv, hxl]
    show (itemsString e.1.program (x :: l)).length = (itemsString E.program (x :: l)).length
    have hEp : E.program = e.1.program ++ (mpr ++ mp) := by
      show (r.wlpTrackPre ops cT dT d F).program = _
      rw [hpp, hmp, hmpr, List.append_assoc]
    rw [hEp, itemsString_grow]
    rw [← hxl]; exact hmvlt
  have hlt : Record.faceContent E fB < e.1.exprs.length + 4 := by rw [hc]; omega
  have hWLs : Cat.WordsListed E.program := by show Cat.WordsListed (r.wlpTrackPre ops cT dT d F).program; rw [hpp]; exact hWL
  have hOWs : Cat.OldWords E.program := by show Cat.OldWords (r.wlpTrackPre ops cT dT d F).program; rw [hpp]; exact hOW
  obtain ⟨hL, hW', -⟩ := Record.rotWrap_link W hWLs hOWs hfi hr (c'' := e.1.exprs.length + 4) hrot hlt rfl
  rw [hnode']
  exact ⟨hL, hW'⟩

end Run

end SymPlGH.Paper.Section14Record
