module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvTrees

/-!
# The unshaded bigon on records: the darts of the faces after the merge (Theorem 14.10, `The diagram`)

After the merge on records (`Record.mergeOp`) the darts of the faces are distinct surviving darts, renumbered by rank,
and every face has an entry for each of its darts (`Record.mergeOp_facesNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem flatMap_sublist_of_sublist {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    List.Sublist (l₁.flatMap f) (l₂.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih => simp only [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simp only [List.flatMap_cons]; exact (List.Sublist.refl _).append ih

/-- **The faces after the merge, read on the faces before it**: the faces of the merge are the faces before the merge
but the disk, renumbered, the entry beyond merged and the content beyond set. -/
theorem Record.mergeOp_faces_eq (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) {r : Record} {i : ℕ} {vis : Bool} {cD c : ℕ}
    (hfa : (r.mgContent i vis ops).faces = (r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c)))
    (hg : (r.mgContent i vis ops).graph = r.graph) :
    (r.mergeOp i vis ops).faces = ((((r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c))).modify (r.faceIdx (r.graph.mgKz i))
        ((r.mgContent i vis ops).mgFaceB i (r.mgRoot i vis))).eraseIdx (r.faceIdx i)).map
          (renumberFace (ubKeep r.graph i)) := by
  have hfst : (r.mgContent i vis ops).faces.map Prod.fst = r.faces.map Prod.fst := by
    rw [hfa, map_fst_modify_setc, map_fst_modify_setc]
  have hBi : (r.mgContent i vis ops).faceIdx ((r.mgContent i vis ops).graph.mgKz i) = r.faceIdx (r.graph.mgKz i) := by
    rw [hg]; exact faceIdx_eq_of_fst hfst _
  have hDi : (r.mgContent i vis ops).faceIdx i = r.faceIdx i := faceIdx_eq_of_fst hfst _
  show (((r.mgContent i vis ops).faces.modify ((r.mgContent i vis ops).faceIdx ((r.mgContent i vis ops).graph.mgKz i))
    ((r.mgContent i vis ops).mgFaceB i (r.mgRoot i vis))).eraseIdx ((r.mgContent i vis ops).faceIdx i)).map
      (renumberFace (ubKeep (r.mgContent i vis ops).graph i)) = _
  rw [hBi, hDi, hfa, hg]

theorem map_fst_modify_mgFaceB (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))
    (l : List (List ℕ × List (List RItem) × ℕ)) (j : ℕ) :
    (l.modify j (r.mgFaceB i ρ)).map Prod.fst = l.map Prod.fst := by
  apply List.ext_getElem (by simp)
  intro m h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

theorem length_entries_modify_mgFaceB (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))
    (f : List ℕ × List (List RItem) × ℕ) : (r.mgFaceB i ρ f).2.1.length = f.2.1.length := by
  simp [Record.mgFaceB]

/-- **The darts of the faces after the merge** (`Record.mergeOp`). -/
theorem Record.mergeOp_facesNodup (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) (ht : MergeTreeShape r i vis) :
    ((r.mergeOp i vis ops).faces.flatMap Prod.fst).Nodup ∧
      (∀ f ∈ (r.mergeOp i vis ops).faces, ∀ x ∈ f.1, x < (r.mergeOp i vis ops).graph.count) ∧
      ∀ f ∈ (r.mergeOp i vis ops).faces, f.2.1.length = f.1.length := by
  obtain ⟨fm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨-, -, hG⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  have hfe := Record.mergeOp_faces_eq ops hfa hg
  set keep := ubKeep r.graph i with hkeep
  set F₀ := ((r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify (r.faceIdx (r.graph.mgKz i))
    (fun f => (f.1, f.2.1, fm.node))).modify (r.faceIdx (r.graph.mgKz i)) ((r.mgContent i vis ops).mgFaceB i (r.mgRoot i vis))
    with hF₀
  have hF₀fst : F₀.map Prod.fst = r.faces.map Prod.fst := by
    rw [hF₀, map_fst_modify_mgFaceB, map_fst_modify_setc, map_fst_modify_setc]
  have hF₀len : F₀.length = r.faces.length := by
    have := congrArg List.length hF₀fst; simpa using this
  have hF₀j : ∀ j (hj : j < F₀.length), (F₀[j]'hj).1 = (r.faces[j]'(hF₀len ▸ hj)).1 ∧
      (F₀[j]'hj).2.1.length = (r.faces[j]'(hF₀len ▸ hj)).2.1.length := by
    intro j hj
    refine ⟨?_, ?_⟩
    · have := congrArg (fun l => l[j]?) hF₀fst
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hF₀len ▸ hj),
        Option.map_some, Option.some.injEq] at this
      exact this
    · simp only [hF₀, List.getElem_modify]
      split
      · rw [length_entries_modify_mgFaceB]; split <;> (try split) <;> rfl
      · split <;> (try split) <;> rfl
  -- members of the faces after the merge
  have hmem : ∀ f ∈ (r.mergeOp i vis ops).faces, ∃ j, ∃ hj : j < r.faces.length, j ≠ r.faceIdx i ∧
      f.1 = (r.faces[j]'hj).1.map (rankBelow keep) ∧ f.2.1.length = (r.faces[j]'hj).2.1.length := by
    intro f hf
    rw [hfe] at hf
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hf
    obtain ⟨j, hj, hjD, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hg'
    obtain ⟨e1, e2⟩ := hF₀j j hj
    exact ⟨j, hF₀len ▸ hj, hjD, by simp [renumberFace, e1], by simpa [renumberFace] using e2⟩
  have hkept : ∀ x ∈ (F₀.eraseIdx (r.faceIdx i)).flatMap Prod.fst, keep x = true ∧ x < r.graph.count := by
    intro x hx
    obtain ⟨g, hg', hxg⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, hjD, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hg'
    rw [(hF₀j j hj).1] at hxg
    exact ⟨ht.kept j (hF₀len ▸ hj) hjD x hxg, hS.facesNodup.2.1 _ (List.getElem_mem _) x hxg⟩
  refine ⟨?_, fun f hf x hx => ?_, fun f hf => ?_⟩
  · rw [hfe, List.flatMap_map]
    have e : ((F₀.eraseIdx (r.faceIdx i)).flatMap fun g => (renumberFace keep g).1) =
        ((F₀.eraseIdx (r.faceIdx i)).flatMap Prod.fst).map (rankBelow keep) := by
      simp [renumberFace, List.map_flatMap]
    rw [e]
    have hnd : ((F₀.eraseIdx (r.faceIdx i)).flatMap Prod.fst).Nodup := by
      refine List.Nodup.sublist (flatMap_sublist_of_sublist Prod.fst (List.eraseIdx_sublist _ _)) ?_
      have e2 : F₀.flatMap Prod.fst = r.faces.flatMap Prod.fst := by
        show (F₀.map Prod.fst).flatten = (r.faces.map Prod.fst).flatten
        rw [hF₀fst]
      rw [e2]; exact hS.facesNodup.1
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
    exact rankBelow_injective keep (hkept x hx).1 (hkept y hy).1 hxy
  · obtain ⟨j, hj, hjD, e1, -⟩ := hmem f hf
    rw [e1] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hG]
    exact rankBelow_lt keep (hS.facesNodup.2.1 _ (List.getElem_mem _) y hy) (ht.kept j hj hjD y hy)
  · obtain ⟨j, hj, -, e1, e2⟩ := hmem f hf
    rw [e1, e2, List.length_map]
    exact hS.facesNodup.2.2 _ (List.getElem_mem _)

end SymPlGH.Paper.Section14Record
