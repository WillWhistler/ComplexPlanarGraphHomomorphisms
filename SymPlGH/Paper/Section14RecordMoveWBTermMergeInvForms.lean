module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvValue

/-!
# The unshaded bigon on records: the forms after the merge are sound (Theorem 14.10, `The diagram`)

After the merge on records (`Record.mergeOp`) every stored form is sound and the content of every face has a form
(proof of Lemma 14.23, `Boxes`): the forms are those of the record before the merge, but for the content of the disk,
whose form is dropped, and the content beyond, whose form is the new sound form of the merged content
(`Record.mergeOp_formsSound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The faces after the merge come from the faces before it, but the disk, with their contents. -/
theorem Record.mergeOp_face_cases (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) {r : Record} {i : ℕ} {vis : Bool} {cD c : ℕ}
    (hfa : (r.mgContent i vis ops).faces = (r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c)))
    (hg : (r.mgContent i vis ops).graph = r.graph) {face : List ℕ × List (List RItem) × ℕ}
    (hface : face ∈ (r.mergeOp i vis ops).faces) :
    ∃ j, ∃ hj : j < r.faces.length, j ≠ r.faceIdx i ∧
      face.2.2 = if j = r.faceIdx (r.graph.mgKz i) then c else (r.faces[j]'hj).2.2 := by
  set C := r.mgContent i vis ops with hC
  have hfst : C.faces.map Prod.fst = r.faces.map Prod.fst := by
    rw [hfa, map_fst_modify_setc, map_fst_modify_setc]
  have hBi : C.faceIdx (C.graph.mgKz i) = r.faceIdx (r.graph.mgKz i) := by
    rw [hg]; exact faceIdx_eq_of_fst hfst _
  have hDi : C.faceIdx i = r.faceIdx i := faceIdx_eq_of_fst hfst _
  have hface' : face ∈ ((C.faces.modify (C.faceIdx (C.graph.mgKz i)) (C.mgFaceB i (r.mgRoot i vis))).eraseIdx
      (C.faceIdx i)).map (renumberFace (ubKeep C.graph i)) := hface
  rw [hBi, hDi] at hface'
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hface'
  obtain ⟨j, hj, hjD, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hg'
  have hjr : j < r.faces.length := by simpa [hfa] using hj
  refine ⟨j, hjr, hjD, ?_⟩
  simp only [renumberFace, List.getElem_modify]
  have hjC : j < C.faces.length := by simpa using hj
  have e : (C.faces[j]'hjC).2.2 = if j = r.faceIdx (r.graph.mgKz i) then c else (r.faces[j]'hjr).2.2 := by
    simp only [hfa, List.getElem_modify]
    by_cases h₁ : r.faceIdx (r.graph.mgKz i) = j
    · simp [h₁]
    · have h₂ : r.faceIdx i ≠ j := fun h => hjD h.symm
      simp [h₁, h₂, Ne.symm h₁]
  split
  · simpa [Record.mgFaceB] using e
  · exact e

/-- **The forms after the merge are sound** (`Record.mergeOp`). -/
theorem Record.mergeOp_formsSound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    (r.mergeOp i vis ops).FormsSound K Kt := by
  obtain ⟨fm, more, es, hp, hx, -, -, hfr, hn, -, -, -, -, -, -, -, hg, -, -, -, hfo, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  set C := r.mgContent i vis ops with hC
  have hext : r.Extends C := ⟨⟨more, hp⟩, ⟨es, hx⟩⟩
  have hpr : (r.mergeOp i vis ops).program = C.program := rfl
  have hex : (r.mergeOp i vis ops).exprs = C.exprs := rfl
  have hfm : (r.mergeOp i vis ops).forms = C.forms := rfl
  rw [formsSound_iff]
  have hF' := (formsSound_iff K Kt r).mp hF
  refine ⟨fun f hf => ?_, fun face hface => ?_⟩
  · rw [hfm, hfo] at hf
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hf
    split
    · exact hfr.sound.of_eq hpr hex
    · exact (((hF'.1 h (List.mem_filter.mp hh).1).extend_mg hK hext hS.backward hS.exprsBelow)).of_eq hpr hex
  · obtain ⟨j, hj, hjD, hc⟩ := Record.mergeOp_face_cases ops hfa hg hface
    rw [hfm]
    split at hc
    · exact ⟨fm, hfr.mem, hc.symm⟩
    · next hjB =>
      obtain ⟨h, hh, hhn⟩ := hF'.2 _ (List.getElem_mem hj)
      have hnd := hS.contentsFree.1
      have hne : ∀ k (hk : k < r.faces.length), k ≠ j → h.node ≠ r.contentOf k := by
        intro k hk hkj e
        apply hkj
        have e' : (r.faces.map fun f => f.2.2)[k]'(by simpa using hk) =
            (r.faces.map fun f => f.2.2)[j]'(by simpa using hj) := by
          simp only [List.getElem_map]
          rw [← hhn, e]; simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hk]
        exact (List.Nodup.getElem_inj_iff hnd).mp e'
      refine ⟨h, ?_, by rw [hc, hhn]⟩
      rw [hfo]
      refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, ?_⟩, ?_⟩
      · simpa using hne _ hsh.fD_lt (Ne.symm hjD)
      · rw [if_neg (hne _ hsh.fB_lt (Ne.symm hjB))]
