module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesAll
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvDisk
public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskLegs
public import SymPlGH.Paper.Section14RecordMoveWBTermForm

/-!
# The unshaded bigon on records: the faces of the record after the vacuum step (Theorem 14.10, `The content`)

The record side of the faces after the vacuum step at the dart `i` with the left wire `N` (`vac_faces_record`): the
faces place by place (`Record.vacNewFace`), the contents of the untouched faces, the content of the disk (the map of
the stored form summed against the vacuum on the right wire, `wbVacMap`), and the legs and the content of the face
beyond (the vacuum on `N` at the new leg `a₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- The legs of a reading are as many as the letters of its word. -/
theorem vacRec_readingLegs_length (nm : Naming) : ∀ Y : List RItem,
    (readingLegs r.program nm Y).length = (Y.flatMap r.itemWord).length
  | [] => rfl
  | it :: Y => by
    simp only [readingLegs, List.flatMap_cons, List.length_append] at *
    rw [← readingLegs, vacRec_readingLegs_length nm Y, RItem.legs, length_names]
    congr 1
    unfold Record.itemWord
    split <;> (simp only [crossWord]; try (split <;> simp [WordNode.dualWord]))

section Faces

variable {nm : Naming} {a₁ a₂ : ℕ}

/-- **The faces of the record after the vacuum step** with the left wire `N`: place by place, the untouched contents,
the content of the disk, and the legs and the content of the face beyond. -/
theorem vac_faces_record (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hvacL : ∀ b, K.bank false (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) {N : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N) :
    ∃ dV bV : ℕ,
      (r.vacFull ops i).faces =
        r.faces.mapIdx (r.vacNewFace i (r.vacFaceIdx i) (r.vacFaceIdx (r.graph.vacKb i)) dV bV) ∧
      (∀ k (hk : k < r.faces.length), k ≠ r.vacFaceIdx i → k ≠ r.vacFaceIdx (r.graph.vacKb i) →
        ∀ l, contentMap K (r.vacFull ops i) (r.faces[k]).2.2 l = contentMap K r (r.faces[k]).2.2 l) ∧
      (∀ o x, o.length =
          (readingLegs r.program nm (Record.faceReading (r.faces[r.vacFaceIdx i]'C.site.fi_lt))).length →
        x < K.A.dim (K.wire N).1 →
        contentMap K (r.vacFull ops i) dV (o ++ [x]) = wbVacMap Kt.dim vac (formTerm K r K.wire fm) o x) ∧
      readingLegs (r.vacFull ops i).program (vacNm r nm i a₁ a₂)
          (Record.faceReading ((r.faces[r.vacFaceIdx i]'C.site.fi_lt).1,
            (r.vacFaceOf i (r.faces[r.vacFaceIdx i]'C.site.fi_lt)).2.1, dV)) =
        readingLegs r.program nm (Record.faceReading (r.faces[r.vacFaceIdx i]'C.site.fi_lt)) ++ [a₁] ∧
      readingLegs r.program nm (Record.faceReading (r.faces[r.vacFaceIdx (r.graph.vacKb i)]'C.site.fj_lt)) =
        readingLegs r.program nm (r.vacSplit i (K.wire N)).1 ++ readingLegs r.program nm (r.vacSplit i (K.wire N)).2 ∧
      readingLegs (r.vacFull ops i).program (vacNm r nm i a₁ a₂)
          (Record.faceReading ((r.faces[r.vacFaceIdx (r.graph.vacKb i)]'C.site.fj_lt).1,
            (r.vacFaceOf i (r.faces[r.vacFaceIdx (r.graph.vacKb i)]'C.site.fj_lt)).2.1, bV)) =
        readingLegs r.program nm (r.vacSplit i (K.wire N)).1 ++
          a₂ :: readingLegs r.program nm (r.vacSplit i (K.wire N)).2 ∧
      (∀ L₁ L₂ x, L₁.length = (readingLegs r.program nm (r.vacSplit i (K.wire N)).1).length →
        L₂.length = (readingLegs r.program nm (r.vacSplit i (K.wire N)).2).length →
        contentMap K (r.vacFull ops i) bV (L₁ ++ x :: L₂) =
          contentMap K r (r.faces[r.vacFaceIdx (r.graph.vacKb i)]'C.site.fj_lt).2.2 (L₁ ++ L₂) *
            (K.fixedVal (ops.baseTag N) [] [K.wire N]).f [x] []) ∧
      (∀ x, x < K.A.dim (K.wire N).1 → (K.fixedVal (ops.baseTag N) [] [K.wire N]).f [x] [] = vac (K.wire N) x) := by
  have hS := C.stage
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  obtain ⟨hP, hcr, -, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨dV, dM, bV, fb, hfaces, -, -, -, -, -, -, -, -, -, -, -, -, hkeep, hdVf, -, -, hbVf, -⟩ :=
    vacFull_facts hK hdim PL ops M hbl hvac hP hcr hfm hL hfm₂ hf hR hN hg hf₂ hR₂ hL₂ hg₂ hYn hon₁ hon₂ hv₂ hJ₂
  have gi : r.faces.getD (r.vacFaceIdx i) ([], [], 0) = r.faces[r.vacFaceIdx i] := List.getD_eq_getElem _ _ hfi
  have gj : r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0) = r.faces[r.vacFaceIdx (r.graph.vacKb i)] :=
    List.getD_eq_getElem _ _ hfj
  -- the legs of the face beyond
  have hold : ∀ it ∈ (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).2.1.flatten, VacOld r it := by
    intro it hit
    obtain ⟨E, hE, hitE⟩ := List.mem_flatten.mp hit
    have hmemf := List.getElem_mem hfj
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
    obtain ⟨w, -, hEw⟩ := vac_mem_entries (e := Equiv.refl (Fin r.graph.count)) hS.facesNodup.1 hmemf
      (hS.facesNodup.2.1 _ hmemf) (hS.facesNodup.2.2 _ hmemf) (List.getElem_mem hj)
    rw [hEw] at hitE
    exact vac_entry_old hS _ it hitE
  have hBL := vac_beyond_legs (M := K.wire N) (nm := nm) (a₁ := a₁) (a₂ := a₂) hcr hfj hold
    (fun κ pp inv hc => by
      obtain ⟨-, hκr⟩ := vacCross_key C hc
      obtain ⟨A, hA⟩ := C.site.near κ pp inv hc
      obtain ⟨B₁, B₂, hB⟩ := C.site.far κ pp inv hc
      rw [gi] at hA; rw [gj] at hB
      obtain ⟨-, kB, -⟩ := vac_keys hS.keyed hκr hfi hfj C.site.ne hA rfl hB rfl
      exact ⟨B₁, B₂, hB, fun it h => kB it (List.mem_append_left _ h), fun it h => kB it (List.mem_append_right _ h)⟩)
    (fun hc => by
      have hφ := (C.site.phi hc).1
      rw [gi] at hφ
      refine ⟨fun h => C.site.ne (vac_face_idx_eq hS.facesNodup.1 hfi hfj hφ h), by rw [← gj]; exact C.site.beyond hc,
        hS.facesNodup.2.2 _ (List.getElem_mem hfj)⟩)
  obtain ⟨-, -, -, ⟨A, hA₀, hA₁, hAw⟩, ⟨B, hB₂, -, hrd₁, -⟩⟩ := vac_readings C (K.wire N)
  have hnodes : ∀ it ∈ Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD (r.vacFaceIdx (r.graph.vacKb i))
      ([], [], 0)), it.node < (r.vacTrees i (K.wire N)).program.length := by
    intro it hit
    rw [hrd₁] at hit
    have hle : r.program.length ≤ (r.vacTrees i (K.wire N)).program.length := by
      rw [vacTrees_program, List.length_append]; omega
    rcases List.mem_append.mp hit with h | h
    · exact lt_of_lt_of_le (hYn it (List.mem_append_left _ h)) hle
    · rcases List.mem_cons.mp h with rfl | h
      · show vacNode r.program.length (r.vacCross i) < _
        rw [vacTrees_program, List.length_append]; exact vacNode_lt _ (K.wire N) _
      · exact lt_of_lt_of_le (hYn it (List.mem_append_right _ (by rw [hB₂]; exact List.mem_append_right _ h))) hle
  have hword := vacFull_word ops hfm hL hfm₂
  have hle : r.program.length ≤ (r.vacTrees i (K.wire N)).program.length := by
    rw [vacTrees_program, List.length_append]; omega
  have hnearlt : vacNode r.program.length (r.vacCross i) < (r.vacTrees i (K.wire N)).program.length := by
    rw [vacTrees_program, List.length_append]; exact vacNode_lt _ (K.wire N) _
  have hAn : ∀ it ∈ A, it.node < r.program.length := fun it h => vac_item_node_lt hS
    (vac_mem_allItems_of_face (List.getElem_mem hfi) (by rw [← gi, hA₀]; exact List.mem_append_left _ h))
  refine ⟨dV, bV, vacFull_faces_mapIdx C.site.ne hfaces, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the untouched contents
    intro k hk _ _ l
    have hmk := List.getElem_mem hk
    obtain ⟨g, hg', hgn⟩ := hF.2 _ hmk
    have hlt : (r.faces[k]).2.2 < r.exprs.length := by rw [← hgn]; exact (vac_formParts hS hF hg').1.1
    unfold contentMap
    rw [hkeep _ hlt]
  · -- the content of the disk
    intro o x ho hx
    have hlen : o.length = (nodeValue K r fm.map).tgt.length := by
      rw [vac_mapTgt hS hF hmem, hnode, gi, hS.contentWord _ (List.getElem_mem hfi), ← vacRec_readingLegs_length nm]
      exact ho
    unfold contentMap
    rw [hdVf o x hlen hx]
    simp only [wbVacMap, formTerm]
    rw [hdim]
  · -- the legs of the disk after the step
    have e₁ : Record.faceReading ((r.faces[r.vacFaceIdx i]).1, (r.vacFaceOf i (r.faces[r.vacFaceIdx i])).2.1, dV) =
        Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD (r.vacFaceIdx i) ([], [], 0)) := by
      rw [vacTrees_faces_eq, List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_map]
      rfl
    rw [e₁, hA₁, readingLegs_congr_prog_vi _ fun it hit => hword _ (by
      rcases List.mem_append.mp hit with h | h
      · exact lt_of_lt_of_le (hAn it h) hle
      · rw [List.mem_singleton] at h; subst h; exact hnearlt), ← gi, hA₀, vac_readingLegs_app, vac_readingLegs_app]
    have hAl : readingLegs (r.vacTrees i (K.wire N)).program (vacNm r nm i a₁ a₂) A = readingLegs r.program nm A := by
      unfold readingLegs
      exact List.flatMap_congr fun it h => vac_legs_old it (hAw it h).1 (hAn it h)
    rw [hAl, List.append_assoc]
    congr 1
    rcases hc : r.vacCross i with _ | ⟨κ, p, inv⟩
    · have hn : r.vacOldNear i = [] := by simp [Record.vacOldNear, hc]
      rw [hn]
      show (Record.vacNear r i).legs _ _ ++ [] = [] ++ [a₁]
      rw [Record.vacNear, vac_legs_near_none hc]; rfl
    · have hn : r.vacOldNear i = [⟨κ, some false, p⟩] := by simp [Record.vacOldNear, hc]
      rw [hn]
      show (Record.vacNear r i).legs _ _ ++ [] = ((⟨κ, some false, p⟩ : RItem).legs r.program nm ++ []) ++ [a₁]
      rw [Record.vacNear, vac_legs_near hc (hcr _ (by rw [hc]; rfl))]; simp
  · exact hBL.2
  · -- the legs of the face beyond after the step
    have e₁ : Record.faceReading ((r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1,
        (r.vacFaceOf i (r.faces[r.vacFaceIdx (r.graph.vacKb i)])).2.1, bV) =
        Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) := by
      rw [vacTrees_faces_eq, List.getD_eq_getElem _ _ (by simpa using hfj), List.getElem_map]
      rfl
    rw [e₁, readingLegs_congr_prog_vi _ fun it hit => hword _ (hnodes it hit)]
    exact hBL.1
  · -- the content of the face beyond
    intro L₁ L₂ x h₁ h₂
    unfold contentMap
    rw [vacRec_readingLegs_length nm] at h₁ h₂
    rw [hbVf L₁ L₂ x h₁ h₂, hnode₂, gj]
  · intro x hx
    rw [ops.base_fixed false N hN [x] [] (List.Forall₂.cons (by exact hx) List.Forall₂.nil) List.Forall₂.nil]
    exact hvacL N hN x

end Faces

end SymPlGH.Paper.Section14Record
