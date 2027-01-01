module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShapesOut

/-!
# The unshaded bigon on records: the disk after the vacuum step (Theorem 14.10, `The content`)

When the form of the disk has the left wire `N` (`M` its letter), the disk after the vacuum step reads the first sides
of `psX`, of `psY` and the new leg `a₁`, with the naming `vacNm r nm i a₁ a₂`, and its content, the emitted vector, is
a vector on the old target followed by `M^∨` (`vacFull_diskUnrotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}
  {nm : Naming} {a₁ a₂ : ℕ}

theorem stackFirst_snoc_vi (ps : StripStack) (x : Word × List ℕ × List ℕ) :
    stackFirst (ps ++ [x]) = stackFirst ps ++ x.2.1 := by
  simp [stackFirst]

theorem vac_formOfNode_mem {c : ℕ} {fm : BVForm} (h : r.formOfNode c = some fm) : fm ∈ r.forms ∧ fm.node = c := by
  unfold Record.formOfNode at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem readingLegs_congr_prog_vi {ws ws' : WordProgram} (nm : Naming) {E : List RItem}
    (h : ∀ it ∈ E, ws'.word it.node = ws.word it.node) : readingLegs ws' nm E = readingLegs ws nm E := by
  unfold readingLegs RItem.legs
  exact List.flatMap_congr fun it hit => by rw [h it hit]

/-- The face holding a dart is the face of the index `vacFaceIdx`. -/
theorem vac_face_of_mem (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1) :
    r.vacFaceIdx j < r.faces.length ∧ f = r.faces.getD (r.vacFaceIdx j) ([], [], 0) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  have hlt : r.vacFaceIdx j < r.faces.length := by
    unfold Record.vacFaceIdx
    exact List.findIdx_lt_length_of_exists ⟨r.faces[k], List.getElem_mem hk, by simpa using hj⟩
  have hget : decide (j ∈ (r.faces[r.vacFaceIdx j]'hlt).1) = true := List.findIdx_getElem (w := hlt)
  have := vac_dart_face_eq hnd hk hlt hj (by simpa using hget)
  subst this
  exact ⟨hlt, (List.getD_eq_getElem _ _ hlt).symm⟩

/-- **The disk after the vacuum step.** -/
theorem vacFull_diskUnrotated (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) {N : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    {psX psY : StripStack} {Y : Word} (hD : DiskUnrotated K r nm i psX psY Y) :
    DiskUnrotated K (r.vacFull ops i) (vacNm r nm i a₁ a₂) i psX (psY ++ [([K.wire N], [a₁], [a₂])])
      (Y ++ WordNode.dualWord [K.wire N]) := by
  have hS := C.stage
  obtain ⟨f₀, hf₀, hi₀, hF₀, hrd₀, hsrc₀, htgt₀⟩ := hD
  obtain ⟨-, hf₀e⟩ := vac_face_of_mem hS.facesNodup.1 hf₀ hi₀
  subst hf₀e
  obtain ⟨hP, hcr, -, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨dV, dM, bV, fb, hfaces, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdVt, -⟩ :=
    vacFull_facts hK hdim PL ops M hbl hvac hP hcr hfm hL hfm₂ hf hR hN hg hf₂ hR₂ hL₂ hg₂ hYn hon₁ hon₂ hv₂ hJ₂
  have hfi := C.site.fi_lt
  have hne := C.site.ne
  obtain ⟨hlen', hface'⟩ := vac_face_full C (K.wire N) hfaces
  obtain ⟨-, hparts, -, ⟨A, hA₀, hA₁, hAw⟩, -⟩ := vac_readings C (K.wire N)
  obtain ⟨e₁, e₂, e₃⟩ := hface' _ hfi
  rw [if_neg hne, if_pos rfl] at e₃
  have hdV : dV = vacDiskNode r.exprs.length fm.right := by
    rw [← e₃, vacFull_disk_content ops hfm hL hfi hne]
  subst hdV
  have hext := vacFull_ext_trees ops hfm hL
  refine ⟨(r.vacFull ops i).faces.getD (r.vacFaceIdx i) ([], [], 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact hfi)]; exact List.getElem_mem _
  · rw [e₁, (hparts _).1]; exact hi₀
  · have hg : (r.vacFull ops i).graph = r.graph := (vacSame_full ops hfm hL).graph
    rw [e₁, (hparts _).1, hg]; exact hF₀
  · have hrd : Record.faceReading ((r.vacFull ops i).faces.getD (r.vacFaceIdx i) ([], [], 0)) = A ++ [r.vacNear i] := by
      unfold Record.faceReading; rw [e₂]; exact hA₁
    have hAn : ∀ it ∈ A, it.node < r.program.length := fun it hit =>
      vac_item_node_lt hS (vac_mem_allItems_of_face hf₀ (by rw [hA₀]; exact List.mem_append_left _ hit))
    have hlt : vacNode r.program.length (r.vacCross i) < (r.vacTrees i (K.wire N)).program.length := by
      rw [vacTrees_program, List.length_append]; exact vacNode_lt _ (K.wire N) _
    rw [hrd, readingLegs_congr_prog_vi (ws := (r.vacTrees i (K.wire N)).program) _ (fun it hit => by
      rcases List.mem_append.mp hit with h | h
      · exact hext.word _ (lt_of_lt_of_le (hAn it h) (by rw [vacTrees_program, List.length_append]; omega))
      · simp only [List.mem_singleton] at h; subst h; exact hext.word _ hlt)]
    rw [vac_readingLegs_app, vac_readingLegs_old (fun it hit => ⟨(hAw it hit).1, hAn it hit⟩), stackFirst_snoc_vi,
      ← List.append_assoc, ← hrd₀, hA₀, vac_readingLegs_app]
    rcases Option.eq_none_or_eq_some (r.vacCross i) with hc | ⟨⟨κ, p, inv⟩, hc⟩
    · have eN : r.vacOldNear i = [] := by simp [Record.vacOldNear, hc]
      rw [eN]
      simp only [readingLegs, List.flatMap_nil, List.append_nil, List.flatMap_cons, Record.vacNear]
      rw [vac_legs_near_none hc]
    · have eN : r.vacOldNear i = [⟨κ, some false, p⟩] := by simp [Record.vacOldNear, hc]
      have hp : p < r.program.length := hcr _ hc
      rw [eN]
      simp only [readingLegs, List.flatMap_nil, List.append_nil, List.flatMap_cons, Record.vacNear]
      rw [vac_legs_near hc hp, List.append_assoc]
  · rw [e₃]; exact vacFull_disk_src ops hfm hL
  · rw [e₃, hdVt, vac_mapTgt hS hF hmem, hnode, htgt₀]

end SymPlGH.Paper.Section14Record
