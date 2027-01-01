module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvSplit

/-!
# The unshaded bigon on records: the record after the disk step (Theorem 14.10, `The content`)

After the joined crossing (`Record.vacTrees`) the expressions are those of the old record; after the disk step they
keep their invariants: well typed, typechecked, backward, linear, with free contents and maps and forms of distinct
nodes with distinct maps; the emitted vector and its map `G` have the target items of the old content followed by the
dual of the letter `M` (`vac_disk_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- The mapsFree clause of the invariants. -/
def MapsFreeVI (s : Record) : Prop :=
  ∀ fm ∈ s.forms, fm.map ∉ s.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ s.exprs.flatMap ENode.mapRefs → ∃ b, s.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ s.faces, fm.map ≠ f.2.2

theorem vacTrees_contents (r : Record) (i : ℕ) (M : Letter) :
    (r.vacTrees i M).faces.map (fun f => f.2.2) = r.faces.map (fun f => f.2.2) := by
  have := congrArg (List.map fun x : List ℕ × ℕ × ℕ => x.2.2) (vacTrees_faces_shape r i M)
  simp only [List.map_map] at this; exact this

theorem forall_contents {r r' : Record} (h : r'.faces.map (fun f => f.2.2) = r.faces.map (fun f => f.2.2))
    {P : ℕ → Prop} (hP : ∀ f ∈ r.faces, P f.2.2) : ∀ f ∈ r'.faces, P f.2.2 := by
  intro f hf
  have : f.2.2 ∈ r.faces.map (fun f => f.2.2) := by rw [← h]; exact List.mem_map_of_mem hf
  obtain ⟨g, hg, e⟩ := List.mem_map.mp this
  rw [← e]; exact hP g hg

/-- **The record after the disk step.** -/
theorem vac_disk_stage (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) {N : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N) :
    let r₁ := r.vacTrees i (K.wire N)
    let r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁
    r₁.ApplySwap r₂ (r.vacFaceIdx i) fm
        ⟨vacDiskNode r.exprs.length fm.right, fm.right, none, vacDiskMap r.exprs.length fm.right⟩
        (vacDiskNodes ops ops.unitTag r.exprs.length fm.map r.program.length r₁.program.length
          (r₁.program.length + 1) fm.right) ∧
      OldExprs K r₂ ∧ r₂.ExprTyped K ∧ r₂.ExprsBackward ∧ r₂.ExprsLinear ∧ r₂.ContentsFree ∧ MapsFreeVI r₂ ∧
      ((r₂.forms.map BVForm.node).Nodup ∧ (r₂.forms.map BVForm.map).Nodup) ∧ Record.FaceSwap.OldBelow r₂ ∧
      r.Extends r₂ ∧ (∀ j < r.exprs.length, nodeValue K r₂ j = nodeValue K r j) ∧
      (∀ j < r.exprs.length, r₂.exprLegs K j = r.exprLegs K j) ∧
      ∃ its : List (List Item), r.exprLegs K fm.node = some ([], its.flatten) ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord r.program l).length = (r.program.word it.node).length)
          (Record.faceReading (r.faces.getD (r.vacFaceIdx i) ([], [], 0))) its ∧
        r₂.exprLegs K (vacDiskNode r.exprs.length fm.right) = some ([], its.flatten ++ [Item.node r₁.program.length false]) ∧
        ∃ S, r₂.exprLegs K (vacDiskMap r.exprs.length fm.right) = some (S, its.flatten ++ [Item.node r₁.program.length false]) := by
  intro r₁ r₂
  have hS := C.stage
  obtain ⟨hP, hcr, -, -⟩ := vac_inputs C hF
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  have hfi := C.site.fi_lt
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have ext₀ : r.Extends r₁ := vacTrees_extends r i (K.wire N)
  have hP₁ : VacProg r₁ := vacTrees_vacProg hP (K.wire N) hcr
  have hl₁ : r₁.exprs = r.exprs := rfl
  have O₁ : OldExprs K r₁ := ⟨hP₁.1, hP₁.2, wellTyped_extend hO ext₀ fun i h₁ h₂ => absurd h₂ (by
    rw [hl₁]; omega), hK⟩
  have T₁ : r₁.ExprTyped K := exprTyped_extend_of hO ext₀ hS.exprTyped hS.exprBackward fun i hi hle =>
    absurd hi (by rw [hl₁]; omega)
  have B₁ : r₁.ExprsBackward := exprsBackward_congr hl₁ hS.exprBackward
  have hc₁ : (r₁.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = fm.node := by
    rw [((vac_readings C (K.wire N)).2.1 _).2.1, hnode]
  have hfi₁ : r.vacFaceIdx i < r₁.faces.length := by rw [(vac_readings C (K.wire N)).1]; exact hfi
  have hA := vacDisk_applySwap ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ hfi₁ hc₁ hmem hf.2.1
  -- the facts of the disk step
  have hpA : r.program.length < r₁.program.length := by
    rw [vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have hf₁ : r₁.FormSoundAt K Kt fm := FormSoundAt_congr_pe rfl rfl (formSoundAt_keep (fun j hj =>
    nodeValue_extend hK ext₀ hS.backward hS.exprsBelow j hj) ext₀ hf)
  have keep₁ : ∀ j < r.exprs.length, nodeValue K r₁ j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK ext₀ hS.backward hS.exprsBelow j hj
  obtain ⟨-, -, -, -, -, d₆, d₇, -, -, -, -⟩ := vacDiskStep_facts hK hdim PL ops M hbl hvac (vac := vac) hP₁ hf₁ hR hL
    hN hpA (vacTrees_word_pA r i (K.wire N)) (by rw [keep₁ _ hf.2.1]; exact hg) (r.vacFaceIdx i)
  -- the items of the old content and of its map
  have hmemF : r.faces.getD (r.vacFaceIdx i) ([], [], 0) ∈ r.faces := by
    rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem _
  obtain ⟨its, hits, hfa⟩ := hS.contentItems _ hmemF
  obtain ⟨Sj, Tj, hn₀, hm₀⟩ := hS.formItems fm hmem
  have hn₁ := hn₀
  have hTj : Tj = its.flatten := by rw [hnode, hits] at hn₀; simp at hn₀; exact hn₀.symm
  have hJ₁ : r₁.exprLegs K fm.map = some (Sj, Tj) := by
    rw [exprLegs_extend hK ext₀ hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hf.2.1, hm₀]
  have hJs₀ : (nodeValue K r₁ fm.map).src = K.baseWordOf fm.right fm.left := by
    rw [keep₁ _ hf.2.1, hf.2.2.1]; exact (vacBaseOf_shape ops hR hLb).2
  -- the typing of the disk nodes
  have hty : (∀ k (hk : k < (vacDiskNodes ops ops.unitTag r.exprs.length fm.map r.program.length r₁.program.length
        (r₁.program.length + 1) fm.right).length), VTyped r₂.program (r₂.exprLegs K (r₁.exprs.length + k))
        (nodeValue K r₂ (r₁.exprs.length + k))) ∧ r₂.ExprTypedFrom K r₁.exprs.length ∧
      r₂.exprLegs K (vacDiskNode r.exprs.length fm.right) = some ([], Tj ++ [Item.node r₁.program.length false]) ∧
      ∃ S, r₂.exprLegs K (vacDiskMap r.exprs.length fm.right) = some (S, Tj ++ [Item.node r₁.program.length false]) := by
    rcases hRc : fm.right with _ | b
    · obtain ⟨a, b', c, d⟩ := vacDisk_typed_none ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ O₁ hRc hpA
        (vacTrees_word_pA r i (K.wire N)) hf.2.1 (by rw [hJs₀, hRc, hL]; rfl) hJ₁
      refine ⟨fun k hk => a k (by simpa [vacDiskNodes] using hk), b', ?_, ⟨[], ?_⟩⟩
      · simp only [vacDiskNode]; exact c
      · simp only [vacDiskMap]; exact d
    · obtain ⟨a, b', c, d⟩ := vacDisk_typed_some ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ O₁ hRc hpA
        (vacTrees_word_pA r i (K.wire N)) hf.2.1 (by rw [hJs₀, hRc, hL]; rfl) hJ₁
      refine ⟨fun k hk => a k (by simpa [vacDiskNodes] using hk), b', ?_, ⟨[Item.node (r₁.program.length + 1) false], ?_⟩⟩
      · simp only [vacDiskNode]; exact c
      · simp only [vacDiskMap]; exact d
  obtain ⟨hty₁, hty₂, hty₃, hty₄⟩ := hty
  obtain ⟨hbk, -⟩ := vacDiskNodes_refs ops ops.unitTag r.exprs.length fm.map r.program.length r₁.program.length
    (r₁.program.length + 1) fm.right hf.2.1
  obtain ⟨g₁, g₂, g₃⟩ := vac_global_extend O₁ T₁ B₁ hA.applyExtends hA.exprs hty₁ hty₂ hbk d₆
  -- the old invariants of `r₁`
  have hcon₁ := vacTrees_contents r i (K.wire N)
  have OB₁ : Record.FaceSwap.OldBelow r₁ := ⟨fun h hh => ⟨(hF.1 h hh).1, (hF.1 h hh).2.1⟩,
    forall_contents (P := fun c => c < r.exprs.length) hcon₁ fun f hf' => by obtain ⟨g, hg', e⟩ := hF.2 f hf'; rw [← e]; exact (hF.1 g hg').1⟩
  have CF₁ : r₁.ContentsFree := ⟨by rw [hcon₁]; exact hS.contentsFree.1,
    forall_contents (P := fun c => c ∉ r.exprs.flatMap ENode.refs) hcon₁ hS.contentsFree.2⟩
  have MF₁ : MapsFreeVI r₁ := fun g hg' => ⟨(hS.mapsFree g hg').1, (hS.mapsFree g hg').2.1,
    forall_contents (P := fun c => g.map ≠ c) hcon₁ (hS.mapsFree g hg').2.2⟩
  have ext₂ : r.Extends r₂ := ext₀.vacTrans hA.applyExtends
  refine ⟨hA, g₁, g₂, g₃, hA.applyLinear hS.exprLinear B₁ (hS.mapsFree fm hmem).1 hf.2.1,
    hA.applyContentsFree OB₁ B₁ CF₁ (forall_contents (P := fun c => fm.map ≠ c) hcon₁ (hS.mapsFree fm hmem).2.2),
    hA.applyMapsFree OB₁ B₁ MF₁ hS.formsNodup, hA.applyFormsNodup OB₁ hS.formsNodup, ?_, ext₂,
    fun j hj => nodeValue_extend hK ext₂ hS.backward hS.exprsBelow j hj,
    fun j hj => exprLegs_extend hK ext₂ hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) j hj,
    its, by rw [← hTj]; exact hn₁, hfa, by rw [← hTj]; exact hty₃, by rw [← hTj]; exact hty₄⟩
  -- the nodes and maps of the forms and the contents lie below the nodes after the disk step
  have hlen : r₁.exprs.length ≤ r₂.exprs.length := hA.applyExtends.length_le
  refine ⟨fun h hh => ?_, fun f hf' => ?_⟩
  · rw [hA.forms] at hh
    rcases mem_forms_replace hh with rfl | ⟨hh, -⟩
    · exact ⟨hA.node_new.2, hA.map_new.2⟩
    · have := OB₁.forms h hh; omega
  · have hc : f.2.2 ∈ (r₁.faces.map fun f => f.2.2).set (r.vacFaceIdx i) (vacDiskNode r.exprs.length fm.right) := by
      have := List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.2) hf'
      rw [hA.faces, map_content_modify] at this; exact this
    rcases set_mem_cases hc with e | ⟨j, hj, -, e⟩
    · rw [e]; exact hA.node_new.2
    · have := OB₁.faces (r₁.faces[j]'(by simpa using hj)) (List.getElem_mem _)
      rw [← e]; simp only [List.getElem_map]; omega

end SymPlGH.Paper.Section14Record
