module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvDiskStage

/-!
# The unshaded bigon on records: the record after the step of the face beyond (Theorem 14.10, `The content`)

After the step of the face beyond, the record after the vacuum step keeps the invariants of the expressions: well
typed, typechecked, backward, linear, with free contents and maps and forms of distinct nodes with distinct maps; the
content of the face beyond and its map have the target items `T₁ pA T₂`, `T₁ T₂` the items of the old content cut at
the parts `Y₁ Y₂` of its reading (`vac_beyond_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem vac_item_word_ne_nil {r : Record} (hne : ∀ p < r.program.length, r.program.word p ≠ []) {it : Item}
    (h : it.InProgram r.program) : it.word r.program ≠ [] := by
  rcases it with ⟨p, _ | _⟩ | a
  · exact hne p h
  · intro e; apply hne p h
    have := congrArg List.length e
    simp only [Item.word, WordNode.dualWord, List.length_map, List.length_reverse, List.length_nil] at this
    exact List.length_eq_zero_iff.mp this
  · simp [Item.word]

/-- **The record after the vacuum step**, its expressions. -/
theorem vac_beyond_stage (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) {N : ℕ} {fm fm₂ : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    let r₁ := r.vacTrees i (K.wire N)
    let r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁
    let rf := vacRotStep ops r (r.vacSplit i (K.wire N)).2
      (vacJuxtStep ops N r.program.length (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r₂, fm₂)))
    let r' := r.vacFull ops i
    (∃ new, r₂.FaceSwap r' (r.vacFaceIdx (r.graph.vacKb i)) fm₂ rf.2 new) ∧
      r'.program = rf.1.program ∧ r'.exprs = rf.1.exprs ∧
      OldExprs K r' ∧ r'.ExprTyped K ∧ r'.ExprsBackward ∧ r'.ExprsLinear ∧ r'.ContentsFree ∧ MapsFreeVI r' ∧
      ((r'.forms.map BVForm.node).Nodup ∧ (r'.forms.map BVForm.map).Nodup) ∧ Record.FaceSwap.OldBelow r' ∧
      r.Extends r' ∧
      ∃ its₁ its₂ : List (List Item), r.exprLegs K fm₂.node = some ([], (its₁ ++ its₂).flatten) ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord r.program l).length = (r.program.word it.node).length) (r.vacSplit i (K.wire N)).1 its₁ ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord r.program l).length = (r.program.word it.node).length) (r.vacSplit i (K.wire N)).2 its₂ ∧
        r'.exprLegs K rf.2.node = some ([], its₁.flatten ++ [Item.node r.program.length false] ++ its₂.flatten) ∧
        ∃ S, r'.exprLegs K rf.2.map = some (S, its₁.flatten ++ [Item.node r.program.length false] ++ its₂.flatten) := by
  intro r₁ r₂ rf r'
  have hS := C.stage
  obtain ⟨hA, O₂, T₂, B₂, L₂, CF₂, MF₂, ND₂, OB₂, ext₂, keep₂, keepL₂, -⟩ :=
    vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  have hcne : fm.node ≠ fm₂.node := by
    rw [hnode, hnode₂]; exact contents_ne hS.contentsFree.1 hfi hfj hne
  -- the inputs of the step of the face beyond, on `r₂`
  have hf₂' : r₂.FormSoundAt K Kt fm₂ := formSoundAt_keep keep₂ ext₂ hf₂
  have hpA₁ : r.program.length < r₁.program.length := by
    rw [vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have hpA : r.program.length < r₂.program.length := lt_of_lt_of_le hpA₁ hA.applyExtends.programLength_le
  have hpw : r₂.program.word r.program.length = [K.wire N] := by
    rw [hA.applyExtends.word _ hpA₁, vacTrees_word_pA]
  have hYn₂ : ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2,
      it.node < r₂.program.length ∧ r₂.program.word it.node = r.program.word it.node := fun it hit =>
    ⟨lt_of_lt_of_le (hYn it hit) ext₂.programLength_le, ext₂.word _ (hYn it hit)⟩
  have hYne : ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2, r.itemWord it ≠ [] := by
    intro it hit e
    have := congrArg List.length e
    rw [vac_length_itemWord] at this
    exact hS.wordsNonempty _ (hYn it hit) (List.length_eq_zero_iff.mp this)
  -- the items of the old content of the face beyond
  obtain ⟨-, -, -, -, ⟨B, hB₂, hrd, -, -⟩⟩ := vac_readings C (K.wire N)
  have hmemF : r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0) ∈ r.faces := by
    rw [List.getD_eq_getElem _ _ hfj]; exact List.getElem_mem _
  obtain ⟨its₁, its₂, hl₀, hfa₁, hfa₂, hw₁, hw₂⟩ := content_items_split hS hmemF
    (Y₁ := (r.vacSplit i (K.wire N)).1) (Y₂ := (r.vacSplit i (K.wire N)).2) (by rw [hrd, hB₂, List.append_assoc])
  obtain ⟨S₂, T₂', hn₂', hm₂'⟩ := hS.formItems fm₂ hmem₂
  have hT : T₂' = (its₁ ++ its₂).flatten := by
    rw [hnode₂, hl₀] at hn₂'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hn₂'; exact hn₂'.symm
  have hlt₂ : fm₂.node < r.exprs.length := hf₂.1
  have hon : ∀ it ∈ (its₁ ++ its₂).flatten, it.InProgram r.program := by
    rw [← hT]; exact items_inProgram_of_legs hS.typed hlt₂ hn₂'
  obtain ⟨more, hmore⟩ := ext₂.program
  have hc : r₂.exprLegs K fm₂.node = some ([], its₁.flatten ++ its₂.flatten) := by
    rw [keepL₂ _ hlt₂, hnode₂, hl₀, List.flatten_append]
  have hm : r₂.exprLegs K fm₂.map = some (S₂, its₁.flatten ++ its₂.flatten) := by
    rw [keepL₂ _ hf₂.2.1, hm₂', hT, List.flatten_append]
  have hon' : ∀ it ∈ its₁.flatten ++ its₂.flatten, it.InProgram r.program := by
    rw [← List.flatten_append]; exact hon
  have hw₁' : itemsWord r₂.program its₁.flatten = (r.vacSplit i (K.wire N)).1.flatMap r.itemWord := by
    rw [hmore, itemsWord_append_prog _ _ _ fun it h => hon' it (List.mem_append_left _ h), hw₁]
  have hw₂' : itemsWord r₂.program its₂.flatten = (r.vacSplit i (K.wire N)).2.flatMap r.itemWord := by
    rw [hmore, itemsWord_append_prog _ _ _ fun it h => hon' it (List.mem_append_right _ h), hw₂]
  have hne' : ∀ it ∈ its₁.flatten ++ its₂.flatten, it.word r₂.program ≠ [] := fun it h => by
    rw [hmore, Item.word_append _ _ _ (hon' it h)]; exact vac_item_word_ne_nil hS.wordsNonempty (hon' it h)
  obtain ⟨z₁, z₂, z₃, z₄, ⟨S', z₅⟩⟩ := vacBeyond_typed hK hdim PL ops hrot M hbl r (r.vacSplit i (K.wire N)).1
    (r.vacSplit i (K.wire N)).2 (N := N) (pA := r.program.length) (r := r₂) (fm := fm₂) O₂ T₂ B₂ hf₂' hR₂ hL₂ hN hpA hpw
    hYn₂ hYne hon₁ hon₂ (by rw [keep₂ _ hf₂.1]; exact hv₂) (by rw [keep₂ _ hf₂.2.1]; exact hJ₂)
    (by rw [keep₂ _ hf₂.2.1]; exact hg₂) hc hm hw₁' hw₂' hne'
  -- the record after the vacuum step
  have hR_eq : r' = (rf.1.vacSetContent (r.vacFaceIdx (r.graph.vacKb i)) rf.2.node).vacSetForm fm₂.node rf.2 :=
    vacFull_eq ops hfm hL hfm₂
  have hpR : r'.program = rf.1.program := by rw [hR_eq]; rfl
  have heR : r'.exprs = rf.1.exprs := by rw [hR_eq]; rfl
  -- the replacement at the face beyond
  have hfj₂ : r.vacFaceIdx (r.graph.vacKb i) < r₂.faces.length := by
    rw [hA.faces, List.length_modify, (vac_readings C (K.wire N)).1]; exact hfj
  have hcj : r₂.contentOf (r.vacFaceIdx (r.graph.vacKb i)) = fm₂.node := by
    unfold Record.contentOf
    rw [hA.faces, getD_modify_lt _ _ _ _ _ (by rw [(vac_readings C (K.wire N)).1]; exact hfj), if_neg hne,
      ((vac_readings C (K.wire N)).2.1 _).2.1, hnode₂]
  have hmem₂' : fm₂ ∈ r₂.forms := by
    rw [hA.forms]; exact List.mem_map.mpr ⟨fm₂, hmem₂, by rw [if_neg (Ne.symm hcne)]⟩
  obtain ⟨new, hFS, -⟩ := vacBeyond_faceSwap ops r N r.program.length (r.vacFaceIdx (r.graph.vacKb i)) fm₂
    (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2 r₂ hfj₂ hcj hmem₂' (lt_of_lt_of_le hf₂.1 ext₂.length_le)
    (lt_of_lt_of_le hf₂.2.1 ext₂.length_le)
  have hFS' : r₂.FaceSwap r' (r.vacFaceIdx (r.graph.vacKb i)) fm₂ rf.2 new := by
    rw [hR_eq]; exact hFS
  obtain ⟨mf₁, -, mf₃⟩ := MF₂ fm₂ hmem₂'
  have hlt' : fm₂.node < r₂.exprs.length ∧ fm₂.map < r₂.exprs.length := OB₂.forms fm₂ hmem₂'
  refine ⟨⟨new, hFS'⟩, hpR, heR, ⟨by rw [hpR]; exact z₁.backward, by rw [hpR, heR]; exact z₁.below,
    vac_wellTyped_congr_pe hpR heR z₁.typed, hK⟩, vac_exprTyped_congr_pe hpR heR z₂, exprsBackward_congr heR z₃,
    hFS'.exprsLinear L₂ B₂ CF₂ mf₁ mf₃ hlt', hFS'.contentsFree OB₂ B₂ CF₂ mf₃,
    hFS'.mapsFree OB₂ B₂ CF₂ MF₂ ND₂, hFS'.formsNodup OB₂ ND₂, ?_, ext₂.vacTrans hFS'.extends_,
    its₁, its₂, by rw [hnode₂, hl₀], hfa₁, hfa₂, by rw [exprLegs_congr_pe hpR heR]; exact z₄,
    ⟨S', by rw [exprLegs_congr_pe hpR heR]; exact z₅⟩⟩
  have hlen : r₂.exprs.length ≤ r'.exprs.length := hFS'.extends_.length_le
  refine ⟨fun h hh => ?_, fun f hf' => ?_⟩
  · rw [hFS'.forms] at hh
    rcases mem_forms_replace hh with rfl | ⟨hh, -⟩
    · exact ⟨hFS'.node_new.2, hFS'.map_new.2⟩
    · have := OB₂.forms h hh; exact ⟨lt_of_lt_of_le this.1 hlen, lt_of_lt_of_le this.2 hlen⟩
  · have hc' : f.2.2 ∈ (r₂.faces.map fun f => f.2.2).set (r.vacFaceIdx (r.graph.vacKb i)) rf.2.node := by
      have := List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.2) hf'
      rw [hFS'.faces, map_content_modify] at this; exact this
    rcases set_mem_cases hc' with e | ⟨j, hj, -, e⟩
    · rw [e]; exact hFS'.node_new.2
    · have := OB₂.faces (r₂.faces[j]'(by simpa using hj)) (List.getElem_mem _)
      rw [← e]; simp only [List.getElem_map]; exact lt_of_lt_of_le this hlen

end SymPlGH.Paper.Section14Record
