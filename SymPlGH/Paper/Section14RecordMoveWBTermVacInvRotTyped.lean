module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvDiskTyped

/-!
# The unshaded bigon on records: a rotation at the face beyond has its items (Theorem 14.10, `The content`)

The rotation of a content with its form by the letters of nonempty items `Y` (`vacRotStep`) writes the dual chain of
`Y` and then the nodes of `Record.rotFace` across it. On a record whose only face holds the node of the form the two
records have the same program and expressions, so `rotFace_typed` applies: when the target items of the content and
of its map start with items `T₁` spelling the strings of `Y`, the record stays well typed and typechecked, and the new
content and map have the target items `T₂ T₁` (`vacRot_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit}

theorem exprLegs_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) (i : ℕ) :
    r'.exprLegs K i = r.exprLegs K i := by
  unfold Record.exprLegs; rw [hp, he]

theorem vac_wellTyped_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : r.WellTyped K) : r'.WellTyped K := by
  intro i hi
  rw [he] at hi
  obtain ⟨src, tgt, e, h₁, h₂, h₃⟩ := h i hi
  exact ⟨src, tgt, by rw [exprLegs_congr_pe hp he, e], by rw [hp, nodeValue_congr_pe K hp he, h₁],
    by rw [hp, nodeValue_congr_pe K hp he, h₂], by rw [hp]; exact h₃⟩

theorem vac_exprTyped_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : r.ExprTyped K) : r'.ExprTyped K := by
  intro i hi
  have hi' : i < r.exprs.length := by rw [← he]; exact hi
  have := h i hi'
  have e : r'.exprs[i] = r.exprs[i] := by simp only [he]
  rw [e]
  revert this
  cases r.exprs[i] <;> simp only [nodeValue_congr_pe K hp he] <;> exact id

theorem exprsBackward_congr {r r' : Record} (he : r'.exprs = r.exprs) (h : r.ExprsBackward) : r'.ExprsBackward := by
  intro i hi c hc
  have hi' : i < r.exprs.length := by rw [← he]; exact hi
  have e : r'.exprs[i] = r.exprs[i] := by simp only [he]
  rw [e] at hc
  exact h i hi' c hc

/-- The old invariants of the expressions, kept by words appended to the program. -/
theorem OldExprs.pushWords {r : Record} (hO : OldExprs K r) (ns : List (WordNode ℕ ℕ))
    (hns : ∀ k (hk : k < ns.length), vacRefsBelow (r.program.length + k) ns[k]) :
    OldExprs K (r.vacPushWords ns) := by
  have hext : r.Extends (r.vacPushWords ns) := vacPushWords_extends r ns
  refine ⟨backward_append hO.backward hns, fun e he => ?_, wellTyped_extend hO hext fun i h₁ h₂ => ?_, hO.detached⟩
  · exact vacNodesBelow_mono hext.programLength_le e (hO.below e he)
  · exact absurd h₂ (by simp [Record.vacPushWords]; omega)

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A rotation by nonempty items keeps the items**, and moves the items of the strings of `Y` to the end. -/
theorem vacRot_typed (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) (r₀ : Record) {Y : List RItem} (hY : Y ≠ []) (rf : Record × BVForm)
    (hO : OldExprs K rf.1) (hf : rf.1.FormSoundAt K Kt rf.2) (hR : OptBank bank true rf.2.right)
    (hL : OptBank bank false rf.2.left)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length ∧ rf.1.program.word it.node = r₀.program.word it.node)
    (hYne : Y.flatMap r₀.itemWord ≠ []) (hYon : MagicBlocks.OnWord letters (Y.flatMap r₀.itemWord))
    {S T₁ T₂ : List Item} (hc : rf.1.exprLegs K rf.2.node = some ([], T₁ ++ T₂))
    (hm : rf.1.exprLegs K rf.2.map = some (S, T₁ ++ T₂))
    (hw : itemsWord rf.1.program T₁ = Y.flatMap r₀.itemWord) (hne : ∀ it ∈ T₁, it.word rf.1.program ≠ [])
    (hT : rf.1.ExprTyped K) (hBk : rf.1.ExprsBackward) :
    (vacRotStep ops r₀ Y rf).1.WellTyped K ∧
      (vacRotStep ops r₀ Y rf).1.exprLegs K (vacRotStep ops r₀ Y rf).2.node = some ([], T₂ ++ T₁) ∧
      (∃ S', (vacRotStep ops r₀ Y rf).1.exprLegs K (vacRotStep ops r₀ Y rf).2.map = some (S', T₂ ++ T₁)) ∧
      (vacRotStep ops r₀ Y rf).1.ExprTyped K := by
  rw [vacRotStep_eq ops r₀ hY rf]
  set ch := dualChain r₀ rf.1.program.length Y with hch
  set s₁ := rf.1.vacPushWords ch.1 with hs₁
  obtain ⟨hrefs, -, -⟩ := dualChain_refs r₀ Y rf.1.program.length fun it hit => (hYn it hit).1
  obtain ⟨hpl, hpw⟩ := word_dualChain r₀ Y rf.1.program hY hYn
  have hO₁ : OldExprs K s₁ := hO.pushWords ch.1 hrefs
  have hext : rf.1.Extends s₁ := vacPushWords_extends _ _
  -- the record with one face, holding the node of the form
  set s : Record := { s₁ with faces := [([], [], rf.2.node)], forms := [rf.2] } with hs
  have hsp : s.program = s₁.program := rfl
  have hse : s.exprs = s₁.exprs := rfl
  have hOs : OldExprs K s := ⟨hO₁.backward, hO₁.below, vac_wellTyped_congr_pe hsp hse hO₁.typed, hO₁.detached⟩
  have hfo : s.formOfNode (s.contentOf 0) = some rf.2 := by
    simp [Record.formOfNode, Record.contentOf, hs]
  have hp : ch.2 < s.program.length := by
    show ch.2 < (rf.1.program ++ ch.1).length; rw [List.length_append]; exact hpl
  have hpw' : s.program.word ch.2 = WordNode.dualWord (Y.flatMap r₀.itemWord) := hpw
  have hc' : s.exprLegs K rf.2.node = some ([], T₁ ++ T₂) := by
    rw [exprLegs_congr_pe hsp hse, exprLegs_extend hO.detached hext hO.backward hO.below
      (itemsOn_of_wellTyped hO.typed) _ hf.1, hc]
  have hm' : s.exprLegs K rf.2.map = some (S, T₁ ++ T₂) := by
    rw [exprLegs_congr_pe hsp hse, exprLegs_extend hO.detached hext hO.backward hO.below
      (itemsOn_of_wellTyped hO.typed) _ hf.2.1, hm]
  have hT₁on : ∀ it ∈ T₁, it.InProgram rf.1.program := by
    obtain ⟨src, tgt, e, -, -, hon⟩ := hO.typed rf.2.node hf.1
    rw [hc] at e; cases e
    exact fun it hit => hon it (List.mem_append_right _ (List.mem_append_left _ hit))
  obtain ⟨more, hmore⟩ := hext.program
  have hw' : itemsWord s.program T₁ = WordNode.dualWord (s.program.word ch.2) := by
    rw [hpw', vac_dualWord_dualWord, hsp, hmore, itemsWord_append_prog _ _ _ hT₁on, hw]
  have hne' : ∀ it ∈ T₁, it.word s.program ≠ [] := fun it hit => by
    rw [hsp, hmore, Item.word_append _ _ _ (hT₁on it hit)]; exact hne it hit
  have hf' : s.FormSoundAt K Kt rf.2 := FormSoundAt_congr_pe hsp hse (FormSoundAt_congr_pe rfl rfl (by
    obtain ⟨hn, hm₀, hb, hfo'⟩ := hf
    refine ⟨lt_of_lt_of_le hn hext.length_le, lt_of_lt_of_le hm₀ hext.length_le, ?_⟩
    rw [nodeValue_extend hO.detached hext hO.backward hO.below _ hn,
      nodeValue_extend hO.detached hext hO.backward hO.below _ hm₀]
    exact ⟨hb, hfo'⟩))
  have hpne : s.program.word ch.2 ≠ [] := by
    rw [hpw']; intro h; apply hYne
    have := congrArg List.length h
    simp only [WordNode.dualWord, List.length_map, List.length_reverse, List.length_nil] at this
    exact List.length_eq_zero_iff.mp this
  have hpon : MagicBlocks.OnWord letters (s.program.word ch.2) := by rw [hpw']; exact MapClosure.onWord_dual hYon
  obtain ⟨t₁, t₂, ⟨S', t₃⟩, t₄⟩ := rotFace_typed ops hrot M hOs hfo hf' hR hL hp hpne hpon hc' hm' hw' hne'
  have hk : (s.program.word ch.2).length = itemsLetters' r₀ Y := by
    rw [hpw']; simp [WordNode.dualWord, itemsLetters']
  rw [hk] at t₁ t₂ t₃ t₄
  -- the rotated record has the program and the expressions of the vacuum step's
  have hrw : s.rotFace ops 0 ch.2 (itemsLetters' r₀ Y) = ((s.pushExprs (rotateNodes ops s rf.2 ch.2 (itemsLetters' r₀ Y))).setContent 0
      (s.exprs.length + 4)).setForm rf.2.node (rotateForm ops s rf.2 ch.2) := by
    unfold Record.rotFace; rw [hfo]
  have ep : (s.rotFace ops 0 ch.2 (itemsLetters' r₀ Y)).program =
      (s₁.pushExprs (rotateNodes ops s₁ rf.2 ch.2 (itemsLetters' r₀ Y))).program := by
    rw [hrw]; simp [Record.setForm, Record.setContent, Record.pushExprs_program, hs]
  have ee : (s.rotFace ops 0 ch.2 (itemsLetters' r₀ Y)).exprs =
      (s₁.pushExprs (rotateNodes ops s₁ rf.2 ch.2 (itemsLetters' r₀ Y))).exprs := by
    rw [hrw]; simp [Record.setForm, Record.setContent, Record.pushExprs_exprs, hs]; rfl
  refine ⟨vac_wellTyped_congr_pe ep.symm ee.symm t₁, ?_, ⟨S', ?_⟩,
    vac_exprTyped_congr_pe ep.symm ee.symm (t₄ (vac_exprTyped_congr_pe hsp hse ?_) (exprsBackward_congr hse ?_))⟩
  · rw [exprLegs_congr_pe ep.symm ee.symm]; simpa [rotateForm, hs] using t₂
  · rw [exprLegs_congr_pe ep.symm ee.symm]; simpa [rotateForm, hs] using t₃
  · have hl : s₁.exprs.length = rf.1.exprs.length := rfl
    exact exprTyped_extend_of hO hext hT hBk (fun i hi hle => absurd hi (by omega))
  · have hl : s₁.exprs.length = rf.1.exprs.length := rfl
    exact exprsBackward_extend hext hBk (fun i hi hle => absurd hi (by omega))

end Rot

end SymPlGH.Paper.Section14Record
