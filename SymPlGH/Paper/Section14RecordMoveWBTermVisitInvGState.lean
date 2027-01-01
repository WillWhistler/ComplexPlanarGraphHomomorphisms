module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSwapOps

/-!
# The unshaded bigon on records: the invariants of the expressions through the contents (Lemma 14.23, `Boxes`)

The invariants of the expressions and the forms that the cups and rotations of the contents keep (`Record.GState`):
the program refers backwards and writes nonempty words of the listed letters, the expressions are typed, refer
backwards, linearly, the contents and the maps of the forms are free, the forms are of distinct nodes with distinct
maps, sound, with bank wires, generated maps and the target items of their nodes, and every face has a form.
A rotation of a content by its first item (`GState.rotItemFace`) and a cup placed at an item boundary
(`GState.cupFace`) keep them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The invariants of the expressions and forms through the contents of the visit.** -/
structure Record.GState (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (bank : Bool → ℕ → Prop)
    (Gen : NVal → Prop) (s : Record) : Prop where
  old : OldExprs K s
  exprTyped : s.ExprTyped K
  exprBackward : s.ExprsBackward
  ne : ∀ p < s.program.length, s.program.word p ≠ []
  on : ∀ p < s.program.length, MagicBlocks.OnWord letters (s.program.word p)
  linear : s.ExprsLinear
  contentsFree : s.ContentsFree
  mapsFree : ∀ fm ∈ s.forms, fm.map ∉ s.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ s.exprs.flatMap ENode.mapRefs → ∃ b, s.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ s.faces, fm.map ≠ f.2.2
  formsNodup : (s.forms.map BVForm.node).Nodup ∧ (s.forms.map BVForm.map).Nodup
  below : Record.FaceSwap.OldBelow s
  formItems : ∀ fm ∈ s.forms, ∃ src tgt, s.exprLegs K fm.node = some ([], tgt) ∧ s.exprLegs K fm.map = some (src, tgt)
  sound : ∀ fm ∈ s.forms, s.FormSoundAt K Kt fm
  banks : ∀ fm ∈ s.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left
  gen : ∀ fm ∈ s.forms, Gen (nodeValue K s fm.map)
  hasForm : ∀ f ∈ s.faces, ∃ fm ∈ s.forms, fm.node = f.2.2
  belowSep : s.BelowSep
  fixedArity : ∀ e ∈ s.exprs, match e with
    | .fixed _ s' g => (legWord s.program s').length + (legWord s.program g).length ≤ K.arity
    | .fixedMap _ s' g => (legWord s.program s').length + (legWord s.program g).length ≤ K.arity
    | _ => True

namespace Record.GState

variable {s : Record}

theorem formSoundAt_extend {s s' : Record} (hO : OldExprs K s) (h : s.Extends s') {fm : BVForm}
    (hf : s.FormSoundAt K Kt fm) : s'.FormSoundAt K Kt fm := by
  obtain ⟨hn, hm, hs, hF⟩ := hf
  refine ⟨lt_of_lt_of_le hn h.length_le, lt_of_lt_of_le hm h.length_le, ?_⟩
  rw [nodeValue_extend hO.detached h hO.backward hO.below _ hn, nodeValue_extend hO.detached h hO.backward hO.below _ hm]
  exact ⟨hs, hF⟩

/-- The map of a form has the target of its node. -/
theorem mapTgt (hg : s.GState K Kt letters bank Gen) {fm : BVForm} (hfm : fm ∈ s.forms) :
    (nodeValue K s fm.map).tgt = (nodeValue K s fm.node).tgt := by
  obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems fm hfm
  obtain ⟨a, b, e₁, -, t₁, -⟩ := hg.old.typed fm.node (hg.sound fm hfm).1
  obtain ⟨c, d, e₂, -, t₂, -⟩ := hg.old.typed fm.map (hg.sound fm hfm).2.1
  rw [h₁] at e₁; rw [h₂] at e₂; cases e₁; cases e₂
  rw [← t₁, ← t₂]

/-- **A rotated face** in the sense of the content operations. -/
theorem faceRot (hg : s.GState K Kt letters bank Gen) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) : FaceRot K Kt letters bank s fi fm := by
  obtain ⟨hmem, -⟩ := Record.formOfNode_mem_node hfo
  exact ⟨hg.old.backward, hg.old.below, hg.on, hfi, hfo, hmem, fun h hh => (hg.below.forms h hh).1,
    hg.sound fm hmem, (hg.banks fm hmem).1, (hg.banks fm hmem).2, hg.mapTgt hmem⟩

/-- **The invariants after a replacement of the content of one face**, from the facts of the new nodes. -/
theorem of_swap (hg : s.GState K Kt letters bank Gen) {s' : Record} {fi : ℕ} {fm fm' : BVForm} {new : List ENode}
    (h : s.FaceSwap s' fi fm fm' new)
    (hO' : OldExprs K s') (hT' : s'.ExprTyped K) (hBk' : s'.ExprsBackward)
    (hne' : ∀ p < s'.program.length, s'.program.word p ≠ [])
    (hon' : ∀ p < s'.program.length, MagicBlocks.OnWord letters (s'.program.word p))
    (hitems : ∃ src tgt, s'.exprLegs K fm'.node = some ([], tgt) ∧ s'.exprLegs K fm'.map = some (src, tgt))
    (hsound : s'.FormSoundAt K Kt fm') (hbank : OptBank bank true fm'.right ∧ OptBank bank false fm'.left)
    (hgen : Gen (nodeValue K s' fm'.map))
    (hA : ∃ A : List ℕ, A.Nodup ∧ (∀ x ∈ A, s.exprs.length ≤ x) ∧
      s'.below (s'.exprs.length + 1) fm'.node = A ++ s.below (s.exprs.length + 1) fm.node)
    (hB : ∃ B : List ℕ, B.Nodup ∧ (∀ x ∈ B, s.exprs.length ≤ x) ∧
      s'.below (s'.exprs.length + 1) fm'.map = B ++ s.below (s.exprs.length + 1) fm.map)
    (hfix : ∀ e ∈ new, e.NotFixed) : s'.GState K Kt letters bank Gen := by
  have hext := h.extends_
  have hmem := h.mem
  have hm₀ := hg.mapsFree fm hmem
  have hlt₀ := hg.below.forms fm hmem
  have hold : ∀ g ∈ s'.forms, g = fm' ∨ (g ∈ s.forms ∧ g.node ≠ fm.node) := by
    intro g hg'; rw [h.forms] at hg'; exact mem_forms_replace hg'
  have hlen := hext.length_le
  refine ⟨hO', hT', hBk', hne', hon', h.exprsLinear hg.linear hg.exprBackward hg.contentsFree hm₀.1 hm₀.2.2 hlt₀,
    h.contentsFree hg.below hg.exprBackward hg.contentsFree hm₀.2.2,
    h.mapsFree hg.below hg.exprBackward hg.contentsFree hg.mapsFree hg.formsNodup,
    h.formsNodup hg.below hg.formsNodup, ⟨fun g hg' => ?_, fun f hf => ?_⟩, fun g hg' => ?_, fun g hg' => ?_,
    fun g hg' => ?_, fun g hg' => ?_, fun f hf => ?_,
    h.belowSep hg.exprBackward hg.belowSep hg.contentsFree hg.formsNodup hg.below hA hB,
    fixedArity_extend hext hg.old.below hg.fixedArity h.exprs fun e he => ?_⟩
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact ⟨h.node_new.2, h.map_new.2⟩
    · have := hg.below.forms g hg'; omega
  · rcases h.content_cases hg.contentsFree hf with e | ⟨f₀, hf₀, e, -⟩
    · rw [e]; exact h.node_new.2
    · rw [← e]; have := hg.below.faces f₀ hf₀; omega
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hitems
    · obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems g hg'
      have hon := itemsOn_of_wellTyped hg.old.typed
      refine ⟨src, tgt, ?_, ?_⟩
      · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.below.forms g hg').1, h₁]
      · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.below.forms g hg').2, h₂]
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hsound
    · exact formSoundAt_extend hg.old hext (hg.sound g hg')
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hbank
    · exact hg.banks g hg'
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hgen
    · rw [nodeValue_extend hg.old.detached hext hg.old.backward hg.old.below _ (hg.below.forms g hg').2]
      exact hg.gen g hg'
  · rcases h.content_cases hg.contentsFree hf with e | ⟨f₀, hf₀, e, hne⟩
    · refine ⟨fm', ?_, e.symm⟩
      rw [h.forms]
      exact List.mem_map.mpr ⟨fm, hmem, by simp⟩
    · obtain ⟨g, hg', hgn⟩ := hg.hasForm f₀ hf₀
      refine ⟨g, ?_, hgn.trans e⟩
      rw [h.forms]
      exact List.mem_map.mpr ⟨g, hg', by rw [if_neg (by rw [hgn]; exact hne)]⟩
  · have := hfix e he
    cases e <;> first | trivial | exact absurd this id

end Record.GState

end SymPlGH.Paper.Section14Record
