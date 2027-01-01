module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsSound
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRot

/-!
# The rotation step of the content of the face beyond typechecks at its composites (proof of Lemma 14.23)

The rotation step (`wlpRotStep`) writes the nodes of a rotation of a content across the dual of the string of the
items rotated (`rotateNodes`); its snake typechecks when the form has items whose leading block spells that string
(`rotFace_typed`, read on a record with the one face and the one form). So the rotation step keeps the composites
typed (`wlpRotStep_exprTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem nodeValue_congr_wlp {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    nodeValue K r' = nodeValue K r := by
  funext j; unfold nodeValue; rw [hp, he]

/-- The composites typecheck on a record with the same expressions and values. -/
theorem exprTyped_congr_wlp {r r' : Record} (hv : nodeValue K r' = nodeValue K r) (he : r'.exprs = r.exprs)
    (h : r.ExprTyped K) : r'.ExprTyped K := by
  intro i hi
  have hi' : i < r.exprs.length := by rw [← he]; exact hi
  have hg : r'.exprs[i] = r.exprs[i] := by simp only [he]
  rw [hg, hv]
  exact h i hi'

theorem exprLegs_congr_wlp {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    r'.exprLegs K = r.exprLegs K := by
  funext j; unfold Record.exprLegs; rw [hp, he]

theorem wellTyped_congr_wlp {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : r.WellTyped K) : r'.WellTyped K := by
  intro i hi
  rw [exprLegs_congr_wlp hp he, nodeValue_congr_wlp hp he, hp]
  exact h i (by rw [← he]; exact hi)

theorem exprsBackward_congr_wlp {r r' : Record} (he : r'.exprs = r.exprs) (h : r.ExprsBackward) :
    r'.ExprsBackward := by
  intro i hi c hc
  have hi' : i < r.exprs.length := by rw [← he]; exact hi
  have hg : r'.exprs[i] = r.exprs[i] := by simp only [he]
  rw [hg] at hc
  exact h i hi' c hc

theorem itemsString_cons_ne_nil {ws : WordProgram} {y : ℕ × Bool} {l : List (ℕ × Bool)}
    (h : ∀ x ∈ y :: l, crossWord ws x.1 x.2 ≠ []) : itemsString ws (y :: l) ≠ [] := by
  simp only [itemsString, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
  exact fun e => absurd e (h y List.mem_cons_self)

/-- **The rotation step keeps the composites typed.** -/
theorem wlpRotStep_exprTyped (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) {s : Record} (hO : OldExprs K s) (hT : s.ExprTyped K)
    (hBk : s.ExprsBackward) {fm : BVForm} (hf : s.FormSoundAt K Kt fm) (hR : OptBank bank true fm.right)
    (hL : OptBank bank false fm.left) (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < s.program.length)
    (hon : ProgAll (MagicBlocks.OnWord letters) s.program)
    (hlne : ∀ x ∈ l, crossWord s.program x.1 x.2 ≠ []) {S T₁ T₂ : List Item}
    (hc : s.exprLegs K fm.node = some ([], T₁ ++ T₂)) (hm : s.exprLegs K fm.map = some (S, T₁ ++ T₂))
    (hw : itemsWord s.program T₁ = itemsString s.program l) (hne : ∀ it ∈ T₁, it.word s.program ≠ []) :
    (wlpRotStep ops s fm l).1.ExprTyped K ∧ OldExprs K (wlpRotStep ops s fm l).1 ∧
      (wlpRotStep ops s fm l).1.exprLegs K (wlpRotStep ops s fm l).2.node = some ([], T₂ ++ T₁) ∧
      ∃ S', (wlpRotStep ops s fm l).1.exprLegs K (wlpRotStep ops s fm l).2.map = some (S', T₂ ++ T₁) := by
  cases l with
  | nil =>
    have hT₁ : T₁ = [] := items_nil_of_length (by rw [hw]; rfl) hne
    subst hT₁
    exact ⟨hT, hO, by simpa [wlpRotStep] using hc, S, by simpa [wlpRotStep] using hm⟩
  | cons y l =>
    obtain ⟨hB', ⟨mo, hmo⟩, hp⟩ := wlpDualNode_spec hO.backward (y :: l) (by simp) hl
    set ws := (wlpDualNode s.program (y :: l)).2 with hws
    set p := (wlpDualNode s.program (y :: l)).1 with hpdef
    have hwp : ws.word p = WordNode.dualWord (itemsString s.program (y :: l)) :=
      wlpDualNode_word hO.backward (y :: l) (by simp) hl
    have hl' : ∀ x ∈ wlpDualPairs (y :: l), x.1 < s.program.length := fun x hx => by
      simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact hl z hz
    have hon' : ProgAll (MagicBlocks.OnWord letters) ws := progAll_onWord_pushAll hO.backward hon _ hl'
    -- the record with the one face and the one form
    set t : Record := { s with program := ws, faces := [([], [], fm.node)], forms := [fm] }
    have hE : s.Extends t := ⟨⟨mo, hmo⟩, ⟨[], by simp [t]⟩⟩
    have hOt : OldExprs K t := ⟨hB', fun e he => wlpNodesBelow_le (by show s.program.length ≤ ws.length; rw [hmo]; simp) e (hO.below e he),
      wellTyped_extend hO hE (fun i h₁ h₂ => by simp [t] at h₂; omega), hO.detached⟩
    have hfo : t.formOfNode (t.contentOf 0) = some fm := by simp [t, Record.formOfNode, Record.contentOf]
    have hvt : ∀ j, nodeValue K t j = nodeValue K s j := fun j => by
      rw [show nodeValue K t = nodeValue K { s with program := s.program ++ mo } from
        nodeValue_congr_wlp (by simp [t, hmo]) rfl]
      exact nodeValue_progExt hO.detached ⟨hO.backward, hO.below⟩ mo j
    have hft : t.FormSoundAt K Kt fm := by
      obtain ⟨hn, hm', hb, hF⟩ := hf
      exact ⟨hn, hm', by rw [hvt, hvt]; exact ⟨hb, hF⟩⟩
    have hon₀ := itemsOn_of_wellTyped hO.typed
    have hct : t.exprLegs K fm.node = some ([], T₁ ++ T₂) := by
      rw [exprLegs_extend hO.detached hE hO.backward hO.below hon₀ _ hf.1, hc]
    have hmt : t.exprLegs K fm.map = some (S, T₁ ++ T₂) := by
      rw [exprLegs_extend hO.detached hE hO.backward hO.below hon₀ _ hf.2.1, hm]
    have onT : ∀ it ∈ T₁, it.InProgram s.program := fun it h =>
      (legsAt_of_typed hO.typed hc).2.2.2 it (by simp [h])
    have hwt : itemsWord t.program T₁ = WordNode.dualWord (t.program.word p) := by
      show itemsWord ws T₁ = WordNode.dualWord (ws.word p)
      rw [hwp, dualWord_dual, hmo, itemsWord_append_prog _ _ _ onT, hw]
    have hnet : ∀ it ∈ T₁, it.word t.program ≠ [] := fun it h => by
      show it.word ws ≠ []
      rw [hmo, Item.word_append _ _ _ (onT it h)]; exact hne it h
    have hpne : t.program.word p ≠ [] := by
      show ws.word p ≠ []
      rw [hwp]
      simp only [WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
      exact itemsString_cons_ne_nil hlne
    have hTt : t.ExprTyped K := exprTyped_congr_wlp (r := s) (r' := t) (funext hvt) rfl hT
    have hBt : t.ExprsBackward := exprsBackward_congr_wlp (r := s) (r' := t) rfl hBk
    obtain ⟨kW, kN, ⟨S', kM⟩, kT⟩ := rotFace_typed ops hrot M hOt hfo hft hR hL hp hpne (hon' p hp) hct hmt hwt hnet
    have key := kT hTt hBt
    have hk : (t.program.word p).length = (itemsString s.program (y :: l)).length := by
      show (ws.word p).length = _
      rw [hwp, dualWord_length]
    have ep : (wlpRotStep ops s fm (y :: l)).1.program = (t.rotFace ops 0 p (t.program.word p).length).program := by
      simp [Record.rotFace, hfo, Record.setContent, Record.setForm, Record.pushExprs_program', wlpRotStep, t]
      rfl
    have ee : (wlpRotStep ops s fm (y :: l)).1.exprs = (t.rotFace ops 0 p (t.program.word p).length).exprs := by
      simp only [Record.rotFace, hfo, Record.setContent, Record.setForm, wlpRotStep, Record.pushExprs_exprs]
      rw [hk]; rfl
    have hnode : (wlpRotStep ops s fm (y :: l)).2.node = s.exprs.length + 4 := rfl
    have hmap : (wlpRotStep ops s fm (y :: l)).2.map = s.exprs.length + 3 := rfl
    have hG := (wlpRotStep_val ops hO.detached ⟨hO.backward, hO.below⟩ fm hf.1 (y :: l) hl).1
    refine ⟨exprTyped_congr_wlp (nodeValue_congr_wlp ep ee) ee key, ⟨hG.1, hG.2, wellTyped_congr_wlp ep ee kW,
      hO.detached⟩, ?_, S', ?_⟩
    · rw [exprLegs_congr_wlp ep ee, hnode]; exact kN
    · rw [exprLegs_congr_wlp ep ee, hmap]; exact kM

end SymPlGH.Paper.Section14Record
