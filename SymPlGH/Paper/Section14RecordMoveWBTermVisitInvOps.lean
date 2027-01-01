module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvGState
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitContent

/-!
# The unshaded bigon on records: one cup or one rotation keeps the invariants (proof of Lemma 14.23, `Boxes`)

A rotation of the content of a face by its first item (`GState.rotItemFace_step`), when its items start with items
spelling the string of the item, and a cup placed at an item boundary (`GState.cupFace_step`) keep the invariants of
the expressions and forms (`Record.GState`); the new content has a form found for it, and its items and those of the
new map are the old ones rotated, or with the two items of the cup inserted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The words of the program after a rotation by an item stay nonempty. -/
theorem rotItemFace_ne (ops : KitFormOps K Kt letters bank Gen) {s : Record}
    (hne : ∀ p < s.program.length, s.program.word p ≠ []) (fi : ℕ) {it : Item} (hin : it.InProgram s.program) :
    ∀ p < (s.rotItemFace ops fi it).program.length, (s.rotItemFace ops fi it).program.word p ≠ [] := by
  have rot : ∀ (r₀ : Record) (p₀ k : ℕ), (r₀.rotFace ops fi p₀ k).program = r₀.program := by
    intro r₀ p₀ k
    unfold Record.rotFace
    split
    · rfl
    · simp [Record.setForm, Record.setContent, Record.pushExprs_program]
  rcases it with ⟨q, b⟩ | a
  · have hq : q < s.program.length := hin
    cases b with
    | true => simp only [Record.rotItemFace]; rw [rot]; exact hne
    | false =>
      simp only [Record.rotItemFace]; rw [rot, Record.pushWord_program]
      intro p hp
      simp only [List.length_append, List.length_singleton] at hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · rw [WordProgram.word_append _ _ hp]; exact hne p hp
      · rw [word_snoc]; simpa [WordNode.read, WordNode.dualWord] using hne q hq
  · simp only [Record.rotItemFace]; rw [rot, Record.pushWord_program]
    intro p hp
    simp only [List.length_append, List.length_singleton] at hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · rw [WordProgram.word_append _ _ hp]; exact hne p hp
    · rw [word_snoc]; simp [WordNode.read]

/-- **The nodes of a rotation refer backwards.** -/
theorem rotFace_backward (ops : KitFormOps K Kt letters bank Gen) {s : Record} {fi : ℕ} {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hBk : s.ExprsBackward) (hnn : fm.node < s.exprs.length)
    (hnm : fm.map < s.exprs.length) (p k : ℕ) : (s.rotFace ops fi p k).ExprsBackward := by
  have hrw : s.rotFace ops fi p k = ((s.pushExprs (rotateNodes ops s fm p k)).setContent fi
      (s.exprs.length + 4)).setForm fm.node (rotateForm ops s fm p) := by
    unfold Record.rotFace; rw [hfo]
  have he : (s.rotFace ops fi p k).exprs = s.exprs ++ rotateNodes ops s fm p k := by
    rw [hrw]; simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]
  intro i hi c hc
  have hi' : i < s.exprs.length + 5 := by rw [he] at hi; simpa [rotateNodes] using hi
  by_cases hold : i < s.exprs.length
  · have e : (s.rotFace ops fi p k).exprs[i] = s.exprs[i] := by
      simp only [he, List.getElem_append_left hold]
    rw [e] at hc
    exact hBk i hold c hc
  · obtain ⟨j, rfl⟩ : ∃ j, i = s.exprs.length + j := ⟨i - s.exprs.length, by omega⟩
    have e : (s.rotFace ops fi p k).exprs[s.exprs.length + j] = (rotateNodes ops s fm p k)[j]'(by
        simp [rotateNodes]; omega) := by
      simp only [he]; rw [List.getElem_append_right (by omega)]; simp
    rw [e] at hc
    have hj : j < 5 := by omega
    interval_cases j
    · simp only [rotateNodes, List.getElem_cons_zero] at hc
      revert hc; generalize fm.right = o; cases o <;> simp [rotSideNode, ENode.refs]
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hc
      revert hc; generalize fm.left = o; cases o <;> simp [rotSideNode, ENode.refs]
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.mem_nil_iff, or_false] at hc
      omega
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.mem_nil_iff, or_false] at hc
      omega
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.mem_nil_iff, or_false] at hc
      omega

theorem rotItemFace_backward (ops : KitFormOps K Kt letters bank Gen) {s : Record} {fi : ℕ} {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hBk : s.ExprsBackward) (hnn : fm.node < s.exprs.length)
    (hnm : fm.map < s.exprs.length) : ∀ it : Item, (s.rotItemFace ops fi it).ExprsBackward
  | .node p true => rotFace_backward ops hfo hBk hnn hnm p _
  | .node p false => rotFace_backward ops (s := s.pushWord (WordNode.dual p)) hfo hBk hnn hnm _ _
  | .wire a => rotFace_backward ops (s := s.pushWord (WordNode.letter a.1 (!a.2))) hfo hBk hnn hnm _ _

namespace Record.GState

variable {s : Record}

/-- **A rotation of a content by its first item keeps the invariants.** -/
theorem rotItemFace_step (hg : s.GState K Kt letters bank Gen) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ}
    (hfi : fi < s.faces.length) {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm) {it : Item}
    (hin : it.InProgram s.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters)
    {S T₁ T₂ : List Item} (hc : s.exprLegs K fm.node = some ([], T₁ ++ T₂))
    (hm : s.exprLegs K fm.map = some (S, T₁ ++ T₂))
    (hw : itemsWord s.program T₁ = it.word s.program) (hT₁ : ∀ x ∈ T₁, x.word s.program ≠ []) :
    (s.rotItemFace ops fi it).GState K Kt letters bank Gen ∧
      (s.rotItemFace ops fi it).formOfNode ((s.rotItemFace ops fi it).contentOf fi) =
        some (rotItemForm ops s.exprs.length fm (it.word s.program)) ∧
      (s.rotItemFace ops fi it).exprLegs K (s.exprs.length + 4) = some ([], T₂ ++ T₁) ∧
      (∃ S', (s.rotItemFace ops fi it).exprLegs K (s.exprs.length + 3) = some (S', T₂ ++ T₁)) ∧
      (s.rotItemFace ops fi it).exprs.length = s.exprs.length + 5 ∧
      (∃ more : WordProgram, more.length ≤ 1 ∧ (s.rotItemFace ops fi it).program = s.program ++ more) ∧
      (s.rotItemFace ops fi it).faces = s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4)) := by
  have hr := hg.faceRot hfi hfo
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hg.old.typed fm.node (hg.sound fm hmem).1
  rw [hc] at hce; cases hce
  have hv : (nodeValue K s fm.node).tgt = it.word s.program ++ itemsWord s.program T₂ := by
    rw [← hct, itemsWord_app, hw]
  have hJ : (nodeValue K s fm.map).tgt = it.word s.program ++ itemsWord s.program T₂ := by
    rw [hg.mapTgt hmem, hv]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := Record.rotItemFace_spec hK hdim PL ops M hg.old.backward
    hg.old.below hg.on hfi hfo hmem hr.nodes (hg.sound fm hmem) hr.right hr.left hin hwire hv hJ
  obtain ⟨tW, tL, tC, tE⟩ := rotItemFace_typed ops hrot M hg.old hg.ne hg.on hfo (hg.sound fm hmem) hr.right hr.left
    hin hwire hc hm hw hT₁
  obtain ⟨pB, pE, pO, -, -⟩ := Record.rotItemFace_prog ops hg.old.backward hg.old.below hg.on fi hin hwire
  obtain ⟨eR, eL, kk, cc, hsw, r₁, r₂, f₁, f₂⟩ := rotItemFace_swap ops hfi hfo it
  obtain ⟨bN, bM⟩ := Record.FaceSwap.below_rot hg.exprBackward hsw.exprs r₁ r₂ (hg.sound fm hmem).2.1
    (hg.sound fm hmem).1
  obtain ⟨S', hS'⟩ := tC
  have hgs : s.GState K Kt letters bank Gen := hg
  refine ⟨hgs.of_swap hsw ⟨pB, pE, tW, hg.old.detached⟩ (tE hg.exprTyped hg.exprBackward)
    (rotItemFace_backward ops hfo hg.exprBackward (hg.sound fm hmem).1 (hg.sound fm hmem).2.1 it)
    (rotItemFace_ne ops hg.ne fi hin) pO ⟨S', _, tL, hS'⟩ h₃ ⟨?_, ?_⟩ (h₁₀ hbl (hg.gen fm hmem))
    ⟨[s.exprs.length + 4], by simp, by simp, bN⟩
    ⟨[s.exprs.length + 3, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1], by simp, by simp, bM⟩
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> first | assumption | trivial), ?_, tL, ⟨S', hS'⟩,
    h₆, h₇, h₉⟩
  · exact optBank_rotWire ops (onWord_item_dual hg.on hin hwire) hr.right
  · exact optBank_rotWire ops (onWord_item_dual hg.on hin hwire) hr.left
  · rw [h₁]; exact h₂

/-- **A cup placed at an item boundary keeps the invariants.** -/
theorem cupFace_step (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) {P : ℕ} (hP : P < s.program.length)
    {S A B : List Item} (hc : s.exprLegs K fm.node = some ([], A ++ B)) (hm : s.exprLegs K fm.map = some (S, A ++ B))
    (hne : ∀ it ∈ A, it.word s.program ≠ []) :
    (s.cupFace P fi (itemsWord s.program A).length).GState K Kt letters bank Gen ∧
      (s.cupFace P fi (itemsWord s.program A).length).formOfNode
        ((s.cupFace P fi (itemsWord s.program A).length).contentOf fi) =
        some ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ ∧
      (s.cupFace P fi (itemsWord s.program A).length).exprLegs K (s.exprs.length + 1) =
        some ([], A ++ [Item.node P false, Item.node P true] ++ B) ∧
      (s.cupFace P fi (itemsWord s.program A).length).exprLegs K s.exprs.length =
        some (S, A ++ [Item.node P false, Item.node P true] ++ B) ∧
      (s.cupFace P fi (itemsWord s.program A).length).exprs.length = s.exprs.length + 2 ∧
      (s.cupFace P fi (itemsWord s.program A).length).program = s.program ∧
      (s.cupFace P fi (itemsWord s.program A).length).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 1)) := by
  have hr := hg.faceRot hfi hfo
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hg.old.typed fm.node (hg.sound fm hmem).1
  rw [hc] at hce; cases hce
  have hpos : (itemsWord s.program A).length ≤ (nodeValue K s fm.node).tgt.length := by
    rw [← hct, itemsWord_app, List.length_append]; omega
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, -⟩ := Record.cupFace_faceRot hdim PL hr hP hpos
  obtain ⟨tW, tL, tM, tE⟩ := cupFace_typed hg.old hfo (hg.sound fm hmem) hP hc hm hne
  have hsw := cupFace_swap hfi hfo P (itemsWord s.program A).length
  have hlen : (s.cupFace P fi (itemsWord s.program A).length).exprs.length = s.exprs.length + 2 := by
    rw [r₆]; simp
  have hbk : (s.cupFace P fi (itemsWord s.program A).length).ExprsBackward := by
    intro i hi c hc'
    rw [hlen] at hi
    by_cases hold : i < s.exprs.length
    · have e : (s.cupFace P fi (itemsWord s.program A).length).exprs[i] = s.exprs[i] := by
        simp only [r₆, List.getElem_append_left hold]
      rw [e] at hc'
      exact hg.exprBackward i hold c hc'
    · obtain ⟨j, rfl⟩ : ∃ j, i = s.exprs.length + j := ⟨i - s.exprs.length, by omega⟩
      have e : (s.cupFace P fi (itemsWord s.program A).length).exprs[s.exprs.length + j] =
          [ENode.placeCup P fm.map (itemsWord s.program A).length,
            ENode.placeCup P fm.node (itemsWord s.program A).length][j]'(by simp; omega) := by
        simp only [r₆]; rw [List.getElem_append_right (by omega)]; simp
      rw [e] at hc'
      have hj : j < 2 := by omega
      have h₁ := (hg.sound fm hmem).1
      have h₂ := (hg.sound fm hmem).2.1
      interval_cases j
      · simp only [List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc'; omega
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc'; omega
  have hbelow : ∀ e ∈ (s.cupFace P fi (itemsWord s.program A).length).exprs,
      e.NodesBelow (s.cupFace P fi (itemsWord s.program A).length).program.length := by
    rw [r₇, r₆]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hg.old.below e he
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> exact hP
  have hgen : Gen (nodeValue K (s.cupFace P fi (itemsWord s.program A).length) s.exprs.length) := by
    rw [r₄]
    have hmt : (nodeValue K s fm.map).tgt =
        (nodeValue K s fm.map).tgt.take (itemsWord s.program A).length ++
          (nodeValue K s fm.map).tgt.drop (itemsWord s.program A).length := (List.take_append_drop _ _).symm
    have hl : ((nodeValue K s fm.map).tgt.take (itemsWord s.program A).length).length =
        (itemsWord s.program A).length := by
      rw [List.length_take, hg.mapTgt hmem]; exact Nat.min_eq_left hpos
    have := M.cup (Y := s.program.word P) (hg.on P hP) hmt (hg.gen fm hmem)
    rwa [hl] at this
  have hgs : s.GState K Kt letters bank Gen := hg
  obtain ⟨bN, bM⟩ := Record.FaceSwap.below_cup hg.exprBackward hsw.exprs (hg.sound fm hmem).2.1
    (hg.sound fm hmem).1
  refine ⟨hgs.of_swap hsw ⟨by rw [r₇]; exact hg.old.backward, hbelow, tW, hg.old.detached⟩
    (tE hg.exprTyped hg.exprBackward) hbk (by rw [r₇]; exact hg.ne) (by rw [r₇]; exact hg.on)
    ⟨S, _, tL, tM⟩ r₁.sound ⟨hr.right, hr.left⟩ hgen ⟨[s.exprs.length + 1], by simp, by simp, bN⟩
    ⟨[s.exprs.length], by simp, by simp, bM⟩
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> trivial), ?_, tL, tM, hlen, r₇, r₈⟩
  exact r₁.form

end Record.GState

end SymPlGH.Paper.Section14Record
