module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotLegs

/-!
# The unshaded bigon on records: a rotated content is typed (proof of Lemma 14.23, `Boxes`)

The content of a face rotated across the string `Q` of a node `p` (`Record.rotFace`), when its items start with items
`T₁` spelling `Q^∨` and its map has the same target items, keeps the record well typed and typechecked at its
composites, and its new content and new map have the target items `T₂ T₁` (`rotFace_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The composites at the nodes from `n` on typecheck.** -/
def Record.ExprTypedFrom (K : RecordKit) (r : Record) (n : ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < r.exprs.length), n ≤ i → match r.exprs[i] with
    | .apply m a => (nodeValue K r a).tgt = (nodeValue K r m).src
    | .mcomp a b => (nodeValue K r a).tgt = (nodeValue K r b).src
    | .rotate a _ => (nodeValue K r a).src = []
    | .rotMap tR tL j k =>
      (nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++ (nodeValue K r tL).tgt =
          (nodeValue K r tR).src ++ (nodeValue K r tL).tgt.drop k ∧
        ((nodeValue K r tR).tgt.take k).length = k ∧ k ≤ (nodeValue K r tL).src.length ∧
        (nodeValue K r tL).src.drop ((nodeValue K r tL).src.length - k) = (nodeValue K r tR).tgt.take k ∧
        (nodeValue K r tR).tgt.drop k ++ (nodeValue K r tL).tgt.drop k = (nodeValue K r j).src ∧
        (nodeValue K r j).tgt.take k = SymPlGH.NativeOwner.WordNode.dualWord ((nodeValue K r tR).tgt.take k)
    | _ => True

variable {K : RecordKit} {r r' : Record}

theorem itemsWord_app (ws : WordProgram) (a b : List Item) : itemsWord ws (a ++ b) = itemsWord ws a ++ itemsWord ws b :=
  List.flatMap_append

/-- The items of an appended node, from those of the nodes before it. -/
theorem exprLegs_pushExprs_at (K : RecordKit) (s : Record) (es : List ENode) (j : ℕ) (hj : j < es.length) :
    (s.pushExprs es).exprLegs K (s.exprs.length + j) =
      es[j].legs K s.program (fun i => if i < s.exprs.length + j then (s.pushExprs es).exprLegs K i else none) := by
  have hl : s.exprs.length + j < (s.pushExprs es).exprs.length := by
    rw [Record.pushExprs_exprs, List.length_append]; omega
  rw [exprLegs_eq K _ _ hl, Record.pushExprs_program]
  congr 1
  simp only [Record.pushExprs_exprs]
  rw [List.getElem_append_right (by omega)]
  simp

/-- **A record with appended nodes typechecks at its composites** when the new nodes do. -/
theorem exprTyped_extend_of (hO : OldExprs K r) (h : r.Extends r') (hT : r.ExprTyped K) (hBk : r.ExprsBackward)
    (hnew : r'.ExprTypedFrom K r.exprs.length) : r'.ExprTyped K := by
  intro i hi
  by_cases hold : i < r.exprs.length
  · have hv : ∀ c ∈ (r.exprs[i]).refs, nodeValue K r' c = nodeValue K r c := fun c hc =>
      nodeValue_extend hO.detached h hO.backward hO.below c (lt_trans (hBk i hold c hc) hold)
    have hT' := hT i hold
    rw [h.getElem i hold]
    revert hv hT'
    cases r.exprs[i] <;> simp only [ENode.refs, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, false_implies, implies_true] <;> intros <;> simp_all
  · exact hnew i hi (by omega)

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A content rotated across the string of a node is typed.** -/
theorem rotFace_typed (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) {s : Record} {fi : ℕ} {fm : BVForm} (hO : OldExprs K s)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hf : s.FormSoundAt K Kt fm)
    (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) {p : ℕ} (hp : p < s.program.length)
    (hpne : s.program.word p ≠ []) (hpon : MagicBlocks.OnWord letters (s.program.word p))
    {S T₁ T₂ : List Item} (hc : s.exprLegs K fm.node = some ([], T₁ ++ T₂))
    (hm : s.exprLegs K fm.map = some (S, T₁ ++ T₂))
    (hw : itemsWord s.program T₁ = WordNode.dualWord (s.program.word p)) (hne : ∀ it ∈ T₁, it.word s.program ≠ []) :
    (s.rotFace ops fi p (s.program.word p).length).WellTyped K ∧
      (s.rotFace ops fi p (s.program.word p).length).exprLegs K (s.exprs.length + 4) = some ([], T₂ ++ T₁) ∧
      (∃ S', (s.rotFace ops fi p (s.program.word p).length).exprLegs K (s.exprs.length + 3) = some (S', T₂ ++ T₁)) ∧
      (s.ExprTyped K → s.ExprsBackward → (s.rotFace ops fi p (s.program.word p).length).ExprTyped K) := by
  set eR := rotSideNode ops true (s.program.word p) p fm.right with heR
  set eL := rotSideNode ops false (s.program.word p) p fm.left with heL
  set eM : ENode := .rotMap s.exprs.length (s.exprs.length + 1) fm.map (s.program.word p).length with heM
  set eS : ENode := .scalar (ops.rotConst fm.right fm.left (s.program.word p)) (s.exprs.length + 2) with heS
  set eT : ENode := .rotate fm.node (s.program.word p).length with heT
  set s₁ := s.pushExprs [eR, eL, eM, eS, eT] with hs₁
  have hes : rotateNodes ops s fm p (s.program.word p).length = [eR, eL, eM, eS, eT] := rfl
  have hrw : s.rotFace ops fi p (s.program.word p).length =
      (s₁.setContent fi (s.exprs.length + 4)).setForm fm.node (rotateForm ops s fm p) := by
    unfold Record.rotFace; rw [hfo]; rfl
  have hp₁ : s₁.program = s.program := Record.pushExprs_program s _
  have he₁ : s₁.exprs = s.exprs ++ [eR, eL, eM, eS, eT] := Record.pushExprs_exprs s _
  have hpr : (s.rotFace ops fi p (s.program.word p).length).program = s₁.program := by rw [hrw]; rfl
  have hex : (s.rotFace ops fi p (s.program.word p).length).exprs = s₁.exprs := by rw [hrw]; rfl
  have hext : s.Extends s₁ := ⟨⟨[], by rw [hp₁, List.append_nil]⟩, ⟨_, he₁⟩⟩
  have hext' : s.Extends (s.rotFace ops fi p (s.program.word p).length) := ⟨⟨[], by rw [hpr, hp₁, List.append_nil]⟩, ⟨_, by rw [hex, he₁]⟩⟩
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < s.exprs.length, s₁.exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached hext hO.backward hO.below hon i hi
  have hnm : fm.map < s.exprs.length := hf.2.1
  have hnn : fm.node < s.exprs.length := hf.1
  have hlen₁ : s₁.exprs.length = s.exprs.length + 5 := by rw [he₁]; simp
  -- the items of the new nodes
  have hkT₁ : (itemsWord s.program T₁).length = (s.program.word p).length := by rw [hw, length_dualWord']
  have lR : s₁.exprLegs K s.exprs.length = some ((optWire K (fm.right.map (ops.rotWire true (s.program.word p)))).map Item.wire ++
      [Item.node p false], Item.node p false :: (optWire K fm.right).map Item.wire) := by
    have := exprLegs_pushExprs_at K s [eR, eL, eM, eS, eT] 0 (by simp)
    rw [Nat.add_zero] at this
    rw [this]
    exact rotSide_legs' ops hrot s.program _ hR hpon
  have lL : s₁.exprLegs K (s.exprs.length + 1) = some ((optWire K (fm.left.map (ops.rotWire false (s.program.word p)))).map Item.wire ++
      [Item.node p false], Item.node p false :: (optWire K fm.left).map Item.wire) := by
    rw [exprLegs_pushExprs_at K s [eR, eL, eM, eS, eT] 1 (by simp)]
    exact rotSide_legs' ops hrot s.program _ hL hpon
  have hQw : itemsWord s.program [Item.node p false] = (s.program.word p) := by simp [itemsWord, Item.word]
  have hQne : ∀ it ∈ [Item.node p false], it.word s.program ≠ [] := by
    intro it hit; simp only [List.mem_singleton] at hit; subst hit; simpa [Item.word] using hpne
  have hcut : ∀ (o : Option ℕ), splitItems s.program ((itemsWord s.program ((optWire K o).map Item.wire ++
      [Item.node p false])).length - (s.program.word p).length) ((optWire K o).map Item.wire ++ [Item.node p false]) =
      some ((optWire K o).map Item.wire, [Item.node p false]) := by
    intro o
    have e : (itemsWord s.program ((optWire K o).map Item.wire ++ [Item.node p false])).length - (s.program.word p).length =
        (itemsWord s.program ((optWire K o).map Item.wire)).length := by
      simp only [itemsWord, List.flatMap_append, List.length_append] at hQw ⊢
      rw [hQw]; omega
    rw [e]
    exact splitItems_of_append s.program _ _ (wires_word_ne s.program _)
  have hcJ : splitItems s.program (s.program.word p).length (T₁ ++ T₂) = some (T₁, T₂) := by
    rw [← hkT₁]; exact splitItems_of_append s.program _ _ hne
  have hcLt : ∀ o : Option ℕ, splitItems s.program (s.program.word p).length (Item.node p false :: (optWire K o).map Item.wire) =
      some ([Item.node p false], (optWire K o).map Item.wire) := by
    intro o
    have := splitItems_of_append s.program [Item.node p false] ((optWire K o).map Item.wire) hQne
    rw [hQw] at this; exact this
  -- the wires of the map
  have hS : itemsWord s.program S = optWire K fm.right ++ optWire K fm.left := by
    obtain ⟨src, tgt, he, hs, -, -⟩ := hO.typed fm.map hnm
    rw [hm] at he; cases he
    rw [hs, hf.2.2.1, optBase_baseOf]
    simp only [NVal.tensor, (optBase_shape ops hR).2, (optBase_shape ops hL).2]
  have lM : s₁.exprLegs K (s.exprs.length + 2) = some ((optWire K (fm.right.map (ops.rotWire true (s.program.word p)))).map Item.wire ++
      (optWire K (fm.left.map (ops.rotWire false (s.program.word p)))).map Item.wire, T₂ ++ T₁) := by
    rw [exprLegs_pushExprs_at K s [eR, eL, eM, eS, eT] 2 (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, heM, ENode.legs]
    rw [if_pos (by omega : s.exprs.length < s.exprs.length + 2), if_pos (by omega : s.exprs.length + 1 < s.exprs.length + 2), if_pos (by omega : fm.map < s.exprs.length + 2),
      lR, lL, hold _ hnm, hm]
    simp only [Option.bind_some, hcJ, hcut, hcLt]
    rw [if_pos]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 3
    · rw [hQw, hw, dualWord_dualWord]
    · rw [hQw, hw, dualWord_dualWord]
    · rw [hQw, hw, dualWord_dualWord]
    · rw [hQw, hw, dualWord_dualWord]
    · simp only [itemsWord_app, show ∀ l : List Item, itemsWord s.program (Item.node p false :: l) =
        (s.program.word p) ++ itemsWord s.program l from fun l => rfl, List.append_assoc]
      rfl
    · rw [hS, hw, dualWord_dualWord]
      simp only [show ∀ l : List Item, itemsWord s.program (Item.node p false :: l) = (s.program.word p) ++ itemsWord s.program l from fun l => rfl,
        itemsWord_map_wire, List.append_assoc]
  have lS : s₁.exprLegs K (s.exprs.length + 3) = some ((optWire K (fm.right.map (ops.rotWire true
      (s.program.word p)))).map Item.wire ++ (optWire K (fm.left.map (ops.rotWire false (s.program.word p)))).map
      Item.wire, T₂ ++ T₁) := by
    rw [exprLegs_pushExprs_at K s [eR, eL, eM, eS, eT] 3 (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, heS, ENode.legs]
    rw [if_pos (by omega : s.exprs.length + 2 < s.exprs.length + 3), lM]
  have lT : s₁.exprLegs K (s.exprs.length + 4) = some ([], T₂ ++ T₁) := by
    rw [exprLegs_pushExprs_at K s [eR, eL, eM, eS, eT] 4 (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, heT, ENode.legs]
    rw [if_pos (by omega : fm.node < s.exprs.length + 4), hold _ hnn, hc]
    simp only [Option.bind_some, if_true, hcJ, Option.map_some]
  -- the values of the new nodes
  have vR : nodeValue K s₁ s.exprs.length = eR.value K s.program (nodeValue K s) := by
    have := nodeValue_pushExprs_mid K s [] eR [eL, eM, eS, eT]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    exact this
  have vL : nodeValue K s₁ (s.exprs.length + 1) = eL.value K s.program (nodeValue K (s.pushExprs [eR])) := by
    have := nodeValue_pushExprs_mid K s [eR] eL [eM, eS, eT]
    simpa using this
  have vM : nodeValue K s₁ (s.exprs.length + 2) = eM.value K s.program (nodeValue K (s.pushExprs [eR, eL])) := by
    have := nodeValue_pushExprs_mid K s [eR, eL] eM [eS, eT]
    simpa using this
  have vS : nodeValue K s₁ (s.exprs.length + 3) =
      eS.value K s.program (nodeValue K (s.pushExprs [eR, eL, eM])) := by
    have := nodeValue_pushExprs_mid K s [eR, eL, eM] eS [eT]
    simpa using this
  have vT : nodeValue K s₁ (s.exprs.length + 4) =
      eT.value K s.program (nodeValue K (s.pushExprs [eR, eL, eM, eS])) := by
    have := nodeValue_pushExprs_mid K s [eR, eL, eM, eS] eT []
    simpa using this
  have v2R : nodeValue K (s.pushExprs [eR, eL]) s.exprs.length = eR.value K s.program (nodeValue K s) := by
    have := nodeValue_pushExprs_mid K s [] eR [eL]
    simpa [Record.pushExprs] using this
  have v2L : nodeValue K (s.pushExprs [eR, eL]) (s.exprs.length + 1) =
      eL.value K s.program (nodeValue K (s.pushExprs [eR])) := by
    have := nodeValue_pushExprs_mid K s [eR] eL []
    simpa using this
  have v2m : nodeValue K (s.pushExprs [eR, eL]) fm.map = nodeValue K s fm.map := nodeValue_pushExprs_lt K s _ hnm
  obtain ⟨sR, tR, -⟩ := rotSide_spec ops M true hpon rfl (nodeValue K s) hR
  obtain ⟨sL, tL, -⟩ := rotSide_spec ops M false hpon rfl (nodeValue K (s.pushExprs [eR])) hL
  -- the words of the content and the map
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed fm.node hnn
  rw [hc] at hce; cases hce
  obtain ⟨ms, mt, hme, hms, hmt, hmon⟩ := hO.typed fm.map hnm
  rw [hm] at hme; cases hme
  have hT12 : itemsWord s.program (T₁ ++ T₂) = itemsWord s.program T₁ ++ itemsWord s.program T₂ := itemsWord_app _ _ _
  have mtgt : (nodeValue K s fm.map).tgt = WordNode.dualWord (s.program.word p) ++ itemsWord s.program T₂ := by
    rw [← hmt, hT12, hw]
  have ctgt : (nodeValue K s fm.node).tgt = WordNode.dualWord (s.program.word p) ++ itemsWord s.program T₂ := by
    rw [← hct, hT12, hw]
  have csrc : (nodeValue K s fm.node).src = [] := by rw [← hcs]; rfl
  have hkd : (WordNode.dualWord (s.program.word p)).length = (s.program.word p).length := length_dualWord' _
  -- the value of the snake
  have mv : (nodeValue K s₁ (s.exprs.length + 2)).src = optWire K (fm.right.map (ops.rotWire true (s.program.word p)))
      ++ optWire K (fm.left.map (ops.rotWire false (s.program.word p))) ∧
      (nodeValue K s₁ (s.exprs.length + 2)).tgt = itemsWord s.program T₂ ++ WordNode.dualWord
        (s.program.word p) := by
    have aRs : (nodeValue K (s.pushExprs [eR, eL]) s.exprs.length).src =
        optWire K (fm.right.map (ops.rotWire true (s.program.word p))) ++ s.program.word p := by rw [v2R, sR]
    have aRt : (nodeValue K (s.pushExprs [eR, eL]) s.exprs.length).tgt = s.program.word p ++ optWire K fm.right := by
      rw [v2R, tR]
    have aLs : (nodeValue K (s.pushExprs [eR, eL]) (s.exprs.length + 1)).src =
        optWire K (fm.left.map (ops.rotWire false (s.program.word p))) ++ s.program.word p := by rw [v2L, sL]
    have aJt : (nodeValue K (s.pushExprs [eR, eL]) fm.map).tgt =
        WordNode.dualWord (s.program.word p) ++ itemsWord s.program T₂ := by rw [v2m, mtgt]
    rw [vM]
    simp only [heM, ENode.value, NVal.comp, NVal.tensor, aRs, aRt, aLs, aJt]
    constructor
    · have e0 : ∀ A C : Word, (A ++ C).take ((A ++ C).length - C.length) = A := fun A C => by
        rw [List.length_append, Nat.add_sub_cancel, List.take_left]
      have e1 : ∀ A B C : Word, (A ++ (B ++ C)).take ((A ++ (B ++ C)).length - C.length) = A ++ B :=
        fun A B C => by
          rw [← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left]
      rw [e0, e1]
    · simp [List.drop_left' hkd]
  have tgt_eq : (itemsWord s.program T₂ ++ itemsWord s.program T₁) =
      itemsWord s.program (T₂ ++ T₁) := (itemsWord_app _ _ _).symm
  -- the values at the scalar and the rotation
  have v3 : (nodeValue K s₁ (s.exprs.length + 3)).src = (nodeValue K s₁ (s.exprs.length + 2)).src ∧
      (nodeValue K s₁ (s.exprs.length + 3)).tgt = (nodeValue K s₁ (s.exprs.length + 2)).tgt := by
    have e : nodeValue K s₁ (s.exprs.length + 2) = nodeValue K (s.pushExprs [eR, eL, eM]) (s.exprs.length + 2) :=
      nodeValue_pushExprs_prefix K s [eR, eL, eM] [eS, eT] (i := s.exprs.length + 2) (by simp)
    rw [vS, heS, e]
    refine ⟨?_, ?_⟩ <;> simp [ENode.value, NVal.smul, e]
  have v4 : (nodeValue K s₁ (s.exprs.length + 4)).src = [] ∧
      (nodeValue K s₁ (s.exprs.length + 4)).tgt = itemsWord s.program T₂ ++ WordNode.dualWord (s.program.word p) := by
    have e : nodeValue K (s.pushExprs [eR, eL, eM, eS]) fm.node = nodeValue K s fm.node :=
      nodeValue_pushExprs_lt K s _ hnn
    rw [vT, heT]
    simp only [ENode.value, NVal.rotateOut, e, csrc, ctgt, true_and]
    rw [List.drop_left' hkd, List.take_left' hkd]
  have hin : ∀ it ∈ T₁ ++ T₂, it.InProgram s.program := fun it hit => hcon it (List.mem_append_right _ hit)
  have hwires : ∀ (o : Option ℕ), ∀ it ∈ (optWire K o).map Item.wire, it.InProgram s.program := by
    intro o it hit; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hit; trivial
  have hpin : (Item.node p false).InProgram s.program := hp
  have hcons : ∀ l : List Item, itemsWord s.program (Item.node p false :: l) =
      s.program.word p ++ itemsWord s.program l := fun l => rfl
  -- the record with the new nodes is typed
  have hW₁ : s₁.WellTyped K := by
    refine wellTyped_extend hO hext fun i h₁ h₂ => ?_
    rw [hlen₁] at h₂
    rw [hp₁]
    have hcases : i = s.exprs.length ∨ i = s.exprs.length + 1 ∨ i = s.exprs.length + 2 ∨
        i = s.exprs.length + 3 ∨ i = s.exprs.length + 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, _, lR, ?_, ?_, ?_⟩
      · rw [vR, sR, itemsWord_app, itemsWord_map_wire, hQw]
      · rw [vR, tR, hcons, itemsWord_map_wire]
      · intro it hit
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hit
        rcases hit with (h | h) | h | h
        · exact hwires _ it h
        · subst h; exact hpin
        · subst h; exact hpin
        · exact hwires _ it h
    · refine ⟨_, _, lL, ?_, ?_, ?_⟩
      · rw [vL, sL, itemsWord_app, itemsWord_map_wire, hQw]
      · rw [vL, tL, hcons, itemsWord_map_wire]
      · intro it hit
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hit
        rcases hit with (h | h) | h | h
        · exact hwires _ it h
        · subst h; exact hpin
        · subst h; exact hpin
        · exact hwires _ it h
    · refine ⟨_, _, lM, ?_, ?_, ?_⟩
      · rw [mv.1, itemsWord_app, itemsWord_map_wire, itemsWord_map_wire]
      · rw [mv.2, itemsWord_app, hw]
      · intro it hit
        simp only [List.mem_append] at hit
        rcases hit with (h | h) | h | h
        · exact hwires _ it h
        · exact hwires _ it h
        · exact hin it (List.mem_append_right _ h)
        · exact hin it (List.mem_append_left _ h)
    · refine ⟨_, _, lS, ?_, ?_, ?_⟩
      · rw [v3.1, mv.1, itemsWord_app, itemsWord_map_wire, itemsWord_map_wire]
      · rw [v3.2, mv.2, itemsWord_app, hw]
      · intro it hit
        simp only [List.mem_append] at hit
        rcases hit with (h | h) | h | h
        · exact hwires _ it h
        · exact hwires _ it h
        · exact hin it (List.mem_append_right _ h)
        · exact hin it (List.mem_append_left _ h)
    · refine ⟨_, _, lT, ?_, ?_, ?_⟩
      · rw [v4.1]; rfl
      · rw [v4.2, itemsWord_app, hw]
      · intro it hit
        simp only [List.nil_append, List.mem_append] at hit
        rcases hit with h | h
        · exact hin it (List.mem_append_right _ h)
        · exact hin it (List.mem_append_left _ h)
  -- the composites
  have hET₁ : s.ExprTyped K → s.ExprsBackward → s₁.ExprTyped K := by
    intro hT hBk
    refine exprTyped_extend_of hO hext hT hBk fun i h₁ h₂ => ?_
    rw [hlen₁] at h₁
    have hcases : i = s.exprs.length ∨ i = s.exprs.length + 1 ∨ i = s.exprs.length + 2 ∨
        i = s.exprs.length + 3 ∨ i = s.exprs.length + 4 := by omega
    have g : ∀ j (hj : j < 5), s₁.exprs[s.exprs.length + j]? = some ([eR, eL, eM, eS, eT][j]) := by
      intro j hj
      rw [he₁, List.getElem?_append_right (by omega)]
      simp
    have g0 := g 0 (by omega)
    have g1 := g 1 (by omega)
    have g2 := g 2 (by omega)
    have g3 := g 3 (by omega)
    have g4 := g 4 (by omega)
    simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at g0 g1 g2 g3 g4
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [List.getElem?_eq_some_iff] at g0
      obtain ⟨_, g0⟩ := g0
      simp only [g0, heR]
      cases fm.right <;> trivial
    · rw [List.getElem?_eq_some_iff] at g1
      obtain ⟨_, g1⟩ := g1
      simp only [g1, heL]
      cases fm.left <;> trivial
    · rw [List.getElem?_eq_some_iff] at g2
      obtain ⟨_, g2⟩ := g2
      simp only [g2, heM]
      have eJ : nodeValue K s₁ fm.map = nodeValue K s fm.map := nodeValue_pushExprs_lt K s _ hnm
      have hJs : (nodeValue K s fm.map).src = optWire K fm.right ++ optWire K fm.left := by
        rw [hf.2.2.1, optBase_baseOf]
        simp only [NVal.tensor, (optBase_shape ops hR).2, (optBase_shape ops hL).2]
      rw [vR, vL, eJ, sR, tR, sL, tL, hJs, mtgt]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.add_sub_cancel, List.take_left, List.drop_left, List.append_assoc]
      · rw [List.take_left]
      · simp
      · rw [List.length_append, Nat.add_sub_cancel, List.drop_left, List.take_left]
      · rw [List.drop_left, List.drop_left]
      · rw [List.take_left' hkd, List.take_left]
    · rw [List.getElem?_eq_some_iff] at g3
      obtain ⟨_, g3⟩ := g3
      simp only [g3, heS]
    · rw [List.getElem?_eq_some_iff] at g4
      obtain ⟨_, g4⟩ := g4
      simp only [g4, heT]
      rw [nodeValue_pushExprs_lt K s _ hnn, csrc]
  rw [hrw]
  refine ⟨hW₁, lT, ⟨_, lS⟩, fun hT hBk => hET₁ hT hBk⟩

end Rot

end SymPlGH.Paper.Section14Record
