module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossAssoc

/-!
# The created runs of a crossing added with a wire between two contents (Lemma 14.39(d))

Let the new content of the face `fD` have the runs of `A ; (J ⊗ I)` (`ExprSame`), with the head `A` (`AddHead`), the
map `J` of `T.length + 1` source letters and the identity `I` of one letter, and let the new content of the face `fB`
be `Y ⊗ B`, with `B` a box with one output leg. The created letters are those of `A` and `I`, the new letters
`NewM` of `J`, the letters of `B` and those of the sides of the new crossing `kM` (`Record.AddShape`). They are attached
to the places of the source of `J` along the labels of the head, the last place through the cup letter, the letter of
`I`, the two sides of `kM` and the output of `B`, or lie on the runs of their own of the head
(`Record.AddShape.addOuter`), and they form the created letters around the map `J` (`Record.AddShape.embedNew`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The labels of the created letters of the two faces and of the crossing. -/
def addOLab (fD : ℕ) (A : CExpr P.R.signature) (T : List ((ℕ × ℕ) × Bool)) (lab : ℕ × ℕ → ℕ ⊕ ℕ) :
    WPos → ℕ ⊕ ℕ
  | .content f y => if f = fD then addHeadLab A T lab y else .inl T.length
  | .side _ _ _ => .inl T.length

/-- The outer ends: the marker of the head at a place of `T`, and the marker of the box `B` at the last place. -/
def addOEnd (fD fB : ℕ) (T : List ((ℕ × ℕ) × Bool)) (oA : ℕ → ℕ) (lY oN : ℕ) (k : ℕ) : WPos :=
  if k < T.length then .content fD (oA k, 0) else .content fB (lY + oN, 0)

section Outer

variable {r R : Record} {fD fB kM pM : ℕ} {βD φD βB φB : ℕ × ℕ → ℕ × ℕ} {ND GD NB GB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A J Y Bx : CExpr P.R.signature} {w : ℕ × Bool} {T : List ((ℕ × ℕ) × Bool)} {c₀ : ℕ × ℕ}
  {lab : ℕ × ℕ → ℕ ⊕ ℕ} {oA iA₁ iA₂ oN cN : ℕ → ℕ} {NewM : ℕ × ℕ → Prop}
  (h : Record.AddShape Cat K r R fD fB kM pM βD φD βB φB ND GD NB GB uD uB CED CEB)
  (hE : Record.nodeTagged Cat K R (Record.faceContent R fD) = E)
  (hS : ExprSame (Cat.plusProgram r.program) E (.comp A (.tensor J (.identity w))))
  (hA : AddHead (Cat.plusProgram r.program) A T c₀ lab oA iA₁ iA₂)
  (hw : (portWordAt (Cat.plusProgram r.program) w).length = 1)
  (hJ : (runSrc (Cat.plusProgram r.program) J 0).length = T.length + 1)
  (hND : ∀ x, ND x ↔ newMid A J NewM x)
  (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
  (hBx : GatherShape (Cat.plusProgram r.program) Bx 0 1 oN cN)
  (hNB : ∀ x, NB x ↔ leafCount Y ≤ x.1)

include h hE hS hw in
/-- The targets of the new content of `fD`. -/
theorem Record.AddShape.tgtD :
    runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fD)) 0 =
      (runTgt (Cat.plusProgram r.program) J 0).map (shiftLB (leafCount A)) ++ [(addI A J, false)] := by
  rw [hE, hS.tgt, runTgt_addX hw]

include h hE hS hw in
theorem Record.AddShape.tgtJ_len :
    (runTgt (Cat.plusProgram r.program) J 0).length = (Record.readingSlots Cat r fD).length := by
  have h1 := h.locD.tgtLen
  rw [h.tgtD hE hS hw, h.tgtSlots fD h.fD_lt] at h1
  simpa using h1

include h hYe in
theorem Record.AddShape.tgtB :
    runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fB)) 0 =
      runTgt (Cat.plusProgram r.program) Y 0 ++ (runTgt (Cat.plusProgram r.program) Bx 0).map (shiftLB (leafCount Y)) := by
  rw [hYe]
  show runTgt _ Y 0 ++ runTgt _ Bx (0 + leafCount Y) = _
  rw [Nat.zero_add, runTgt_offset _ Bx (leafCount Y)]

include h hYe hBx in
theorem Record.AddShape.tgtY_len :
    (runTgt (Cat.plusProgram r.program) Y 0).length = (Record.readingSlots Cat r fB).length := by
  have h1 := h.locB.tgtLen
  rw [h.tgtB hYe, h.tgtSlots fB h.fB_lt, List.length_append, List.length_map, hBx.tgtLen] at h1
  omega

include h hE hS hw in
/-- **A created side joined to a letter of the new content of `fD`** is the near side of `kM`, at the letter of
`I`. -/
theorem Record.AddShape.joinD_side {y : ℕ × ℕ} {κ c k : ℕ} (hj : Record.WJoin Cat K R (.content fD y) (.side κ c k))
    (hκ : κ = kM) : y = addI A J ∧ c = 0 ∧ k = 0 := by
  obtain ⟨-, j, b, hx, hs⟩ := hj
  rw [h.plusW, h.tgtD hE hS hw] at hx
  rw [h.slotsD] at hs
  have hl := h.tgtJ_len hE hS hw
  by_cases hjl : j < (Record.readingSlots Cat r fD).length
  · rw [List.getElem?_append_left hjl] at hs
    exact absurd hκ (h.slotFresh fD h.fD_lt _ (List.mem_of_getElem? hs))
  · have hjl' : j < (Record.readingSlots Cat r fD).length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hs).1; simpa using this
    have hje : j = (Record.readingSlots Cat r fD).length := by omega
    subst hje
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hs
    rw [List.getElem?_append_right (by simp [hl]), List.length_map, hl, Nat.sub_self] at hx
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hs hx
    exact ⟨hx.1.symm, hs.2.1.symm, hs.2.2.symm⟩

include h hE hS hw in
theorem Record.AddShape.joinD_I : Record.WJoin Cat K R (.content fD (addI A J)) (.side kM 0 0) := by
  have hl := h.tgtJ_len hE hS hw
  refine ⟨by rw [h.len]; exact h.fD_lt, (Record.readingSlots Cat r fD).length, false, ?_, ?_⟩
  · rw [h.plusW, h.tgtD hE hS hw, List.getElem?_append_right (by simp [hl]), List.length_map, hl, Nat.sub_self]; rfl
  · rw [h.slotsD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl

include h hYe hBx in
theorem Record.AddShape.joinB_side {y : ℕ × ℕ} {κ c k : ℕ} (hj : Record.WJoin Cat K R (.content fB y) (.side κ c k))
    (hκ : κ = kM) : y = shiftL (leafCount Y) (tgtLetter (Cat.plusProgram r.program) Bx 0) ∧ c = 1 ∧ k = 0 := by
  obtain ⟨-, j, b, hx, hs⟩ := hj
  rw [h.plusW, h.tgtB hYe] at hx
  rw [h.slotsB] at hs
  have hl := h.tgtY_len hYe hBx
  by_cases hjl : j < (Record.readingSlots Cat r fB).length
  · rw [List.getElem?_append_left hjl] at hs
    exact absurd hκ (h.slotFresh fB h.fB_lt _ (List.mem_of_getElem? hs))
  · have hjl' : j < (Record.readingSlots Cat r fB).length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hs).1; simpa using this
    have hje : j = (Record.readingSlots Cat r fB).length := by omega
    subst hje
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hs
    rw [List.getElem?_append_right (by simp [hl]), hl, Nat.sub_self, List.getElem?_map] at hx
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hBx.tgtLen
    rw [ha] at hx
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq, shiftLB] at hs hx
    refine ⟨?_, hs.2.1.symm, hs.2.2.symm⟩
    rw [← hx.1]; simp [tgtLetter, ha]

include h hYe hBx in
theorem Record.AddShape.joinB_box :
    Record.WJoin Cat K R (.content fB (shiftL (leafCount Y) (tgtLetter (Cat.plusProgram r.program) Bx 0))) (.side kM 1 0) := by
  have hl := h.tgtY_len hYe hBx
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hBx.tgtLen
  refine ⟨by rw [h.len]; exact h.fB_lt, (Record.readingSlots Cat r fB).length, a.2, ?_, ?_⟩
  · rw [h.plusW, h.tgtB hYe, List.getElem?_append_right (by simp [hl]), hl, Nat.sub_self, List.getElem?_map, ha]
    simp [shiftLB, tgtLetter, ha]
  · rw [h.slotsB, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl

include h in
theorem Record.AddShape.join_sides : Record.WJoin Cat K R (.side kM 0 0) (.side kM 1 0) :=
  ⟨rfl, .inl ⟨pM, (h.crossM pM).mpr rfl, rfl, rfl, by rw [h.lenM]; omega, by rw [h.lenM]⟩⟩

include h hE in
theorem Record.AddShape.liftD {u v : ℕ × ℕ} (hl : LinkedAt (Cat.plusProgram r.program) E 0 u v) :
    Record.WLinked Cat K R (.content fD u) (.content fD v) := by
  rw [← hE, ← h.plusW] at hl
  exact linkedAt_wLinked Cat K (by rw [h.len]; exact h.fD_lt) hl

include h hYe in
theorem Record.AddShape.liftB {u v : ℕ × ℕ} (hl : LinkedAt (Cat.plusProgram r.program) (.tensor Y Bx) 0 u v) :
    Record.WLinked Cat K R (.content fB u) (.content fB v) := by
  rw [← hYe, ← h.plusW] at hl
  exact linkedAt_wLinked Cat K (by rw [h.len]; exact h.fB_lt) hl

include h hE hS hA hw hJ hYe hBx in
/-- **The run of the last place of the source of `J`**: through the cup letter, the letter of `I`, the two sides of
`kM` and the output of `B`. -/
theorem Record.AddShape.chainM :
    Record.WLinked Cat K R (.content fD (shiftL (leafCount A) (addSrcAt (Cat.plusProgram r.program) J T.length)))
      (.content fB (shiftL (leafCount Y) (tgtLetter (Cat.plusProgram r.program) Bx 0))) := by
  have e1 : LinkedAt (Cat.plusProgram r.program) E 0
      (shiftL (leafCount A) (addSrcAt (Cat.plusProgram r.program) J T.length)) (addI A J) := by
    rw [hS.linkedAt_eq]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (join_c₀_src hA hw hJ)))
      (Relation.EqvGen.rel _ _ (join_c₀_I hA hw hJ))
  exact Relation.EqvGen.trans _ _ _ (h.liftD hE e1) (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (h.joinD_I hE hS hw)) (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ h.join_sides) (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (h.joinB_box hYe hBx)))))

include h hYe hBx in
theorem Record.AddShape.boxB_marker :
    Record.WLinked Cat K R (.content fB (shiftL (leafCount Y) (tgtLetter (Cat.plusProgram r.program) Bx 0)))
      (.content fB (leafCount Y + oN 0, 0)) := by
  have := linkedAt_tensor_right0 (f := Y) (hBx.linkO 0 (by omega))
  refine h.liftB hYe ?_
  simpa [shiftL, Nat.add_comm] using this

include hND in
theorem addNew_D_iff {y : ℕ × ℕ} (hne : fD ≠ fB) :
    Record.addNew fD fB kM ND NB (.content fD y) ↔ newMid A J NewM y := by
  simp only [Record.addNew, true_and, hne, false_and, or_false, hND]

include hNB in
theorem addNew_B_iff {y : ℕ × ℕ} (hne : fD ≠ fB) :
    Record.addNew fD fB kM ND NB (.content fB y) ↔ leafCount Y ≤ y.1 := by
  simp only [Record.addNew, Ne.symm hne, false_and, true_and, false_or, hNB]

/-- An outer letter of the face `fD` is outside `J`. -/
theorem addOut_D_not_emb {New : WPos → Prop} {oJ nJ : ℕ} {y : ℕ × ℕ} (h : addOut New fD oJ nJ (.content fD y)) :
    ¬ EmbIn oJ nJ y := h.2 y rfl

include h hE hS hA hw hJ hND hYe hBx hNB in
/-- **The created letters outside `J` are attached or on runs of their own.** -/
theorem Record.AddShape.addOuter {srcL : ℕ → Letter}
    (hInner : ∀ x j, Record.WLetter Cat K R x → addOut (Record.addNew fD fB kM ND NB) fD (leafCount A) (leafCount J) x →
      addOLab fD A T lab x = .inr j →
      (Record.AuxAt Cat K R (.content fD (iA₁ j, 0)) ∨ Record.AuxAt Cat K R (.content fD (iA₂ j, 0))) →
      (Record.StartAt Cat K R (.content fD (iA₁ j, 0)) ∧ ¬ Record.StartAt Cat K R (.content fD (iA₂ j, 0))) ∨
        (¬ Record.StartAt Cat K R (.content fD (iA₁ j, 0)) ∧ Record.StartAt Cat K R (.content fD (iA₂ j, 0))))
    (hAux : ∀ k < (runSrc (Cat.plusProgram r.program) J 0).length,
      Record.AuxAt Cat K R (addOEnd fD fB T oA (leafCount Y) (oN 0) k) ↔ Cat.isColour (srcL k) = false)
    (hStart : ∀ k < (runSrc (Cat.plusProgram r.program) J 0).length,
      Record.StartAt Cat K R (addOEnd fD fB T oA (leafCount Y) (oN 0) k) ↔
        ((srcL k).2 = false ∧ Cat.isColour (srcL k) = false)) :
    Record.AddOuter Cat K R (Record.addNew fD fB kM ND NB) fD (leafCount A) (Cat.plusProgram r.program) J srcL
      (addOEnd fD fB T oA (leafCount Y) (oN 0)) (addOLab fD A T lab)
      (fun j => .content fD (iA₁ j, 0)) (fun j => .content fD (iA₂ j, 0)) := by
  set W := Cat.plusProgram r.program with hW
  set New := Record.addNew fD fB kM ND NB with hNew
  have hne := h.ne
  have hfD : fD < R.faces.length := by rw [h.len]; exact h.fD_lt
  have hfB : fD ≠ fB := hne
  have hfBl : fB < R.faces.length := by rw [h.len]; exact h.fB_lt
  have hmkE : ∀ e ∈ markers A, e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R fD)) := by
    intro e he; rw [hE, hS.markers_same]; exact mem_markers_comp.mpr (.inl he)
  have hlabD : ∀ y, addOLab fD A T lab (.content fD y) = addHeadLab A T lab y := fun y => by simp [addOLab]
  have hlabB : ∀ y, addOLab fD A T lab (.content fB y) = .inl T.length := fun y => by
    simp [addOLab, Ne.symm hne]
  have hlabS : ∀ κ c k, addOLab fD A T lab (.side κ c k) = .inl T.length := fun _ _ _ => rfl
  have hoA : ∀ k < T.length, oA k < leafCount A := by
    intro k hk
    obtain ⟨-, -, -, ⟨e, he, h1⟩, -⟩ := hA.markO k hk
    rw [← h1]; exact markers_lt he
  have hOEnd_lt : ∀ k < T.length, addOEnd fD fB T oA (leafCount Y) (oN 0) k = .content fD (oA k, 0) := by
    intro k hk; simp [addOEnd, hk]
  have hOEnd_m : addOEnd fD fB T oA (leafCount Y) (oN 0) T.length = .content fB (leafCount Y + oN 0, 0) := by
    simp [addOEnd]
  have hoAlab : ∀ k < T.length, lab (oA k, 0) = .inl k := by
    intro k hk
    obtain ⟨y, b, hy, -, hl⟩ := hA.markO k hk
    rw [← hA.linkedLab hl]; exact hA.tgtLab k y b hy
  have hBxm : ∃ e ∈ markers Bx, e.1 = oN 0 := by obtain ⟨e, he, h1, -⟩ := hBx.mkO 0 (by omega); exact ⟨e, he, h1⟩
  have hsideNew : ∀ κ c k, New (.side κ c k) → κ = kM := fun κ c k hn => hn
  -- the outer letters of the face `fB` lie in the box
  have hchainB : ∀ y, LetterAt W (.tensor Y Bx) 0 y → leafCount Y ≤ y.1 →
      Record.WLinked Cat K R (.content fB y) (.content fB (shiftL (leafCount Y) (tgtLetter W Bx 0))) := by
    intro y hy hyY
    rcases letterAt_tensor.mp hy with hy' | hy'
    · have := letterAt_range hy'; omega
    · rw [Nat.zero_add] at hy'
      have hy'' : LetterAt W Bx 0 (unshiftL (leafCount Y) y) := by
        rw [← letterAt_offset W Bx (leafCount Y), shiftL_unshiftL hyY]; exact hy'
      rcases hBx.cover _ hy'' with ⟨j, hj, -⟩ | ⟨j, hj, hl⟩
      · omega
      · have hj0 : j = 0 := by omega
        subst hj0
        have := linkedAt_tensor_right0 (f := Y) hl
        rw [shiftL_unshiftL hyY] at this
        exact h.liftB hYe this
  have hM := h.chainM hE hS hA hw hJ hYe hBx
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun a b hab ha hb => ?_,
    fun a y ha hy hj => ?_, fun x k hx ha hk => ?_, fun c k hc ha hk => ?_, fun x j hx ha hk => ?_,
    fun c j hc ha hk => ?_, hInner, hAux, hStart⟩
  · -- end_
    rcases Nat.lt_or_ge k T.length with hlt | hge
    · rw [hOEnd_lt k hlt]
      obtain ⟨-, -, -, ⟨e, he, h1⟩, -⟩ := hA.markO k hlt
      exact ⟨hfD, e, hmkE e he, by rw [h1]⟩
    · have hk' : k = T.length := by omega
      subst hk'
      rw [hOEnd_m]
      obtain ⟨e, he, h1⟩ := hBxm
      refine ⟨hfBl, (e.1 + leafCount Y, e.2), ?_, by simp [h1, Nat.add_comm]⟩
      rw [hYe, markers_tensor]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · -- out
    rcases Nat.lt_or_ge k T.length with hlt | hge
    · rw [hOEnd_lt k hlt]
      have hl := hoA k hlt
      refine ⟨(addNew_D_iff hND hne).mpr (.inl fun hm => by unfold inMid at hm; simp at hm; omega), ?_⟩
      intro y hy hin; cases hy; simp [EmbIn] at hin; omega
    · have hk' : k = T.length := by omega
      subst hk'
      rw [hOEnd_m]
      exact ⟨(addNew_B_iff hNB hne).mpr (by simp), fun y hy => by cases hy; exact absurd rfl hne⟩
  · -- label
    rcases Nat.lt_or_ge k T.length with hlt | hge
    · rw [hOEnd_lt k hlt, hlabD, addHeadLab_A (hoA k hlt), hoAlab k hlt]
    · have hk' : k = T.length := by omega
      subst hk'
      rw [hOEnd_m, hlabB]
  · -- link
    rcases Nat.lt_or_ge k T.length with hlt | hge
    · rw [hOEnd_lt k hlt]
      obtain ⟨y, b, hy, -, hl⟩ := hA.markO k hlt
      refine h.liftD hE ?_
      rw [hS.linkedAt_eq]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (join_tgt_src hA hw hJ hlt hy)))
        hl.comp_left
    · have hk' : k = T.length := by omega
      subst hk'
      rw [hOEnd_m]
      exact Relation.EqvGen.trans _ _ _ hM (h.boxB_marker hYe hBx)
  · -- join
    cases a with
    | content f y =>
      cases b with
      | content f' z =>
        obtain ⟨rfl, -, φ, hj⟩ := hab
        by_cases hf : f = fD
        · subst hf
          rw [hlabD, hlabD]
          rw [h.plusW, hE] at hj
          have hj' : JoinsAt W (.comp A (.tensor J (.identity w))) 0 y z := by rw [← hS.joinsAt_eq]; exact ⟨φ, hj⟩
          exact addX_join_out hA hw hJ hj' (addOut_D_not_emb ha) (addOut_D_not_emb hb)
        · simp [addOLab, hf]
      | side κ c k =>
        rw [hlabS]
        by_cases hf : f = fD
        · subst hf
          obtain ⟨rfl, -, -⟩ := h.joinD_side hE hS hw hab (hsideNew _ _ _ hb.1)
          rw [hlabD, addHeadLab_I]
        · simp [addOLab, hf]
    | side κ c k =>
      cases b with
      | content f' z => exact hab.elim
      | side κ' c' k' => rfl
  · -- joinJ
    cases a with
    | content f x =>
      rcases hj with hj | hj
      · obtain ⟨rfl, -, φ, hj⟩ := hj
        rw [h.plusW, hE] at hj
        have hj' : JoinsAt W (.comp A (.tensor J (.identity w))) 0 x y := by rw [← hS.joinsAt_eq]; exact ⟨φ, hj⟩
        rw [hlabD]; exact addX_joinJ hA hw hJ (addOut_D_not_emb ha) hy (.inl hj')
      · obtain ⟨hff, -, φ, hj⟩ := hj
        subst hff
        rw [h.plusW, hE] at hj
        have hj' : JoinsAt W (.comp A (.tensor J (.identity w))) 0 y x := by rw [← hS.joinsAt_eq]; exact ⟨φ, hj⟩
        rw [hlabD]; exact addX_joinJ hA hw hJ (addOut_D_not_emb ha) hy (.inr hj')
    | side κ c k =>
      rcases hj with hj | hj
      · exact hj.elim
      · obtain ⟨rfl, -, -⟩ := h.joinD_side hE hS hw hj (hsideNew _ _ _ ha.1)
        exact absurd hy addI_not_emb
  · -- attached
    cases x with
    | content f y =>
      by_cases hf : f = fD
      · subst hf
        rw [hlabD] at hk
        have hyl : LetterAt W (.comp A (.tensor J (.identity w))) 0 y := by
          rw [← hS.letterAt_iff]; have := hx.2; rw [hE, h.plusW] at this; exact this
        obtain ⟨hk', hl⟩ := addX_attached hA hw hJ hyl (addOut_D_not_emb ha) hk
        exact ⟨hk', h.liftD hE (by rw [hS.linkedAt_eq]; exact hl)⟩
      · have hfB : f = fB := by
          rcases ha.1 with ⟨hf', -⟩ | ⟨hf', -⟩
          · exact absurd hf' hf
          · exact hf'
        subst hfB
        rw [hlabB] at hk
        cases hk
        have hyY : leafCount Y ≤ y.1 := (addNew_B_iff hNB hne).mp ha.1
        have hyl : LetterAt W (.tensor Y Bx) 0 y := by have := hx.2; rw [hYe, h.plusW] at this; exact this
        exact ⟨by omega, Relation.EqvGen.trans _ _ _ (hchainB y hyl hyY) (Relation.EqvGen.symm _ _ hM)⟩
    | side κ c k' =>
      rw [hlabS] at hk
      cases hk
      have hκ := hsideNew _ _ _ ha.1
      rw [hκ] at hx ⊢
      have hside : Record.WLinked Cat K R (.side kM c k') (.side kM 1 0) := by
        rcases hx with ⟨p, hp, hc, hkl⟩ | ⟨p, d, hp, -, -⟩
        · have hp' := (h.crossM p).mp hp
          subst hp'
          rw [h.lenM] at hkl
          have hk0 : k' = 0 := by omega
          subst hk0
          rcases Nat.lt_or_ge c 1 with hc0 | hc1
          · have : c = 0 := by omega
            subst this
            exact Relation.EqvGen.rel _ _ h.join_sides
          · have : c = 1 := by omega
            subst this
            exact Relation.EqvGen.refl _
        · exact absurd hp (h.freshR p d)
      refine ⟨by omega, Relation.EqvGen.trans _ _ _ hside (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (h.joinB_box hYe hBx))) (Relation.EqvGen.symm _ _ hM))⟩
  · -- attachEnd
    cases c with
    | content f y =>
      by_cases hf : f = fD
      · subst hf
        rw [hlabD] at hk
        obtain ⟨-, e, he, rfl⟩ := hc
        have hout := addOut_D_not_emb ha
        rw [hE, hS.markers_same] at he
        have heA := addX_marker_out he hout
        rw [addHeadLab_A (markers_lt heA)] at hk
        rcases hA.marks e heA with ⟨k', hk', hl, h1⟩ | ⟨j, hl, -⟩
        · rw [hl] at hk; cases hk
          exact ⟨by omega, by rw [hOEnd_lt k hk', ← h1]⟩
        · rw [hl] at hk; cases hk
      · have hfB : f = fB := by
          rcases ha.1 with ⟨hf', -⟩ | ⟨hf', -⟩
          · exact absurd hf' hf
          · exact hf'
        subst hfB
        rw [hlabB] at hk
        cases hk
        have hyY : leafCount Y ≤ y.1 := (addNew_B_iff hNB hne).mp ha.1
        obtain ⟨-, e, he, rfl⟩ := hc
        rw [hYe] at he
        rcases markers_tensor_mem he with ⟨-, hlt⟩ | ⟨e', he', rfl⟩
        · simp at hyY; omega
        · rcases hBx.marks e' he' with ⟨j, hj, -⟩ | ⟨j, hj, h1, -⟩
          · omega
          · have hj0 : j = 0 := by omega
            subst hj0
            exact ⟨by omega, by rw [hOEnd_m]; simp [h1, Nat.add_comm]⟩
    | side κ c' k' =>
      obtain ⟨p, d, hp, -⟩ := hc
      exact absurd hp (by rw [hsideNew _ _ _ ha.1]; exact h.freshR p d)
  · -- inner
    cases x with
    | content f y =>
      by_cases hf : f = fD
      · subst hf
        rw [hlabD] at hk
        have hyl : LetterAt W (.comp A (.tensor J (.identity w))) 0 y := by
          rw [← hS.letterAt_iff]; have := hx.2; rw [hE, h.plusW] at this; exact this
        obtain ⟨hne', ⟨e₁, he₁, h₁⟩, ⟨e₂, he₂, h₂⟩, hl₁, hl₂⟩ := addX_inner hA hw hJ hyl (addOut_D_not_emb ha) hk
        refine ⟨fun h' => hne' (by simpa using h'), ⟨hfD, e₁, ?_, by rw [h₁]⟩, ⟨hfD, e₂, ?_, by rw [h₂]⟩,
          h.liftD hE (by rw [hS.linkedAt_eq]; exact hl₁), h.liftD hE (by rw [hS.linkedAt_eq]; exact hl₂)⟩
        · rw [hE, hS.markers_same]; exact he₁
        · rw [hE, hS.markers_same]; exact he₂
      · simp [addOLab, hf] at hk
    | side κ c k => simp [addOLab] at hk
  · -- innerEnds
    cases c with
    | content f y =>
      by_cases hf : f = fD
      · subst hf
        rw [hlabD] at hk
        obtain ⟨-, e, he, rfl⟩ := hc
        have hout := addOut_D_not_emb ha
        rw [hE, hS.markers_same] at he
        have heA := addX_marker_out he hout
        rw [addHeadLab_A (markers_lt heA)] at hk
        rcases hA.marks e heA with ⟨k', -, hl, -⟩ | ⟨j', hl, h1 | h1⟩
        · rw [hl] at hk; cases hk
        · rw [hl] at hk; cases hk; exact .inl (by rw [h1])
        · rw [hl] at hk; cases hk; exact .inr (by rw [h1])
      · simp [addOLab, hf] at hk
    | side κ c' k' => simp [addOLab] at hk

include h hE hS hA hw hJ hND in
/-- **The created letters around the map `J`.** -/
theorem Record.AddShape.embedNew (hNt : ∀ vb ∈ runTgt (Cat.plusProgram r.program) J 0, ¬ NewM vb.1) :
    Record.EmbedNew Cat K r R fD (leafCount A) E J NewM (Record.addNew fD fB kM ND NB) where
  program := h.prog
  exprs := h.exprs
  fi_lt := by rw [h.len]; exact h.fD_lt
  content := hE
  embed := hS.embed (addX_embed hA hw hJ)
  newJoin := h.new_join
  newIn y hy := by
    rw [addNew_D_iff hND h.ne]
    unfold newMid inMid
    exact ⟨fun h' => h'.resolve_left (fun hn => hn ⟨hy.1, hy.2⟩), fun h' => .inr h'⟩
  tgtOld vb hvb hin := by
    rw [hS.tgt, runTgt_addX hw] at hvb
    rcases List.mem_append.mp hvb with hm | hm
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      simp only [shiftLB, unshift_shift_emb]
      exact hNt u hu
    · simp only [List.mem_singleton] at hm
      subst hm
      exact absurd hin addI_not_emb

end Outer

end SymPlGH.Paper.Section14Record
