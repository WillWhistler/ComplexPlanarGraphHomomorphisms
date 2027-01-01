module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRun
public import SymPlGH.Paper.Section14RecordMoveDetachedSmallWLP

/-!
# The laws of the emission (Lemma 14.11, (B2), (B5), Lemma 14.23)

What the move at an unshaded doubled leaf needs of the emission `leafEmission`:

* the program of the emission refers backwards and its expressions refer below it, the emitted vector is a node of
  the expressions, its stored form is sound with wires in the banks and a generated map, the listed readout of (B2)
  reads the dual of the exposed wire, and the emitted vector reads `c J(u a, β b)` or `c J(u a, b β)`
  (`leafEmission_some`), or the aligned node turned without an exposed wire (`leafEmission_none`);
* no node of the emission is the box of a detached tree (`leafEmission_noDetached`);
* the emission writes at most `2 p + 7` program nodes, `p` the items of the reading of the bigon before `U`, and at
  most `19` expression nodes (`leafEmission_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Laws

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The record with the emission -/

/-- The record with the program and the expressions of the emission. -/
abbrev Record.withEmission (r : Record) (lk : LeafEmission) (d : ℕ) : Record :=
  { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }

theorem leafEmission_with (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record)
    (d : ℕ) (h : r.Extends (r.leafRun ops cT d).1) :
    (r.withEmission (leafEmission ops cT dT) d).program = (r.leafRun ops cT d).1.program ∧
      (r.withEmission (leafEmission ops cT dT) d).exprs = (r.leafRun ops cT d).1.exprs := by
  obtain ⟨⟨p, hp⟩, ⟨e, he⟩⟩ := h
  refine ⟨?_, ?_⟩
  · show r.program ++ (r.leafRun ops cT d).1.program.drop r.program.length = _
    rw [hp, List.drop_left]
  · show r.exprs ++ (r.leafRun ops cT d).1.exprs.drop r.exprs.length = _
    rw [he, List.drop_left]

theorem nodeValue_congr_progExprs (K : RecordKit) {r r' : Record} (hp : r.program = r'.program) (he : r.exprs = r'.exprs)
    (i : ℕ) : nodeValue K r i = nodeValue K r' i := by
  unfold nodeValue; rw [hp, he]

theorem formSoundAt_congr_pe {r r' : Record} (hp : r.program = r'.program) (he : r.exprs = r'.exprs) {f : BVForm}
    (h : r'.FormSoundAt K Kt f) : r.FormSoundAt K Kt f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [he]; exact h₁, by rw [he]; exact h₂, ?_⟩
  rw [nodeValue_congr_progExprs K hp he, nodeValue_congr_progExprs K hp he]
  exact ⟨h₃, h₄⟩

/-- The stored form of the emitted vector is the form of the run. -/
theorem leafEmission_form (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record)
    (d : ℕ) : ((leafEmission ops cT dT).forms r d).getLastD
      ⟨(r.exprs ++ (leafEmission ops cT dT).exprs r d).length - 1, none, none, 0⟩ = (r.leafRun ops cT d).2 := rfl

/-- **The emission, its record and its form**: the general clauses. -/
theorem leafEmission_general (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    {r : Record} {d : ℕ} (hS : (r.leafRun ops cT d).1.FormSoundAt K Kt (r.leafRun ops cT d).2)
    (hR : OptBank bank true (r.leafRun ops cT d).2.right) (hL : OptBank bank false (r.leafRun ops cT d).2.left)
    (hG : Gen (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.map))
    (hW : WlpGood (r.leafRun ops cT d).1) (hE : r.Extends (r.leafRun ops cT d).1) :
    Backward (r.program ++ (leafEmission ops cT dT).prog r d) ∧
      (∀ x ∈ (leafEmission ops cT dT).exprs r d, x.NodesBelow (r.program ++ (leafEmission ops cT dT).prog r d).length) ∧
      (((leafEmission ops cT dT).forms r d).getLastD
        ⟨(r.exprs ++ (leafEmission ops cT dT).exprs r d).length - 1, none, none, 0⟩).node <
        (r.exprs ++ (leafEmission ops cT dT).exprs r d).length ∧
      (r.withEmission (leafEmission ops cT dT) d).FormSoundAt K Kt
        (((leafEmission ops cT dT).forms r d).getLastD
          ⟨(r.exprs ++ (leafEmission ops cT dT).exprs r d).length - 1, none, none, 0⟩) ∧
      OptBank bank true (r.leafRun ops cT d).2.right ∧ OptBank bank false (r.leafRun ops cT d).2.left ∧
      Gen (nodeValue K (r.withEmission (leafEmission ops cT dT) d) (r.leafRun ops cT d).2.map) := by
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  rw [leafEmission_form]
  have hp' : r.program ++ (leafEmission ops cT dT).prog r d = (r.leafRun ops cT d).1.program := hp
  have he' : r.exprs ++ (leafEmission ops cT dT).exprs r d = (r.leafRun ops cT d).1.exprs := he
  refine ⟨by rw [hp']; exact hW.1, fun x hx => ?_, by rw [he']; exact hS.1, formSoundAt_congr_pe hp he hS, hR, hL,
    by rw [nodeValue_congr_progExprs K hp he]; exact hG⟩
  rw [hp']
  refine hW.2 x ?_
  rw [← he']
  exact List.mem_append_right _ hx

/-! ## What the emission writes -/

theorem pushNodeS_grow (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNodeS ws acc p inv).2 = ws ++ more ∧ more.length ≤ 2 := by
  cases acc <;> cases inv <;> simp [pushNodeS]

theorem pushAll_grow_len (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more ∧ more.length ≤ 2 * l.length
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m₁, h₁, l₁⟩ := pushAll_grow_len ws xs
    obtain ⟨m₂, h₂, l₂⟩ := pushNodeS_grow (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    refine ⟨m₁ ++ m₂, ?_, ?_⟩
    · show (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2 = _
      rw [h₂, h₁, List.append_assoc]
    · simp only [List.length_append, List.length_cons]; omega

/-- **A rotation writes at most two program nodes for each item and five expression nodes, none a detached tree.** -/
theorem wlpRotStep_grow (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) :
    (∃ more, (wlpRotStep ops s fm l).1.program = s.program ++ more ∧ more.length ≤ 2 * l.length) ∧
      ∃ es, (wlpRotStep ops s fm l).1.exprs = s.exprs ++ es ∧ es.length ≤ 5 ∧ ∀ e ∈ es, e.isDet = false := by
  cases l with
  | nil => exact ⟨⟨[], by simp [wlpRotStep]⟩, ⟨[], by simp [wlpRotStep]⟩⟩
  | cons x l =>
    obtain ⟨more, hm, hl⟩ := pushAll_grow_len s.program (wlpDualPairs (x :: l))
    have hx : wlpRotStep ops s fm (x :: l) = (({ s with program := (wlpDualNode s.program (x :: l)).2 } : Record).pushExprs
        (rotateNodes ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm
          (wlpDualNode s.program (x :: l)).1 (itemsString s.program (x :: l)).length),
      rotateForm ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm (wlpDualNode s.program (x :: l)).1) :=
      rfl
    rw [hx]
    refine ⟨⟨more, ?_, ?_⟩, ⟨rotateNodes ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm
      (wlpDualNode s.program (x :: l)).1 (itemsString s.program (x :: l)).length, ?_, by simp [rotateNodes],
      rotateNodes_isDet ops _ _ _ _⟩⟩
    · rw [Record.pushExprs_program]
      exact hm
    · simpa [wlpDualPairs] using hl
    · rw [Record.pushExprs_exprs]

/-- **The emission step writes at most three program nodes and nine expression nodes, none a detached tree.** -/
theorem emitStep_grow (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool) (s : Record)
    (f : BVForm) :
    (∃ more, (emitStep ops cT side s f).1.program = s.program ++ more ∧ more.length ≤ 3) ∧
      ∃ es, (emitStep ops cT side s f).1.exprs = s.exprs ++ es ∧ es.length ≤ 9 ∧ ∀ e ∈ es, e.isDet = false := by
  cases hm : f.sideWire side with
  | none =>
    unfold emitStep; rw [hm]
    exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | some m =>
    rw [emitStep_unfold ops cT side s f hm]
    refine ⟨⟨emitWords K s.program.length m (f.sideWire !side), ?_, ?_⟩, ⟨_, Record.pushExprs_exprs _ _, ?_, ?_⟩⟩
    · rw [Record.pushExprs_program]; rfl
    · rw [emitWords_length]; cases f.sideWire !side <;> simp
    · cases f.sideWire !side <;> cases side <;> simp [emitNodes]
    · intro e he
      cases ho : f.sideWire !side <;> rw [ho] at he <;> cases side <;>
        simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false,
          ite_true] at he <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem leafNear_length_le (U : Option (ℕ × ℕ × Bool)) : (leafNear U).length ≤ 1 := by
  cases U with
  | none => simp [leafNear]
  | some x => obtain ⟨k, p, i⟩ := x; simp [leafNear]

/-- **What the run of the emission writes.** -/
theorem leafRun_grow (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (r : Record) (d : ℕ) :
    (∃ more, (r.leafRun ops cT d).1.program = r.program ++ more ∧ more.length ≤ 2 * (r.bigonPre d).length + 7) ∧
      ∃ es, (r.leafRun ops cT d).1.exprs = r.exprs ++ es ∧ es.length ≤ 19 ∧ ∀ e ∈ es, e.isDet = false := by
  obtain ⟨⟨m₁, p₁, l₁⟩, ⟨e₁, q₁, k₁, d₁⟩⟩ := wlpRotStep_grow ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  obtain ⟨⟨m₂, p₂, l₂⟩, ⟨e₂, q₂, k₂, d₂⟩⟩ :=
    emitStep_grow ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  obtain ⟨⟨m₃, p₃, l₃⟩, ⟨e₃, q₃, k₃, d₃⟩⟩ := wlpRotStep_grow ops
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1))
  have hlen : (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1)).length ≤ 2 := by
    unfold Record.emitMoved
    have := leafNear_length_le (r.leafU d)
    split <;> simp <;> omega
  have p₁' : (r.leafAligned ops d).1.program = r.program ++ m₁ := p₁
  have q₁' : (r.leafAligned ops d).1.exprs = r.exprs ++ e₁ := q₁
  refine ⟨⟨m₁ ++ m₂ ++ m₃, ?_, ?_⟩, ⟨e₁ ++ e₂ ++ e₃, ?_, ?_, ?_⟩⟩
  · show (wlpRotStep ops _ _ _).1.program = _
    rw [p₃, p₂, p₁', List.append_assoc, List.append_assoc, List.append_assoc]
  · simp only [List.length_append, List.length_map] at l₁ ⊢; omega
  · show (wlpRotStep ops _ _ _).1.exprs = _
    rw [q₃, q₂, q₁', List.append_assoc, List.append_assoc, List.append_assoc]
  · simp only [List.length_append]; omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact d₁ e he
      · exact d₂ e he
    · exact d₃ e he

/-- **The emission writes no detached tree.** -/
theorem leafEmission_noDetached (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) :
    (leafEmission ops cT dT).NoDetached := by
  intro r d e he
  obtain ⟨-, ⟨es, hes, -, hd⟩⟩ := leafRun_grow ops cT r d
  have : (leafEmission ops cT dT).exprs r d = es := by
    show (r.leafRun ops cT d).1.exprs.drop r.exprs.length = es
    rw [hes, List.drop_left]
  rw [this] at he
  exact hd e he

/-- **The counts of the emission**: at most `2 p + 7` program nodes, `p` the items of the reading of the bigon
before `U`, and at most `19` expression nodes. -/
theorem leafEmission_counts (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record)
    (d : ℕ) : ((leafEmission ops cT dT).prog r d).length ≤ 2 * (r.bigonPre d).length + 7 ∧
      ((leafEmission ops cT dT).exprs r d).length ≤ 19 := by
  obtain ⟨⟨more, hm, hl⟩, ⟨es, hes, hk, -⟩⟩ := leafRun_grow ops cT r d
  refine ⟨?_, ?_⟩
  · show ((r.leafRun ops cT d).1.program.drop r.program.length).length ≤ _
    rw [hm, List.drop_left]; exact hl
  · show ((r.leafRun ops cT d).1.exprs.drop r.exprs.length).length ≤ _
    rw [hes, List.drop_left]; exact hk

end Laws

end SymPlGH.Paper.Section14Record
