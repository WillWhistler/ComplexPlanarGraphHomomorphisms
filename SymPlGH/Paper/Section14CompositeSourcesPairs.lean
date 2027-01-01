module

public import SymPlGH.Paper.Section14CompositeSourcesStages
public import SymPlGH.Paper.Section14RecordKitFormClose

/-!
# The sources along steps on a node with its form (Section 14.10, Lemma 14.43, 'A port is bounded')

Many steps of the moves and of the entrance act on a record together with the form of the node being written
(`Record × BVForm`). Such a step **grows** the pair (`PGrow`) when it extends the record and, read in every final
record, carries a form with its sources (`FormW`) to a form with its sources and checks the new critical nodes. A
step that writes a new form from nothing (`BGrow`), such as a box, gives a form with its sources outright.
The closing (`closeStep`), the placing of a cup (`cupAtStep`), a fixed scalar (`scalarStep`) and the rotation of a
node with its form (`rotStep`) grow the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable (K : RecordKit)

/-- **A step grows a node with its form**, read in every final record. -/
structure PGrow (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  step : ∀ Rf, rf'.1.Extends Rf → (∀ i, i < rf'.1.exprs.length → RotAt Rf i) → FormW K Rf rf.2 →
    FormW K Rf rf'.2 ∧ CritOK K Rf rf.1 rf'.1

/-- **A step writes a node with its form from a record**, the form with its sources. -/
structure BGrow (r : Record) (rf' : Record × BVForm) : Prop where
  ext : r.Extends rf'.1
  step : ∀ Rf, rf'.1.Extends Rf → (∀ i, i < rf'.1.exprs.length → RotAt Rf i) →
    FormW K Rf rf'.2 ∧ CritOK K Rf r rf'.1

variable {K}

theorem critOK_trans {Rf s s' s'' : Record} (h : s'.exprs.length ≤ s''.exprs.length) (h1 : CritOK K Rf s s')
    (h2 : CritOK K Rf s' s'') : CritOK K Rf s s'' := by
  intro j hj1 hj2 e he hce
  by_cases hj : j < s'.exprs.length
  · exact h1 j hj1 hj e he hce
  · exact h2 j (by omega) hj2 e he hce

theorem PGrow.refl (rf : Record × BVForm) : PGrow K rf rf :=
  ⟨extends_refl _, fun _ _ _ h => ⟨h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem PGrow.trans {rf rf' rf'' : Record × BVForm} (h : PGrow K rf rf') (h' : PGrow K rf' rf'') :
    PGrow K rf rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun Rf hR hrot hF => ?_⟩
  have hl := h'.ext.length_le
  obtain ⟨hF', hc⟩ := h.step Rf (extends_trans h'.ext hR) (fun i hi => hrot i (by omega)) hF
  obtain ⟨hF'', hc'⟩ := h'.step Rf hR hrot hF'
  exact ⟨hF'', critOK_trans hl hc hc'⟩

theorem BGrow.then {r : Record} {rf' rf'' : Record × BVForm} (h : BGrow K r rf') (h' : PGrow K rf' rf'') :
    BGrow K r rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun Rf hR hrot => ?_⟩
  have hl := h'.ext.length_le
  obtain ⟨hF', hc⟩ := h.step Rf (extends_trans h'.ext hR) (fun i hi => hrot i (by omega))
  obtain ⟨hF'', hc'⟩ := h'.step Rf hR hrot hF'
  exact ⟨hF'', critOK_trans hl hc hc'⟩

/-- A step that only extends the program grows the pair. -/
theorem pGrow_program (rf : Record × BVForm) (ws : WordProgram) (hws : ∃ more, ws = rf.1.program ++ more) :
    PGrow K rf ({ rf.1 with program := ws }, rf.2) := by
  obtain ⟨more, hm⟩ := hws
  refine ⟨⟨⟨more, hm⟩, ⟨[], by simp⟩⟩, fun _ _ _ hF => ⟨hF, fun j h1 h2 => ?_⟩⟩
  exact absurd h2 (by simp; omega)

/-- **Two nodes appended, the map and the node of the new form**, each of the source of the old one. -/
theorem pGrow_pair (rf : Record × BVForm) (e₁ e₂ : ENode)
    (h₁ : ∀ Rf, (rf.1.pushExprs [e₁, e₂]).Extends Rf → Record.MapW K Rf 2 rf.2.map →
      Rf.exprs[rf.1.exprs.length]? = some e₁ → Record.MapW K Rf 2 rf.1.exprs.length)
    (h₂ : ∀ Rf, (rf.1.pushExprs [e₁, e₂]).Extends Rf → Record.MapW K Rf 0 rf.2.node →
      Rf.exprs[rf.1.exprs.length + 1]? = some e₂ → Record.MapW K Rf 0 (rf.1.exprs.length + 1))
    (hc₁ : ¬ ENode.Critical e₁) (hc₂ : ¬ ENode.Critical e₂) :
    PGrow K rf (rf.1.pushExprs [e₁, e₂], ⟨rf.1.exprs.length + 1, rf.2.right, rf.2.left, rf.1.exprs.length⟩) := by
  have hn : (rf.1.pushExprs [e₁, e₂]).exprs = rf.1.exprs ++ [e₁, e₂] := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun Rf hR _ hF => ⟨?_, ?_⟩⟩
  · have a0 := at_new hn hR (i := 0) (by simp)
    have a1 := at_new hn hR (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
    exact ⟨h₁ Rf hR hF.1 a0, h₂ Rf hR hF.2 a1⟩
  · refine critOK_of_none hn hR fun e he => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hc₁
    · exact hc₂

/-- **The closing of a node with its form grows the pair.** -/
theorem pGrow_closeStep (i p : ℕ) (rf : Record × BVForm) : PGrow K rf (closeStep i p rf) :=
  pGrow_pair rf _ _ (fun _ _ h a => mapW_close h a) (fun _ _ h a => mapW_close h a)
    (by simp [ENode.Critical]) (by simp [ENode.Critical])

/-- **A fixed scalar times a node with its form grows the pair.** -/
theorem pGrow_scalarStep (c : ℕ) (rf : Record × BVForm) : PGrow K rf (scalarStep c rf) :=
  pGrow_pair rf _ _ (fun _ _ h a => mapW_scalar h a) (fun _ _ h a => mapW_scalar h a)
    (by simp [ENode.Critical]) (by simp [ENode.Critical])

/-- **A cup placed in a node with its form grows the pair.** -/
theorem pGrow_cupAtStep (k p : ℕ) (rf : Record × BVForm) : PGrow K rf (cupAtStep k p rf) :=
  pGrow_pair rf _ _ (fun _ _ h a => mapW_placeCup h a) (fun _ _ h a => mapW_placeCup h a)
    (by simp [ENode.Critical]) (by simp [ENode.Critical])

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

/-- **The rotation of a node with its form grows the pair.** -/
theorem pGrow_rotStep (p k : ℕ) (rf : Record × BVForm) : PGrow K rf (rotStep ops p k rf) := by
  have hn : (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)).exprs = rf.1.exprs ++ rotateNodes ops rf.1 rf.2 p k :=
    Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [rotStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun Rf hR hrA _ => ⟨?_, ?_⟩⟩
  · have a2 := at_new hn hR (i := 2) (by simp [rotateNodes])
    have a3 := at_new hn hR (i := 3) (by simp [rotateNodes])
    have a4 := at_new hn hR (i := 4) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3 a4
    have hlt : rf.1.exprs.length + 2 < (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)).exprs.length := by
      rw [hn]; simp [rotateNodes]
    obtain ⟨h1, h2⟩ := hrA _ hlt _ _ _ _ a2
    exact ⟨mapW_scalar (mapW_rotMap hrot a2 h1 h2) a3, mapW_rotate a4⟩
  · exact critOK_of_none hn hR (rotateNodes_not_critical ops _ _ _ _)

end Rot

end SymPlGH.Paper.Section14Composite
