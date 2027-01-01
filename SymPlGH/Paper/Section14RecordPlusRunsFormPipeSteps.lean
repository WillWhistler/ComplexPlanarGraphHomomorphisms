module

public import SymPlGH.Paper.Section14RecordPlusRunsFormBaseVector

/-!
# The runs of the form of a node through the steps of a pipeline (Lemma 14.39, the stored forms)

A pipeline carries a node with its form `(r, f)` from step to step. A step from `(r, f)` to `(r', f')`
(`FormStepX`) extends the record, and in every record `R` extending the record after the step whose nodes have their
expansions, and in whose new node no shared leaf occurs, no shared leaf occurs in the old node and the runs of the map
of `f` against its node (`Record.FormAtX`) pass to those of `f'`. Steps compose (`FormStepX.trans`). A closing
(`FormStepX.closeStep`) and a placed cup (`FormStepX.cupAtStep`) are steps, and so is a growth of the program alone
(`FormStepX.program`). A pipeline that writes a new form (`FormStartX`) gives its runs at every such record; the box
of a closed tree with a leg and the box with no legs are such starts (`formStartX_box`, `formStartX_unitBox`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- The records whose nodes have their expansions, with the words of the shared leaves of positive length. -/
structure Record.ExpOKP (R : Record) : Prop extends Record.ExpOK Cat K R where
  pos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
    0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length

/-- **A step of a pipeline on the runs of the form** (see the head of the file). -/
structure FormStepX (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  runs : ∀ R : Record, rf'.1.Extends R → Record.ExpOKP Cat K R →
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) ∧
        (Record.FormAtX Cat K R rf.2.map rf.2.node → Record.FormAtX Cat K R rf'.2.map rf'.2.node)

/-- **A pipeline that writes a new form**: in every record extending the record after it whose nodes have their
expansions and in whose new node no shared leaf occurs, the runs of the map of the form against its node. -/
def FormStartX (rf : Record × BVForm) : Prop :=
  ∀ R : Record, rf.1.Extends R → Record.ExpOKP Cat K R →
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) → Record.FormAtX Cat K R rf.2.map rf.2.node

variable {Cat K}

namespace FormStepX

theorem refl (rf : Record × BVForm) : FormStepX Cat K rf rf :=
  ⟨⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, fun _ _ _ h => ⟨h, id⟩⟩

theorem trans {rf rf' rf'' : Record × BVForm} (h₁ : FormStepX Cat K rf rf') (h₂ : FormStepX Cat K rf' rf'') :
    FormStepX Cat K rf rf'' := by
  refine ⟨slExt_trans h₁.ext h₂.ext, fun R hR hE hsh => ?_⟩
  obtain ⟨hsh', h₂'⟩ := h₂.runs R hR hE hsh
  obtain ⟨hsh'', h₁'⟩ := h₁.runs R (slExt_trans h₂.ext hR) hE hsh'
  exact ⟨hsh'', fun h => h₂' (h₁' h)⟩

/-- A growth of the program alone is a step. -/
theorem program {rf : Record × BVForm} (more : WordProgram) :
    FormStepX Cat K rf ({ rf.1 with program := rf.1.program ++ more }, rf.2) :=
  ⟨⟨⟨more, rfl⟩, ⟨[], by simp⟩⟩, fun _ _ _ h => ⟨h, id⟩⟩

theorem program' {rf : Record × BVForm} {ws : WordProgram} (h : ∃ more, ws = rf.1.program ++ more) :
    FormStepX Cat K rf ({ rf.1 with program := ws }, rf.2) := by
  obtain ⟨more, rfl⟩ := h
  exact program more

/-- **A closing is a step**, when the map and the node of the form lie below the expressions. -/
theorem closeStep (i p : ℕ) {rf : Record × BVForm} (hm : rf.2.map < rf.1.exprs.length)
    (hn : rf.2.node < rf.1.exprs.length) : FormStepX Cat K rf (Section14Record.closeStep i p rf) := by
  have e0 : (Section14Record.closeStep i p rf).1.exprs[rf.1.exprs.length]? = some (.close rf.2.map i p) :=
    pushExprs_getElem? rf.1 [.close rf.2.map i p, .close rf.2.node i p] 0 _ rfl
  have e1 : (Section14Record.closeStep i p rf).1.exprs[rf.1.exprs.length + 1]? = some (.close rf.2.node i p) :=
    pushExprs_getElem? rf.1 [.close rf.2.map i p, .close rf.2.node i p] 1 _ rfl
  refine ⟨pushExprs_extends_sl rf.1 _, fun R hR hE hsh => ?_⟩
  have em : (Section14Record.closeStep i p rf).2.map = rf.1.exprs.length := rfl
  have en : (Section14Record.closeStep i p rf).2.node = rf.1.exprs.length + 1 := rfl
  have hlen : rf.1.exprs.length + 2 ≤ R.exprs.length := by
    have := hR.length_le; unfold Section14Record.closeStep at this
    rw [Record.pushExprs_exprs, List.length_append] at this; simpa [cupNodes] using this
  rw [en] at hsh; rw [em, en]
  have h0 := hR.getElem?_mg e0
  have h1 := hR.getElem?_mg e1
  refine ⟨?_, fun H => formAtX_close hE.toExpOK h0 h1 (by omega) (by omega) H hsh⟩
  obtain ⟨s, t, hl, -⟩ := hE.typed rf.2.node (by omega)
  obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, -⟩ := exprLegs_close_of hE.typed h1 (by omega) hl
  have := hsh
  rw [nodeTagged_close hE.toExpOK h1 (by omega) hl hs₁ hs₂] at this
  exact this.comp_left

/-- **A placed cup is a step**, when the map and the node of the form lie below the expressions. -/
theorem cupAtStep (k p : ℕ) {rf : Record × BVForm} (hm : rf.2.map < rf.1.exprs.length)
    (hn : rf.2.node < rf.1.exprs.length) : FormStepX Cat K rf (Section14Record.cupAtStep k p rf) := by
  have e0 : (Section14Record.cupAtStep k p rf).1.exprs[rf.1.exprs.length]? = some (.placeCup p rf.2.map k) :=
    pushExprs_getElem? rf.1 (cupNodes rf.2 k p) 0 _ rfl
  have e1 : (Section14Record.cupAtStep k p rf).1.exprs[rf.1.exprs.length + 1]? = some (.placeCup p rf.2.node k) :=
    pushExprs_getElem? rf.1 (cupNodes rf.2 k p) 1 _ rfl
  refine ⟨pushExprs_extends_sl rf.1 _, fun R hR hE hsh => ?_⟩
  have em : (Section14Record.cupAtStep k p rf).2.map = rf.1.exprs.length := rfl
  have en : (Section14Record.cupAtStep k p rf).2.node = rf.1.exprs.length + 1 := rfl
  have hlen : rf.1.exprs.length + 2 ≤ R.exprs.length := by
    have := hR.length_le; unfold Section14Record.cupAtStep at this
    rw [Record.pushExprs_exprs, List.length_append] at this; simpa [cupNodes] using this
  rw [en] at hsh; rw [em, en]
  have h0 := hR.getElem?_mg e0
  have h1 := hR.getElem?_mg e1
  refine ⟨?_, fun H => formAtX_placeCup hE.toExpOK h0 h1 (by omega) (by omega) H hsh⟩
  obtain ⟨s, t, hl, -⟩ := hE.typed rf.2.node (by omega)
  obtain ⟨c₁, c₂, hs, -⟩ := exprLegs_placeCup_of hE.typed h1 (by omega) hl
  have := hsh
  rw [nodeTagged_placeCup hE.toExpOK h1 (by omega) hl hs] at this
  exact this.comp_left

end FormStepX

end SymPlGH.Paper.Section14Record
