module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteNodes

/-!
# The nodes of the content of the face beyond after the move for one term (Lemma 14.11, proof of Lemma 14.23)

The content of the face beyond the leg of `P_z` after the move for one term (`wlpContent`) is written in four steps
after the program and the expressions of the emission: the rotation of the old content `ρ`, the juxtaposition of the
emitted vector with it (`wlpJuxtStep`, whose node is `.juxt` of the two nodes: `wlpJuxtStep_juxt`), the closing along
`U` (`wlpCloseStep`, whose node closes the juxtaposition against the node of `U` or a dual of it written at the end of
the program: `wlpCloseStep_close`) and the rotation by the letters of the new items and of the items after `U`
(`wlpRotStep_rotate`). Each step only appends (`WlpExt`), so the nodes stay in the record after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The node of the juxtaposition of two forms** is the juxtaposition of their nodes, written four places after the
expressions of the record. -/
theorem wlpJuxtStep_juxt (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).2.node = s.exprs.length + 4 ∧
      (wlpJuxtStep ops s f₁ f₂).1.exprs[s.exprs.length + 4]? = some (.juxt f₁.node f₂.node) ∧
      (wlpJuxtStep ops s f₁ f₂).1.exprs.length = s.exprs.length + 5 := by
  refine ⟨rfl, ?_, ?_⟩
  · show (Record.pushExprs _ _).exprs[_]? = _
    rw [Record.pushExprs_exprs]
    simp [juxtNodes]
  · show (Record.pushExprs _ _).exprs.length = _
    rw [Record.pushExprs_exprs]
    simp [juxtNodes]

/-- **The node of the closing along `U`**: the closing of the node of the form at the letter `pos`, against the node
of `U` for the inverse passage, otherwise against its dual written at the end of the program. -/
theorem wlpCloseStep_close (s : Record) (fm : BVForm) (pos k p : ℕ) (inv : Bool) :
    (wlpCloseStep s fm pos (some (k, p, inv))).2.node = s.exprs.length + 1 ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs[s.exprs.length + 1]? =
        some (.close fm.node pos (if inv then p else s.program.length)) ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1.program = s.program ++ (if inv then [] else [.dual p]) ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs.length = s.exprs.length + 2 := by
  cases inv
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · show (Record.pushExprs _ _).exprs[_]? = _
      rw [Record.pushExprs_exprs]; simp
    · show (Record.pushExprs _ _).program = _
      rw [Record.pushExprs_program']; simp
    · show (Record.pushExprs _ _).exprs.length = _
      rw [Record.pushExprs_exprs]; simp
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · show (Record.pushExprs _ _).exprs[_]? = _
      rw [Record.pushExprs_exprs]; simp
    · show (Record.pushExprs _ _).program = _
      rw [Record.pushExprs_program']; simp
    · show (Record.pushExprs _ _).exprs.length = _
      rw [Record.pushExprs_exprs]; simp

/-- The closing along no string writes nothing. -/
theorem wlpCloseStep_none (s : Record) (fm : BVForm) (pos : ℕ) : wlpCloseStep s fm pos none = (s, fm) := rfl

/-- A rotation by no items writes nothing. -/
theorem wlpRotStep_nil (s : Record) (fm : BVForm) : wlpRotStep ops s fm [] = (s, fm) := rfl

/-- **The emitted vector of the emission of the kit** is the form of the run of the emission. -/
theorem leafEmission_form_getLastD (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (fd : BVForm) :
    ((leafEmission ops cT dT).forms r d).getLastD fd = (r.leafRun ops cT d).2 := rfl

end SymPlGH.Paper.Section14Record
