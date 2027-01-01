module

public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# Reading a compressed expression over a longer program (Section 14.10, Lemma 14.47)

A compressed expression reads its program only at the nodes of its ports. When every port stands at a node of a
program (`CExpr.PortsBelow`), appending nodes to the program keeps the expansion of the expression and the coordinates
of its variables (`expandVars_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

/-- **Every port of an expression stands at a node below `m`.** -/
def _root_.SymPlGH.Record.Direct.CExpr.PortsBelow (m : ℕ) : CExpr S → Prop
  | .table _ s t => s.1 < m ∧ t.1 < m
  | .identity w => w.1 < m
  | .cup w => w.1 < m
  | .cap w => w.1 < m
  | .comp f g => f.PortsBelow m ∧ g.PortsBelow m
  | .tensor f g => f.PortsBelow m ∧ g.PortsBelow m
  | _ => True

theorem portWordAt_append (ws more : WordProgram) {q : ℕ × Bool} (hq : q.1 < ws.length) :
    portWordAt (ws ++ more) q = portWordAt ws q := by
  unfold portWordAt
  rw [WordProgram.word_append ws more hq]

variable (X : CompressedExpansion S)

/-- **Appending nodes to the program keeps the expansion** of an expression whose ports stand at nodes of the
program. -/
theorem expandVars_append (ws more : WordProgram) :
    ∀ c : CExpr S, c.PortsBelow ws.length → CExpr.expandVars X (ws ++ more) c = CExpr.expandVars X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table _ s t, h => by
      simp only [CExpr.expandVars]
      rw [portWordAt_append ws more h.1, portWordAt_append ws more h.2]
  | .identity w, h => by
      simp only [CExpr.expandVars]
      rw [portWordAt_append ws more h]
  | .cup w, h => by
      simp only [CExpr.expandVars]
      rw [portWordAt_append ws more h]
  | .cap w, h => by
      simp only [CExpr.expandVars]
      rw [portWordAt_append ws more h]
  | .comp f g, h => by
      simp only [CExpr.expandVars, expandVars_append ws more f h.1, expandVars_append ws more g h.2]
  | .tensor f g, h => by
      simp only [CExpr.expandVars, expandVars_append ws more f h.1, expandVars_append ws more g h.2]

end SymPlGH.Paper.Section14Record
