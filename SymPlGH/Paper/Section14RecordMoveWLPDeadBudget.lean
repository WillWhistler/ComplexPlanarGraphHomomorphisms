module

public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordMoveWLPBudget

/-!
# The budget of the unshaded doubled leaf with the empty leaf tree left out (Table 14.count)

Leaving the empty leaf tree out of the stretches keeps the program, the expressions and the crossings, so the budget
of the move (`wlpStep_termBounds`) holds for `wlpDead` (`wlpDeadStep_termBounds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {letters : List ℕ} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {r r' : Record} {d : ℕ}

/-- **The budget of the move** with the empty leaf tree left out (as `wlpStep_termBounds`). -/
theorem wlpDeadStep_termBounds {K' : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ}
    {bank' : Bool → ℕ → Prop} {Gen' : NVal → Prop} (ops' : KitFormOps K' Kt' letters' bank' Gen') (cT : ℕ → ℕ)
    (dT : Bool → ℕ → ℕ) (hI : StageInv K letters r) (hS : LeafShape r d)
    (h : (wlpStep ops (leafEmission ops' cT dT) r d).map (wlpDead r d) = some r')
    {lam : ℕ} (hX : r.treeCrossings ≤ 4 * lam) (hro : r.treeReadouts ≤ lam) :
    r'.programNodes + 3 * r'.treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + termProgramBound lam + 5 * r.graph.count ∧
      r'.exprNodes ≤ r.exprNodes + termExprBound lam + 6 * r.graph.count := by
  obtain ⟨r₀, h₀, rfl⟩ := wlpDeadStep_some h
  have hb := wlpStep_termBounds ops' cT dT hI hS h₀ hX hro
  obtain ⟨-, -, -, k₄⟩ := wlpDead_counts h₀ hS
  obtain ⟨-, -, f₃, f₄, -⟩ := wlpDead_fields (r := r) (d := d) (r' := r₀)
  unfold Record.programNodes Record.exprNodes at hb ⊢
  rw [k₄, f₃, f₄]
  exact hb

end SymPlGH.Paper.Section14Record
