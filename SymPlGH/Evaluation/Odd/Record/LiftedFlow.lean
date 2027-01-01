module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLifted

/-!
# The flow condition of the evaluator at the lifts

Sections 12 and 14, at the lifts of the letters. The evaluator at the lifts (`evalOL`) reads the
record of the text where a condition passes along its recursion
(the hypotheses `hflow_comp`, `hflow_tensor`, `hflow_line` and `hkeeps` of `sum_agrees_eq_evalOL`): from a composite
read in two steps to its arms, the second at the label and the twist `1` on the output of the first; from a tensor
product to its arms at their frames; and at every node it reaches, the words of the node are of line letters and, where
its occurrences are read, the node keeps the selected parts.

The condition of the walk at the lifts (`EvenProg.FlowIL`, a condition `C` at the blocks and `C'` along the outputs of
the island cores) passes along that recursion by its definition. The nodes the evaluator reaches are the nodes outside
the island cores and the occurrences read at their outputs, the cores and those blocks included; that their words are of
line letters and that they keep the selected parts is a condition on the compressed expression alone (`VisitOKL`).
Together they are the flow condition of the evaluator (`FlowL`; `flowL_comp`, `flowL_tensor`, `flowL_line`,
`flowL_keeps`), which reads `C` at the blocks (`flowL_block`) and `C'` along the outputs of the cores (`flowL_island`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Flow

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (X : CompressedExpansion S)
  (Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop) (Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)

/-- **A node of the compressed expression is good at the lifts**: at every lift the words of its expansion are of line
letters and, where its occurrences are read at their outputs, its expansion keeps the selected parts. -/
def NodeOKL (c : CExpr S) : Prop :=
  ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    ∀ ρ : H, Line ρ E.2.2 ∧ (CExpr.OccRead carries c → Keeps ρ E.2.2)

variable (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) (lift : Fin n → H)

end Flow

end SymPlGH.Evaluation.Odd.Record
