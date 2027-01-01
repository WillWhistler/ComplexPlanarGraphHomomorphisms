module

public import SymPlGH.Problem.Counting.CountingVerifierTotalStepCircuit

/-!
# Relational Boolean expressions

These operations let a formula over one row become a formula over the
left half of a pair of rows. Boolean equality and conjunction then
assemble all coordinate equations into one actual circuit. Reindexing
preserves formula size exactly.
-/

@[expose] public section

namespace SymPlGH.Problem.BooleanExpression

/-- Rename every external input wire of a Boolean formula. -/
def reindex {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs) :
    BooleanExpression inputs → BooleanExpression outputs
  | .falseExpr => .falseExpr
  | .trueExpr => .trueExpr
  | .input index => .input (wire index)
  | .neg child => .neg (reindex wire child)
  | .conj first second =>
      .conj (reindex wire first) (reindex wire second)

/-- Evaluating a reindexed expression evaluates the original at the rewired input. -/
theorem reindex_eval {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (expr : BooleanExpression inputs)
    (value : Fin outputs → Bool) :
    (reindex wire expr).eval value =
      expr.eval (value ∘ wire) := by
  induction expr with
  | falseExpr | trueExpr | input _ => rfl
  | neg child ih => simp [reindex, eval, ih]
  | conj first second ihFirst ihSecond =>
      simp [reindex, eval, ihFirst, ihSecond]

/-- Boolean equality of two formulas. -/
def equal {inputs : ℕ}
    (first second : BooleanExpression inputs) :
    BooleanExpression inputs :=
  disj (.conj first second)
    (.conj (.neg first) (.neg second))

/-- The equality expression evaluates to whether the two expressions have the same value. -/
theorem equal_eval {inputs : ℕ}
    (first second : BooleanExpression inputs)
    (value : Fin inputs → Bool) :
    (equal first second).eval value =
      decide (first.eval value = second.eval value) := by
  cases hfirst : first.eval value <;>
    cases hsecond : second.eval value <;>
      simp [equal, eval_disj, eval, hfirst, hsecond]

/-- Conjunction of a finite ordered list of formulas. -/
def bigAnd {inputs : ℕ} :
    List (BooleanExpression inputs) → BooleanExpression inputs
  | [] => .trueExpr
  | first :: rest => .conj first (bigAnd rest)

/-- A finite conjunction is true exactly when every term is true. -/
theorem bigAnd_eval_true_iff {inputs : ℕ}
    (terms : List (BooleanExpression inputs))
    (value : Fin inputs → Bool) :
    (bigAnd terms).eval value = true ↔
      ∀ term ∈ terms, term.eval value = true := by
  induction terms with
  | nil => simp [bigAnd, eval]
  | cons first rest ih =>
      simp [bigAnd, eval, ih]

end SymPlGH.Problem.BooleanExpression
