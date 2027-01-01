module

public import SymPlGH.Problem.Counting.CountingBooleanExpressionCompiler

/-!
# Finite lookup tables as Boolean expressions

The control state and each reachable stack alphabet of a fixed TM2 are
finite. A one-hot input code permits any fixed finite function to be
expressed as a disjunction over its truth table. The expression has a
size bound proportional to that finite domain, independent of the
public input length or tableau width.
-/

@[expose] public section

namespace SymPlGH.Problem.BooleanExpression

variable {inputs : ℕ}

/-- Derived Boolean disjunction. -/
def disj (first second : BooleanExpression inputs) :
    BooleanExpression inputs :=
  .neg (.conj (.neg first) (.neg second))

/-- A disjunction evaluates to the Boolean or of its two terms. -/
theorem eval_disj (first second : BooleanExpression inputs)
    (input : Fin inputs → Bool) :
    (disj first second).eval input =
      (first.eval input || second.eval input) := by
  cases hfirst : first.eval input <;>
    cases hsecond : second.eval input <;>
      simp [disj, BooleanExpression.eval, hfirst, hsecond]

/-- Derived Boolean conditional. -/
def cond (test thenBranch elseBranch : BooleanExpression inputs) :
    BooleanExpression inputs :=
  disj (.conj test thenBranch)
    (.conj (.neg test) elseBranch)

/-- A conditional expression evaluates to the then-branch when the test is true and to the
    else-branch otherwise. -/
theorem eval_cond (test thenBranch elseBranch : BooleanExpression inputs)
    (input : Fin inputs → Bool) :
    (cond test thenBranch elseBranch).eval input =
      (if test.eval input then thenBranch.eval input
        else elseBranch.eval input) := by
  cases htest : test.eval input <;>
    cases hthen : thenBranch.eval input <;>
      cases helse : elseBranch.eval input <;>
        simp [cond, eval_disj, BooleanExpression.eval,
          htest, hthen, helse]

/-- Disjunction of a finite ordered list of expressions. -/
def bigOr : List (BooleanExpression inputs) →
    BooleanExpression inputs
  | [] => .falseExpr
  | first :: rest => disj first (bigOr rest)

/-- The disjunction of a list of terms evaluates to `true` exactly when some term does. -/
theorem eval_bigOr (terms : List (BooleanExpression inputs))
    (input : Fin inputs → Bool) :
    (bigOr terms).eval input =
      terms.any (fun term => term.eval input) := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
      simp [bigOr, eval_disj, ih]

/-- One row of a finite one-hot lookup table. -/
def finiteLookupTerm
    {A B : Type*} [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs) (value : A) :
    BooleanExpression inputs :=
  if function value = target then .input (wire value)
  else .falseExpr

/-- Output bit for one value of a fixed finite function, assuming its
argument is supplied in one-hot input wires. -/
noncomputable def finiteLookup
    {A B : Type*} [Fintype A] [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs) : BooleanExpression inputs :=
  bigOr ((Finset.univ : Finset A).toList.map
    (finiteLookupTerm function target wire))

end SymPlGH.Problem.BooleanExpression
