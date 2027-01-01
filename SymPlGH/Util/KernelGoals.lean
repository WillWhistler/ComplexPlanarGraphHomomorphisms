module

public import Lean

/-!
# Goals closed by terms checked by the kernel

* `kernel_exact_at_goal e` closes the goal by `e`, elaborated without expected type, with the goal as the stated type
  of the proof;
* `kernel_heq_refl` closes a goal `HEq a b` by `HEq.refl a`;
* `exact_rw_head_of h using e`, for `e : a = b`, closes the goal by `h` after replacing in the type of `h` the first
  subterm with the head and arity of `b` by `a`.

In each the agreement of the term with the goal is checked by the kernel, not by unification.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Tactic Meta

/-- `kernel_exact_at_goal e`: close the goal by `e`, elaborated without expected type, wrapped with the goal as its
stated type; the agreement of the type of `e` with the goal is checked by the kernel, and the proof term reports the
goal as its type. -/
syntax (name := kernelExactAtGoal) "kernel_exact_at_goal " term : tactic

@[tactic kernelExactAtGoal, inherit_doc kernelExactAtGoal]
def evalKernelExactAtGoal : Tactic := fun stx => do
  let g ← getMainGoal
  g.withContext do
    let e ← Term.elabTermAndSynthesize stx[1] none
    let e ← instantiateMVars e
    if e.hasExprMVar then throwError "kernel_exact_at_goal: the term has unassigned metavariables"
    g.assign (← mkExpectedTypeHint e (← instantiateMVars (← g.getType)))
    replaceMainGoal []

/-- `kernel_heq_refl`: close a goal `HEq a b` by `HEq.refl a`; the kernel checks that `a` and `b` agree. -/
elab "kernel_heq_refl" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``HEq 4 do throwError "expected a heterogeneous equality"
  let args := t.getAppArgs
  g.assign (mkApp2 (mkConst ``HEq.refl t.getAppFn.constLevels!) args[0]! args[1]!)
  replaceMainGoal []

/-- `exact_rw_head_of h using e`, for `e : a = b`: close the goal by `h` after replacing in the type of `h` the first
subterm with the head and the arity of `b` by `a` (a congruence along `e`); the kernel checks that the result is the
goal. -/
elab "exact_rw_head_of " h:term:max " using " eqn:term : tactic => withMainContext do
  let g ← getMainGoal
  let v ← instantiateMVars (← elabTerm h none)
  let t ← instantiateMVars (← inferType v)
  let e ← instantiateMVars (← elabTerm eqn none)
  let some (α,a,b) := (← instantiateMVars (← inferType e)).eq? | throwError "expected an equality"
  let u ← getLevel α
  let same := fun (w : Lean.Expr) => w.getAppFn == b.getAppFn && w.getAppNumArgs == b.getAppNumArgs
  let some occ := t.find? same | throwError "no subterm with the head of the right-hand side found"
  let m ← withLocalDeclD `p α fun p => do
    let body := t.replace fun w => if w == occ then some p else none
    mkLambdaFVars #[p] body
  let hc := mkApp6 (mkConst ``congrArg [u, Level.succ Level.zero]) α (mkSort Level.zero) a b m e
  g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) (mkApp m a) (mkApp m b) hc v)
  replaceMainGoal []

end SymPlGH
