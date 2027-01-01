module

public import Lean

/-!
# Rewriting checked by the kernel

`rw_kernel h` rewrites the goal with an equation `h : a = b` at the first subterm of the goal with the head constant
and the arity of `a` (and at every syntactic copy of that subterm). It builds the proof
`Eq.mpr (congrArg motive h) ?new` directly, without asking the elaborator whether that subterm is `a` or whether the
abstracted goal (the motive) is type-correct: both are checked once, by the kernel, when the declaration is added.

Use it when `rw [h]` reports that the motive is not type correct, or does not find the pattern, only because the
subterm of the goal and `a` are the same term spelled through two definitionally equal families of data, and the
elaborator cannot (or can only at great cost) see that. If the chosen subterm is not definitionally equal to `a`, the
kernel rejects the declaration.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta Elab Tactic

/-- Replace the occurrences of the closed term `o` in `e` by the loose bound variable of the binder enclosing `e`,
at binder depth `d`. -/
partial def abstractClosed (o : Lean.Expr) : Lean.Expr → Nat → Lean.Expr
  | e, d =>
    if e == o then mkBVar d else
    match e with
    | .app f a => .app (abstractClosed o f d) (abstractClosed o a d)
    | .lam n t b bi => .lam n (abstractClosed o t d) (abstractClosed o b (d + 1)) bi
    | .forallE n t b bi => .forallE n (abstractClosed o t d) (abstractClosed o b (d + 1)) bi
    | .letE n t v b nd => .letE n (abstractClosed o t d) (abstractClosed o v d) (abstractClosed o b (d + 1)) nd
    | .mdata m b => .mdata m (abstractClosed o b d)
    | .proj s i b => .proj s i (abstractClosed o b d)
    | e => e

/-- `rw_kernel h`: rewrite the goal with `h : a = b` at the first subterm with the head and arity of `a` (and its
syntactic copies), without checking in the elaborator that this subterm is `a` or that the abstracted goal is
type-correct; the kernel checks the resulting proof. -/
syntax (name := rwKernel) "rw_kernel " term : tactic

/-- Rewrite the goal with an equation, the motive being checked by the kernel. -/
@[tactic rwKernel, inherit_doc rwKernel]
def evalRwKernel : Tactic := fun stx => withMainContext do
  let e ← elabTerm stx[1] none
  let t ← instantiateMVars (← inferType e)
  let some (α, a, b) := t.eq? | throwError "rw_kernel: not an equation"
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some hd := a.getAppFn.constName? | throwError "rw_kernel: the head of the left side is not a constant"
  let some occ := tgt.find? (fun y => y.isAppOfArity hd a.getAppNumArgs)
    | throwError "rw_kernel: no subterm with the head of the left side"
  let abst := abstractClosed occ tgt 0
  unless abst.hasLooseBVars do throwError "rw_kernel: pattern not found"
  let motive := Lean.mkLambda `x .default α abst
  let newTgt := abst.instantiate1 b
  let ng ← mkFreshExprSyntheticOpaqueMVar newTgt
  let u ← getLevel α
  let hc := mkApp6 (mkConst ``congrArg [u, (Level.succ Level.zero)]) α (mkSort Level.zero) a b motive e
  g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) tgt newTgt hc ng)
  replaceMainGoal [ng.mvarId!]

end SymPlGH
