module

public import Lean

/-!
# Goals closed by the kernel

`kernel_refl` closes a goal `a = b` by `Eq.refl a`, and `kernel_exact e` closes a goal by the term `e` elaborated
without the goal as expected type, in both cases without asking the elaborator whether the type of the proof agrees
with the goal: the definitional equality is checked once, by the kernel, when the declaration is added. For two
constructions that agree only after deep unfolding (the same map spelled through two families of data), the
elaborator's unifier may unfold far more than the kernel's checker, which compares the two sides lazily with caching.
If they do not agree, the declaration is rejected by the kernel.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Tactic Meta

/-- `kernel_refl`: close `a = b` by `Eq.refl a`, the definitional equality being checked by the kernel. -/
syntax (name := kernelRefl) "kernel_refl" : tactic

/-- Close an equation goal by reflexivity, checked by the kernel. -/
@[tactic kernelRefl, inherit_doc kernelRefl]
def evalKernelRefl : Tactic := fun _ => do
  let g ← getMainGoal
  let some (ty, lhs, _) := (← instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "kernel_refl: the goal is not an equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty lhs)
  replaceMainGoal []

/-- `kernel_exact e`: close the goal by `e`, elaborated without expected type; the agreement of the type of `e` with
the goal is checked by the kernel. -/
syntax (name := kernelExact) "kernel_exact " term : tactic

/-- Close a goal with a term, checked by the kernel. -/
@[tactic kernelExact, inherit_doc kernelExact]
def evalKernelExact : Tactic := fun stx => do
  let g ← getMainGoal
  g.withContext do
    let e ← Term.elabTermAndSynthesize stx[1] none
    let e ← instantiateMVars e
    if e.hasExprMVar then throwError "kernel_exact: the term has unassigned metavariables"
    g.assign e
    replaceMainGoal []

end SymPlGH
