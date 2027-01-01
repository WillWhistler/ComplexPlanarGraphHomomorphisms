module

public import Mathlib.Data.Fintype.Defs
public import SymPlGH.Util.KernelRw
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Tactics that build their proof terms directly

Each tactic assembles its proof from `Exists.elim`, `And.elim`, `Exists.choose`, `congrArg` and `Eq.mpr` without the
elaborator's checks of motives and patterns; the kernel checks the proof once, when the declaration is added. They are
meant for goals and hypotheses whose terms agree with the stated ones only up to unfolding the elaborator would find
costly.

* `take_chain [x₁, …, xₙ] := h`: the parts of a nested chain of existentials and conjunctions, named in order;
* `take_parts h => a b`: the witness and the property of one existential, or the two sides of one conjunction;
* `rw_cast h`: rewrite the goal along `h : a = b` at the occurrences of `a` as written;
* `rw_last h`: rewrite the last argument of the goal along `h`;
* `rw_kernel_fun h`: rewrite the goal along a pointwise equation `h : ∀ x, f x = g x` at the function `fun x => f x`;
* `subst_eq h`: substitute `h : x = e` for a local `x` in the goal and the hypotheses depending on `x`;
* `prop_def n : t := v`: a definition whose value is added as written, its proofs kept inline.
-/

@[expose] public section

namespace SymPlGH

open Lean Meta Elab Tactic in
/-- `take_chain [x₁, …, xₙ] := h`: for `h` a chain `∃ a, p ∧ ∃ b, …` of existentials and conjunctions (up to
reducible unfolding), the first `n - 1` parts of the chain as locals `x₁ … xₙ₋₁` and the remaining statement as `xₙ`.
The proof is a nest of `Exists.elim` and `And.elim`; a part whose type is `Fintype _` or `DecidableEq _` is an
instance local. -/
elab "take_chain " "[" ns:ident,* "]" " := " arg:term : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let e ← instantiateMVars (← Term.elabTermAndSynthesize arg none)
  let names := ns.getElems.map (·.getId)
  let rec go (fuel i : Nat) (h ty : Lean.Expr) : TacticM (Lean.Expr × MVarId) := do
    let fuel+1 := fuel | throwError "take_chain: ran out of names"
    let t ← whnfR (← instantiateMVars ty).consumeMData.headBeta
    let isEx := t.isAppOfArity ``_root_.Exists 2
    unless isEx || t.isAppOfArity ``_root_.And 2 do
      throwError "take_chain: unexpected binder {i} at {t.getAppFn}"
    let d := t.appFn!.appArg!
    let p := t.appArg!
    let bi := if d.isAppOf ``Fintype || d.isAppOf ``DecidableEq then BinderInfo.instImplicit else .default
    withLocalDecl names[i]! bi d fun x => do
      let next := if isEx then (mkApp p x).headBeta else p
      let last := i + 2 == names.size
      withLocalDeclD (if last then names[i+1]! else `remaining) next fun y => do
        let (body, m) ← if last then do
            let hole ← mkFreshExprSyntheticOpaqueMVar tgt
            pure (hole, hole.mvarId!)
          else go fuel (i+1) y next
        let k ← mkLambdaFVars #[x,y] body
        let pf := if isEx then mkApp5 (mkConst ``_root_.Exists.elim t.getAppFn.constLevels!) d p tgt h k
                  else mkApp5 (mkConst ``_root_.And.elim [.zero]) d p tgt k h
        return (pf, m)
  let (pf, sub) ← go names.size 0 e (← instantiateMVars (← inferType e))
  g.assign pf
  replaceMainGoal [sub]

open Lean Meta Elab Tactic in
/-- `take_parts h => a b`: for a local `h : ∃ x, p x`, the local definition `a := h.choose` and `b : p a` from
`h.choose_spec`; for `h : A ∧ B`, the locals `a : A` and `b : B`. The type of `h` is unfolded (reducibly, then by
`whnf`) until it is an existential or a conjunction. -/
elab "take_parts " h:ident " => " a:ident b:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let hd ← getLocalDeclFromUserName h.getId
    let hE := hd.toExpr
    let mut ty ← instantiateMVars hd.type
    unless ty.isAppOfArity `Exists 2 || ty.isAppOfArity `And 2 do
      ty ← whnfR ty
    unless ty.isAppOfArity `Exists 2 || ty.isAppOfArity `And 2 do
      ty ← whnf ty
    if ty.isAppOfArity `Exists 2 then
      let α := ty.getArg! 0
      let p := ty.getArg! 1
      let u ← getLevel α
      let w := mkApp3 (mkConst `Exists.choose [u]) α p hE
      let g₁ ← g.define a.getId α w
      let (fa, g₂) ← g₁.intro1P
      let spec := mkApp3 (mkConst `Exists.choose_spec [u]) α p hE
      let g₃ ← g₂.assert b.getId (p.beta #[mkFVar fa]) spec
      let (_, g₄) ← g₃.intro1P
      replaceMainGoal [g₄]
    else if ty.isAppOfArity `And 2 then
      let A := ty.getArg! 0
      let B := ty.getArg! 1
      let g₁ ← g.assert a.getId A (mkApp3 (mkConst `And.left) A B hE)
      let (_, g₂) ← g₁.intro1P
      let g₃ ← g₂.assert b.getId B (mkApp3 (mkConst `And.right) A B hE)
      let (_, g₄) ← g₃.intro1P
      replaceMainGoal [g₄]
    else
      throwError "take_parts: the hypothesis is neither an existential nor a conjunction"

open Lean Meta Elab Tactic in
/-- `rw_cast h` for `h : a = b`: the goal with `b` in place of the occurrences of `a` as written (syntactic equality),
through `Eq.mpr (congrArg motive h)`; the motive is not checked by the elaborator. -/
elab "rw_cast " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let hh ← instantiateMVars (← Term.elabTermAndSynthesize h none)
  let some (α, lhs, rhs) := (← instantiateMVars (← inferType hh)).eq? | throwError "rw_cast: not an equation"
  let tgt ← instantiateMVars (← g.getType)
  let motive ← withLocalDeclD `x α fun y => do
    let body := tgt.replace fun e => if e == lhs then some y else none
    unless body.containsFVar y.fvarId! do throwError "rw_cast: no occurrence of the left side"
    mkLambdaFVars #[y] body
  let newTgt := motive.beta #[rhs]
  let ng ← mkFreshExprSyntheticOpaqueMVar newTgt
  let u ← getLevel α
  let pr := mkApp6 (mkConst ``congrArg [u, levelOne]) α (mkSort levelZero) lhs rhs motive hh
  g.assign (mkApp4 (mkConst ``Eq.mpr [levelZero]) tgt newTgt pr ng)
  replaceMainGoal [ng.mvarId!]

open Lean Meta Elab Tactic in
/-- `rw_last h` for `h : a = b`: for a goal `F … (a' c₁ … cₖ)` whose last argument has the head of `a` and at least as
many arguments, the goal `F … (b cᵢ…)` with the trailing arguments kept; the kernel checks that the last argument
is `a` applied to them. -/
elab "rw_last " t:term : tactic => withMainContext do
  let e ← instantiateMVars (← Lean.Elab.Tactic.elabTerm t none)
  let ty ← instantiateMVars (← inferType e)
  let some (α, a, b) := ty.eq? | throwError "rw_last: not an equation"
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let fn := tgt.getAppFn
  let args := tgt.getAppArgs
  if args.isEmpty then throwError "rw_last: the goal is not an application: {tgt.ctorName} {tgt.getAppFn}"
  let last := args.back!
  unless last.getAppFn == a.getAppFn && last.getAppNumArgs ≥ a.getAppNumArgs do
    throwError "rw_last: the last argument of the goal is not an application of the left side"
  let extra := last.getAppArgs.extract a.getAppNumArgs last.getAppNumArgs
  let body := mkAppN fn (args.pop.push (mkAppN (.bvar 0) extra))
  let motive := Lean.mkLambda `x .default α body
  let newTgt := mkAppN fn (args.pop.push (mkAppN b extra))
  let ng ← mkFreshExprSyntheticOpaqueMVar newTgt
  let u ← getLevel α
  let hc := mkApp6 (mkConst ``congrArg [u, Level.succ Level.zero]) α (mkSort Level.zero) a b motive e
  g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) tgt newTgt hc ng)
  replaceMainGoal [ng.mvarId!]

open Lean Meta Elab Tactic in
/-- `rw_kernel_fun h` for `h : ∀ x, f x = g x`: the goal with `fun x => g x` in place of the first lambda
`fun x => f' x` of the goal whose body has the head and arity of `f x` and the same head in its second argument
(and its syntactic copies), by `funext h`; the kernel checks that the chosen lambda is `fun x => f x`. -/
elab "rw_kernel_fun " t:term : tactic => withMainContext do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  let ty ← instantiateMVars (← inferType e)
  let .forallE n dom body bi := ty | throwError "rw_kernel_fun: not a pointwise equation"
  let some (α, l, r) := body.eq? | throwError "rw_kernel_fun: not an equation"
  if α.hasLooseBVars then throwError "rw_kernel_fun: dependent codomain"
  let some hd := l.getAppFn.constName? | throwError "rw_kernel_fun: the head of the left side is not a constant"
  let k := l.getAppNumArgs
  let arg1 := (l.getArg! 1).getAppFn
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let isOcc (y : Lean.Expr) : Bool := match y with
    | .lam _ _ b _ => b.isAppOfArity hd k && (b.getArg! 1).getAppFn == arg1
    | _ => false
  let some occ := tgt.find? isOcc | throwError "rw_kernel_fun: no occurrence"
  let lamL := Lean.mkLambda n bi dom l
  let lamR := Lean.mkLambda n bi dom r
  let fty := Lean.mkForall n bi dom α
  let abst := SymPlGH.abstractClosed occ tgt 0
  let motive := Lean.mkLambda `F .default fty abst
  let newTgt := abst.instantiate1 lamR
  let ng ← mkFreshExprSyntheticOpaqueMVar newTgt
  let u ← getLevel dom
  let v ← getLevel α
  let feq := mkApp5 (mkConst ``funext [u, v]) dom (Lean.mkLambda n bi dom α) lamL lamR e
  let w ← getLevel fty
  let hc := mkApp6 (mkConst ``congrArg [w, Level.succ Level.zero]) fty (mkSort Level.zero) lamL lamR motive feq
  g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) tgt newTgt hc ng)
  replaceMainGoal [ng.mvarId!]

open Lean Meta Elab Tactic in
/-- `subst_eq h` for a local `h : x = e` with `x` a local: the goal with `e` in place of `x`, the hypotheses that
depend on `x` reverted, rewritten and introduced again. Unlike `subst`, it keeps `x` and needs no check that `e` is
free of `x`; the kernel checks the rewrite. -/
elab "subst_eq " h:ident : tactic => withMainContext do
  let some hd := (← getLCtx).findFromUserName? h.getId | throwError "subst_eq: no hypothesis {h.getId}"
  let some (_, lhs, rhs) := (← instantiateMVars hd.type).eq? | throwError "subst_eq: not an equation"
  unless lhs.isFVar do throwError "subst_eq: the left side is not a local"
  let g ← getMainGoal
  let lctx ← getLCtx
  let mut deps : Array FVarId := #[]
  for d in lctx do
    if d.fvarId != hd.fvarId && d.fvarId != lhs.fvarId! && !d.isImplementationDetail then
      if (← instantiateMVars d.type).containsFVar lhs.fvarId! then deps := deps.push d.fvarId
  let (rev, g) ← g.revert deps (preserveOrder := true)
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let ty ← inferType lhs
    let motive := Lean.mkLambda `x .default ty (tgt.abstract #[lhs])
    let ng ← mkFreshExprSyntheticOpaqueMVar (tgt.replaceFVar lhs rhs)
    let u ← getLevel ty
    let pr := mkApp6 (mkConst ``congrArg [u, levelOne]) ty (mkSort levelZero) lhs rhs motive hd.toExpr
    g.assign (mkApp4 (mkConst ``Eq.mpr [levelZero]) tgt (tgt.replaceFVar lhs rhs) pr ng)
    let (_, g') ← ng.mvarId!.introNP rev.size
    replaceMainGoal [g']

open Lean Elab Command Term Meta in
/-- `prop_def n : t := v`, after a docstring: the definition `n : t := v` in the current namespace, added to the
environment as elaborated, so that the proofs inside `v` stay in its value instead of becoming auxiliary lemmas. -/
elab doc:docComment "prop_def " n:ident " : " t:term " := " v:term : command => do
  let declName := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let ty ← elabType t
    let val ← elabTermEnsuringType v ty
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    if ty.hasMVar || val.hasMVar then throwError "prop_def: unassigned metavariables"
    let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) val + 1)
    addDecl (Declaration.defnDecl (mkDefinitionValEx declName [] ty val hints .safe [declName])) (forceExpose := true)
    addDocStringCore declName (← getDocStringText doc)

end SymPlGH
