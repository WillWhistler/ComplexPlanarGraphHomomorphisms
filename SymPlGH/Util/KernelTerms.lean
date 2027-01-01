module

public import Lean
public import Batteries.Logic
public import Batteries.Tactic.Alias

/-!
# Term elaborators whose results the kernel checks

Each elaborator builds its term from parts elaborated on their own and leaves the agreement of the types to the kernel,
which checks it once when the declaration is added. They are meant for arguments whose types agree only up to
unfolding the elaborator would find costly, typically the same data spelled through two definitionally equal families.

* `kapp% f a₁ … aₙ`: `f` applied to the `aᵢ`, filling the binders of `f` in order;
* `kappr% f a₁ … aₙ`: `f` applied to the `aᵢ` at its explicit binders, the implicit ones read off by unification;
* `crossApp% f a₁ … aₙ`: `mkAppN f #[a₁, …, aₙ]`, with no intermediate type computed;
* `kterm% t`: `t` elaborated alone, stated at the expected type;
* `typed% T e`: `e` elaborated alone, stated at the type `T`;
* `ktrans% h₁ h₂`: `Eq.trans h₁ h₂`, the middle terms of the two equations identified by the kernel;
* `kappend% h₁ h₂`: `congrArg₂ (· ++ ·) h₁ h₂`, likewise;
* `mirror_kernel% t`: `t` elaborated at the expected type, with common subterms shared;
* `law_at% h [x₁, …, xₙ]`: the local `h` applied to the locals `xᵢ`, with no elaboration.

When the kernel rejects a declaration built with them, the parts did not have the types the binders ask for.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta Elab Term in
/-- `kapp% f a₁ … aₙ`: `f` applied to the `aᵢ`, which fill the next binders of `f` in order, implicit and instance
binders included. Each `aᵢ` is elaborated alone; one that cannot be (such as `⊤` or an anonymous constructor) is
elaborated at the type of its binder. No argument may keep unassigned metavariables. The type of the application is
read off the type of `f`; the kernel checks that each argument has the type of its binder. -/
elab "kapp% " f:term:max xs:(ppSpace colGt term:max)* : term => do
  let alone (a : Syntax) (d : Option Lean.Expr) : TermElabM Lean.Expr := do
    let st ← saveState
    try
      let e ← elabTerm a none
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasExprMVar then throwErrorAt a "kapp%: this argument has unassigned metavariables"
      return e
    catch ex =>
      st.restore
      let some d := d | throw ex
      let e ← elabTermEnsuringType a d
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasExprMVar then throwErrorAt a "kapp%: this argument has unassigned metavariables"
      return e
  let mut e ← alone f none
  let mut t ← inferType e
  for x in xs do
    t ← whnf t
    match t with
    | Lean.Expr.forallE _ d b _ =>
      let v ← alone x (some d)
      e := mkApp e v
      t := b.instantiate1 v
    | _ => throwErrorAt x "kapp%: too many arguments"
  return e

open Lean Meta Elab Term in
/-- `kappr% f a₁ … aₙ`: `f` applied to the `aᵢ` at its explicit binders, in order. An implicit binder gets a
metavariable, assigned by reducible unification of the type of a later explicit binder with the type of its argument;
an instance binder is synthesized as soon as its type is known. Each `aᵢ` is elaborated alone (a `fun` at its binder
type when that type is known); if that fails, or its type does not unify with the binder type, it is elaborated at the
binder type. No metavariables may remain; the kernel checks the application. -/
elab "kappr% " f:term:max xs:(ppSpace colGt term:max)* : term => do
  let mut e ← elabTerm f none
  synthesizeSyntheticMVarsNoPostponing
  e ← instantiateMVars e
  let mut t ← inferType e
  let mut insts : Array Lean.Expr := #[]
  let mut rest := xs.toList
  while !rest.isEmpty do
    t ← whnf t
    match t with
    | .forallE _ d b bi =>
      if bi.isExplicit then
        let a := rest.head!
        rest := rest.tail!
        for m in insts do
          unless ← m.mvarId!.isAssigned do
            let ty ← instantiateMVars (← inferType m)
            unless ty.hasExprMVar do m.mvarId!.assign (← synthInstance ty)
        let d' ← instantiateMVars d
        let isFun := a.raw.isOfKind ``Lean.Parser.Term.fun ||
          (a.raw.isOfKind ``Lean.Parser.Term.paren && a.raw[1].isOfKind ``Lean.Parser.Term.fun)
        let alone : TermElabM (Option Lean.Expr) := do
          let v ← if isFun && !d'.hasExprMVar then elabTerm a d' else elabTerm a none
          synthesizeSyntheticMVarsNoPostponing
          let v ← instantiateMVars v
          if v.hasExprMVar then return none
          if d'.hasExprMVar then
            unless ← withReducible (isDefEq d' (← inferType v)) do return none
          return some v
        let s ← saveState
        let r ← try alone catch _ => pure none
        let v ← match r with
          | some v => pure v
          | none => do
            s.restore
            let v ← elabTermEnsuringType a d'
            synthesizeSyntheticMVarsNoPostponing
            instantiateMVars v
        e := mkApp e v
        t := b.instantiate1 v
      else
        let m ← mkFreshExprMVar d
        if bi.isInstImplicit then insts := insts.push m
        e := mkApp e m
        t := b.instantiate1 m
    | _ => throwError "kappr%: too many arguments"
  for m in insts do
    unless ← m.mvarId!.isAssigned do
      let ty ← instantiateMVars (← inferType m)
      m.mvarId!.assign (← synthInstance ty)
  e ← instantiateMVars e
  if e.hasExprMVar then throwError "kappr%: unassigned implicit arguments remain"
  return e

open Lean Meta Elab Term in
/-- `crossApp% f a₁ … aₙ`: the plain application `mkAppN f #[a₁, …, aₙ]` of the parts, each elaborated alone and
complete; no intermediate type is computed, so the parts fill the binders of `f` in order, implicit ones included.
Use it, with `kernel_exact` or `obtain ⟨…⟩ := crossApp% h …`, when the types of the arguments and of the binders
differ only in hidden form; the kernel checks the application. -/
elab "crossApp% " f:term:max xs:(ppSpace colGt term:max)* : term => do
  let alone (a : Syntax) : TermElabM Lean.Expr := do
    let e ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt a "crossApp%: this argument has unassigned metavariables"
    return e
  return mkAppN (← alone f) (← xs.mapM fun x => alone x)

open Lean Meta Elab Term in
/-- `kterm% t`: `t` elaborated alone and complete, returned as a metavariable of the expected type assigned to `t`.
The elaborator does not compare the two types; the kernel does. If later steps infer the type of the result again,
state the goal in one spelling. -/
elab "kterm% " t:term:max : term <= expectedType => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar then throwErrorAt t "kterm%: the term has unassigned metavariables"
  let m ← mkFreshExprMVar expectedType
  m.mvarId!.assign e
  return m

open Lean Meta Elab Term in
/-- `typed% T e`: `T` and `e` elaborated separately, and `e` stated at the type `T` (`@id T e`). The elaborator does
not unify the type of `e` with `T`; the kernel checks that they agree. -/
elab "typed% " T:term:max e:term:max : term => do
  let ty ← elabType T
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let v ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  mkExpectedTypeHint v ty

open Lean Meta Elab Term in
/-- `ktrans% h₁ h₂`: for `h₁ : x = y` and `h₂ : y' = z`, the proof `Eq.trans h₁ h₂ : x = z`, with `h₂` stated at
`y = z`; the kernel checks that `y` and `y'` agree. -/
elab "ktrans% " h₁:term:max h₂:term:max : term => do
  let alone (a : Syntax) : TermElabM Lean.Expr := do
    let e ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt a "ktrans%: this argument has unassigned metavariables"
    return e
  let a ← alone h₁
  let b ← alone h₂
  let ta ← instantiateMVars (← inferType a)
  let tb ← instantiateMVars (← inferType b)
  let some (α, x, y) := ta.consumeMData.eq? | throwErrorAt h₁ "ktrans%: not an equation"
  let some (_, _, z) := tb.consumeMData.eq? | throwErrorAt h₂ "ktrans%: not an equation"
  let u ← getLevel α
  return mkApp6 (mkConst ``Eq.trans [u]) α x y z a (← mkExpectedTypeHint b (mkApp3 (mkConst ``Eq [u]) α y z))

open Lean Meta Elab Term in
/-- `kappend% h₁ h₂`: for `h₁ : x = x'` and `h₂ : y = y'` in one type with `++`, the proof `x ++ y = x' ++ y'` by
`congrArg₂`, with `h₂` stated at the type of `h₁`; the kernel checks that the two types agree. -/
elab "kappend% " h₁:term:max h₂:term:max : term => do
  let alone (a : Syntax) : TermElabM Lean.Expr := do
    let e ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt a "kappend%: this argument has unassigned metavariables"
    return e
  let a ← alone h₁
  let b ← alone h₂
  let some (α, x, x') := (← instantiateMVars (← inferType a)).consumeMData.eq?
    | throwErrorAt h₁ "kappend%: not an equation"
  let some (_, y, y') := (← instantiateMVars (← inferType b)).consumeMData.eq?
    | throwErrorAt h₂ "kappend%: not an equation"
  let f ← withLocalDeclD `x α fun xv => withLocalDeclD `y α fun yv => do
    mkLambdaFVars #[xv, yv] (← mkAppM ``HAppend.hAppend #[xv, yv])
  let u ← getLevel α
  let n := (← getConstInfo ``congrArg₂).levelParams.length
  let b' ← mkExpectedTypeHint b (mkApp3 (mkConst ``Eq [u]) α y y')
  return mkAppN (mkConst ``congrArg₂ (List.replicate n u)) #[α, α, α, f, x, x', y, y', a, b']

open Lean Meta Elab Term in
/-- `mirror_kernel% t`: `t` elaborated at the expected type, its common subterms shared (`ShareCommon.shareCommon'`),
and returned through an opaque metavariable of the expected type, so that later elaboration does not unfold it. -/
elab "mirror_kernel% " t:term : term <= ty => do
  let p ← elabTermAndSynthesize t (some ty)
  let p := ShareCommon.shareCommon' (← instantiateMVars p)
  let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ty)
  g.mvarId!.assign p
  return g

open Lean Meta Elab Term in
/-- `law_at% h [x₁, …, xₙ]`: the local hypothesis `h` applied to the locals `x₁ … xₙ` as they stand, with no
elaboration and no unification; the kernel checks the application. -/
elab "law_at% " h:ident "[" xs:ident,* "]" : term => do
  let f := (← getLocalDeclFromUserName h.getId).toExpr
  let args ← xs.getElems.mapM fun x => do
    return (← getLocalDeclFromUserName x.getId).toExpr
  return mkAppN f args

end SymPlGH
