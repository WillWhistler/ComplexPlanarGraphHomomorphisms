module

public import Lean

/-!
# Applications and constructors checked by the kernel

For very large applications whose arguments are all known, the elaborator's unification of each argument's type
with its binder can unfold far more than the kernel's checker. The tools here build such applications without that
unification and leave the agreement to the kernel:

* `matchFill t g` assigns the metavariables of `t` from the matching subterms of `g`.
* `kernel_match e` closes a goal by `e`, elaborated without the goal, its metavariables filled from the goal.
* `kernel_ctor C (f := e) …` closes a goal whose type unfolds to an instance of the inductive type of `C`, each field
  elaborated on its own and each proof field added as its own auxiliary theorem-like definition at its binder type.
* `napp% f (x := e) …` applies the constant `f` up to its last named binder, each named argument elaborated on its
  own and each proof argument added as its own auxiliary definition at its binder type.
* `kernel_refine e` is `refine e` with the same treatment as `kernel_match`, its holes `?_` left as goals.
* `fld% h f` is the projection `f` applied to the arguments of the type of `h`.

The environment variable `KERNEL_CTOR_LOG`, if set, names a file to which the elaboration and kernel times of each
field and argument are appended.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta in
/-- Assign the metavariables of `t` from the matching subterms of `g`, descending through applications of the same
constant, binders and projections, and through reducible unfolding where the heads differ; subterms that do not match
are left to the kernel. -/
partial def matchFill (t g : Lean.Expr) (fuel : Nat := 64) : MetaM Unit := do
  if !t.hasMVar || fuel == 0 then return
  let fuel := fuel - 1
  match t with
  | .mdata _ b => matchFill b g fuel
  | .mvar m =>
    match ← getExprMVarAssignment? m with
    | some v => matchFill v g fuel
    | none =>
      if !(← m.isDelayedAssigned) && !g.hasLooseBVars then
        let g ← instantiateMVars g
        if (g.findMVar? (· == m)).isNone then m.assign g
  | _ =>
    let g := g.consumeMData
    let tf := t.getAppFn
    if tf.isMVar then
      if !g.hasLooseBVars && !t.hasLooseBVars then
        if !(← withReducible (isDefEq t g)) then
          match ← getExprMVarAssignment? tf.mvarId! with
          | some v => matchFill (v.betaRev t.getAppRevArgs) g fuel
          | none => pure ()
      return
    let gf := g.getAppFn
    if tf.isConst && gf.isConst && tf.constName! == gf.constName! && t.getAppNumArgs == g.getAppNumArgs then
      for u in tf.constLevels!, w in gf.constLevels! do
        discard <| isLevelDefEq u w
      for a in t.getAppArgs, b in g.getAppArgs do
        matchFill a b fuel
      return
    match t, g with
    | .forallE _ d₁ b₁ _, .forallE _ d₂ b₂ _ => matchFill d₁ d₂ fuel; matchFill b₁ b₂ fuel
    | .lam _ d₁ b₁ _, .lam _ d₂ b₂ _ => matchFill d₁ d₂ fuel; matchFill b₁ b₂ fuel
    | .sort u, .sort w => discard <| isLevelDefEq u w
    | .proj _ i₁ e₁, .proj _ i₂ e₂ => if i₁ == i₂ then matchFill e₁ e₂ fuel
    | .letE _ _ v₁ b₁ _, .letE _ _ v₂ b₂ _ => matchFill v₁ v₂ fuel; matchFill b₁ b₂ fuel
    | _, _ =>
      if t.hasLooseBVars || g.hasLooseBVars then return
      let t' ← withReducible (whnfCore t >>= fun e => return (← unfoldDefinition? e).getD e)
      let g' ← withReducible (whnfCore g >>= fun e => return (← unfoldDefinition? e).getD e)
      if t' != t || g' != g then matchFill t' g' fuel

open Lean Elab Tactic Meta in
/-- Whether a named field of `kernel_ctor` is elaborated against its binder type (binders, tactic blocks,
anonymous constructors and holes); other fields are elaborated alone and matched. -/
partial def ctorUsesExpected (stx : Lean.Syntax) : Bool :=
  let k := stx.getKind
  if k == ``Lean.Parser.Term.paren then ctorUsesExpected stx[1]
  else k == ``Lean.Parser.Term.fun || k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Term.anonymousCtor ||
    k == ``Lean.Parser.Term.hole || k == ``Lean.Parser.Term.syntheticHole || k == ``Lean.Parser.Term.show

open Lean Elab Term in
/-- Elaborate an argument without expected type; against a binder type `d` that begins with an implicit binder, an
identifier is elaborated as `@x`, so that a constant whose type begins with implicit binders is not applied to
metavariables. -/
def elabAlone (stx : Lean.Syntax) (d : Lean.Expr) : TermElabM Lean.Expr := do
  let implicitFirst := match d.consumeMData with
    | .forallE _ _ _ bi => !bi.isExplicit
    | _ => false
  if stx.isIdent && implicitFirst then
    Term.elabTerm (← `(@$(⟨stx⟩))) none
  else
    Term.elabTerm stx none

open Lean in
/-- Append a timing line to the file named by `KERNEL_CTOR_LOG`, if set. -/
def ctorLog (s : String) : IO Unit := do
  if let some p ← IO.getEnv "KERNEL_CTOR_LOG" then
    let h ← IO.FS.Handle.mk p .append
    h.putStrLn s
    h.flush

open Lean Meta in
/-- Add `v : d` as the auxiliary definition `aName₀` (with an index appended if that name is taken), checked by the
kernel, and return its application. -/
def kernelAux (what : String) (aName₀ : Lean.Name) (d v : Lean.Expr) : MetaM Lean.Expr := do
  let mut aName := aName₀
  let mut i := 1
  while (← getEnv).contains aName do
    aName := aName₀.appendIndexAfter i
    i := i + 1
  let a ← withCurrHeartbeats <|
    try mkAuxDefinition aName d v (compile := false)
    catch ex =>
      ctorLog s!"ERROR {what}: {← ex.toMessageData.toString}"
      throw ex
  modifyEnv (addNoncomputable · aName)
  return a

open Lean Elab Tactic Meta in
/-- `kernel_ctor C (f₁ := e₁) … (fₙ := eₙ)`: close a goal whose type unfolds to the inductive type of the constructor
`C` by `C` at the parameters of the goal and the given fields. Each field is elaborated on its own, with its own
heartbeat budget (against its binder type for binders and tactic blocks); the fields not given and the remaining
metavariables are filled by matching the types of the fields against their binders. Each proof field is completed at
once and becomes an auxiliary definition at its binder type, checked by the kernel on its own, so that the binder
types of the later fields mention that constant; data fields stay in place. With `using h`, the parameters,
and the fields named as arguments of the type of `h` (an application of a constant), are those arguments. -/
def kernelCtorCore (c : Lean.Syntax) (src : Option Lean.Syntax) (args : Array Lean.Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let cName ← realizeGlobalConstNoOverloadWithInfo c
    let some (.ctorInfo ci) := (← getEnv).find? cName | throwError "kernel_ctor: {cName} is not a constructor"
    let declName ← match ← Term.getDeclName? with
      | some n => pure n
      | none => throwError "kernel_ctor: no declaration name"
    let mut G ← instantiateMVars (← g.getType)
    for _ in [0:32] do
      if G.getAppFn.isConstOf ci.induct then break
      let G' ← whnfCore G
      if G' != G then
        G := G'
      else
        match ← unfoldDefinition? G with
        | some G' => G := G'
        | none => break
    unless G.getAppFn.isConstOf ci.induct do throwError "kernel_ctor: the goal is not an instance of {ci.induct}"
    let lvls := G.getAppFn.constLevels!
    let mut params := G.getAppArgs.extract 0 ci.numParams
    let mut hm : Std.HashMap Lean.Name Lean.Expr := {}
    if let some h := src then
      let hE ← Term.elabTerm h none
      let hT := (← instantiateMVars (← inferType hE)).consumeMData
      let some sName := hT.getAppFn.constName? | throwError "kernel_ctor: the type of {h} is not an application"
      let hArgs := hT.getAppArgs
      let hNames ← forallBoundedTelescope (← getConstInfo sName).type (some hArgs.size) fun xs _ =>
        xs.mapM fun x => x.fvarId!.getUserName
      for i in [0:min hNames.size hArgs.size] do
        hm := hm.insert hNames[i]! hArgs[i]!
      let pNames ← forallBoundedTelescope ci.type (some ci.numParams) fun xs _ =>
        xs.mapM fun x => x.fvarId!.getUserName
      for i in [0:params.size] do
        if let some a := hm.get? pNames[i]! then
          let mut a' := a
          if let some n := a.getAppFn.constName? then
            if n.isStr && n.getString!.startsWith "arg_" then
              if let some u ← unfoldDefinition? a then a' := u.headBeta
          ctorLog s!"{declName} param {pNames[i]!} {if a' == params[i]! then "same" else "differs"}"
          params := params.set! i a
    let ty₀ ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams lvls) params
    let mut ty := ty₀
    let mut m : Std.HashMap Lean.Name Lean.Syntax := {}
    for a in args do
      m := m.insert a[1].getId a[3]
    let mut e := mkAppN (mkConst cName lvls) params
    for _ in [0:ci.numFields] do
      let .forallE n d b _ := ty | throwError "kernel_ctor: the constructor has fewer fields than expected"
      let t₀ ← IO.monoMsNow
      let v ← match m.get? n, hm.get? n with
        | _, some a => pure a
        | some stx, none => withRef stx <| withCurrHeartbeats <| Term.withSynthesize (postpone := .partial) do
          if ctorUsesExpected stx then
            Term.elabTerm stx (some (← instantiateMVars d))
          else
            let v ← Term.withSynthesize (postpone := .partial) <| elabAlone stx d
            let vt ← instantiateMVars (← inferType v)
            let d' ← instantiateMVars d
            matchFill d' vt
            matchFill vt d'
            pure v
        | none, none => mkFreshExprMVar d
      ctorLog s!"{declName} field {n} elab {(← IO.monoMsNow) - t₀} ms"
      m := m.erase n
      let mut a := v
      if (← isProp d) && !(hm.contains n) then
        let t₀ ← IO.monoMsNow
        Term.synthesizeSyntheticMVarsNoPostponing
        let v ← instantiateMVars v
        let d ← instantiateMVars d
        if v.hasMVar || d.hasMVar then
          ctorLog s!"{declName} field {n} left in place: metavariables remain"
        else
          let aName := Lean.Name.str declName s!"field_{n.toString (escape := false)}"
          a ← kernelAux s!"kernel_ctor: field {n}" aName d v
          ctorLog s!"{declName} field {n} kernel {(← IO.monoMsNow) - t₀} ms"
      e := mkApp e a
      ty := b.instantiate1 a
    unless m.isEmpty do throwError "kernel_ctor: no fields {m.toList.map (·.1)}"
    Term.synthesizeSyntheticMVarsNoPostponing
    e ← instantiateMVars e
    if e.hasExprMVar then
      let ms ← getMVars e
      let ds ← ms.toList.mapM fun m => return m!"{Lean.Expr.mvar m} : {← m.getType}"
      let msg := m!"kernel_ctor: unassigned metavariables{indentD (MessageData.joinSep ds Format.line)}"
      ctorLog s!"ERROR {← msg.toString}"
      throwError msg
    g.assign e
    replaceMainGoal []

@[inherit_doc kernelCtorCore]
elab "kernel_ctor " c:ident args:("(" ident " := " term ")")* : tactic =>
  kernelCtorCore c none (args.map (·.raw))

@[inherit_doc kernelCtorCore]
elab "kernel_ctor " c:ident " using " h:ident args:("(" ident " := " term ")")* : tactic =>
  kernelCtorCore c (some h) (args.map (·.raw))

open Lean Elab Term Meta in
/-- `napp% f (x₁ := e₁) … (xₙ := eₙ)`: the constant `f` applied up to its last named binder, each named argument
elaborated on its own (against its binder type for binders and tactic blocks) and the other binders filled by
matching the types of the arguments against their binders, without unifying the arguments with their binders. Each
named proof argument is completed at once (its tactic blocks run) and becomes an auxiliary definition at its binder
type, checked by the kernel on its own, so that the binder types of the later arguments mention that constant; data
arguments stay in place. -/
elab "napp% " f:ident args:("(" ident " := " term ")")* : term => do
  let fName ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo fName
  let lvls ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut e := Lean.mkConst fName lvls
  let mut ty ← instantiateTypeLevelParams ci.toConstantVal lvls
  let mut m : Std.HashMap Lean.Name Lean.Syntax := {}
  for a in args do
    m := m.insert a.raw[1].getId a.raw[3]
  let pfx ← match ← Term.getDeclName? with
    | some n => pure n
    | none => pure ((← getCurrNamespace) ++ fName)
  while !m.isEmpty do
    let .forallE n d b bi := ty | throwError "napp%: {fName} has no binders {m.toList.map (·.1)}"
    let t₀ ← IO.monoMsNow
    let v ← match m.get? n with
      | some stx => withRef stx do
        if ctorUsesExpected stx then
          Term.elabTerm stx (some (← instantiateMVars d))
        else
          let v ← Term.withSynthesize (postpone := .partial) <| elabAlone stx d
          let vt ← instantiateMVars (← inferType v)
          let d' ← instantiateMVars d
          matchFill d' vt
          matchFill vt d'
          pure v
      | none =>
        if bi.isInstImplicit then
          let d' ← instantiateMVars d
          if d'.hasExprMVar then
            Term.mkInstMVar d'
          else
            match ← trySynthInstance d' with
            | .some i => pure i
            | _ => Term.mkInstMVar d'
        else mkFreshExprMVar d
    let given := m.contains n
    if given then ctorLog s!"napp% {fName} {n} {(← IO.monoMsNow) - t₀} ms"
    let mut a := v
    if given && (← isProp d) then
      let t₀ ← IO.monoMsNow
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      let d ← instantiateMVars d
      if v.hasMVar || d.hasMVar then
        ctorLog s!"napp% {fName} {n} left in place: metavariables remain"
      else
        let aName := Lean.Name.str pfx s!"arg_{n.toString (escape := false)}"
        a ← kernelAux s!"napp%: argument {n}" aName d v
        ctorLog s!"napp% {fName} {n} kernel {(← IO.monoMsNow) - t₀} ms"
    m := m.erase n
    e := mkApp e a
    ty := b.instantiate1 a
  let t₀ ← IO.monoMsNow
  Term.synthesizeSyntheticMVarsNoPostponing
  ctorLog s!"napp% {fName} pending {(← IO.monoMsNow) - t₀} ms"
  instantiateMVars e

open Lean Elab Tactic Meta in
/-- `kernel_match e`: close the goal by `e`, elaborated without expected type, its remaining metavariables filled from
the matching subterms of the goal; the agreement is checked by the kernel. -/
elab "kernel_match " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goalTy ← instantiateMVars (← g.getType)
    let v ← Term.withSynthesize (postpone := .partial) <| Term.elabTerm e none
    let ty ← instantiateMVars (← inferType v)
    unless ← withReducible (isDefEq ty goalTy) do
      matchFill ty goalTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then
      let ms ← getMVars v
      let ds ← ms.toList.mapM fun m => return m!"{Lean.Expr.mvar m} : {← m.getType}"
      throwError "kernel_match: the term has unassigned metavariables{indentD (MessageData.joinSep ds Format.line)}"
    g.assign v
    replaceMainGoal []

open Lean Elab Term Meta in
/-- `fld% h f`: the field `f` of `h`, a term whose type is an application of a structure, as the projection applied to
the arguments of that type (no unification). -/
elab "fld% " h:ident f:ident : term => do
  let hE ← elabTerm h none
  let mut hT := (← instantiateMVars (← inferType hE)).consumeMData
  unless hT.getAppFn.isConst do hT ← whnfR hT
  let .const sName lvls := hT.getAppFn | throwError "fld%: the type of {h} is not an application of a constant"
  let projFn := sName ++ f.getId
  unless (← getEnv).contains projFn do throwError "fld%: no field {f.getId} of {sName}"
  return mkAppN (mkConst projFn lvls) (hT.getAppArgs.push hE)

open Lean Elab Tactic Meta in
/-- `kernel_refine e`: as `refine e`, with `e` elaborated without the goal as expected type and its metavariables
filled from the goal by `matchFill`; the holes `?_` of `e` become the new goals, in the order of their creation; the
agreement of the type of `e` with the goal is checked by the kernel. -/
elab "kernel_refine " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goalTy ← instantiateMVars (← g.getType)
    let v ← Term.withSynthesize (postpone := .partial) <| Term.elabTerm e none
    let ty ← instantiateMVars (← inferType v)
    matchFill ty goalTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    let ms ← getMVarsNoDelayed v
    let mut holes : Array (Nat × MVarId) := #[]
    let mut other : Array MVarId := #[]
    for m in ms do
      let decl ← m.getDecl
      if decl.kind.isSyntheticOpaque then holes := holes.push (decl.index, m) else other := other.push m
    unless other.isEmpty do
      let ds ← other.toList.mapM fun m => return m!"{Lean.Expr.mvar m} : {← m.getType}"
      throwError "kernel_refine: the term has unassigned metavariables{indentD (MessageData.joinSep ds Format.line)}"
    g.assign v
    replaceMainGoal ((holes.qsort (·.1 < ·.1)).toList.map (·.2))

end SymPlGH
