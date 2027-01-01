module

public import SymPlGH.Util.KernelApp

/-!
# Instances of a structure read off another structure, and a constructor built over variables

* `rem_at% A R (x₁ := e₁) … with_walk f g body`: the structure `R` applied to its parameters, where a parameter that
  bears the name of a parameter of the structure type that `A` unfolds to is that argument of `A`, a named parameter is
  elaborated on its own (as by `napp%`), an instance parameter is synthesized, and the parameter `Wt` is `body`
  applied to `f` and `g` at the arguments of `R`.
* `make_ctor_over N R C (y₁ := e₁) …`: the definition `N : ∀ xs (h : R xs), T xs`, where `C` is a constructor of `T`
  and `T`'s parameters and `C`'s fields are taken by name from `xs`, from the fields of `h`, or from the given terms
  (elaborated over the variables `xs` and `h`).
* `ctor_over% N h`: `N` applied to the arguments of the type of `h` and to `h`.
-/

@[expose] public section

namespace SymPlGH

open Lean Meta

/-- The structure type that `e` unfolds to, as an application of `T`. -/
meta partial def unfoldToConst (T : Lean.Name) (e : Lean.Expr) (fuel : Nat := 32) : MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.getAppFn.isConstOf T || fuel == 0 then return e
  let e' ← whnfCore e
  if e' != e then return ← unfoldToConst T e' (fuel - 1)
  match ← unfoldDefinition? e with
  | some e' => unfoldToConst T e'.headBeta (fuel - 1)
  | none => return e

/-- The binder names of the first `n` binders of the type `t`. -/
meta def binderNames (t : Lean.Expr) (n : Nat) : MetaM (Array Lean.Name) :=
  forallBoundedTelescope t (some n) fun xs _ => xs.mapM fun x => x.fvarId!.getUserName

/-- `via% N e₁ … eₖ` inside `rem_at%`: the lemma `N` (made by `make_param_lemma`) at the arguments so far, then at
`e₁ … eₖ`. -/
syntax (name := viaStx) "via% " ident (ppSpace colGt term:max)* : term

open Elab Term in
elab "rem_at% " A:term:max R:ident args:("(" ident " := " term ")")* " with_walk " f:ident g:ident
    body:term:max : term => do
  let Ae ← instantiateMVars (← elabTerm A none)
  let Aty ← unfoldToConst `SymPlGH.Record.Direct.RouteWitnessOpenIn Ae
  let .const tName _ := Aty.getAppFn | throwError "rem_at%: {Ae} does not unfold to an application of a constant"
  let aArgs := Aty.getAppArgs
  let aNames ← binderNames (← getConstInfo tName).type aArgs.size
  let mut am : Std.HashMap Lean.Name Lean.Expr := {}
  for i in [0:aArgs.size] do am := am.insert aNames[i]! aArgs[i]!
  let rName ← realizeGlobalConstNoOverloadWithInfo R
  let ci ← getConstInfo rName
  let lvls ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut e := Lean.mkConst rName lvls
  let mut ty ← instantiateTypeLevelParams ci.toConstantVal lvls
  let mut m : Std.HashMap Lean.Name Lean.Syntax := {}
  for a in args do m := m.insert a.raw[1].getId a.raw[3]
  let pfx ← match ← Term.getDeclName? with
    | some n => pure n
    | none => pure ((← getCurrNamespace) ++ rName)
  let mut rm : Std.HashMap Lean.Name Lean.Expr := {}
  let mut fromA := 0
  repeat
    let .forallE n d b bi := ty | break
    if n == `Wt then break
    let t₀ ← IO.monoMsNow
    let v ← match m.get? n, am.get? n with
      | some stx₀, _ => withRef stx₀ <| withCurrHeartbeats do
        let stx := if stx₀.getKind == ``Lean.Parser.Term.paren && stx₀[1].getKind == ``viaStx then stx₀[1] else stx₀
        if stx.getKind == ``viaStx then
          let lName ← realizeGlobalConstNoOverloadWithInfo stx[1]
          let mut x ← mkConstWithFreshMVarLevels lName
          let mut t ← inferType x
          let mut used := 0
          repeat
            match t with
            | .forallE n' d' b' _ =>
              match rm.get? n' with
              | some a => x := mkApp x a; t := b'.instantiate1 a; used := used + 1
              | none => break
            | _ => break
          for es in stx[2].getArgs do
            let .forallE _ d' b' _ := t | throwError "via%: too many arguments"
            let a ← Term.withSynthesize <| Term.elabTermEnsuringType es (← instantiateMVars d')
            x := mkApp x a; t := b'.instantiate1 a
          ctorLog s!"rem_at% {n} via {lName} at {used} parameters"
          pure x
        else if ctorUsesExpected stx then
          Term.elabTerm stx (some (← instantiateMVars d))
        else
          let v ← Term.withSynthesize (postpone := .partial) <| elabAlone stx d
          let vt ← instantiateMVars (← inferType v)
          let d' ← instantiateMVars d
          matchFill d' vt
          matchFill vt d'
          pure v
      | none, some a => pure a
      | none, none =>
        if bi.isInstImplicit then
          let d' ← instantiateMVars d
          match ← trySynthInstance d' with
          | .some i => pure i
          | _ => throwError "rem_at%: no instance for parameter {n}"
        else if bi.isImplicit then mkFreshExprMVar d
        else throwError "rem_at%: no value for parameter {n}"
    let mut a := v
    if m.contains n then
      ctorLog s!"rem_at% {n} {(← IO.monoMsNow) - t₀} ms"
      if (← instantiateMVars v).hasSorry || (← instantiateMVars d).hasSorry then
        ctorLog s!"STOP rem_at% {n}: sorry from an earlier error"
        throwError "rem_at%: the argument {n} contains sorry"
      if ← isProp d then
        let t₀ ← IO.monoMsNow
        Term.synthesizeSyntheticMVarsNoPostponing
        let v ← instantiateMVars v
        let d ← instantiateMVars d
        if v.hasMVar || d.hasMVar then
          ctorLog s!"rem_at% {n} left in place: metavariables remain"
        else
          a ← kernelAux s!"rem_at%: argument {n}" (Lean.Name.str pfx s!"arg_{n.toString (escape := false)}") d v
          ctorLog s!"rem_at% {n} kernel {(← IO.monoMsNow) - t₀} ms"
    else fromA := fromA + 1
    m := m.erase n
    rm := rm.insert n a
    e := mkApp e a
    ty := b.instantiate1 a
  unless m.isEmpty do throwError "rem_at%: no parameters {m.toList.map (·.1)}"
  ctorLog s!"rem_at% {fromA} parameters from {tName}"
  Term.synthesizeSyntheticMVarsNoPostponing
  e ← instantiateMVars e
  ty ← instantiateMVars ty
  let byName (c : Lean.Name) : TermElabM Lean.Expr := do
    let mut x ← mkConstWithFreshMVarLevels c
    let mut t ← inferType x
    repeat
      match t with
      | .forallE n d b bi =>
        match rm.get? n with
        | some a => x := mkApp x a; t := b.instantiate1 a
        | none =>
          if bi.isInstImplicit then
            let a ← synthInstance d
            x := mkApp x a; t := b.instantiate1 a
          else break
      | _ => break
    return x
  let ea ← byName (← realizeGlobalConstNoOverloadWithInfo f)
  let da ← byName (← realizeGlobalConstNoOverloadWithInfo g)
  let .forallE `Wt wd _ _ := ty | throwError "rem_at%: expected Wt as the next parameter"
  let bt ← mkArrow (← inferType ea) (← mkArrow (← inferType da) wd)
  let t₀ ← IO.monoMsNow
  let bv ← withCurrHeartbeats <| Term.withSynthesize <| elabTermEnsuringType body bt
  let bv ← instantiateMVars bv
  ctorLog s!"rem_at% Wt {(← IO.monoMsNow) - t₀} ms"
  let wv := mkApp2 bv ea da
  if wv.hasSorry || wd.hasSorry || e.hasSorry then
    ctorLog "STOP rem_at% Wt: sorry from an earlier error"
    throwError "rem_at%: the walk argument contains sorry"
  let t₀ ← IO.monoMsNow
  let wa ← kernelAux "rem_at%: argument Wt" (Lean.Name.str pfx "arg_Wt") wd wv
  ctorLog s!"rem_at% Wt kernel {(← IO.monoMsNow) - t₀} ms"
  return ShareCommon.shareCommon' (mkApp e wa)

open Elab Command Term in
meta def makeParamDecl (isDef : Bool) (N R x : Lean.Syntax) (bs : Array Lean.Syntax) (e : Lean.Syntax) :
    CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ N.getId
  liftTermElabM do
    let rName ← realizeGlobalConstNoOverloadWithInfo R
    let rci ← getConstInfo rName
    let names ← forallTelescope rci.type fun xs _ => xs.mapM fun y => y.fvarId!.getUserName
    let some i := names.findIdx? (· == x.getId) | throwError "make_param_lemma: no parameter {x.getId}"
    let (ty, val) ← forallBoundedTelescope rci.type (some (i + 1)) fun xs _ => do
      let ys := xs.extract 0 i
      let target ← inferType xs[i]!
      Term.elabBinders bs fun zs => do
        let v ← withCurrHeartbeats <| Term.withSynthesize <| Term.elabTermEnsuringType e target
        let v ← instantiateMVars v
        let fv := ys ++ zs
        return (← mkForallFVars fv target, ← mkLambdaFVars fv v)
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    if ty.hasMVar || val.hasMVar then throwError "make_param_lemma: metavariables remain"
    if ty.hasSorry || val.hasSorry then
      ctorLog s!"STOP make_param_lemma {declName}: sorry"
      throwError "make_param_lemma: the declaration contains sorry"
    let t₀ ← IO.monoMsNow
    if isDef then
      addDecl (Declaration.defnDecl (mkDefinitionValEx declName rci.levelParams ty val .abbrev .safe [])) (forceExpose := true)
      modifyEnv (addNoncomputable · declName)
    else
      addDecl (Declaration.thmDecl { name := declName, levelParams := rci.levelParams, type := ty, value := val })
    ctorLog s!"make_param_lemma {declName} kernel {(← IO.monoMsNow) - t₀} ms"


open Elab Command Term in
/-- `make_param_lemma N R x (b₁) … (bₖ) := e`: the theorem `N : ∀ ys b₁ … bₖ, T`, where `ys` are the parameters of
`R` before its parameter `x` and `T` is the type of `x` (literally), proved by `e`. -/
elab "make_param_lemma " N:ident R:ident x:ident bs:bracketedBinder* " := " e:term : command =>
  makeParamDecl false N.raw R.raw x.raw (bs.map (·.raw)) e.raw

open Elab Command Term in
/-- `make_param_def N R x := e`: as `make_param_lemma`, a definition (for a data parameter `x`). -/
elab "make_param_def " N:ident R:ident x:ident bs:bracketedBinder* " := " e:term : command =>
  makeParamDecl true N.raw R.raw x.raw (bs.map (·.raw)) e.raw

open Elab Command Term in
elab "make_ctor_over " N:ident R:ident C:ident args:("(" ident " := " term ")")* : command => do
  let ns ← getCurrNamespace
  let declName := ns ++ N.getId
  liftTermElabM do
    let rName ← realizeGlobalConstNoOverloadWithInfo R
    let cName ← realizeGlobalConstNoOverloadWithInfo C
    let rci ← getConstInfo rName
    let some (.inductInfo rInd) := (← getEnv).find? rName | throwError "make_ctor_over: {rName} is not inductive"
    let some (.ctorInfo cci) := (← getEnv).find? cName | throwError "make_ctor_over: {cName} is not a constructor"
    let some (.ctorInfo rcci) := (← getEnv).find? rInd.ctors.head! | throwError "make_ctor_over: no constructor"
    let lvls := rci.levelParams.map Level.param
    let mut m : Std.HashMap Lean.Name Lean.Syntax := {}
    for a in args do m := m.insert a.raw[1].getId a.raw[3]
    let (ty, val) ← forallTelescope rci.type fun xs _ => do
      let hT := mkAppN (Lean.mkConst rName lvls) xs
      withLocalDeclD `Hr hT fun hr => do
        let mut vm : Std.HashMap Lean.Name Lean.Expr := {}
        for x in xs do vm := vm.insert (← x.fvarId!.getUserName) x
        -- the fields of `Hr`, by projection
        let rFields ← forallTelescope rcci.type fun ys _ =>
          (ys.extract rcci.numParams ys.size).mapM fun y => y.fvarId!.getUserName
        for fn in rFields do
          let pf := rName ++ fn
          if (← getEnv).contains pf then
            unless vm.contains fn do
              vm := vm.insert fn (mkAppN (Lean.mkConst pf lvls) (xs.push hr))
        let tInd := cci.induct
        let tci ← getConstInfo tInd
        let tl ← tci.levelParams.mapM fun _ => mkFreshLevelMVar
        let mut ps : Array Lean.Expr := #[]
        let mut pty ← instantiateTypeLevelParams tci.toConstantVal tl
        for _ in [0:cci.numParams] do
          let .forallE n d b bi := pty | throwError "make_ctor_over: too few parameters"
          let a ← match vm.get? n with
            | some a => pure a
            | none =>
              if bi.isInstImplicit then synthInstance (← instantiateMVars d)
              else throwError "make_ctor_over: no value for the parameter {n} of {tInd}"
          ps := ps.push a
          pty := b.instantiate1 a
        let mut e := mkAppN (Lean.mkConst cName tl) ps
        let mut cty ← instantiateForall (← instantiateTypeLevelParams cci.toConstantVal tl) ps
        let mut used : Std.HashSet Lean.Name := {}
        for _ in [0:cci.numFields] do
          let .forallE n d b bi := cty | throwError "make_ctor_over: too few fields"
          let v ← match m.get? n with
            | some stx => withRef stx <| withCurrHeartbeats <| Term.withSynthesize do
              let d' ← instantiateMVars d
              Term.elabTermEnsuringType stx d'
            | none => match vm.get? n with
              | some a => pure a
              | none =>
                if bi.isInstImplicit then synthInstance (← instantiateMVars d)
                else throwError "make_ctor_over: no value for the field {n} of {cName}"
          used := used.insert n
          let d' ← instantiateMVars d
          if d'.hasExprMVar then
            unless ← isDefEq d' (← inferType v) do
              throwError "make_ctor_over: the field {n} does not fit its binder"
          let v ← instantiateMVars v
          e := mkApp e v
          cty := b.instantiate1 v
        let unused := (m.toList.map (·.1)).filter (fun n => !used.contains n)
        unless unused.isEmpty do
          throwError "make_ctor_over: unused terms {unused}"
        let e' ← instantiateMVars e
        if e'.hasMVar then throwError "make_ctor_over: metavariables remain"
        let cty' ← instantiateMVars cty
        let fvs := xs.push hr
        return (← mkForallFVars fvs cty', ← mkLambdaFVars fvs e')
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    if ty.hasMVar || val.hasMVar then throwError "make_ctor_over: metavariables remain in the declaration"
    if ty.hasSorry || val.hasSorry then
      ctorLog s!"STOP make_ctor_over {declName}: sorry"
      throwError "make_ctor_over: the declaration contains sorry"
    let t₀ ← IO.monoMsNow
    addDecl (Declaration.defnDecl (mkDefinitionValEx declName rci.levelParams ty val .abbrev .safe [])) (forceExpose := true)
    modifyEnv (addNoncomputable · declName)
    ctorLog s!"make_ctor_over {declName} kernel {(← IO.monoMsNow) - t₀} ms"

open Elab Term in
elab "ctor_over% " N:ident h:term : term => do
  let nName ← realizeGlobalConstNoOverloadWithInfo N
  let hE ← elabTerm h none
  let hT := (← instantiateMVars (← inferType hE)).consumeMData
  let .const _ lv := hT.getAppFn | throwError "ctor_over%: the type of {h} is not an application of a constant"
  let r := mkAppN (Lean.mkConst nName lv) (hT.getAppArgs.push hE)
  if r.hasSorry || hT.hasSorry then
    ctorLog "STOP ctor_over%: sorry in the argument or its type"
    throwError "ctor_over%: the argument or its type contains sorry"
  return r

/-- An instance of the class `c`, synthesized, or classical for `DecidableEq`. -/
meta def synthOrClassical (c : Lean.Expr) : MetaM Lean.Expr := do
  match ← trySynthInstance c with
  | .some i => return i
  | _ =>
    let c' ← whnfR c
    match c'.getAppFn.constName?, c.getAppFn.constName? with
    | _, some ``DecidableEq => mkAppOptM ``Classical.typeDecidableEq #[c.appArg!]
    | _, _ => throwError "no instance {c}"

open Elab Term in
/-- `rem_app2% f h`: as `rem_app% f h`, an instance binder not synthesized being classical (`DecidableEq`). -/
elab "rem_app2% " f:ident h:term : term => do
  let hE ← elabTerm h none
  let hT := (← instantiateMVars (← inferType hE)).consumeMData
  let some sName := hT.getAppFn.constName? | throwError "rem_app2%: the type of the argument is not an application"
  let args := hT.getAppArgs
  let names ← binderNames (← getConstInfo sName).type args.size
  let mut m : Std.HashMap Lean.Name Lean.Expr := {}
  for i in [0:min names.size args.size] do
    m := m.insert names[i]! args[i]!
  let fName ← realizeGlobalConstNoOverloadWithInfo f
  let mut e ← mkConstWithFreshMVarLevels fName
  let mut ty ← inferType e
  repeat
    match ty with
    | .forallE n d b bi =>
      match m.get? n with
      | some a => e := mkApp e a; ty := b.instantiate1 a
      | none =>
        if bi.isInstImplicit then
          let a ← synthOrClassical d
          e := mkApp e a; ty := b.instantiate1 a
        else break
    | _ => break
  return e

end SymPlGH
