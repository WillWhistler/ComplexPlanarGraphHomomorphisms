module

public import Lean

/-!
# Shared elaboration of repeated terms

`share% t` elaborates `t` as usual. When the result has no metavariables and no `sorry`, it is
remembered together with everything the elaboration of `t` read from its context: the expected type,
the universe parameters in scope, the local declarations that the identifiers of `t` name after
macro expansion (nested notations included), and the local instances. A later `share% t` with the same
syntax, in a context that agrees with the remembered one up to a renaming of local variables that
carries the remembered types to the current ones, returns the remembered term with the variables
renamed instead of elaborating `t` again. The term produced is the one the elaboration of `t` gives.

This is meant for large local notations that occur many times in one statement: wrapping the right
side of such a notation in `share%` elaborates each occurrence once per context.

A term containing `sorry` is never reused, so under `debug.byAsSorry`, where tactic blocks become `sorry`,
notations with tactic blocks in their expansion are elaborated at every occurrence.
-/

@[expose] public meta section

namespace SymPlGH.ShareElab

open Lean Elab Term Meta

/-- One remembered elaboration. -/
structure Entry where
  levels : List Name
  expected : Option Expr
  sortExp : Bool
  idents : Array (Name × Option (FVarId × Expr))
  insts : Array FVarId
  val : Expr

initialize shareCache : IO.Ref (Std.HashMap String (Array Entry)) ← IO.mkRef {}

/-- The identifiers of the macro expansion of each shared syntax. -/
initialize identCache : IO.Ref (Std.HashMap String (Array Name)) ← IO.mkRef {}

/-- Every identifier of a syntax tree, together with each of its prefixes. -/
partial def identsOf (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .ident _ _ n _ =>
    let rec pre (n : Name) (acc : Array Name) : Array Name :=
      match n with
      | .anonymous => acc
      | .str p _ => pre p (if acc.contains n then acc else acc.push n)
      | .num p _ => pre p acc
    pre n acc
  | .node _ _ args => args.foldl (fun a s => identsOf s a) acc
  | _ => acc

/-- What the identifiers name in the current local context. -/
def resolveIdents (ns : Array Name) : MetaM (Array (Name × Option (FVarId × Expr))) := do
  let lctx ← getLCtx
  return ns.map fun n => (n, (lctx.findFromUserName? n).map fun d => (d.fvarId, d.type))

/-- The renaming of local variables that carries a remembered resolution of the identifiers to the
current one: the old and the new variables, or `none` if the two resolutions are not related by a
renaming that also carries the old types to the new ones. -/
def matchIdents (old new : Array (Name × Option (FVarId × Expr))) : Option (Array Expr × Array Expr) :=
  Id.run do
    if old.size != new.size then return none
    let mut os : Array Expr := #[]
    let mut ns : Array Expr := #[]
    for (a, b) in old.zip new do
      if a.1 != b.1 then return none
      match a.2, b.2 with
      | none, none => pure ()
      | some (f, _), some (g, _) =>
        match os.idxOf? (.fvar f) with
        | some i => if ns[i]! != .fvar g then return none
        | none =>
          if f != g then
            if ns.contains (.fvar g) then return none
            os := os.push (.fvar f)
            ns := ns.push (.fvar g)
      | _, _ => return none
    for (a, b) in old.zip new do
      match a.2, b.2 with
      | some (_, t), some (_, u) => if t.replaceFVars os ns != u then return none
      | _, _ => pure ()
    return some (os, ns)

syntax (name := shareTerm) "share% " term : term

@[term_elab shareTerm] def elabShare : TermElab := fun stx ty? => do
  let body := stx[1]
  let ty? ← ty?.mapM instantiateMVars
  -- An expected type `Sort ?u` (a binder type) is recorded as `Sort ?`; any other expected type with
  -- metavariables is elaborated without sharing.
  let sortExp := ty?.any fun t => t.isSort && t.hasMVar
  if !sortExp && ty?.any (·.hasMVar) then
    return ← elabTerm body ty?
  let expKey := if sortExp then none else ty?
  let key := toString body
  let names ← match (← identCache.get).get? key with
    | some ns => pure ns
    | none => do
      let full ← liftMacroM (expandMacros body)
      let ns := identsOf full
      identCache.modify (·.insert key ns)
      pure ns
  let ids ← resolveIdents names
  let levels ← getLevelNames
  let insts := (← getLocalInstances).map (·.fvar.fvarId!)
  let lctx ← getLCtx
  let tbl ← shareCache.get
  for e in tbl.getD key #[] do
    unless e.levels == levels && e.sortExp == sortExp do continue
    let some (os, ns) := matchIdents e.idents ids | continue
    let rn (x : Expr) := if os.isEmpty then x else x.replaceFVars os ns
    unless (e.expected.map rn) == expKey do continue
    unless e.insts.map (fun f => rn (.fvar f)) == insts.map (.fvar ·) do continue
    let val := rn e.val
    if val.hasAnyFVar fun f => !lctx.contains f then continue
    if let some t := ty? then
      if sortExp then
        unless ← isDefEq (← inferType val) t do
          continue
    return val
  let v ← withSynthesize (postpone := .yes) (elabTerm body ty?)
  let v ← instantiateMVars v
  if v.hasMVar || v.hasSorry then
    return v
  shareCache.modify fun t => t.insert key ((t.getD key #[]).push ⟨levels, expKey, sortExp, ids, insts, v⟩)
  return v

end SymPlGH.ShareElab
