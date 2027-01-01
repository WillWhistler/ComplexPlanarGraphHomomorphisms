module

public import Lean

/-!
# Applications of a named constant with arguments read off their types

`rapp% c a₁ … aₙ` and `rappN% c [x := t, …] a₁ … aₙ` apply the constant `c` to its explicit arguments. The implicit
arguments are not unified by the elaborator: they are read off by matching the type of each binder, as a pattern,
against the type of its argument (`readOffMatch`), and the kernel checks the application. They are meant for long
statements whose implicit data the elaborator would otherwise have to unify through costly unfolding.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta

/-- One step of `readOffMatch`, with the pairs already visited cached. -/
partial def readOffMatchAux (p e : Lean.Expr) :
    StateT (Std.HashSet (Lean.Expr × Lean.Expr)) MetaM Unit := do
  let p := p.consumeMData.eta
  let e := e.consumeMData.eta
  if !p.hasMVar then return
  if (← get).contains (p, e) then return
  modify (·.insert (p, e))
  match p with
  | .mvar id =>
    if !(← id.isAssigned) && !e.hasLooseBVars then id.assign e
  | .sort u => if let .sort v := e then discard <| isLevelDefEq u v
  | .const n us =>
    if let .const n' vs := e then
      if n == n' && us.length == vs.length then
        for (u, v) in us.zip vs do discard <| isLevelDefEq u v
  | .app .. =>
    let pf := p.getAppFn
    if pf.isMVar then return
    let ef := e.getAppFn.consumeMData
    if p.getAppNumArgs == e.getAppNumArgs && (pf.isConst || pf.isFVar) then
      readOffMatchAux pf ef
      for (x, y) in p.getAppArgs.zip e.getAppArgs do readOffMatchAux x y
  | .forallE _ d b _ =>
    if let .forallE _ d' b' _ := e then
      readOffMatchAux d d'
      readOffMatchAux b b'
  | .lam _ d b _ =>
    if let .lam _ d' b' _ := e then
      readOffMatchAux d d'
      readOffMatchAux b b'
  | .proj _ i x =>
    if let .proj _ j y := e then
      if i == j then readOffMatchAux x y
  | _ => pure ()

/-- `readOffMatch p e`: assign the unassigned metavariables of the pattern `p` from the term `e` at the same positions,
walking both terms in step (up to metadata and η) wherever they have the same head constant or local and the same
number of arguments, and unifying universe levels at sorts and constants. It never fails and never unfolds: positions
where the two terms differ in shape are skipped. -/
def readOffMatch (p e : Lean.Expr) : MetaM Unit := (readOffMatchAux p e).run' {}

open Elab Term in
/-- The elaboration shared by `rapp%` and `rappN%`: the constant `ci` at the universe levels `us`, applied to the
metavariables `ms` (binder infos `bis`) for its binders up to the last explicit one given, the explicit ones filled
from `args` in order. -/
def rappFinish (tool : String) (c : Syntax) (ci : ConstantInfo) (us : List Level) (ms : Array Lean.Expr)
    (bis : Array BinderInfo) (args : Array Syntax) : TermElabM Lean.Expr := do
  let mut k := 0
  let mut later : Array (Nat × Syntax) := #[]
  for i in [:ms.size] do
    unless bis[i]!.isExplicit do continue
    let some a := args[k]? | throwError "{tool}: too few arguments"
    k := k + 1
    if a.isOfKind ``Lean.Parser.Term.hole then continue
    let a' := if a.isOfKind ``Lean.Parser.Term.paren then a[1] else a
    if a'.isOfKind ``Lean.Parser.Term.fun || a'.isOfKind ``Lean.Parser.Term.byTactic then
      later := later.push (i, a)
      continue
    let st ← saveState
    let v ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then
      st.restore
      later := later.push (i, a)
      continue
    let bt ← instantiateMVars (← inferType ms[i]!)
    if bt.hasMVar then readOffMatch bt (← inferType v)
    ms[i]!.mvarId!.assign v
  unless k == args.size do throwError "{tool}: {args.size} arguments given, {k} used"
  for (i, a) in later do
    let bt ← instantiateMVars (← inferType ms[i]!)
    let v ← elabTermEnsuringType a bt
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then throwErrorAt a "{tool}: expected a complete argument"
    ms[i]!.mvarId!.assign v
  for i in [:ms.size] do
    let x ← instantiateMVars ms[i]!
    if let .mvar id := x then
      if bis[i]!.isInstImplicit then
        let it ← instantiateMVars (← id.getType)
        id.assign (← synthInstance it)
      else throwError "{tool}: argument {i} of {c} not determined: {← id.getType}"
  let us ← us.mapM instantiateLevelMVars
  if us.any (·.hasMVar) then throwError "{tool}: universe levels not determined"
  return mkAppN (mkConst ci.name us) (← ms.mapM instantiateMVars)

/-- The number of leading binders of `t` up to and including its `n`-th explicit one. -/
def bindersToExplicit (tool : String) (t : Lean.Expr) (n : Nat) : MetaM Nat := do
  let mut nb := 0
  let mut ne := 0
  let mut t := t
  while ne < n do
    let .forallE _ _ b bi := t | throwError "{tool}: too many arguments"
    nb := nb + 1
    if bi.isExplicit then ne := ne + 1
    t := b
  return nb

open Elab Term in
/-- `rapp% c a₁ … aₙ`: the constant `c` applied to the explicit arguments `aᵢ`, in order (`_` leaves one to be read
off). Each `aᵢ` is elaborated alone, and the implicit arguments before it are read off by matching the type of its
binder against the type of `aᵢ` (`readOffMatch`); an argument that cannot be elaborated alone, a `fun` or a `by`
block is elaborated afterwards at its binder type. Instance arguments left open are synthesized; any other open
argument is an error. The kernel checks the application. -/
elab "rapp% " c:ident xs:(ppSpace colGt term:max)* : term => do
  let ci ← getConstInfo (← realizeGlobalConstNoOverload c)
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let cty := ci.type.instantiateLevelParams ci.levelParams us
  let nb ← bindersToExplicit "rapp%" cty xs.size
  let (ms, bis, _) ← forallMetaBoundedTelescope cty nb
  rappFinish "rapp%" c ci us ms bis (xs.map (·.raw))

open Elab Term in
/-- `rappN% c [x₁ := t₁, …] a₁ … aₙ`: as `rapp%`, with the binders named `xⱼ` (implicit or explicit, among those up to
the last explicit argument given) set to `tⱼ` first, and the implicit arguments their types determine read off. -/
elab "rappN% " c:ident "[" hs:(ident " := " term),* "]" xs:(ppSpace colGt term:max)* : term => do
  let ci ← getConstInfo (← realizeGlobalConstNoOverload c)
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let cty := ci.type.instantiateLevelParams ci.levelParams us
  let nb ← bindersToExplicit "rappN%" cty xs.size
  let (ms, bis, _) ← forallMetaBoundedTelescope cty nb
  let mut names : Array Name := #[]
  let mut t2 := cty
  for _ in [:nb] do
    let .forallE n _ b _ := t2 | break
    names := names.push n
    t2 := b
  for h in hs.getElems do
    let n := h.raw[0].getId
    let some j := names.findIdx? (· == n) | throwErrorAt h.raw[0] "rappN%: no binder {n}"
    let v ← elabTerm h.raw[2] none
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    readOffMatch (← instantiateMVars (← inferType ms[j]!)) (← inferType v)
    ms[j]!.mvarId!.assign v
  rappFinish "rappN%" c ci us ms bis (xs.map (·.raw))

end SymPlGH
