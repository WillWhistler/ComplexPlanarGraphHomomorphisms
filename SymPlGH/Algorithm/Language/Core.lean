module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# A first-order language of computations on codes

Syntax and the two denotations of a small intrinsically typed language whose
programs are certified computable by one theorem
(`SymPlGH.Algorithm.Language.Computability`), a small language of total
computations; proof of record Lemma 45.3 (the decision
algorithm as a finite composition of tests).

* `Ty` is the universe of codes: naturals, booleans, integers, the unit,
  pairs, lists and options.  Rationals are pairs `int × nat`.  Every
  `Ty.denote τ` carries the standard Mathlib `Primcodable` instance; for a
  concrete `τ` the instance is definitionally the one Mathlib infers for the
  Lean type, so results transfer with `Primrec.id`.
* `Expr Γ τ` are programs in the typed context `Γ` (de Bruijn variables).
  Constructs: variables, constants, primitives (any function with a
  `Primrec`, `Computable` or `Partrec` proof), pairs, `let`, Boolean
  conditionals, option and list case analysis, natural recursion with an
  accumulator, left folds over lists and unbounded search `rfind`.
* `Expr.eval` is the total denotation.  It is meaningful when `isTotal`
  holds (no unbounded search, no partial primitive); on the search constructs
  it returns an arbitrary default.
* `Expr.peval` is the partial denotation, defined on every program.
* `Expr.rename` changes contexts; derived combinators use it for weakening.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Language

/-- The universe of codes. -/
inductive Ty where
  | nat
  | bool
  | int
  | unit
  | prod (a b : Ty)
  | list (a : Ty)
  | option (a : Ty)
  deriving DecidableEq

/-- The Lean type of the values of a code type. -/
@[reducible] def Ty.denote : Ty → Type
  | .nat => ℕ
  | .bool => Bool
  | .int => ℤ
  | .unit => Unit
  | .prod a b => a.denote × b.denote
  | .list a => List a.denote
  | .option a => Option a.denote

/-- The standard Mathlib encoding of every code type. -/
@[reducible] def Ty.primcodable : (τ : Ty) → Primcodable τ.denote
  | .nat => inferInstanceAs (Primcodable ℕ)
  | .bool => inferInstanceAs (Primcodable Bool)
  | .int => inferInstanceAs (Primcodable ℤ)
  | .unit => inferInstanceAs (Primcodable Unit)
  | .prod a b =>
      @Primcodable.prod _ _ a.primcodable b.primcodable
  | .list a => @Primcodable.list _ a.primcodable
  | .option a => @Primcodable.option _ a.primcodable

/-- The denotation of every type of the language is primitive-recursively encodable. -/
instance Ty.instPrimcodable (τ : Ty) : Primcodable τ.denote := τ.primcodable

/-- A default value of every code type. -/
def Ty.default : (τ : Ty) → τ.denote
  | .nat => (0 : ℕ)
  | .bool => false
  | .int => (0 : ℤ)
  | .unit => ()
  | .prod a b => (a.default, b.default)
  | .list _ => ([] : List _)
  | .option _ => (none : Option _)

/-- A context as one code type: nested pairs ending in the unit. -/
@[reducible] def Ty.env : List Ty → Ty
  | [] => .unit
  | τ :: Γ => .prod τ (Ty.env Γ)

/-- Environments of a context. -/
abbrev Env (Γ : List Ty) : Type := (Ty.env Γ).denote

/-- Typed de Bruijn variables. -/
inductive Mem : List Ty → Ty → Type where
  | here {τ : Ty} {Γ : List Ty} : Mem (τ :: Γ) τ
  | there {σ τ : Ty} {Γ : List Ty} : Mem Γ τ → Mem (σ :: Γ) τ

/-- Look a variable up in an environment. -/
def Mem.get : {Γ : List Ty} → {τ : Ty} → Mem Γ τ → Env Γ → τ.denote
  | _ :: _, _, .here, env => env.1
  | _ :: _, _, .there i, env => i.get env.2

/-- Programs in context `Γ` with result type `τ`. -/
inductive Expr : List Ty → Ty → Type where
  /-- A variable. -/
  | var {Γ : List Ty} {τ : Ty} (i : Mem Γ τ) : Expr Γ τ
  /-- A constant. -/
  | const {Γ : List Ty} {τ : Ty} (v : τ.denote) : Expr Γ τ
  /-- A primitive recursive primitive applied to an argument. -/
  | prim {Γ : List Ty} {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Primrec f)
      (a : Expr Γ σ) : Expr Γ τ
  /-- A computable primitive applied to an argument. -/
  | comp {Γ : List Ty} {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Computable f)
      (a : Expr Γ σ) : Expr Γ τ
  /-- A partial recursive primitive applied to an argument. -/
  | part {Γ : List Ty} {σ τ : Ty} (f : σ.denote →. τ.denote) (hf : Partrec f)
      (a : Expr Γ σ) : Expr Γ τ
  /-- Pairing. -/
  | pair {Γ : List Ty} {σ τ : Ty} (a : Expr Γ σ) (b : Expr Γ τ) : Expr Γ (.prod σ τ)
  /-- `let x := a; b`, with `x` the new variable `0` of `b`. -/
  | let_ {Γ : List Ty} {σ τ : Ty} (a : Expr Γ σ) (b : Expr (σ :: Γ) τ) : Expr Γ τ
  /-- Boolean conditional. -/
  | cond {Γ : List Ty} {τ : Ty} (c : Expr Γ .bool) (t e : Expr Γ τ) : Expr Γ τ
  /-- Option case analysis; the `some` branch binds the value. -/
  | optCase {Γ : List Ty} {σ τ : Ty} (o : Expr Γ (.option σ)) (n : Expr Γ τ)
      (s : Expr (σ :: Γ) τ) : Expr Γ τ
  /-- List case analysis; the cons branch binds head (variable `0`) and tail
  (variable `1`). -/
  | listCase {Γ : List Ty} {σ τ : Ty} (l : Expr Γ (.list σ)) (n : Expr Γ τ)
      (c : Expr (σ :: .list σ :: Γ) τ) : Expr Γ τ
  /-- Natural recursion `n` times from `z`; the step binds the index
  (variable `0`) and the accumulator (variable `1`). -/
  | natRec {Γ : List Ty} {τ : Ty} (n : Expr Γ .nat) (z : Expr Γ τ)
      (s : Expr (.nat :: τ :: Γ) τ) : Expr Γ τ
  /-- Left fold over a list from `z`; the step binds the element
  (variable `0`) and the accumulator (variable `1`). -/
  | fold {Γ : List Ty} {σ τ : Ty} (l : Expr Γ (.list σ)) (z : Expr Γ τ)
      (s : Expr (σ :: τ :: Γ) τ) : Expr Γ τ
  /-- Unbounded search: the least `n` at which `p` is `true` (`Nat.rfind`). -/
  | rfind {Γ : List Ty} (p : Expr (.nat :: Γ) .bool) : Expr Γ .nat

/-- Left fold with a partial step. -/
def pfoldl {α β : Type} (step : α → β →. β) : β → List α → Part β
  | b, [] => Part.some b
  | b, x :: xs => (step x b).bind fun b' => pfoldl step b' xs

namespace Expr

/-- The total denotation.  On `part` and `rfind` it returns a default; it is
the meaning of a program exactly when `isTotal` holds
(`Expr.peval_eq_some`). -/
def eval : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Env Γ → τ.denote
  | _, _, .var i, env => i.get env
  | _, _, .const v, _ => v
  | _, _, .prim f _ a, env => f (a.eval env)
  | _, _, .comp f _ a, env => f (a.eval env)
  | _, τ, .part _ _ _, _ => τ.default
  | _, _, .pair a b, env => (a.eval env, b.eval env)
  | _, _, .let_ a b, env => b.eval (a.eval env, env)
  | _, _, .cond c t e, env => bif c.eval env then t.eval env else e.eval env
  | _, _, .optCase o n s, env =>
      Option.casesOn (o.eval env) (n.eval env) fun x => s.eval (x, env)
  | _, _, .listCase l n c, env =>
      List.casesOn (l.eval env) (n.eval env) fun x xs => c.eval (x, xs, env)
  | _, τ, .natRec n z s, env =>
      Nat.rec (motive := fun _ => τ.denote) (z.eval env)
        (fun i acc => s.eval (i, acc, env)) (n.eval env)
  | _, _, .fold l z s, env =>
      (l.eval env).foldl (fun acc x => s.eval (x, acc, env)) (z.eval env)
  | _, _, .rfind _, _ => (0 : ℕ)

/-- The partial denotation. -/
def peval : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Env Γ →. τ.denote
  | _, _, .var i, env => Part.some (i.get env)
  | _, _, .const v, _ => Part.some v
  | _, _, .prim f _ a, env => (a.peval env).map f
  | _, _, .comp f _ a, env => (a.peval env).map f
  | _, _, .part f _ a, env => (a.peval env).bind f
  | _, _, .pair a b, env =>
      (a.peval env).bind fun x => (b.peval env).map fun y => (x, y)
  | _, _, .let_ a b, env => (a.peval env).bind fun x => b.peval (x, env)
  | _, _, .cond c t e, env =>
      (c.peval env).bind fun b => bif b then t.peval env else e.peval env
  | _, _, .optCase o n s, env =>
      (o.peval env).bind fun ox =>
        Option.casesOn ox (n.peval env) fun x => s.peval (x, env)
  | _, _, .listCase l n c, env =>
      (l.peval env).bind fun xs =>
        List.casesOn xs (n.peval env) fun x t => c.peval (x, t, env)
  | _, τ, .natRec n z s, env =>
      (n.peval env).bind fun k =>
        Nat.rec (motive := fun _ => Part τ.denote) (z.peval env)
          (fun i IH => IH.bind fun acc => s.peval (i, acc, env)) k
  | _, _, .fold l z s, env =>
      (l.peval env).bind fun xs =>
        (z.peval env).bind fun a => pfoldl (fun x acc => s.peval (x, acc, env)) a xs
  | _, _, .rfind p, env => Nat.rfind fun n => p.peval (n, env)

/-- No unbounded search and no partial or merely computable primitive:
such programs denote primitive recursive functions. -/
def isPrim : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Bool
  | _, _, .var _ => true
  | _, _, .const _ => true
  | _, _, .prim _ _ a => a.isPrim
  | _, _, .comp _ _ _ => false
  | _, _, .part _ _ _ => false
  | _, _, .pair a b => a.isPrim && b.isPrim
  | _, _, .let_ a b => a.isPrim && b.isPrim
  | _, _, .cond c t e => c.isPrim && t.isPrim && e.isPrim
  | _, _, .optCase o n s => o.isPrim && n.isPrim && s.isPrim
  | _, _, .listCase l n c => l.isPrim && n.isPrim && c.isPrim
  | _, _, .natRec n z s => n.isPrim && z.isPrim && s.isPrim
  | _, _, .fold l z s => l.isPrim && z.isPrim && s.isPrim
  | _, _, .rfind _ => false

/-- No unbounded search and no partial primitive: such programs denote
total computable functions, given by `eval`. -/
def isTotal : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Bool
  | _, _, .var _ => true
  | _, _, .const _ => true
  | _, _, .prim _ _ a => a.isTotal
  | _, _, .comp _ _ a => a.isTotal
  | _, _, .part _ _ _ => false
  | _, _, .pair a b => a.isTotal && b.isTotal
  | _, _, .let_ a b => a.isTotal && b.isTotal
  | _, _, .cond c t e => c.isTotal && t.isTotal && e.isTotal
  | _, _, .optCase o n s => o.isTotal && n.isTotal && s.isTotal
  | _, _, .listCase l n c => l.isTotal && n.isTotal && c.isTotal
  | _, _, .natRec n z s => n.isTotal && z.isTotal && s.isTotal
  | _, _, .fold l z s => l.isTotal && z.isTotal && s.isTotal
  | _, _, .rfind _ => false

end Expr

/-- Context renamings. -/
def Ren (Γ Δ : List Ty) : Type := ∀ ⦃τ : Ty⦄, Mem Γ τ → Mem Δ τ

/-- A renaming under one binder. -/
def Ren.lift {Γ Δ : List Ty} {σ : Ty} (ρ : Ren Γ Δ) : Ren (σ :: Γ) (σ :: Δ)
  | _, .here => .here
  | _, .there i => .there (ρ i)

/-- A one-variable context inside a longer one. -/
def Ren.single {Γ : List Ty} {σ : Ty} : Ren [σ] (σ :: Γ)
  | _, .here => .here
  | _, .there j => nomatch j

/-- Weakening by one variable at the front. -/
def Ren.weak {Γ : List Ty} {σ : Ty} : Ren Γ (σ :: Γ) := fun _ i => .there i

namespace Expr

/-- Rename the free variables of a program. -/
def rename : {Γ Δ : List Ty} → {τ : Ty} → Ren Γ Δ → Expr Γ τ → Expr Δ τ
  | _, _, _, ρ, .var i => .var (ρ i)
  | _, _, _, _, .const v => .const v
  | _, _, _, ρ, .prim f hf a => .prim f hf (a.rename ρ)
  | _, _, _, ρ, .comp f hf a => .comp f hf (a.rename ρ)
  | _, _, _, ρ, .part f hf a => .part f hf (a.rename ρ)
  | _, _, _, ρ, .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | _, _, _, ρ, .let_ a b => .let_ (a.rename ρ) (b.rename ρ.lift)
  | _, _, _, ρ, .cond c t e => .cond (c.rename ρ) (t.rename ρ) (e.rename ρ)
  | _, _, _, ρ, .optCase o n s => .optCase (o.rename ρ) (n.rename ρ) (s.rename ρ.lift)
  | _, _, _, ρ, .listCase l n c =>
      .listCase (l.rename ρ) (n.rename ρ) (c.rename ρ.lift.lift)
  | _, _, _, ρ, .natRec n z s => .natRec (n.rename ρ) (z.rename ρ) (s.rename ρ.lift.lift)
  | _, _, _, ρ, .fold l z s => .fold (l.rename ρ) (z.rename ρ) (s.rename ρ.lift.lift)
  | _, _, _, ρ, .rfind p => .rfind (p.rename ρ.lift)

/-- Weaken a program by one new outermost-bound variable. -/
def weaken {Γ : List Ty} {σ τ : Ty} (e : Expr Γ τ) : Expr (σ :: Γ) τ :=
  e.rename Ren.weak

/-- Insert a new variable at position `1`, keeping variable `0`. -/
def weaken1 {Γ : List Ty} {α σ τ : Ty} (e : Expr (α :: Γ) τ) : Expr (α :: σ :: Γ) τ :=
  e.rename Ren.weak.lift

/-- Insert a new variable at position `2`, keeping variables `0` and `1`. -/
def weaken2 {Γ : List Ty} {α β σ τ : Ty} (e : Expr (α :: β :: Γ) τ) :
    Expr (α :: β :: σ :: Γ) τ :=
  e.rename Ren.weak.lift.lift

/-- Call a closed one-argument program. -/
def call {Γ : List Ty} {σ τ : Ty} (f : Expr [σ] τ) (a : Expr Γ σ) : Expr Γ τ :=
  .let_ a (f.rename Ren.single)

end Expr

/-- Two environments related by a renaming. -/
def Ren.Agree {Γ Δ : List Ty} (ρ : Ren Γ Δ) (env : Env Δ) (env' : Env Γ) : Prop :=
  ∀ ⦃τ : Ty⦄ (i : Mem Γ τ), i.get env' = (ρ i).get env

/-- A renaming that agrees with two environments still agrees after both are extended by the same
    value. -/
theorem Ren.Agree.lift {Γ Δ : List Ty} {σ : Ty} {ρ : Ren Γ Δ} {env : Env Δ} {env' : Env Γ}
    (h : ρ.Agree env env') (x : σ.denote) :
    (ρ.lift (σ := σ)).Agree ((x, env) : Env (σ :: Δ)) ((x, env') : Env (σ :: Γ)) := by
  intro τ i
  cases i with
  | here => rfl
  | there j => exact h j

namespace Expr

/-- Evaluating a renamed expression in an environment that agrees with the renaming gives the
    original value. -/
theorem eval_rename {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {Δ : List Ty} (ρ : Ren Γ Δ) (env : Env Δ) (env' : Env Γ),
      ρ.Agree env env' → (e.rename ρ).eval env = e.eval env' := by
  induction e with
  | var i => intro _ _ _ _ h; exact (h i).symm
  | const v => intro _ _ _ _ _; rfl
  | prim f _ a iha => intro _ ρ env env' h; simp only [rename, eval, iha ρ env env' h]
  | comp f _ a iha => intro _ ρ env env' h; simp only [rename, eval, iha ρ env env' h]
  | part f _ a _ => intro _ _ _ _ _; rfl
  | pair a b iha ihb =>
      intro _ ρ env env' h; simp only [rename, eval, iha ρ env env' h, ihb ρ env env' h]
  | let_ a b iha ihb =>
      intro _ ρ env env' h
      simp only [rename, eval, iha ρ env env' h]
      exact ihb _ _ _ (h.lift _)
  | cond c t e ihc iht ihe =>
      intro _ ρ env env' h
      simp only [rename, eval, ihc ρ env env' h, iht ρ env env' h, ihe ρ env env' h]
  | optCase o n s iho ihn ihs =>
      intro _ ρ env env' h
      simp only [rename, eval, iho ρ env env' h, ihn ρ env env' h]
      cases o.eval env' with
      | none => rfl
      | some x => exact ihs _ _ _ (h.lift x)
  | listCase l n c ihl ihn ihc =>
      intro _ ρ env env' h
      simp only [rename, eval, ihl ρ env env' h, ihn ρ env env' h]
      cases l.eval env' with
      | nil => rfl
      | cons x xs => exact ihc _ _ _ ((h.lift _).lift _)
  | natRec n z s ihn ihz ihs =>
      intro _ ρ env env' h
      simp only [rename, eval, ihn ρ env env' h, ihz ρ env env' h]
      induction n.eval env' with
      | zero => rfl
      | succ k ih => simp only [ih]; exact ihs _ _ _ ((h.lift _).lift _)
  | fold l z s ihl ihz ihs =>
      intro _ ρ env env' h
      simp only [rename, eval, ihl ρ env env' h, ihz ρ env env' h]
      generalize z.eval env' = a
      induction l.eval env' generalizing a with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.foldl_cons]
          rw [ihs _ _ _ ((h.lift a).lift x)]
          exact ih _
  | rfind p _ => intro _ _ _ _ _; rfl

/-- Renaming an expression does not change whether it is primitive. -/
theorem isPrim_rename {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {Δ : List Ty} (ρ : Ren Γ Δ), (e.rename ρ).isPrim = e.isPrim := by
  induction e <;> intros <;> simp_all [rename, isPrim]

/-- Renaming does not change totality of an expression. -/
theorem isTotal_rename {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {Δ : List Ty} (ρ : Ren Γ Δ), (e.rename ρ).isTotal = e.isTotal := by
  induction e <;> intros <;> simp_all [rename, isTotal]

/-- The weakening renaming relates the environment `(x, env)` to `env`. -/
theorem Ren.agree_weak {Γ : List Ty} {σ : Ty} (x : σ.denote) (env : Env Γ) :
    (Ren.weak (σ := σ)).Agree ((x, env) : Env (σ :: Γ)) env := fun _ _ => rfl

/-! The weakening lemmas take an arbitrary environment, so that `simp`
matches them without unifying tuple types; projections of explicit tuples
then reduce. -/

/-- Evaluating a weakened expression ignores the new variable. -/
@[simp] theorem eval_weaken {Γ : List Ty} {σ τ : Ty} (e : Expr Γ τ) (env : Env (σ :: Γ)) :
    (e.weaken (σ := σ)).eval env = e.eval env.2 :=
  e.eval_rename _ _ _ (Ren.agree_weak env.1 env.2)

/-- Evaluating an expression weakened at the second position ignores the new variable. -/
@[simp] theorem eval_weaken1 {Γ : List Ty} {α σ τ : Ty} (e : Expr (α :: Γ) τ)
    (env : Env (α :: σ :: Γ)) :
    (e.weaken1 (σ := σ)).eval env = e.eval ((env.1, env.2.2) : Env (α :: Γ)) :=
  e.eval_rename _ _ _ ((Ren.agree_weak env.2.1 env.2.2).lift env.1)

/-- Evaluating an expression weakened below its two innermost variables ignores the inserted
    variable. -/
@[simp] theorem eval_weaken2 {Γ : List Ty} {α β σ τ : Ty} (e : Expr (α :: β :: Γ) τ)
    (env : Env (α :: β :: σ :: Γ)) :
    (e.weaken2 (σ := σ)).eval env =
      e.eval ((env.1, env.2.1, env.2.2.2) : Env (α :: β :: Γ)) :=
  e.eval_rename _ _ _ (((Ren.agree_weak env.2.2.1 env.2.2.2).lift env.2.1).lift env.1)

/-- Calling a one-argument program on an expression evaluates the program at the argument's value. -/
@[simp] theorem eval_call {Γ : List Ty} {σ τ : Ty} (f : Expr [σ] τ) (a : Expr Γ σ)
    (env : Env Γ) : (call f a).eval env = f.eval (a.eval env, ()) :=
  f.eval_rename Ren.single ((a.eval env, env) : Env (σ :: Γ)) ((a.eval env, ()) : Env [σ])
    fun _ i => by cases i with | here => rfl | there j => cases j

/-- Weakening an expression does not change whether it is primitive. -/
@[simp] theorem isPrim_weaken {Γ : List Ty} {σ τ : Ty} (e : Expr Γ τ) :
    (e.weaken (σ := σ)).isPrim = e.isPrim := e.isPrim_rename _

/-- Weakening the context preserves totality of an expression. -/
@[simp] theorem isTotal_weaken {Γ : List Ty} {σ τ : Ty} (e : Expr Γ τ) :
    (e.weaken (σ := σ)).isTotal = e.isTotal := e.isTotal_rename _

end Expr

end SymPlGH.Algorithm.Language
