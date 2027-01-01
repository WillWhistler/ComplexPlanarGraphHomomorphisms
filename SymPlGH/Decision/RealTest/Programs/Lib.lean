module

public import SymPlGH.Algorithm.Language.Library
public import SymPlGH.Decision.Lists
public import SymPlGH.Decision.RealTest.Formula

/-!
# Programs for the real solver: code types and combinators

The real solver of Section 45 is written in
the language `SymPlGH.Algorithm.Language`.  This
file fixes the code types of monomials, polynomials, fractions, sign
conditions, atoms and branching computations (each `Ty.denote` is the Lean
type of `RealTest` by `rfl`) and adds the combinators the solver uses: list
append, reverse, `flatMap`, `filter`, `foldr`, `any`, `zip`, and the
operations of `Br`.  Every combinator has one `eval` lemma.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest.Prog

open SymPlGH.Algorithm.Language Expr

/-- Monomials. -/
abbrev monoT : Ty := .prod .int (.list .nat)
/-- Polynomials. -/
abbrev mpolyT : Ty := .list monoT
/-- Fractions. -/
abbrev fracT : Ty := .prod mpolyT mpolyT
/-- Coefficient lists. -/
abbrev lfT : Ty := .list fracT
/-- Matrices. -/
abbrev matT : Ty := .list lfT
/-- Sign conditions. -/
abbrev condT : Ty := .prod .bool (.prod .bool .bool)
/-- Atoms. -/
abbrev atomT : Ty := .prod mpolyT condT
/-- Branching computations. -/
abbrev brT (τ : Ty) : Ty := .list (.prod (.list atomT) τ)

example : monoT.denote = Mono := rfl
example : fracT.denote = Frac := rfl
example : atomT.denote = Atom := rfl
example (τ : Ty) : (brT τ).denote = Br τ.denote := rfl

variable {Γ : List Ty} {α β σ τ : Ty}

/-! ### Lists -/

/-- Append. -/
def append (a b : Expr Γ (.list α)) : Expr Γ (.list α) :=
  prim₂ (α := .list α) (β := .list α) (τ := .list α) (· ++ ·) Primrec.list_append a b

/-- Reverse. -/
def reverse (l : Expr Γ (.list α)) : Expr Γ (.list α) :=
  .prim (σ := .list α) (τ := .list α) List.reverse Primrec.list_reverse l

/-- `l.flatMap f`. -/
def flatMap (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) (.list τ)) : Expr Γ (.list τ) :=
  .fold l (.const ([] : List τ.denote)) (append v1 f.weaken1)

/-- `l.filter p`. -/
def filter (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) : Expr Γ (.list σ) :=
  .fold l (.const ([] : List σ.denote)) (.cond p.weaken1 (concat v1 v0) v1)

/-- `l.foldr s z`; the step binds the element (variable `0`) and the
accumulator (variable `1`). -/
def foldr (l : Expr Γ (.list σ)) (z : Expr Γ τ) (s : Expr (σ :: τ :: Γ) τ) : Expr Γ τ :=
  .fold (reverse l) z s

/-- `l.any p`. -/
def any (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) : Expr Γ .bool :=
  .fold l (.const false) (or v1 p.weaken1)

/-- `List.zip`. -/
def zip (a : Expr Γ (.list α)) (b : Expr Γ (.list β)) : Expr Γ (.list (.prod α β)) :=
  prim₂ (α := .list α) (β := .list β) (τ := .list (.prod α β)) List.zip
    (SymPlGH.Decision.zipWith_primrec (Ty.default (.prod α β)) Primrec₂.pair) a b

/-- `l.sum` for integers. -/
def sumInt (l : Expr Γ (.list .int)) : Expr Γ .int :=
  .fold l (.const (0 : ℤ)) (intAdd v1 v0)

/-- `nil`. -/
def nil : Expr Γ (.list α) := .const ([] : List α.denote)

section Lemmas

variable (env : Env Γ)

/-- Folding by appending `g x` is appending the `flatMap` of `g`. -/
theorem foldl_append_eq {γ δ : Type} (g : γ → List δ) (acc : List δ) (l : List γ) :
    l.foldl (fun acc x => acc ++ g x) acc = acc ++ l.flatMap g := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, List.flatMap_cons]

/-- A left fold appending the entries satisfying `p` appends the filtered list. -/
theorem foldl_filter_eq {γ : Type} (p : γ → Bool) (acc : List γ) (l : List γ) :
    l.foldl (fun acc x => bif p x then acc ++ [x] else acc) acc = acc ++ l.filter p := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    cases h : p x <;> simp

/-- A left fold of disjunctions is the start or some entry satisfying `p`. -/
theorem foldl_or_eq {γ : Type} (p : γ → Bool) (b : Bool) (l : List γ) :
    l.foldl (fun acc x => acc || p x) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.or_assoc]

/-- Folding addition over a list of integers from `acc` gives `acc` plus the sum. -/
theorem foldl_add_eq (acc : ℤ) (l : List ℤ) :
    l.foldl (fun acc x => acc + x) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-- The program `append` evaluates to `(a.eval env ++ b.eval env : List α.denote)`. -/
@[simp] theorem eval_append (a b : Expr Γ (.list α)) :
    (append a b).eval env = (a.eval env ++ b.eval env : List α.denote) := rfl

/-- The program `reverse` evaluates to `(l.eval env : List α.denote).reverse`. -/
@[simp] theorem eval_reverse (l : Expr Γ (.list α)) :
    (reverse l).eval env = (l.eval env : List α.denote).reverse := rfl

/-- The program `flatMap` evaluates to `(l.eval env : List σ.denote).flatMap fun x => f.eval (x,
    env)`. -/
@[simp] theorem eval_flatMap (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) (.list τ)) :
    (flatMap l f).eval env = (l.eval env : List σ.denote).flatMap fun x => f.eval (x, env) := by
  simp only [flatMap, eval_fold, eval_append, eval_v1, eval_weaken1, eval_const]
  rw [foldl_append_eq]; rfl

/-- The program `filter` evaluates to `(l.eval env : List σ.denote).filter fun x => p.eval (x,
    env)`. -/
@[simp] theorem eval_filter (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) :
    (filter l p).eval env = (l.eval env : List σ.denote).filter fun x => p.eval (x, env) := by
  simp only [filter, eval_fold, eval_cond, eval_concat, eval_v0, eval_v1, eval_weaken1,
    eval_const]
  rw [foldl_filter_eq]; rfl

/-- The program `foldr` evaluates to the right fold of its body. -/
@[simp] theorem eval_foldr (l : Expr Γ (.list σ)) (z : Expr Γ τ) (s : Expr (σ :: τ :: Γ) τ) :
    (foldr l z s).eval env =
      (l.eval env : List σ.denote).foldr (fun x acc => s.eval (x, acc, env)) (z.eval env) := by
  simp [foldr, List.foldl_reverse]

/-- The program `any` evaluates to `(l.eval env : List σ.denote).any fun x => p.eval (x, env)`. -/
@[simp] theorem eval_any (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) :
    (any l p).eval env = (l.eval env : List σ.denote).any fun x => p.eval (x, env) := by
  simp only [any, eval_fold, eval_or, eval_v1, eval_weaken1, eval_const]
  rw [foldl_or_eq]; rfl

/-- The program `zip` evaluates to `List.zip (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_zip (a : Expr Γ (.list α)) (b : Expr Γ (.list β)) :
    (zip a b).eval env = List.zip (a.eval env) (b.eval env) := rfl

/-- The program `sumInt` evaluates to `(l.eval env : List ℤ).sum`. -/
@[simp] theorem eval_sumInt (l : Expr Γ (.list .int)) :
    (sumInt l).eval env = (l.eval env : List ℤ).sum := by
  simp only [sumInt, eval_fold, eval_intAdd, eval_v0, eval_v1, eval_const]
  rw [foldl_add_eq]; simp

/-- The program `nil` evaluates to the empty list. -/
@[simp] theorem eval_nil : (nil : Expr Γ (.list α)).eval env = [] := rfl

end Lemmas

/-! ### Branching computations -/

/-- `Br.pure`. -/
def brPure (a : Expr Γ α) : Expr Γ (brT α) :=
  cons (.pair (.const ([] : List Atom)) a) nil

/-- `Br.bind`; `f` binds the result as variable `0`. -/
def brBind (m : Expr Γ (brT α)) (f : Expr (α :: Γ) (brT β)) : Expr Γ (brT β) :=
  flatMap m (map (.let_ (snd v0) f.weaken1) (.pair (append (fst v1) (fst v0)) (snd v0)))

/-- `Br.map`; `f` binds the result as variable `0`. -/
def brMap (f : Expr (α :: Γ) β) (m : Expr Γ (brT α)) : Expr Γ (brT β) :=
  map m (.pair (fst v0) (.let_ (snd v0) f.weaken1))

/-- `Br.query`. -/
def query (p : Expr Γ mpolyT) : Expr Γ (brT .int) :=
  cons (.pair (cons (.pair p (.const ((true, false, false) : Cond))) nil) (.const (-1 : ℤ)))
    (cons (.pair (cons (.pair p (.const ((false, true, false) : Cond))) nil) (.const (0 : ℤ)))
      (cons (.pair (cons (.pair p (.const ((false, false, true) : Cond))) nil) (.const (1 : ℤ)))
        nil))

/-- `Br.mapM`; `f` binds the entry as variable `0`. -/
def brMapM (f : Expr (α :: Γ) (brT β)) (l : Expr Γ (.list α)) : Expr Γ (brT (.list β)) :=
  foldr l (brPure nil) (brBind v1 (brBind (.let_ v1 f.weaken1.weaken1.weaken1)
    (brPure (cons v0 v1))))

/-- `Br.iter n (fun _ => step) init`; `step` binds the state as variable `0`. -/
def brIter (n : Expr Γ .nat) (step : Expr (σ :: Γ) (brT σ)) (init : Expr Γ σ) :
    Expr Γ (brT σ) :=
  .natRec n (brPure init) (brBind v1 step.weaken1.weaken1)

section BrLemmas

variable (env : Env Γ)

/-- The program `brPure` evaluates to `Br.pure (a.eval env)`. -/
@[simp] theorem eval_brPure (a : Expr Γ α) : (brPure a).eval env = Br.pure (a.eval env) := rfl

/-- The program `brBind` evaluates to `Br.bind (m.eval env) fun a => f.eval (a, env)`. -/
@[simp] theorem eval_brBind (m : Expr Γ (brT α)) (f : Expr (α :: Γ) (brT β)) :
    (brBind m f).eval env = Br.bind (m.eval env) fun a => f.eval (a, env) := by
  simp [brBind, Br.bind]

/-- The program `brMap` evaluates to `Br.map (fun a => f.eval (a, env)) (m.eval env)`. -/
@[simp] theorem eval_brMap (f : Expr (α :: Γ) β) (m : Expr Γ (brT α)) :
    (brMap f m).eval env = Br.map (fun a => f.eval (a, env)) (m.eval env) := by
  simp [brMap, Br.map]

/-- The program `query` evaluates to `Br.query (p.eval env)`. -/
@[simp] theorem eval_query (p : Expr Γ mpolyT) : (query p).eval env = Br.query (p.eval env) := rfl

/-- The program `brMapM` evaluates to `Br.mapM (fun a => f.eval (a, env)) (l.eval env)`. -/
@[simp] theorem eval_brMapM (f : Expr (α :: Γ) (brT β)) (l : Expr Γ (.list α)) :
    (brMapM f l).eval env = Br.mapM (fun a => f.eval (a, env)) (l.eval env) := by
  simp [brMapM, Br.mapM]

/-- The program `brIter` evaluates to `Br.iter (n.eval env) (fun _ s => step.eval (s, env))
    (init.eval env)`. -/
@[simp] theorem eval_brIter (n : Expr Γ .nat) (step : Expr (σ :: Γ) (brT σ)) (init : Expr Γ σ) :
    (brIter n step init).eval env = Br.iter (n.eval env) (fun _ s => step.eval (s, env))
      (init.eval env) := by
  simp [brIter, Br.iter]

end BrLemmas

end SymPlGH.Decision.RealTest.Prog
