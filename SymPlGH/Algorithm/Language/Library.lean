module

public import SymPlGH.Algorithm.Language.Computability
public import SymPlGH.Algorithm.Language.IntPrimrec

/-!
# Standard library of the embedded language

Reusable infrastructure for writing programs: named variables,
the primitive operations on naturals, integers, booleans, pairs, options and
lists, and derived combinators (`all`, `forallLt`, `sumZ`, `map`, bounded
search).  Each item has one `eval` lemma for correctness proofs; none needs
a computability lemma, because the primitives carry their `Primrec` proofs
and `Expr.primrec_eval` covers every composite.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Language

open SymPlGH.Decision (intAdd_primrec intMul_primrec intNatCast_primrec)

namespace Expr

variable {Γ : List Ty} {α β σ τ : Ty}

/-! ### Variables -/

/-- Variable `0`. -/
abbrev v0 {Γ : List Ty} {τ : Ty} : Expr (τ :: Γ) τ := .var .here
/-- Variable `1`. -/
abbrev v1 {Γ : List Ty} {a τ : Ty} : Expr (a :: τ :: Γ) τ := .var (.there .here)
/-- Variable `2`. -/
abbrev v2 {Γ : List Ty} {a b τ : Ty} : Expr (a :: b :: τ :: Γ) τ :=
  .var (.there (.there .here))
/-- Variable `3`. -/
abbrev v3 {Γ : List Ty} {a b c τ : Ty} : Expr (a :: b :: c :: τ :: Γ) τ :=
  .var (.there (.there (.there .here)))

/-! ### Primitives -/

/-- A binary primitive recursive primitive. -/
def prim₂ (f : α.denote → β.denote → τ.denote) (hf : Primrec₂ f) (a : Expr Γ α)
    (b : Expr Γ β) : Expr Γ τ :=
  .prim (σ := .prod α β) (fun p => f p.1 p.2) hf (.pair a b)

/-- A binary primitive recursive operation evaluates to the function applied to the values of its
    arguments. -/
@[simp] theorem eval_prim₂ (f : α.denote → β.denote → τ.denote) (hf : Primrec₂ f)
    (a : Expr Γ α) (b : Expr Γ β) (env : Env Γ) :
    (prim₂ f hf a b).eval env = f (a.eval env) (b.eval env) := rfl

/-- A binary primitive applied to two expressions is primitive exactly when both arguments are. -/
@[simp] theorem isPrim_prim₂ (f : α.denote → β.denote → τ.denote) (hf : Primrec₂ f)
    (a : Expr Γ α) (b : Expr Γ β) : (prim₂ f hf a b).isPrim = (a.isPrim && b.isPrim) := rfl

/-- First projection. -/
def fst (a : Expr Γ (.prod α β)) : Expr Γ α := .prim Prod.fst Primrec.fst a
/-- Second projection. -/
def snd (a : Expr Γ (.prod α β)) : Expr Γ β := .prim Prod.snd Primrec.snd a

/-- Natural addition. -/
def natAdd : Expr Γ .nat → Expr Γ .nat → Expr Γ .nat := prim₂ (α := .nat) (β := .nat)
  (τ := .nat) (· + ·) Primrec.nat_add
/-- Truncated natural subtraction. -/
def natSub : Expr Γ .nat → Expr Γ .nat → Expr Γ .nat := prim₂ (α := .nat) (β := .nat)
  (τ := .nat) (· - ·) Primrec.nat_sub
/-- Natural multiplication. -/
def natMul : Expr Γ .nat → Expr Γ .nat → Expr Γ .nat := prim₂ (α := .nat) (β := .nat)
  (τ := .nat) (· * ·) Primrec.nat_mul
/-- Natural strict order test. -/
def natLt : Expr Γ .nat → Expr Γ .nat → Expr Γ .bool := prim₂ (α := .nat) (β := .nat)
  (τ := .bool) (fun a b : ℕ => decide (a < b)) Primrec.nat_lt.decide
/-- Natural equality test. -/
def natEq : Expr Γ .nat → Expr Γ .nat → Expr Γ .bool := prim₂ (α := .nat) (β := .nat)
  (τ := .bool) (fun a b : ℕ => decide (a = b)) Primrec.eq.decide
/-- Integer addition. -/
def intAdd : Expr Γ .int → Expr Γ .int → Expr Γ .int := prim₂ (α := .int) (β := .int)
  (τ := .int) (· + ·) intAdd_primrec
/-- Integer multiplication. -/
def intMul : Expr Γ .int → Expr Γ .int → Expr Γ .int := prim₂ (α := .int) (β := .int)
  (τ := .int) (· * ·) intMul_primrec
/-- Integer subtraction. -/
def intSub : Expr Γ .int → Expr Γ .int → Expr Γ .int := prim₂ (α := .int) (β := .int)
  (τ := .int) (· - ·) intSub_primrec
/-- Integer equality test. -/
def intEq : Expr Γ .int → Expr Γ .int → Expr Γ .bool := prim₂ (α := .int) (β := .int)
  (τ := .bool) (fun a b : ℤ => decide (a = b)) Primrec.eq.decide
/-- Integer order test. -/
def intLe : Expr Γ .int → Expr Γ .int → Expr Γ .bool := prim₂ (α := .int) (β := .int)
  (τ := .bool) (fun a b : ℤ => decide (a ≤ b)) intLe_primrec
/-- The cast `ℕ → ℤ`. -/
def intOfNat (a : Expr Γ .nat) : Expr Γ .int :=
  .prim (σ := .nat) (τ := .int) (fun n : ℕ => (n : ℤ)) intNatCast_primrec a
/-- Boolean conjunction. -/
def and : Expr Γ .bool → Expr Γ .bool → Expr Γ .bool := prim₂ (α := .bool) (β := .bool)
  (τ := .bool) (· && ·) Primrec.and
/-- Boolean disjunction. -/
def or : Expr Γ .bool → Expr Γ .bool → Expr Γ .bool := prim₂ (α := .bool) (β := .bool)
  (τ := .bool) (· || ·) Primrec.or
/-- Boolean negation. -/
def not (a : Expr Γ .bool) : Expr Γ .bool := .prim (σ := .bool) (τ := .bool) (!·) Primrec.not a
/-- List length. -/
def length (l : Expr Γ (.list α)) : Expr Γ .nat :=
  .prim (σ := .list α) (τ := .nat) List.length Primrec.list_length l
/-- `List.range`. -/
def range (n : Expr Γ .nat) : Expr Γ (.list .nat) :=
  .prim (σ := .nat) (τ := .list .nat) List.range Primrec.list_range n
/-- Indexing with a default. -/
def getD (l : Expr Γ (.list α)) (i : Expr Γ .nat) (d : α.denote) : Expr Γ α :=
  prim₂ (α := .list α) (β := .nat) (τ := α) (fun l n => List.getD l n d)
    (Primrec.list_getD d) l i
/-- Cons. -/
def cons : Expr Γ α → Expr Γ (.list α) → Expr Γ (.list α) :=
  prim₂ (α := α) (β := .list α) (τ := .list α) List.cons Primrec.list_cons
/-- Append one element at the end. -/
def concat : Expr Γ (.list α) → Expr Γ α → Expr Γ (.list α) :=
  prim₂ (α := .list α) (β := α) (τ := .list α) (fun l a => l ++ [a]) Primrec.list_concat
/-- `some`. -/
def some (a : Expr Γ α) : Expr Γ (.option α) :=
  .prim (σ := α) (τ := .option α) Option.some Primrec.option_some a

section Lemmas

variable (env : Env Γ)

/-- The variable `v0` evaluates to the first entry of the environment. -/
@[simp] theorem eval_v0 (e : Env (τ :: Γ)) : (v0 : Expr (τ :: Γ) τ).eval e = e.1 := rfl
/-- The variable `v1` evaluates to the second entry of the environment. -/
@[simp] theorem eval_v1 (e : Env (α :: τ :: Γ)) :
    (v1 : Expr (α :: τ :: Γ) τ).eval e = e.2.1 := rfl
/-- The variable `v2` evaluates to the third entry of the environment. -/
@[simp] theorem eval_v2 (e : Env (α :: β :: τ :: Γ)) :
    (v2 : Expr (α :: β :: τ :: Γ) τ).eval e = e.2.2.1 := rfl
/-- The variable `v3` evaluates to the fourth entry of the environment. -/
@[simp] theorem eval_v3 {γ : Ty} (e : Env (α :: β :: γ :: τ :: Γ)) :
    (v3 : Expr (α :: β :: γ :: τ :: Γ) τ).eval e = e.2.2.2.1 := rfl
/-- A constant evaluates to itself. -/
@[simp] theorem eval_const (v : τ.denote) : (Expr.const v : Expr Γ τ).eval env = v := rfl
/-- The first projection evaluates to the first component. -/
@[simp] theorem eval_fst (a : Expr Γ (.prod α β)) : (fst a).eval env = (a.eval env).1 := rfl
/-- The second projection evaluates to the second component. -/
@[simp] theorem eval_snd (a : Expr Γ (.prod α β)) : (snd a).eval env = (a.eval env).2 := rfl
/-- Natural addition evaluates to the sum. -/
@[simp] theorem eval_natAdd (a b : Expr Γ .nat) :
    (natAdd a b).eval env = (a.eval env : ℕ) + b.eval env := rfl
/-- Natural subtraction evaluates to truncated subtraction. -/
@[simp] theorem eval_natSub (a b : Expr Γ .nat) :
    (natSub a b).eval env = (a.eval env : ℕ) - b.eval env := rfl
/-- Natural multiplication evaluates to the product. -/
@[simp] theorem eval_natMul (a b : Expr Γ .nat) :
    (natMul a b).eval env = (a.eval env : ℕ) * b.eval env := rfl
/-- The comparison `natLt` evaluates to the truth value of `<`. -/
@[simp] theorem eval_natLt (a b : Expr Γ .nat) :
    (natLt a b).eval env = decide ((a.eval env : ℕ) < b.eval env) := rfl
/-- The comparison `natEq` evaluates to the truth value of equality of naturals. -/
@[simp] theorem eval_natEq (a b : Expr Γ .nat) :
    (natEq a b).eval env = decide ((a.eval env : ℕ) = b.eval env) := rfl
/-- Integer addition evaluates to the sum of the values. -/
@[simp] theorem eval_intAdd (a b : Expr Γ .int) :
    (intAdd a b).eval env = (a.eval env : ℤ) + b.eval env := rfl
/-- Integer multiplication evaluates to the product of the values. -/
@[simp] theorem eval_intMul (a b : Expr Γ .int) :
    (intMul a b).eval env = (a.eval env : ℤ) * b.eval env := rfl
/-- The integer subtraction expression evaluates to the difference of the values. -/
@[simp] theorem eval_intSub (a b : Expr Γ .int) :
    (intSub a b).eval env = (a.eval env : ℤ) - b.eval env := rfl
/-- The comparison `intEq` evaluates to the truth value of equality of integers. -/
@[simp] theorem eval_intEq (a b : Expr Γ .int) :
    (intEq a b).eval env = decide ((a.eval env : ℤ) = b.eval env) := rfl
/-- The comparison `intLe` evaluates to the truth value of `≤` on integers. -/
@[simp] theorem eval_intLe (a b : Expr Γ .int) :
    (intLe a b).eval env = decide ((a.eval env : ℤ) ≤ b.eval env) := rfl
/-- The integer cast of a natural number expression evaluates to the cast of its value. -/
@[simp] theorem eval_intOfNat (a : Expr Γ .nat) :
    (intOfNat a).eval env = ((a.eval env : ℕ) : ℤ) := rfl
/-- Conjunction evaluates to Boolean and. -/
@[simp] theorem eval_and (a b : Expr Γ .bool) :
    (and a b).eval env = (a.eval env && b.eval env) := rfl
/-- Disjunction evaluates to Boolean or. -/
@[simp] theorem eval_or (a b : Expr Γ .bool) :
    (or a b).eval env = (a.eval env || b.eval env) := rfl
/-- Negation evaluates to Boolean not. -/
@[simp] theorem eval_not (a : Expr Γ .bool) : (not a).eval env = !a.eval env := rfl
/-- The length operation evaluates to the list length. -/
@[simp] theorem eval_length (l : Expr Γ (.list α)) :
    (length l).eval env = (l.eval env : List α.denote).length := rfl
/-- The range operation evaluates to `List.range`. -/
@[simp] theorem eval_range (n : Expr Γ .nat) :
    (range n).eval env = List.range (n.eval env) := rfl
/-- The indexed read with default evaluates to `List.getD`. -/
@[simp] theorem eval_getD (l : Expr Γ (.list α)) (i : Expr Γ .nat) (d : α.denote) :
    (getD l i d).eval env = (l.eval env : List α.denote).getD (i.eval env) d := rfl
/-- The cons operation evaluates to list cons. -/
@[simp] theorem eval_cons (a : Expr Γ α) (l : Expr Γ (.list α)) :
    (cons a l).eval env = (a.eval env :: l.eval env : List α.denote) := rfl
/-- The concat operation appends one element at the end. -/
@[simp] theorem eval_concat (l : Expr Γ (.list α)) (a : Expr Γ α) :
    (concat l a).eval env = (l.eval env ++ [a.eval env] : List α.denote) := rfl
/-- The `some` constructor evaluates to `Option.some`. -/
@[simp] theorem eval_some (a : Expr Γ α) :
    (some a).eval env = (Option.some (a.eval env) : Option α.denote) := rfl
/-- Pairing evaluates to the pair of values. -/
@[simp] theorem eval_pair (a : Expr Γ α) (b : Expr Γ β) :
    (Expr.pair a b).eval env = (a.eval env, b.eval env) := rfl
/-- A let binding evaluates its body with the bound value pushed onto the environment. -/
@[simp] theorem eval_let (a : Expr Γ α) (b : Expr (α :: Γ) β) :
    (Expr.let_ a b).eval env = b.eval (a.eval env, env) := rfl
/-- A conditional evaluates the branch selected by its condition. -/
@[simp] theorem eval_cond (c : Expr Γ .bool) (t e : Expr Γ τ) :
    (Expr.cond c t e).eval env = bif c.eval env then t.eval env else e.eval env := rfl
/-- A fold evaluates to the left fold of the body over the list. -/
@[simp] theorem eval_fold (l : Expr Γ (.list σ)) (z : Expr Γ τ) (s : Expr (σ :: τ :: Γ) τ) :
    (Expr.fold l z s).eval env =
      (l.eval env : List σ.denote).foldl (fun acc x => s.eval (x, acc, env)) (z.eval env) :=
  rfl
/-- Case analysis on an option evaluates the matching branch. -/
@[simp] theorem eval_optCase (o : Expr Γ (.option σ)) (n : Expr Γ τ) (s : Expr (σ :: Γ) τ) :
    (Expr.optCase o n s).eval env =
      Option.casesOn (motive := fun _ => τ.denote) (o.eval env : Option σ.denote)
        (n.eval env) fun x => s.eval (x, env) := rfl
/-- Natural recursion evaluates to `Nat.rec` with the given base and step. -/
@[simp] theorem eval_natRec (n : Expr Γ .nat) (z : Expr Γ τ) (s : Expr (.nat :: τ :: Γ) τ) :
    (Expr.natRec n z s).eval env =
      Nat.rec (motive := fun _ => τ.denote) (z.eval env)
        (fun i acc => s.eval (i, acc, env)) (n.eval env : ℕ) := rfl

end Lemmas

/-! ### Derived combinators -/

/-- `l.all p`. -/
def all (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) : Expr Γ .bool :=
  .fold l (.const true) (and v1 p.weaken1)

/-- `(List.range n).all p`: a bounded universal quantifier. -/
def forallLt (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) : Expr Γ .bool :=
  all (range n) p

/-- The integer sum `∑ x ∈ l, f x` as a left fold from `0`. -/
def sumZ (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) .int) : Expr Γ .int :=
  .fold l (.const (0 : ℤ)) (intAdd v1 f.weaken1)

/-- `l.map f`. -/
def map (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) τ) : Expr Γ (.list τ) :=
  .fold l (.const ([] : List τ.denote)) (concat v1 f.weaken1)

/-- Bounded search: the least `i < n` with `p i`, if any. -/
def findLt (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) : Expr Γ (.option .nat) :=
  .natRec n (.const (none : Option ℕ))
    (.optCase v1 (.cond p.weaken1 (some v0) (.const none)) (some v0))

/-- Folding conjunction over a list is the conjunction of the initial value and `all`. -/
theorem foldl_and {γ : Type} (q : γ → Bool) (b : Bool) (l : List γ) :
    l.foldl (fun acc x => acc && q x) b = (b && l.all q) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

/-- Folding `acc ↦ acc ++ [f x]` over a list appends the image of the list. -/
theorem foldl_concat {γ δ : Type} (f : γ → δ) (acc : List δ) (l : List γ) :
    l.foldl (fun acc x => acc ++ [f x]) acc = acc ++ l.map f := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The `all` operation evaluates to `List.all` with the predicate. -/
@[simp] theorem eval_all (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) (env : Env Γ) :
    (all l p).eval env = (l.eval env : List σ.denote).all fun x => p.eval (x, env) := by
  simp [all, foldl_and]

/-- The bounded universal quantifier evaluates to whether the predicate holds below `n`. -/
@[simp] theorem eval_forallLt (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) (env : Env Γ) :
    (forallLt n p).eval env = (List.range (n.eval env)).all fun i => p.eval (i, env) := by
  simp [forallLt]

/-- The integer sum expression evaluates to the sum of the summand over the list. -/
@[simp] theorem eval_sumZ (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) .int) (env : Env Γ) :
    (sumZ l f).eval env =
      (l.eval env : List σ.denote).foldl (fun acc x => acc + f.eval (x, env)) 0 := by
  simp [sumZ]

/-- The `map` operation evaluates to `List.map` with the function. -/
@[simp] theorem eval_map (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) τ) (env : Env Γ) :
    (map l f).eval env = (l.eval env : List σ.denote).map fun x => f.eval (x, env) := by
  simp only [map, eval_fold, eval_concat, eval_v1, eval_weaken1, eval_const]
  rw [foldl_concat]
  rfl

/-- The bounded search evaluates to the least index below `n` satisfying the predicate. -/
theorem eval_findLt (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) (env : Env Γ) :
    (findLt n p).eval env =
      Nat.rec (motive := fun _ => Option ℕ) none
        (fun i acc => Option.casesOn acc (bif p.eval (i, env) then Option.some i else none)
          fun x => Option.some x) (n.eval env : ℕ) := by
  simp only [findLt, eval_natRec, eval_const]
  congr
  funext i acc
  cases acc <;> simp

end Expr

end SymPlGH.Algorithm.Language
