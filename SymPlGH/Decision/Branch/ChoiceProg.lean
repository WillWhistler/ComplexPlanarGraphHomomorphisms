module

public import SymPlGH.Decision.Branch.Choice
public import SymPlGH.Decision.Run.SpecProg
public import SymPlGH.Decision.Run.SheetProg

/-!
# The branch tests are computable

Lemma 45.1. The tests `orderOneB` and `oddB` of a code are
programs of the embedded language (`orderOneB_computable`,
`oddB_computable`). A shore of a code is the code with a flag (`entryT`):
the rows, or the columns read as rows.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog

/-- The entries of one shore: the rows (`false`) or the columns read as rows (`true`). -/
def entryT (c : SheetCode) (t : Bool) (x y : ℕ) : NumC :=
  bif t then c.entry y x else c.entry x y

/-- The row shore of a code reads the entries of the code. -/
theorem entryT_false (c : SheetCode) : entryT c false = c.entry := rfl

/-- The column shore of a code reads its column entries. -/
theorem entryT_true (c : SheetCode) : entryT c true = colEntry c := rfl

namespace Prog

variable {Γ : List Ty}

/-- `SheetCode.entry`. -/
def entE (c : Expr Γ sheetT) (i j : Expr Γ .nat) : Expr Γ numT :=
  getD (getD (snd (snd (snd c))) i []) j (CP.int 0, CP.int 1)

/-- The program `entE` evaluates to the entry of the code at the given indices. -/
@[simp] theorem eval_entE (env : Env Γ) (c : Expr Γ sheetT) (i j : Expr Γ .nat) :
    (entE c i j).eval env = SheetCode.entry (c.eval env) (i.eval env) (j.eval env) := rfl

/-- `entryT`. -/
def entTE (c : Expr Γ sheetT) (t : Expr Γ .bool) (i j : Expr Γ .nat) : Expr Γ numT :=
  .cond t (entE c j i) (entE c i j)

/-- The program `entTE` evaluates to `entryT (c.eval env) (t.eval env) (i.eval env) (j.eval env)`. -/
@[simp] theorem eval_entTE (env : Env Γ) (c : Expr Γ sheetT) (t : Expr Γ .bool)
    (i j : Expr Γ .nat) :
    (entTE c t i j).eval env = entryT (c.eval env) (t.eval env) (i.eval env) (j.eval env) := by
  simp [entTE, entryT]

/-- The input of the twin test: code, shore, size of the other shore, two colours. -/
abbrev sameInT : Ty := .prod sheetT (.prod .bool (.prod .nat (.prod .nat .nat)))

/-- The twin test. -/
def sameP : Expr [sameInT] .bool :=
  decideAtE (varsE (fst v0))
    (flatMap (range (fst (snd (snd v0))))
      (eqAtomsE
        (numMul (entTE (fst v1) (fst (snd v1)) (fst (snd (snd (snd v1)))) v0)
          (entTE (fst v1) (fst (snd v1)) (snd (snd (snd (snd v1)))) (.const 0)))
        (numMul (entTE (fst v1) (fst (snd v1)) (snd (snd (snd (snd v1)))) v0)
          (entTE (fst v1) (fst (snd v1)) (fst (snd (snd (snd v1)))) (.const 0)))))

/-- The program `sameP` evaluates to `sameB c.vars (entryT c t) k x x'`. -/
theorem eval_sameP (c : SheetCode) (t : Bool) (k x x' : ℕ) :
    sameP.eval ((c, t, k, x, x'), ()) = sameB c.vars (entryT c t) k x x' := by
  simp [sameP, sameB, sameAtoms, Spec.decideAt]

end Prog

open Prog in
/-- `sameB` is computable as a function of the tuple of its arguments. -/
theorem same_computable : Computable fun p : SheetCode × Bool × ℕ × ℕ × ℕ =>
    sameB p.1.vars (entryT p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed sameP rfl).of_eq fun _ => eval_sameP _ _ _ _ _

namespace Prog

variable {Γ : List Ty}

/-- The twin test inside a program. -/
def sameE (c : Expr Γ sheetT) (t : Expr Γ .bool) (k x x' : Expr Γ .nat) : Expr Γ .bool :=
  fn (σ := sameInT) _ same_computable (.pair c (.pair t (.pair k (.pair x x'))))

/-- The program `sameE` evaluates to `sameB` at the values of its arguments. -/
@[simp] theorem eval_sameE (env : Env Γ) (c : Expr Γ sheetT) (t : Expr Γ .bool)
    (k x x' : Expr Γ .nat) : (sameE c t k x x').eval env =
      sameB (SheetCode.vars (c.eval env)) (entryT (c.eval env) (t.eval env)) (k.eval env) (x.eval env)
        (x'.eval env) := by
  simp only [sameE, eval_fn, eval_pair]

/-- The input of the moment test: code, shore, sizes of the shore and of the other shore. -/
abbrev momInT : Ty := .prod sheetT (.prod .bool (.prod .nat .nat))

/-- The class sum `∑_{x ~ x₀} e x 0 ^ n` in context `n :: x₀ :: input`. -/
def classMomentE : Expr [.nat, .nat, momInT] numT :=
  foldr
    (map (filter (range (fst (snd (snd v2))))
        (sameE (fst v3) (fst (snd v3)) (snd (snd (snd v3))) v0 v2))
      (npowE (entTE (fst v3) (fst (snd v3)) v0 (.const 0)) v1))
    (.const (NumC.ofInt 0)) (numAdd v0 v1)

/-- The atoms of the moment test. -/
def momP : Expr [momInT] (.list atomT) :=
  flatMap (range (fst (snd (snd v0))))
    (flatMap (filter (range (natMul (.const 2) (fst (snd (snd v1)))))
        (natEq (natMod v0 (.const 2)) (.const 1)))
      (zeroAtomsE (fst classMomentE)))

/-- The program `momP` evaluates to `oddMomentAtoms c.vars (entryT c t) m k`. -/
theorem eval_momP (c : SheetCode) (t : Bool) (m k : ℕ) :
    momP.eval ((c, t, m, k), ()) = oddMomentAtoms c.vars (entryT c t) m k := by
  simp [momP, classMomentE, oddMomentAtoms, classMoment, sumC, List.foldr_map]
  rfl

end Prog

open Prog in
/-- `oddMomentAtoms` is computable as a function of the tuple of its arguments. -/
theorem momentAtoms_computable : Computable fun p : SheetCode × Bool × ℕ × ℕ =>
    oddMomentAtoms p.1.vars (entryT p.1 p.2.1) p.2.2.1 p.2.2.2 :=
  (computable_closed momP rfl).of_eq fun _ => eval_momP _ _ _ _

namespace Prog

variable {Γ : List Ty}

/-- The rows of a code. -/
def rowsCE (c : Expr Γ sheetT) : Expr Γ .nat := fst (fst (snd c))

/-- The columns of a code. -/
def colsCE (c : Expr Γ sheetT) : Expr Γ .nat := snd (fst (snd c))

/-- The moment test inside a program. -/
def vanE (c : Expr Γ sheetT) (t : Expr Γ .bool) (m k : Expr Γ .nat) : Expr Γ .bool :=
  decideAtE (varsE c) (fn (σ := momInT) _ momentAtoms_computable (.pair c (.pair t (.pair m k))))

/-- The program `vanE` evaluates to `oddVanishB` at the values of its arguments. -/
@[simp] theorem eval_vanE (env : Env Γ) (c : Expr Γ sheetT) (t : Expr Γ .bool)
    (m k : Expr Γ .nat) : (vanE c t m k).eval env =
      oddVanishB (SheetCode.vars (c.eval env)) (entryT (c.eval env) (t.eval env)) (m.eval env) (k.eval env) := by
  simp [vanE, oddVanishB, Spec.decideAt]

/-- `orderOneB`. -/
def orderOneP : Expr [sheetT] .bool :=
  all (range (rowsCE v0)) (sameE v1 (.const false) (colsCE v1) v0 (.const 0))

/-- `oddB`. -/
def oddP : Expr [sheetT] .bool :=
  .cond (fst v0) (not (vanE v0 (.const false) (rowsCE v0) (colsCE v0)))
    (not (and (vanE v0 (.const false) (rowsCE v0) (colsCE v0))
      (vanE v0 (.const true) (colsCE v0) (rowsCE v0))))

end Prog

open Prog in
/-- **`orderOneB` is computable.** -/
theorem orderOneB_computable : Computable orderOneB :=
  (computable_closed orderOneP rfl).of_eq fun c => by
    simp [orderOneP, orderOneB, oneClassB, rowsCE, colsCE, SheetCode.rows, SheetCode.cols,
      entryT_false]

open Prog in
/-- **`oddB` is computable.** -/
theorem oddB_computable : Computable oddB :=
  (computable_closed oddP rfl).of_eq fun c => by
    simp only [oddP, eval_cond, eval_fst, eval_v0, eval_not, eval_and, eval_vanE, eval_const,
      rowsCE, colsCE, eval_snd, entryT_false, entryT_true, oddB, SheetCode.ordinary,
      SheetCode.rows, SheetCode.cols]
    rcases c with ⟨b, rest⟩
    cases b <;> rfl

end SymPlGH.Decision.Branch
