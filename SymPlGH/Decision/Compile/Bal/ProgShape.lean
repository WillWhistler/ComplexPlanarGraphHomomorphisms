module

public import SymPlGH.Decision.Compile.Bal.ProgBase
public import SymPlGH.Decision.Compile.Bal.Compile

/-!
# Programs for the data of a shape over a reference

See Theorem 45.2. Programs reading the fields of a shape (`shapeT`), its letter sizes
(`cdimE`, `cszE`), indices and unknown matrices (`mvarE`), each with its evaluation lemma.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile

variable {Γ : List Ty}

section Fields

variable (S : Expr Γ shapeT)

/-- The expression for the dimension list of a shape. -/
def dimsE : Expr Γ (.list .nat) := fst S
/-- The expression for the number of symmetric generators of a shape. -/
def nsymE : Expr Γ .nat := fst (snd S)
/-- The expression for the matrix slots of a shape. -/
def matsE : Expr Γ (.list slotT) := fst (snd (snd S))
/-- The expression for the swap lists of a shape. -/
def swapsE : Expr Γ (.list (.list .nat)) := fst (snd (snd (snd S)))
/-- The expression for the remainder passages of a shape. -/
def remPassE : Expr Γ (.list (.list .nat)) := fst (snd (snd (snd (snd S))))
/-- The expression for the bimodule maps of a shape. -/
def bmapsE : Expr Γ (.list bmT) := fst (snd (snd (snd (snd (snd S)))))
/-- The expression for the encoding blocks of a shape. -/
def eblocksE : Expr Γ (.list (.list (.list eblT))) := fst (snd (snd (snd (snd (snd (snd S))))))
/-- The expression for the symmetric generators of a shape. -/
def symGensE : Expr Γ (.list genT) := fst (snd (snd (snd (snd (snd (snd (snd S)))))))
/-- The expression for the concatenation generators of a shape. -/
def catGensE : Expr Γ (.list genT) := fst (snd (snd (snd (snd (snd (snd (snd (snd S))))))))
/-- The expression for the queries of a shape. -/
def queriesE : Expr Γ (.list queryT) := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd S)))))))))
/-- The expression for the extra entries of a shape. -/
def extraE : Expr Γ (.list extraT) := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd S))))))))))
/-- The expression for the reference dimension of a shape. -/
def kdimE : Expr Γ .nat := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd S)))))))))))
/-- The expression for the left action table of a shape. -/
def actLE : Expr Γ (.list (.list .nat)) :=
  fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd S))))))))))))
/-- The expression for the right action table of a shape. -/
def actRE : Expr Γ (.list (.list .nat)) :=
  snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd S))))))))))))

variable (env : Env Γ)

/-- The program `dimsE` evaluates to `Shape.dims (S.eval env)`. -/
@[simp] theorem eval_dimsE : (dimsE S).eval env = Shape.dims (S.eval env) := rfl
/-- The program `nsymE` evaluates to `Shape.nsym (S.eval env)`. -/
@[simp] theorem eval_nsymE : (nsymE S).eval env = Shape.nsym (S.eval env) := rfl
/-- The program `matsE` evaluates to `Shape.mats (S.eval env)`. -/
@[simp] theorem eval_matsE : (matsE S).eval env = Shape.mats (S.eval env) := rfl
/-- The program `swapsE` evaluates to `Shape.swaps (S.eval env)`. -/
@[simp] theorem eval_swapsE : (swapsE S).eval env = Shape.swaps (S.eval env) := rfl
/-- The program `remPassE` evaluates to `Shape.remPass (S.eval env)`. -/
@[simp] theorem eval_remPassE : (remPassE S).eval env = Shape.remPass (S.eval env) := rfl
/-- The program `bmapsE` evaluates to `Shape.bmaps (S.eval env)`. -/
@[simp] theorem eval_bmapsE : (bmapsE S).eval env = Shape.bmaps (S.eval env) := rfl
/-- The program `eblocksE` evaluates to `Shape.eblocks (S.eval env)`. -/
@[simp] theorem eval_eblocksE : (eblocksE S).eval env = Shape.eblocks (S.eval env) := rfl
/-- The program `symGensE` evaluates to `Shape.symGens (S.eval env)`. -/
@[simp] theorem eval_symGensE : (symGensE S).eval env = Shape.symGens (S.eval env) := rfl
/-- The program `catGensE` evaluates to `Shape.catGens (S.eval env)`. -/
@[simp] theorem eval_catGensE : (catGensE S).eval env = Shape.catGens (S.eval env) := rfl
/-- The program `queriesE` evaluates to `Shape.queries (S.eval env)`. -/
@[simp] theorem eval_queriesE : (queriesE S).eval env = Shape.queries (S.eval env) := rfl
/-- The program `extraE` evaluates to `Shape.extra (S.eval env)`. -/
@[simp] theorem eval_extraE : (extraE S).eval env = Shape.extra (S.eval env) := rfl
/-- The program `kdimE` evaluates to `Shape.kdim (S.eval env)`. -/
@[simp] theorem eval_kdimE : (kdimE S).eval env = Shape.kdim (S.eval env) := rfl
/-- The program `actLE` evaluates to `Shape.actL (S.eval env)`. -/
@[simp] theorem eval_actLE : (actLE S).eval env = Shape.actL (S.eval env) := rfl
/-- The program `actRE` evaluates to `Shape.actR (S.eval env)`. -/
@[simp] theorem eval_actRE : (actRE S).eval env = Shape.actR (S.eval env) := rfl

end Fields

variable (env : Env Γ) (S : Expr Γ shapeT)

/-- `Shape.dim`. -/
def dimE (g : Expr Γ .nat) : Expr Γ .nat := getD (dimsE S) g 0

/-- The program `dimE` evaluates to `Shape.dim (S.eval env) (g.eval env)`. -/
@[simp] theorem eval_dimE (g : Expr Γ .nat) : (dimE S g).eval env = Shape.dim (S.eval env) (g.eval env) := rfl

/-- `Shape.cdim`. -/
def cdimE (c : Expr Γ .nat) : Expr Γ .nat :=
  .cond (natEq c (.const 0)) (kdimE S) (dimE S (natSub c (.const 1)))

/-- The program `cdimE` evaluates to `Shape.cdim (S.eval env) (c.eval env)`. -/
@[simp] theorem eval_cdimE (c : Expr Γ .nat) :
    (cdimE S c).eval env = Shape.cdim (S.eval env) (c.eval env) := by
  by_cases h : c.eval env = 0 <;> simp [cdimE, Shape.cdim, h]

/-- `Shape.csz`. -/
def cszE (l : Expr Γ (.list .nat)) : Expr Γ .nat :=
  foldr l (.const 1) (natMul (cdimE S.weaken.weaken v0) v1)

/-- The size of a list of letters is the product of their dimensions. -/
theorem szL_foldr' (dim : ℕ → ℕ) (l : List ℕ) : szL dim l = l.foldr (fun a acc => dim a * acc) 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The program `cszE` evaluates to `Shape.csz (S.eval env) (l.eval env)`. -/
@[simp] theorem eval_cszE (l : Expr Γ (.list .nat)) :
    (cszE S l).eval env = Shape.csz (S.eval env) (l.eval env) := by
  simp [cszE, Shape.csz, szL_foldr']

/-- `Shape.nrem`. -/
def nremE : Expr Γ .nat := natSub (length (dimsE S)) (nsymE S)

/-- The program `nremE` evaluates to `Shape.nrem (S.eval env)`. -/
@[simp] theorem eval_nremE : (nremE S).eval env = Shape.nrem (S.eval env) := rfl

/-- `Shape.rows`, `Shape.cols`. -/
def rowsE (k : Expr Γ .nat) : Expr Γ .nat := fst (getD (matsE S) k (0, 0, none))
/-- The expression for the column count of the `k`-th matrix slot. -/
def colsE (k : Expr Γ .nat) : Expr Γ .nat := fst (snd (getD (matsE S) k (0, 0, none)))

/-- The program `rowsE` evaluates to `Shape.rows (S.eval env) (k.eval env)`. -/
@[simp] theorem eval_rowsE (k : Expr Γ .nat) : (rowsE S k).eval env = Shape.rows (S.eval env) (k.eval env) := rfl
/-- The program `colsE` evaluates to `Shape.cols (S.eval env) (k.eval env)`. -/
@[simp] theorem eval_colsE (k : Expr Γ .nat) : (colsE S k).eval env = Shape.cols (S.eval env) (k.eval env) := rfl

/-- Indices of the swaps, passages and actions. -/
def swapIdxE (a b : Expr Γ .nat) : Expr Γ .nat := getD (getD (swapsE S) a []) b 0
/-- The expression for the `l`-th index of the `a`-th remainder passage. -/
def passIdxE (a l : Expr Γ .nat) : Expr Γ .nat := getD (getD (remPassE S) a []) l 0
/-- The expression for the `i`-th entry of the left action at `c`. -/
def actLIdxE (c i : Expr Γ .nat) : Expr Γ .nat := getD (getD (actLE S) c []) i 0
/-- The expression for the `i`-th entry of the right action at `c`. -/
def actRIdxE (c i : Expr Γ .nat) : Expr Γ .nat := getD (getD (actRE S) c []) i 0

/-- The program `swapIdxE` evaluates to `Shape.swapIdx (S.eval env) (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_swapIdxE (a b : Expr Γ .nat) :
    (swapIdxE S a b).eval env = Shape.swapIdx (S.eval env) (a.eval env) (b.eval env) := rfl
/-- The program `passIdxE` evaluates to `Shape.passIdx (S.eval env) (a.eval env) (l.eval env)`. -/
@[simp] theorem eval_passIdxE (a l : Expr Γ .nat) :
    (passIdxE S a l).eval env = Shape.passIdx (S.eval env) (a.eval env) (l.eval env) := rfl
/-- The program `actLIdxE` evaluates to `Shape.actLIdx (S.eval env) (c.eval env) (i.eval env)`. -/
@[simp] theorem eval_actLIdxE (c i : Expr Γ .nat) :
    (actLIdxE S c i).eval env = Shape.actLIdx (S.eval env) (c.eval env) (i.eval env) := rfl
/-- The program `actRIdxE` evaluates to `Shape.actRIdx (S.eval env) (c.eval env) (i.eval env)`. -/
@[simp] theorem eval_actRIdxE (c i : Expr Γ .nat) :
    (actRIdxE S c i).eval env = Shape.actRIdx (S.eval env) (c.eval env) (i.eval env) := rfl

/-- `Nat.pair`. -/
def npairE (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) Nat.pair Primrec₂.natPair a b

/-- The program `npairE` evaluates to `Nat.pair (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_npairE (a b : Expr Γ .nat) :
    (npairE a b).eval env = Nat.pair (a.eval env) (b.eval env) := rfl

/-- `Shape.mvar`. -/
def mvarE (k : Expr Γ .nat) : Expr Γ smT :=
  tabE (rowsE S k) (colsE S k) (cpVar (npairE k.weaken.weaken (npairE v1 v0)))

/-- The program `mvarE` evaluates to `Shape.mvar (S.eval env) (k.eval env)`. -/
@[simp] theorem eval_mvarE (k : Expr Γ .nat) :
    (mvarE S k).eval env = Shape.mvar (S.eval env) (k.eval env) := by
  simp [mvarE, Shape.mvar]

end SymPlGH.Decision.Compile.Bal.Prog
