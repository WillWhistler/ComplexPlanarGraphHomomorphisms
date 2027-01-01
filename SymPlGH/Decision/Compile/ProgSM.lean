module

public import SymPlGH.Decision.Compile.Symbolic
public import SymPlGH.Decision.Compile.ListMat
public import SymPlGH.Decision.Run.EmbeddingSearch
public import SymPlGH.Decision.Run.Support

/-!
# Programs for symbolic matrices

Theorem 45.2: the finite sentence is computed from the shape.
Programs of the embedded language (`SymPlGH.Algorithm.Language`) computing
the symbolic matrix operations: entries (`getEE`), tabulation (`tabE`), sums
(`sumCPE`), products, Kronecker products, adjoints, identities, sums, scalar
multiples, boxes, shifts (`mulSE`, ...) and the equality atoms (`eqSE`), each
with its evaluation lemma.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog

/-- Symbolic matrices. -/
abbrev smT : Ty := .list (.list cpT)

example : smT.denote = SM := rfl

variable {Γ : List Ty}

/-- The program applying a computable function evaluates to the function at the value of its
    argument. -/
@[simp] theorem eval_compE {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Computable f) (a : Expr Γ σ)
    (env : Env Γ) : (Expr.comp f hf a).eval env = f (a.eval env) := rfl

/-- `getE`. -/
def getEE (M : Expr Γ smT) (i j : Expr Γ .nat) : Expr Γ cpT := getD (getD M i []) j (CP.int 0)

/-- The program `getEE` evaluates to `getE (M.eval env) (i.eval env) (j.eval env)`. -/
@[simp] theorem eval_getEE (env : Env Γ) (M : Expr Γ smT) (i j : Expr Γ .nat) :
    (getEE M i j).eval env = getE (M.eval env) (i.eval env) (j.eval env) := rfl

/-- `tab r c f`; the body sees the column (variable `0`) and the row (variable `1`). -/
def tabE (r c : Expr Γ .nat) (f : Expr (.nat :: .nat :: Γ) cpT) : Expr Γ smT :=
  map (range r) (map (range c.weaken) f)

/-- The program `tabE` evaluates to `tab (r.eval env) (c.eval env) (fun i j => f.eval (j, i,
    env))`. -/
@[simp] theorem eval_tabE (env : Env Γ) (r c : Expr Γ .nat) (f : Expr (.nat :: .nat :: Γ) cpT) :
    (tabE r c f).eval env = tab (r.eval env) (c.eval env) (fun i j => f.eval (j, i, env)) := by
  simp [tabE, tab]

/-- `sumCP`. -/
def sumCPE (l : Expr Γ (.list cpT)) : Expr Γ cpT := foldr l (.const (CP.int 0)) (cpAdd v0 v1)

/-- The program `sumCPE` evaluates to `sumCP (l.eval env)`. -/
@[simp] theorem eval_sumCPE (env : Env Γ) (l : Expr Γ (.list cpT)) :
    (sumCPE l).eval env = sumCP (l.eval env) := by
  simp [sumCPE, sumCP]

/-- Natural remainder. -/
def natModE (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) (· % ·) Primrec.nat_mod a b

/-- The program `natModE` evaluates to `a.eval env % b.eval env`. -/
@[simp] theorem eval_natModE (env : Env Γ) (a b : Expr Γ .nat) :
    (natModE a b).eval env = a.eval env % b.eval env := rfl

/-- The arguments of a product: sizes `r, n, c` and two matrices. -/
abbrev mulArgT : Ty := .prod .nat (.prod .nat (.prod .nat (.prod smT smT)))

/-- `mulS`. -/
def mulSP : Expr [mulArgT] smT :=
  tabE (fst v0) (fst (snd (snd v0)))
    (sumCPE (map (range (fst (snd v2)))
      (cpMul (getEE (fst (snd (snd (snd v3)))) v2 v0) (getEE (snd (snd (snd (snd v3)))) v0 v1))))

/-- The program `mulSP` evaluates to `mulS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2`. -/
theorem eval_mulSP (x : mulArgT.denote) :
    mulSP.eval (x, ()) = mulS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  simp [mulSP, mulS]

/-- `mulS` is computable as a function of the tuple of its arguments. -/
theorem mulSP_computable :
    Computable fun x : mulArgT.denote => mulS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (computable_closed mulSP rfl).of_eq eval_mulSP

/-- `mulS` in a program. -/
def mulSE (r n c : Expr Γ .nat) (A B : Expr Γ smT) : Expr Γ smT :=
  .comp (σ := mulArgT) (τ := smT) (fun x => mulS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) mulSP_computable
    (.pair r (.pair n (.pair c (.pair A B))))

/-- The program `mulSE` evaluates to `mulS (r.eval env) (n.eval env) (c.eval env) (A.eval env)
    (B.eval env)`. -/
@[simp] theorem eval_mulSE (env : Env Γ) (r n c : Expr Γ .nat) (A B : Expr Γ smT) :
    (mulSE r n c A B).eval env = mulS (r.eval env) (n.eval env) (c.eval env) (A.eval env) (B.eval env) := rfl

/-- The arguments of a Kronecker product. -/
abbrev kronArgT : Ty := .prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod smT smT))))

/-- `kronS`. -/
def kronSP : Expr [kronArgT] smT :=
  tabE (natMul (fst v0) (fst (snd (snd v0)))) (natMul (fst (snd v0)) (fst (snd (snd (snd v0)))))
    (cpMul (getEE (fst (snd (snd (snd (snd v2))))) (natDiv v1 (fst (snd (snd v2))))
        (natDiv v0 (fst (snd (snd (snd v2))))))
      (getEE (snd (snd (snd (snd (snd v2))))) (natModE v1 (fst (snd (snd v2))))
        (natModE v0 (fst (snd (snd (snd v2)))))))

/-- The program `kronSP` evaluates to `kronS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2`. -/
theorem eval_kronSP (x : kronArgT.denote) :
    kronSP.eval (x, ()) = kronS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  simp [kronSP, kronS]

/-- `kronS` is computable as a function of the tuple of its arguments. -/
theorem kronSP_computable :
    Computable fun x : kronArgT.denote => kronS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (computable_closed kronSP rfl).of_eq eval_kronSP

/-- `kronS` in a program. -/
def kronSE (r₁ c₁ r₂ c₂ : Expr Γ .nat) (A B : Expr Γ smT) : Expr Γ smT :=
  .comp (σ := kronArgT) (τ := smT) (fun x => kronS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    kronSP_computable (.pair r₁ (.pair c₁ (.pair r₂ (.pair c₂ (.pair A B)))))

/-- The program `kronSE` evaluates to `kronS` at the values of its arguments. -/
@[simp] theorem eval_kronSE (env : Env Γ) (r₁ c₁ r₂ c₂ : Expr Γ .nat) (A B : Expr Γ smT) :
    (kronSE r₁ c₁ r₂ c₂ A B).eval env =
      kronS (r₁.eval env) (c₁.eval env) (r₂.eval env) (c₂.eval env) (A.eval env) (B.eval env) := rfl

/-- `adjS`. -/
def adjSE (r c : Expr Γ .nat) (A : Expr Γ smT) : Expr Γ smT :=
  tabE c r (cpConj (getEE A.weaken.weaken v0 v1))

/-- The program `adjSE` evaluates to `adjS (r.eval env) (c.eval env) (A.eval env)`. -/
@[simp] theorem eval_adjSE (env : Env Γ) (r c : Expr Γ .nat) (A : Expr Γ smT) :
    (adjSE r c A).eval env = adjS (r.eval env) (c.eval env) (A.eval env) := by
  simp [adjSE, adjS]

/-- `idS`. -/
def idSE (n : Expr Γ .nat) : Expr Γ smT :=
  tabE n n (.cond (natEq v1 v0) (.const (CP.int 1)) (.const (CP.int 0)))

/-- The program `idSE` evaluates to `idS (n.eval env)`. -/
@[simp] theorem eval_idSE (env : Env Γ) (n : Expr Γ .nat) : (idSE n).eval env = idS (n.eval env) := by
  simp only [idSE, idS, eval_tabE]
  congr 1; funext i j
  by_cases h : i = j <;> simp [h]

/-- `addS`. -/
def addSE (r c : Expr Γ .nat) (A B : Expr Γ smT) : Expr Γ smT :=
  tabE r c (cpAdd (getEE A.weaken.weaken v1 v0) (getEE B.weaken.weaken v1 v0))

/-- The program `addSE` evaluates to `addS (r.eval env) (c.eval env) (A.eval env) (B.eval env)`. -/
@[simp] theorem eval_addSE (env : Env Γ) (r c : Expr Γ .nat) (A B : Expr Γ smT) :
    (addSE r c A B).eval env = addS (r.eval env) (c.eval env) (A.eval env) (B.eval env) := by
  simp [addSE, addS]

/-- `scaleS`. -/
def scaleSE (r c : Expr Γ .nat) (a : Expr Γ cpT) (A : Expr Γ smT) : Expr Γ smT :=
  tabE r c (cpMul a.weaken.weaken (getEE A.weaken.weaken v1 v0))

/-- The program `scaleSE` evaluates to `scaleS (r.eval env) (c.eval env) (a.eval env) (A.eval
    env)`. -/
@[simp] theorem eval_scaleSE (env : Env Γ) (r c : Expr Γ .nat) (a : Expr Γ cpT) (A : Expr Γ smT) :
    (scaleSE r c a A).eval env = scaleS (r.eval env) (c.eval env) (a.eval env) (A.eval env) := by
  simp [scaleSE, scaleS]

/-- `boxS`. -/
def boxSE (r c : Expr Γ .nat) (A : Expr Γ smT) : Expr Γ smT :=
  tabE r c (getEE A.weaken.weaken v1 v0)

/-- The program `boxSE` evaluates to `boxS (r.eval env) (c.eval env) (A.eval env)`. -/
@[simp] theorem eval_boxSE (env : Env Γ) (r c : Expr Γ .nat) (A : Expr Γ smT) :
    (boxSE r c A).eval env = boxS (r.eval env) (c.eval env) (A.eval env) := by
  simp [boxSE, boxS]

/-- `MPoly.shift`. -/
def mpShiftE (k : Expr Γ .nat) (p : Expr Γ mpolyT) : Expr Γ mpolyT :=
  map p (.pair (fst v0) (append (replicate k.weaken (.const 0)) (snd v0)))

/-- The program `mpShiftE` evaluates to `Run.MPoly.shift (k.eval env) (p.eval env)`. -/
@[simp] theorem eval_mpShiftE (env : Env Γ) (k : Expr Γ .nat) (p : Expr Γ mpolyT) :
    (mpShiftE k p).eval env = Run.MPoly.shift (k.eval env) (p.eval env) := by
  simp [mpShiftE, Run.MPoly.shift]

/-- `CP.shift`. -/
def cpShiftE (k : Expr Γ .nat) (p : Expr Γ cpT) : Expr Γ cpT :=
  .pair (mpShiftE k (fst p)) (mpShiftE k (snd p))

/-- The program `cpShiftE` evaluates to `CP.shift (k.eval env) (p.eval env)`. -/
@[simp] theorem eval_cpShiftE (env : Env Γ) (k : Expr Γ .nat) (p : Expr Γ cpT) :
    (cpShiftE k p).eval env = CP.shift (k.eval env) (p.eval env) := by
  simp [cpShiftE, CP.shift]

/-- `shiftS`. -/
def shiftSE (r c k : Expr Γ .nat) (A : Expr Γ smT) : Expr Γ smT :=
  tabE r c (cpShiftE k.weaken.weaken (getEE A.weaken.weaken v1 v0))

/-- The program `shiftSE` evaluates to `shiftS (r.eval env) (c.eval env) (k.eval env) (A.eval
    env)`. -/
@[simp] theorem eval_shiftSE (env : Env Γ) (r c k : Expr Γ .nat) (A : Expr Γ smT) :
    (shiftSE r c k A).eval env = shiftS (r.eval env) (c.eval env) (k.eval env) (A.eval env) := by
  simp [shiftSE, shiftS]

/-- `eqS`. -/
def eqSE (r c : Expr Γ .nat) (A B : Expr Γ smT) : Expr Γ (.list atomT) :=
  flatMap (range r) (flatMap (range c.weaken)
    (zeroAtomsE (cpSub (getEE A.weaken.weaken v1 v0) (getEE B.weaken.weaken v1 v0))))

/-- The program `eqSE` evaluates to `eqS (r.eval env) (c.eval env) (A.eval env) (B.eval env)`. -/
@[simp] theorem eval_eqSE (env : Env Γ) (r c : Expr Γ .nat) (A B : Expr Γ smT) :
    (eqSE r c A B).eval env = eqS (r.eval env) (c.eval env) (A.eval env) (B.eval env) := by
  simp [eqSE, eqS]

end SymPlGH.Decision.Compile.Prog
