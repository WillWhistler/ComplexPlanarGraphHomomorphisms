module

public import SymPlGH.Decision.Compile.Bal.ProgList

/-!
# Programs for the codes of the formulas over a reference

Theorem 45.2: for a computed basis, membership, independence and spanning are imposed by minors
or quantified coefficients. The postfix codes of conjunctions (`andCode`), equalities and listed
memberships are explicit token lists (`code_andF`, `code_eqF`, `code_memF`); programs compute them
from symbolic matrices. Over a shape the codes of the equalities and memberships between code lists
(`Shape.eqAt`, `Shape.memAt`), of the map tests (`Shape.slotF`) and of the listed memberships on data
(`Shape.lmemT`) are computable (`slotFC_computable`, `lmemC_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile

/-- The code of a conjunction of formulas with the given codes. -/
def andCode (l : List (List Token)) : List Token :=
  l.foldr (fun c acc => c ++ acc ++ [(3, noAtom)]) [(1, noAtom)]

/-- The code of a conjunction of formulas is the conjunction code of their codes. -/
theorem code_andF (l : List RFormula) : (andF l).code = andCode (l.map RFormula.code) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp only [andF, List.foldr_cons, RFormula.code, List.map_cons, andCode] at ih ⊢; rw [ih]

/-- The code of an equality formula is the conjunction code of its entry equations. -/
theorem code_eqF (r c : ℕ) (S T : SM) : (eqF r c S T).code = conjCode (eqS r c S T) := by
  rw [eqF, code_conjF]

/-- The code of a membership formula quantifies over the coefficients of the combination. -/
theorem code_memF (r c : ℕ) (S : SM) (Ts : List SM) : (memF r c S Ts).code =
    exTokens (2 * Ts.length) (conjCode (eqS r c (shiftS r c (2 * Ts.length) S) (combS r c Ts))) := by
  rw [memF, code_exN, code_eqF]

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog
open SymPlGH.Decision.Compile.Prog

variable {Γ : List Ty}

/-- `andCode`. -/
def andCodeE (l : Expr Γ (.list (.list tokenT))) : Expr Γ (.list tokenT) :=
  foldr l (.const [(1, noAtom)]) (append (append v0 v1) (.const [(3, noAtom)]))

/-- The program `andCodeE` evaluates to `andCode (l.eval env)`. -/
@[simp] theorem eval_andCodeE (env : Env Γ) (l : Expr Γ (.list (.list tokenT))) :
    (andCodeE l).eval env = andCode (l.eval env) := by
  simp [andCodeE, andCode]

/-- The code of `eqF`. -/
def eqCodeE (r c : Expr Γ .nat) (S T : Expr Γ smT) : Expr Γ (.list tokenT) := conjCodeE (eqSE r c S T)

/-- The program `eqCodeE` evaluates to `(eqF (r.eval env) (c.eval env) (S.eval env) (T.eval
    env)).code`. -/
@[simp] theorem eval_eqCodeE (env : Env Γ) (r c : Expr Γ .nat) (S T : Expr Γ smT) :
    (eqCodeE r c S T).eval env = (eqF (r.eval env) (c.eval env) (S.eval env) (T.eval env)).code := by
  simp [eqCodeE, code_eqF]

/-- `combS`. -/
def combSE (r c : Expr Γ .nat) (Ts : Expr Γ (.list smT)) : Expr Γ smT :=
  sumSE r c (map (range (length Ts))
    (scaleSE r.weaken c.weaken (cpVar v0) (shiftSE r.weaken c.weaken (natMul (.const 2) (length Ts.weaken))
      (getD Ts.weaken v0 []))))

/-- The program `combSE` evaluates to `combS (r.eval env) (c.eval env) (Ts.eval env)`. -/
@[simp] theorem eval_combSE (env : Env Γ) (r c : Expr Γ .nat) (Ts : Expr Γ (.list smT)) :
    (combSE r c Ts).eval env = combS (r.eval env) (c.eval env) (Ts.eval env) := by
  simp [combSE, combS]

/-- `exTokens`. -/
def exTokensE (n : Expr Γ .nat) (ts : Expr Γ (.list tokenT)) : Expr Γ (.list tokenT) :=
  .comp (σ := .prod .nat (.list tokenT)) (fun p => exTokens p.1 p.2) exTokens_computable (.pair n ts)

/-- The program `exTokensE` evaluates to `exTokens (n.eval env) (ts.eval env)`. -/
@[simp] theorem eval_exTokensE (env : Env Γ) (n : Expr Γ .nat) (ts : Expr Γ (.list tokenT)) :
    (exTokensE n ts).eval env = exTokens (n.eval env) (ts.eval env) := rfl

/-- The code of `memF`. -/
def memCodeE (r c : Expr Γ .nat) (S : Expr Γ smT) (Ts : Expr Γ (.list smT)) : Expr Γ (.list tokenT) :=
  exTokensE (natMul (.const 2) (length Ts))
    (conjCodeE (eqSE r c (shiftSE r c (natMul (.const 2) (length Ts)) S) (combSE r c Ts)))

/-- The program `memCodeE` evaluates to `(memF (r.eval env) (c.eval env) (S.eval env) (Ts.eval
    env)).code`. -/
@[simp] theorem eval_memCodeE (env : Env Γ) (r c : Expr Γ .nat) (S : Expr Γ smT) (Ts : Expr Γ (.list smT)) :
    (memCodeE r c S Ts).eval env = (memF (r.eval env) (c.eval env) (S.eval env) (Ts.eval env)).code := by
  simp [memCodeE, code_memF]

/-- The code of `Shape.eqAt`. -/
def eqAtE (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (A B : Expr Γ smT) : Expr Γ (.list tokenT) :=
  eqCodeE (cszE S lY) (cszE S lX) A B

/-- The program `eqAtE` evaluates to `Shape.eqAt` at the values of its arguments. -/
@[simp] theorem eval_eqAtE (env : Env Γ) (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (A B : Expr Γ smT) :
    (eqAtE S lX lY A B).eval env =
      (Shape.eqAt (S.eval env) (lX.eval env) (lY.eval env) (A.eval env) (B.eval env)).code := by
  simp [eqAtE, Shape.eqAt]

/-- The code of `Shape.memAt`. -/
def memAtE (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (A : Expr Γ smT) (Ts : Expr Γ (.list smT)) :
    Expr Γ (.list tokenT) :=
  memCodeE (cszE S lY) (cszE S lX) A Ts

/-- The program `memAtE` evaluates to `Shape.memAt` at the values of its arguments. -/
@[simp] theorem eval_memAtE (env : Env Γ) (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (A : Expr Γ smT)
    (Ts : Expr Γ (.list smT)) : (memAtE S lX lY A Ts).eval env =
      (Shape.memAt (S.eval env) (lX.eval env) (lY.eval env) (A.eval env) (Ts.eval env)).code := by
  simp [memAtE, Shape.memAt]

/-- The arguments of a map test: shape, the two code lists, the index. -/
abbrev slotArgT : Ty := .prod shapeT (.prod (.list .nat) (.prod (.list .nat) .nat))

/-- The code of `Shape.slotF` at the unknown matrices. -/
def slotFP : Expr [slotArgT] (.list tokenT) :=
  let S := fst v0
  let lX := fst (snd v0)
  let lY := fst (snd (snd v0))
  let k := snd (snd (snd v0))
  .cond (and (natEq (rowsE S k) (cszE S lY)) (natEq (colsE S k) (cszE S lX)))
    (andCodeE (append
      (cons (eqAtE S lX lY (scompE S lX lY lY (sPE S lY) (mvarE S k)) (mvarE S k))
        (cons (eqAtE S lX lY (scompE S lX lX lY (mvarE S k) (sPE S lX)) (mvarE S k)) nil))
      (flatMap (range (kdimE S))
        (cons (eqAtE (fst v1) (fst (snd v1)) (fst (snd (snd v1)))
            (scompE (fst v1) (fst (snd v1)) (fst (snd v1)) (fst (snd (snd v1))) (mvarE (fst v1) (snd (snd (snd v1))))
              (sLlE (fst v1) (fst (snd v1)) v0))
            (scompE (fst v1) (fst (snd v1)) (fst (snd (snd v1))) (fst (snd (snd v1)))
              (sLlE (fst v1) (fst (snd (snd v1))) v0) (mvarE (fst v1) (snd (snd (snd v1))))))
          (cons (eqAtE (fst v1) (fst (snd v1)) (fst (snd (snd v1)))
              (scompE (fst v1) (fst (snd v1)) (fst (snd v1)) (fst (snd (snd v1))) (mvarE (fst v1) (snd (snd (snd v1))))
                (sRlE (fst v1) (fst (snd v1)) v0))
              (scompE (fst v1) (fst (snd v1)) (fst (snd (snd v1))) (fst (snd (snd v1)))
                (sRlE (fst v1) (fst (snd (snd v1))) v0) (mvarE (fst v1) (snd (snd (snd v1))))))
            nil)))))
    (.const RFormula.ff.code)

set_option maxHeartbeats 1000000 in
/-- The program `slotFP` evaluates to `(Shape.slotF x.1 (Shape.mvar x.1) x.2.1 x.2.2.1
    x.2.2.2).code`. -/
theorem eval_slotFP (x : slotArgT.denote) :
    slotFP.eval (x, ()) = (Shape.slotF x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2).code := by
  obtain ⟨S, lX, lY, k⟩ := x
  unfold Shape.slotF
  by_cases h : Shape.rows S k = Shape.csz S lY ∧ Shape.cols S k = Shape.csz S lX
  · rw [ite_of h, code_andF]
    simp [slotFP, h.1, h.2, List.map_flatMap]
  · rw [ite_of_not h]
    by_cases h₁ : Shape.rows S k = Shape.csz S lY
    · have h₂ : ¬ Shape.cols S k = Shape.csz S lX := fun h₂ => h ⟨h₁, h₂⟩
      simp [slotFP, h₁, h₂]
    · simp [slotFP, h₁]

set_option maxHeartbeats 2000000 in
/-- **The codes of the map tests are computable.** -/
theorem slotFC_computable : TComputable slotArgT (.list tokenT)
    fun x => (Shape.slotF x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2).code :=
  tcomp_of slotFP rfl _ eval_slotFP

/-- The code of `Shape.slotF` in a program. -/
def slotFE (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (k : Expr Γ .nat) : Expr Γ (.list tokenT) :=
  .comp (σ := slotArgT) (τ := .list tokenT) _ slotFC_computable (.pair S (.pair lX (.pair lY k)))

/-- The program `slotFE` evaluates to `Shape.slotF` at the values of its arguments. -/
@[simp] theorem eval_slotFE (env : Env Γ) (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (k : Expr Γ .nat) :
    (slotFE S lX lY k).eval env =
      (Shape.slotF (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) (lY.eval env) (k.eval env)).code := rfl

/-- The arguments of a listed membership on data: shape, code `i`, word `u`, code `j`, word `v`, map. -/
abbrev lmemArgT : Ty := .prod shapeT (.prod .nat (.prod (.list .nat) (.prod .nat (.prod (.list .nat) smT))))

/-- The code of `Shape.lmemT` at the unknown matrices. -/
def lmemP : Expr [lmemArgT] (.list tokenT) :=
  let S := fst v0
  let ki := fst (snd v0)
  let u := fst (snd (snd v0))
  let kj := fst (snd (snd (snd v0)))
  let v := fst (snd (snd (snd (snd v0))))
  let F := snd (snd (snd (snd (snd v0))))
  memAtE S (append (rlNE S ki) (slTE S u)) (append (rlNE S kj) (slTE S v)) F (shtermsTE S ki kj u v)

/-- The program `lmemP` evaluates to `Shape.lmemT` at the values of its arguments. -/
theorem eval_lmemP (x : lmemArgT.denote) :
    lmemP.eval (x, ()) = (Shape.lmemT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).code := by
  simp [lmemP, Shape.lmemT]

set_option maxHeartbeats 1000000 in
/-- **The codes of the listed memberships on data are computable.** -/
theorem lmemC_computable : TComputable lmemArgT (.list tokenT)
    fun x => (Shape.lmemT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).code :=
  tcomp_of lmemP rfl _ eval_lmemP

/-- The code of `Shape.lmemT` in a program. -/
def lmemE (S : Expr Γ shapeT) (ki : Expr Γ .nat) (u : Expr Γ (.list .nat)) (kj : Expr Γ .nat)
    (v : Expr Γ (.list .nat)) (F : Expr Γ smT) : Expr Γ (.list tokenT) :=
  .comp (σ := lmemArgT) (τ := .list tokenT) _ lmemC_computable (.pair S (.pair ki (.pair u (.pair kj (.pair v F)))))

/-- The program `lmemE` evaluates to the code of `Shape.lmemT` at the shape's variable map and the
    values of its arguments. -/
@[simp] theorem eval_lmemE (env : Env Γ) (S : Expr Γ shapeT) (ki : Expr Γ .nat) (u : Expr Γ (.list .nat))
    (kj : Expr Γ .nat) (v : Expr Γ (.list .nat)) (F : Expr Γ smT) : (lmemE S ki u kj v F).eval env =
      (Shape.lmemT (S.eval env) (Shape.mvar (S.eval env)) (ki.eval env) (u.eval env) (kj.eval env) (v.eval env)
        (F.eval env)).code := rfl

end Prog

end SymPlGH.Decision.Compile.Bal
