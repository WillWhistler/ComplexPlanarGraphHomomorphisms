module

public import SymPlGH.Decision.RealTest.Programs.Param
public import SymPlGH.Decision.RealTest.ParamSig

/-!
# Programs for matrices, diagonalization and trace forms

The routines of `RealTest/ParamSig` as programs of the language, each with its
`eval` lemma Lemma 17.29.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest.Prog

open SymPlGH.Algorithm.Language Expr Frac

variable {Γ : List Ty}

/-- `lgetF`. -/
def lgetFE (M : Expr Γ matT) (a b : Expr Γ .nat) : Expr Γ fracT :=
  getD (getD M a ([] : List Frac)) b Frac.zero

/-- The program `lgetFE` evaluates to `lgetF (M.eval env) (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_lgetFE (env : Env Γ) (M : Expr Γ matT) (a b : Expr Γ .nat) :
    (lgetFE M a b).eval env = lgetF (M.eval env) (a.eval env) (b.eval env) := rfl

/-- `tabF`; the entry binds the column as variable `0` and the row as
variable `1`. -/
def tabFE (m : Expr Γ .nat) (f : Expr (.nat :: .nat :: Γ) fracT) : Expr Γ matT :=
  map (range m) (map (range m.weaken) f)

/-- The program `tabFE` evaluates to `tabF (m.eval env) fun a b => f.eval (b, a, env)`. -/
@[simp] theorem eval_tabFE (env : Env Γ) (m : Expr Γ .nat) (f : Expr (.nat :: .nat :: Γ) fracT) :
    (tabFE m f).eval env = tabF (m.eval env) fun a b => f.eval (b, a, env) := by
  simp [tabFE, tabF]

/-- `swapIdx`. -/
def swapIdxE (k a : Expr Γ .nat) : Expr Γ .nat :=
  .cond (natEq a (.const 0)) k (.cond (natEq a k) (.const 0) a)

/-- The program `swapIdxE` evaluates to `swapIdx (k.eval env) (a.eval env)`. -/
@[simp] theorem eval_swapIdxE (env : Env Γ) (k a : Expr Γ .nat) :
    (swapIdxE k a).eval env = swapIdx (k.eval env) (a.eval env) := by
  simp only [swapIdxE, swapIdx, eval_cond, eval_natEq, eval_const]
  split_ifs <;> simp_all

/-- `swapF`. -/
def swapFP : Expr [.prod .nat matT] matT :=
  tabFE (length (snd v0)) (lgetFE (snd v2) (swapIdxE (fst v2) v1) (swapIdxE (fst v2) v0))

/-- The expression for `swapF`: congruence by the transposition of the basis vectors `0` and `k`. -/
def swapFE (k : Expr Γ .nat) (M : Expr Γ matT) : Expr Γ matT := call swapFP (.pair k M)

/-- The program `swapFE` evaluates to `swapF (k.eval env) (M.eval env)`. -/
@[simp] theorem eval_swapFE (env : Env Γ) (k : Expr Γ .nat) (M : Expr Γ matT) :
    (swapFE k M).eval env = swapF (k.eval env) (M.eval env) := by
  simp [swapFE, swapFP, swapF]

/-- `iteZ`. -/
def iteZE (c : Expr Γ .bool) (a : Expr Γ fracT) : Expr Γ fracT := .cond c a fZero

/-- The program `iteZE` evaluates to `iteZ (c.eval env) (a.eval env)`. -/
@[simp] theorem eval_iteZE (env : Env Γ) (c : Expr Γ .bool) (a : Expr Γ fracT) :
    (iteZE c a).eval env = iteZ (c.eval env) (a.eval env) := by
  simp only [iteZE, iteZ, eval_cond, eval_fZero]; cases c.eval env <;> rfl

/-- `addMF`. -/
def addMFP : Expr [.prod .nat (.prod .nat matT)] matT :=
  let M : Expr (.nat :: .nat :: [.prod .nat (.prod .nat matT)]) matT := snd (snd v2)
  let i : Expr (.nat :: .nat :: [.prod .nat (.prod .nat matT)]) .nat := fst v2
  let j : Expr (.nat :: .nat :: [.prod .nat (.prod .nat matT)]) .nat := fst (snd v2)
  tabFE (length (snd (snd v0)))
    (fAdd (fAdd (fAdd (lgetFE M v1 v0) (iteZE (natEq v1 i) (lgetFE M j v0)))
      (iteZE (natEq v0 i) (lgetFE M v1 j))) (iteZE (and (natEq v1 i) (natEq v0 i)) (lgetFE M j j)))

/-- The expression for `addMF`: congruence replacing `e_i` by `e_i + e_j`. -/
def addMFE (i j : Expr Γ .nat) (M : Expr Γ matT) : Expr Γ matT := call addMFP (.pair i (.pair j M))

/-- The program `addMFE` evaluates to `addMF (i.eval env) (j.eval env) (M.eval env)`. -/
@[simp] theorem eval_addMFE (env : Env Γ) (i j : Expr Γ .nat) (M : Expr Γ matT) :
    (addMFE i j M).eval env = addMF (i.eval env) (j.eval env) (M.eval env) := by
  simp only [addMFE, addMFP, addMF, eval_call, eval_tabFE, eval_length, eval_snd, eval_v0,
    eval_fAdd, eval_lgetFE, eval_v1, eval_v2, eval_iteZE, eval_natEq, eval_fst, eval_and,
    eval_pair]
  congr 1

/-- `schurF`. -/
def schurFP : Expr [matT] matT :=
  tabFE (natSub (length v0) (.const 1))
    (fSub (lgetFE v2 (natAdd v1 (.const 1)) (natAdd v0 (.const 1)))
      (fMul (fMul (lgetFE v2 (natAdd v1 (.const 1)) (.const 0))
        (lgetFE v2 (.const 0) (natAdd v0 (.const 1)))) (fInv (lgetFE v2 (.const 0) (.const 0)))))

/-- The expression for `schurF`: the Schur complement of the pivot `(0, 0)`. -/
def schurFE (H : Expr Γ matT) : Expr Γ matT := call schurFP H

/-- The program `schurFE` evaluates to `schurF (H.eval env)`. -/
@[simp] theorem eval_schurFE (env : Env Γ) (H : Expr Γ matT) :
    (schurFE H).eval env = schurF (H.eval env) := by
  simp [schurFE, schurFP, schurF]

/-- `pairsBelow`. -/
def pairsBelowE (m : Expr Γ .nat) : Expr Γ (.list (.prod .nat .nat)) :=
  flatMap (range m) (map (range m.weaken) (.pair v1 v0))

/-- The program `pairsBelowE` evaluates to `pairsBelow (m.eval env)`. -/
@[simp] theorem eval_pairsBelowE (env : Env Γ) (m : Expr Γ .nat) :
    (pairsBelowE m).eval env = pairsBelow (m.eval env) := by
  simp [pairsBelowE, pairsBelow]

/-- `findB`; the test binds the entry as variable `0`. -/
def findBE {σ : Ty} (l : Expr Γ (.list σ)) (test : Expr (σ :: Γ) (brT .bool)) :
    Expr Γ (brT (.option σ)) :=
  foldr l (brPure (.const none)) (brBind test.weaken1 (.cond v0 (brPure (some v1)) v2))

/-- The program `findBE` evaluates to `findB (l.eval env) fun a => test.eval (a, env)`. -/
@[simp] theorem eval_findBE {σ : Ty} (env : Env Γ) (l : Expr Γ (.list σ))
    (test : Expr (σ :: Γ) (brT .bool)) :
    (findBE l test).eval env = findB (l.eval env) fun a => test.eval (a, env) := by
  simp only [findBE, findB, eval_foldr, eval_brPure, eval_const, eval_brBind, eval_weaken1]
  congr 1; funext a acc; congr 1; funext t; cases t <;> rfl

/-- `pivotStep`. -/
def pivotStepE (H : Expr Γ matT) (acc : Expr Γ .int) : Expr Γ (brT (.prod matT (.prod .int .bool))) :=
  brBind (signBE (lgetFE H (.const 0) (.const 0)))
    (brPure (.pair (schurFE H.weaken) (.pair (intAdd acc.weaken v0) (.const false))))

/-- The program `pivotStepE` evaluates to `pivotStep (H.eval env) (acc.eval env)`. -/
@[simp] theorem eval_pivotStepE (env : Env Γ) (H : Expr Γ matT) (acc : Expr Γ .int) :
    (pivotStepE H acc).eval env = pivotStep (H.eval env) (acc.eval env) := by
  simp [pivotStepE, pivotStep]

/-- `diagStep`. -/
def diagStepP : Expr [.prod matT (.prod .int .bool)] (brT (.prod matT (.prod .int .bool))) :=
  .cond (snd (snd v0)) (brPure v0) <|
  .cond (natEq (length (fst v0)) (.const 0))
    (brPure (.pair (fst v0) (.pair (fst (snd v0)) (.const true)))) <|
  brBind (findBE (range (length (fst v0)))
      (brMap (not v0) (isZeroBE (lgetFE (fst v1) v0 v0))))
    (.optCase v0
      (brBind (findBE (pairsBelowE (length (fst v1)))
          (brMap (not v0) (isZeroBE (lgetFE (fst v2) (fst v0) (snd v0)))))
        (.optCase v0 (brPure (.pair (fst v2) (.pair (fst (snd v2)) (.const true))))
          (pivotStepE (swapFE (fst v0) (addMFE (fst v0) (snd v0) (fst v3))) (fst (snd v3)))))
      (pivotStepE (swapFE v0 (fst v2)) (fst (snd v2))))

/-- The program `diagStepP` evaluates to `diagStep env.1`. -/
@[simp] theorem eval_diagStepP (env : Env [.prod matT (.prod .int .bool)]) :
    diagStepP.eval env = diagStep env.1 := by
  obtain ⟨⟨M, acc, d⟩, u⟩ := env
  simp only [diagStepP, diagStep]
  cases d
  · by_cases hm : M.length = 0
    · simp [hm]
    · simp only [eval_cond, eval_snd, eval_v0, Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
        eval_natEq, eval_length, eval_fst, eval_const, hm, decide_false]
      simp only [eval_brBind, eval_findBE, eval_range, eval_length, eval_fst, eval_v1,
        eval_brMap, eval_not, eval_v0, eval_isZeroBE, eval_lgetFE]
      congr 1; funext ko
      cases ko with
      | none =>
        simp only [eval_optCase, eval_brBind, eval_findBE, eval_pairsBelowE, eval_length,
          eval_fst, eval_v1, eval_brMap, eval_not, eval_v0, eval_isZeroBE, eval_lgetFE,
          eval_snd, eval_v2]
        congr 1; funext po
        cases po <;> simp
      | some k => simp
  · simp

/-- `diagB`. -/
def diagBE (M : Expr Γ matT) : Expr Γ (brT .int) :=
  brMap (fst (snd v0)) (brIter (length M) (call diagStepP v0)
    (.pair M (.pair (.const (0 : ℤ)) (.const false))))

/-- The program `diagBE` evaluates to `diagB (M.eval env)`. -/
@[simp] theorem eval_diagBE (env : Env Γ) (M : Expr Γ matT) :
    (diagBE M).eval env = diagB (M.eval env) := by
  simp [diagBE, diagB]

/-- `traceF`. -/
def traceFP : Expr [.prod .nat (.prod lfT lfT)] fracT :=
  fSum (map (range (fst v0))
    (getD (snd (divModWithE (fInv (leadLFE (fst (snd v1)))) (fst (snd v1))
      (mulLFE (xpowLFE v0) (snd (snd v1))))) v0 Frac.zero))

/-- The expression for the trace form value. -/
def traceFE (n : Expr Γ .nat) (Q f : Expr Γ lfT) : Expr Γ fracT := call traceFP (.pair n (.pair Q f))

/-- The program `traceFE` evaluates to `traceF (n.eval env) (Q.eval env) (f.eval env)`. -/
@[simp] theorem eval_traceFE (env : Env Γ) (n : Expr Γ .nat) (Q f : Expr Γ lfT) :
    (traceFE n Q f).eval env = traceF (n.eval env) (Q.eval env) (f.eval env) := by
  simp [traceFE, traceFP, traceF]

/-- `hermiteF`. -/
def hermiteFP : Expr [.prod .nat (.prod lfT lfT)] matT :=
  tabFE (fst v0) (traceFE (fst v2) (fst (snd v2))
    (mulLFE (snd (snd v2)) (xpowLFE (natAdd v1 v0))))

/-- The expression for the Hermite matrix of a coefficient list. -/
def hermiteFE (n : Expr Γ .nat) (Q b : Expr Γ lfT) : Expr Γ matT :=
  call hermiteFP (.pair n (.pair Q b))

/-- The program `hermiteFE` evaluates to `hermiteF (n.eval env) (Q.eval env) (b.eval env)`. -/
@[simp] theorem eval_hermiteFE (env : Env Γ) (n : Expr Γ .nat) (Q b : Expr Γ lfT) :
    (hermiteFE n Q b).eval env = hermiteF (n.eval env) (Q.eval env) (b.eval env) := by
  simp [hermiteFE, hermiteFP, hermiteF]

/-- `sigmaB`. -/
def sigmaBE (Q : Expr Γ lfT) (F : Expr Γ (.list lfT)) (es : Expr Γ (.list .nat)) :
    Expr Γ (brT .int) :=
  diagBE (hermiteFE (natSub (length Q) (.const 1)) Q (powProdLFE F es))

/-- The program `sigmaBE` evaluates to `sigmaB (Q.eval env) (F.eval env) (es.eval env)`. -/
@[simp] theorem eval_sigmaBE (env : Env Γ) (Q : Expr Γ lfT) (F : Expr Γ (.list lfT))
    (es : Expr Γ (.list .nat)) :
    (sigmaBE Q F es).eval env = sigmaB (Q.eval env) (F.eval env) (es.eval env) := by
  simp [sigmaBE, sigmaB]

end SymPlGH.Decision.RealTest.Prog
