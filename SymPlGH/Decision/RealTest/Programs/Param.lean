module

public import SymPlGH.Decision.RealTest.Programs.Arith
public import SymPlGH.Decision.RealTest.ParamPoly

/-!
# Programs for trimming, division, the Euclidean algorithm and square-free parts

The routines of `RealTest/ParamPoly` as programs of the language, each with
its `eval` lemma Lemma 17.29.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest.Prog

open SymPlGH.Algorithm.Language Expr Frac

variable {Γ : List Ty}

/-- A recursion that ignores the index is iteration. -/
theorem natRec_eq_iterate {γ : Type} (f : γ → γ) (z : γ) (n : ℕ) :
    Nat.rec (motive := fun _ => γ) z (fun _ acc => f acc) n = f^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

/-- `trimStep`. -/
def trimStepP : Expr [.prod fracT (.prod .bool lfT)] (brT (.prod .bool lfT)) :=
  .cond (fst (snd v0)) (brPure (.pair (.const true) (cons (fst v0) (snd (snd v0)))))
    (brMap (.cond v0 (.const ((false, []) : Bool × List Frac))
      (.pair (.const true) (cons (fst v1) nil))) (isZeroBE (fst v0)))

/-- The program `trimStepP` evaluates to `trimStep env.1.1 env.1.2`. -/
@[simp] theorem eval_trimStepP (env : Env [.prod fracT (.prod .bool lfT)]) :
    trimStepP.eval env = trimStep env.1.1 env.1.2 := by
  simp only [trimStepP, trimStep, eval_cond, eval_fst, eval_snd, eval_v0, eval_brPure,
    eval_brMap, eval_isZeroBE, eval_pair, eval_const, eval_cons, eval_v1, eval_nil]
  cases env.1.2.1 <;> simp [Br.map]

/-- `trimB`. -/
def trimBP : Expr [lfT] (brT lfT) :=
  brMap (snd v0) (foldr v0 (brPure (.const ((false, []) : Bool × List Frac)))
    (brBind v1 (call trimStepP (.pair v1 v0))))

/-- The expression for the trimming of a coefficient list. -/
def trimBE (l : Expr Γ lfT) : Expr Γ (brT lfT) := call trimBP l

/-- The program `trimBE` evaluates to `trimB (l.eval env)`. -/
@[simp] theorem eval_trimBE (env : Env Γ) (l : Expr Γ lfT) :
    (trimBE l).eval env = trimB (l.eval env) := by
  simp [trimBE, trimBP, trimB]

/-- `divStep`. -/
def divStepP : Expr [.prod fracT (.prod lfT (.prod lfT lfT))] (.prod lfT lfT) :=
  .cond (natLt (length (snd (snd (snd v0)))) (length (fst (snd v0)))) (snd (snd v0))
    (.let_ (natSub (length (snd (snd (snd v0)))) (length (fst (snd v0))))
      (.let_ (fMul (leadLFE (snd (snd (snd v1)))) (fst v1))
        (.pair (addLFE (fst (snd (snd v2))) (append (replicate v1 fZero) (cons v0 nil)))
          (dropLast (subLFE (snd (snd (snd v2)))
            (append (replicate v1 fZero) (smulLFE v0 (fst (snd v2)))))))))

/-- The program `divStepP` evaluates to `divStep env.1.1 env.1.2.1 env.1.2.2`. -/
@[simp] theorem eval_divStepP (env : Env [.prod fracT (.prod lfT (.prod lfT lfT))]) :
    divStepP.eval env = divStep env.1.1 env.1.2.1 env.1.2.2 := by
  simp only [divStepP, divStep, eval_cond, eval_natLt, eval_length, eval_fst, eval_snd, eval_v0,
    eval_let, eval_natSub, eval_fMul, eval_leadLFE, eval_v1, eval_v2, eval_pair, eval_addLFE,
    eval_append, eval_replicate, eval_fZero, eval_cons, eval_nil, eval_dropLast, eval_subLFE,
    eval_smulLFE]
  split_ifs with h <;> simp [h]

/-- `divModWith`. -/
def divModWithE (ci : Expr Γ fracT) (b a : Expr Γ lfT) : Expr Γ (.prod lfT lfT) :=
  .natRec (length a) (.pair nil a)
    (call divStepP (.pair ci.weaken.weaken (.pair b.weaken.weaken v1)))

/-- The program `divModWithE` evaluates to `divModWith (ci.eval env) (b.eval env) (a.eval env)`. -/
@[simp] theorem eval_divModWithE (env : Env Γ) (ci : Expr Γ fracT) (b a : Expr Γ lfT) :
    (divModWithE ci b a).eval env = divModWith (ci.eval env) (b.eval env) (a.eval env) := by
  simp only [divModWithE, eval_natRec, eval_length, eval_pair, eval_nil, eval_call,
    eval_divStepP, eval_weaken, eval_v1]
  rw [natRec_eq_iterate (fun st => divStep (ci.eval env) (b.eval env) st)]
  rfl

/-- `euclidStep`. -/
def euclidStepP : Expr [.prod lfT (.prod lfT .bool)] (brT (.prod lfT (.prod lfT .bool))) :=
  .cond (snd (snd v0)) (brPure v0)
    (brBind (trimBE (fst (snd v0)))
      (.cond (natEq (length v0) (.const 0))
        (brPure (.pair (fst v1) (.const ((([] : List Frac), true) : List Frac × Bool))))
        (brPure (.pair v0 (.pair (snd (divModWithE (fInv (leadLFE v0)) v0 (fst v1)))
          (.const false))))))

/-- The program `euclidStepP` evaluates to `euclidStep env.1`. -/
@[simp] theorem eval_euclidStepP (env : Env [.prod lfT (.prod lfT .bool)]) :
    euclidStepP.eval env = euclidStep env.1 := by
  simp only [euclidStepP, euclidStep]
  cases h : env.1.2.2
  · simp [h]
  · simp [h]

/-- `euclidB`. -/
def euclidBE (a b : Expr Γ lfT) : Expr Γ (brT (.prod lfT (.prod lfT .bool))) :=
  brIter (natAdd (length b) (.const 1)) (call euclidStepP v0) (.pair a (.pair b (.const false)))

/-- The program `euclidBE` evaluates to `euclidB (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_euclidBE (env : Env Γ) (a b : Expr Γ lfT) :
    (euclidBE a b).eval env = euclidB (a.eval env) (b.eval env) := by
  simp [euclidBE, euclidB]

/-- `sqfreeCore`. -/
def sqfreeCoreP : Expr [lfT] (brT lfT) :=
  brBind (euclidBE v0 (derivLFE v0)) (brBind (trimBE (fst v0))
    (brBind (trimBE (fst (divModWithE (fInv (leadLFE v0)) v0 v2)))
      (brPure (smulLFE (fInv (leadLFE v0)) v0))))

/-- The program `sqfreeCoreP` evaluates to `sqfreeCore env.1`. -/
@[simp] theorem eval_sqfreeCoreP (env : Env [lfT]) : sqfreeCoreP.eval env = sqfreeCore env.1 := by
  simp [sqfreeCoreP, sqfreeCore]

/-- `sqfreeB`. -/
def sqfreeBE (p : Expr Γ lfT) : Expr Γ (brT lfT) :=
  brBind (trimBE p) (.cond (natEq (length v0) (.const 0)) (brPure (cons fOne nil))
    (call sqfreeCoreP v0))

/-- The program `sqfreeBE` evaluates to `sqfreeB (p.eval env)`. -/
@[simp] theorem eval_sqfreeBE (env : Env Γ) (p : Expr Γ lfT) :
    (sqfreeBE p).eval env = sqfreeB (p.eval env) := by
  simp only [sqfreeBE, sqfreeB, eval_brBind, eval_trimBE]
  congr 1; funext t
  by_cases ht : t = [] <;> simp [ht]

end SymPlGH.Decision.RealTest.Prog
