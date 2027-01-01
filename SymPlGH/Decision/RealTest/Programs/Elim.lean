module

public import SymPlGH.Decision.RealTest.Programs.Sig

/-!
# Programs for the parametric sign test

The routines of `RealTest/Eliminate` as programs of the language, each with
its `eval` lemma Lemma 17.29.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest.Prog

open SymPlGH.Algorithm.Language Expr Frac

variable {Γ : List Ty}

/-- `Cond.holds`. -/
def condHoldsE (c : Expr Γ condT) (s : Expr Γ .int) : Expr Γ .bool :=
  .cond (not (intLe (.const 0) s)) (fst c) (.cond (intEq s (.const 0)) (fst (snd c)) (snd (snd c)))

/-- The program `condHoldsE` evaluates to `Cond.holds (c.eval env) (s.eval env)`. -/
@[simp] theorem eval_condHoldsE (env : Env Γ) (c : Expr Γ condT) (s : Expr Γ .int) :
    (condHoldsE c s).eval env = Cond.holds (c.eval env) (s.eval env) := by
  simp only [condHoldsE, Cond.holds, eval_cond, eval_not, eval_intLe, eval_const, eval_fst,
    eval_intEq, eval_snd]
  by_cases h1 : (s.eval env : ℤ) < 0
  · simp [h1, not_le.2 h1]
  · have : (0 : ℤ) ≤ s.eval env := le_of_not_gt h1
    by_cases h2 : (s.eval env : ℤ) = 0 <;> simp [h1, this, h2]

/-- `condsHoldZ`. -/
def condsHoldZE (cs : Expr Γ (.list condT)) (ss : Expr Γ (.list .int)) : Expr Γ .bool :=
  and (natEq (length cs) (length ss)) (all (zip cs ss) (condHoldsE (fst v0) (snd v0)))

/-- The program `condsHoldZE` evaluates to `condsHoldZ (cs.eval env) (ss.eval env)`. -/
@[simp] theorem eval_condsHoldZE (env : Env Γ) (cs : Expr Γ (.list condT)) (ss : Expr Γ (.list .int)) :
    (condsHoldZE cs ss).eval env = condsHoldZ (cs.eval env) (ss.eval env) := by
  simp [condsHoldZE, condsHoldZ, Bool.beq_eq_decide_eq]
  rfl

/-- `weightZ`. -/
def weightZE (a : Expr Γ .int) (e : Expr Γ .nat) : Expr Γ .int :=
  .cond (natEq e (.const 0)) (.cond (intEq a (.const 0)) (.const 2) (.const 0))
    (.cond (natEq e (.const 1)) a (.cond (intEq a (.const 0)) (.const (-2)) (.const 1)))

/-- The program `weightZE` evaluates to `weightZ (a.eval env) (e.eval env)`. -/
@[simp] theorem eval_weightZE (env : Env Γ) (a : Expr Γ .int) (e : Expr Γ .nat) :
    (weightZE a e).eval env = weightZ (a.eval env) (e.eval env) := by
  simp only [weightZE, weightZ, eval_cond, eval_natEq, eval_intEq, eval_const]
  split_ifs <;> simp_all

/-- A left fold of multiplication is the start times the product. -/
theorem foldl_mul_eq (acc : ℤ) (l : List ℤ) :
    l.foldl (fun acc x => acc * x) acc = acc * l.prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

/-- `prodW`. -/
def prodWE (s : Expr Γ (.list .int)) (es : Expr Γ (.list .nat)) : Expr Γ .int :=
  .fold (map (zip s es) (weightZE (fst v0) (snd v0))) (.const (1 : ℤ)) (intMul v1 v0)

/-- The program `prodWE` evaluates to `prodW (s.eval env) (es.eval env)`. -/
@[simp] theorem eval_prodWE (env : Env Γ) (s : Expr Γ (.list .int)) (es : Expr Γ (.list .nat)) :
    (prodWE s es).eval env = prodW (s.eval env) (es.eval env) := by
  simp only [prodWE, eval_fold, eval_map, eval_zip, eval_weightZE, eval_fst, eval_snd, eval_v0,
    eval_intMul, eval_v1, eval_const]
  rw [foldl_mul_eq, one_mul]; rfl

/-- `allExps`. -/
def allExpsE (k : Expr Γ .nat) : Expr Γ (.list (.list .nat)) :=
  .natRec k (.const [[]]) (flatMap v1 (cons (cons (.const 0) v0) (cons (cons (.const 1) v0)
    (cons (cons (.const 2) v0) nil))))

/-- The program `allExpsE` evaluates to `allExps (k.eval env)`. -/
@[simp] theorem eval_allExpsE (env : Env Γ) (k : Expr Γ .nat) :
    (allExpsE k).eval env = allExps (k.eval env) := by
  simp only [allExpsE, eval_natRec, eval_const, eval_flatMap, eval_cons, eval_v0, eval_v1,
    eval_nil]
  induction (k.eval env : ℕ) with
  | zero => rfl
  | succ n ih => simp only [allExps]; rw [← ih]

/-- `allSignsZ`. -/
def allSignsZE (k : Expr Γ .nat) : Expr Γ (.list (.list .int)) :=
  .natRec k (.const [[]]) (flatMap v1 (cons (cons (.const (-1)) v0) (cons (cons (.const 0) v0)
    (cons (cons (.const 1) v0) nil))))

/-- The program `allSignsZE` evaluates to `allSignsZ (k.eval env)`. -/
@[simp] theorem eval_allSignsZE (env : Env Γ) (k : Expr Γ .nat) :
    (allSignsZE k).eval env = allSignsZ (k.eval env) := by
  simp only [allSignsZE, eval_natRec, eval_const, eval_flatMap, eval_cons, eval_v0, eval_v1,
    eval_nil]
  induction (k.eval env : ℕ) with
  | zero => rfl
  | succ n ih => simp only [allSignsZ]; rw [← ih]

/-- `invZ`. -/
def invZE (s : Expr Γ (.list .int)) (table : Expr Γ (.list .int)) : Expr Γ .int :=
  sumInt (map (zip (allExpsE (length s)) table) (intMul (prodWE s.weaken (fst v0)) (snd v0)))

/-- The program `invZE` evaluates to `invZ (s.eval env) (table.eval env)`. -/
@[simp] theorem eval_invZE (env : Env Γ) (s table : Expr Γ (.list .int)) :
    (invZE s table).eval env = invZ (s.eval env) (table.eval env) := by
  simp [invZE, invZ]

/-- `rootDecide`. -/
def rootDecideE (C : Expr Γ (.list condT)) (k : Expr Γ .nat) (table : Expr Γ (.list .int)) :
    Expr Γ .bool :=
  any (allSignsZE k) (and (condsHoldZE C.weaken v0) (not (intLe (invZE v0 table.weaken)
    (.const 0))))

/-- The program `rootDecideE` evaluates to `rootDecide (C.eval env) (k.eval env) (table.eval env)`. -/
@[simp] theorem eval_rootDecideE (env : Env Γ) (C : Expr Γ (.list condT)) (k : Expr Γ .nat)
    (table : Expr Γ (.list .int)) :
    (rootDecideE C k table).eval env = rootDecide (C.eval env) (k.eval env) (table.eval env) := by
  simp [rootDecideE, rootDecide, ← decide_not, not_le]

/-- `rootB`. -/
def rootBE (C : Expr Γ (.list condT)) (F : Expr Γ (.list lfT)) (Q : Expr Γ lfT) : Expr Γ (brT .bool) :=
  brMap (rootDecideE C.weaken (length F.weaken) v0)
    (brMapM (sigmaBE Q.weaken F.weaken v0) (allExpsE (length F)))

/-- The program `rootBE` evaluates to `rootB (C.eval env) (F.eval env) (Q.eval env)`. -/
@[simp] theorem eval_rootBE (env : Env Γ) (C : Expr Γ (.list condT)) (F : Expr Γ (.list lfT))
    (Q : Expr Γ lfT) :
    (rootBE C F Q).eval env = rootB (C.eval env) (F.eval env) (Q.eval env) := by
  simp [rootBE, rootB]

/-- `topB`. -/
def topBE (F : Expr Γ (.list lfT)) : Expr Γ (brT (.list .int)) := brMapM (signBE (leadLFE v0)) F

/-- The program `topBE` evaluates to `topB (F.eval env)`. -/
@[simp] theorem eval_topBE (env : Env Γ) (F : Expr Γ (.list lfT)) :
    (topBE F).eval env = topB (F.eval env) := by simp [topBE, topB]

/-- `botB`. -/
def botBE (F : Expr Γ (.list lfT)) : Expr Γ (brT (.list .int)) :=
  brMapM (signBE (fMul (fOfInt (intPow (.const (-1)) (natSub (length v0) (.const 1))))
    (leadLFE v0))) F

/-- The program `botBE` evaluates to `botB (F.eval env)`. -/
@[simp] theorem eval_botBE (env : Env Γ) (F : Expr Γ (.list lfT)) :
    (botBE F).eval env = botB (F.eval env) := by simp [botBE, botB]

/-- `decideNZ`. -/
def decideNZP : Expr [.prod (.list lfT) (.list condT)] (brT .bool) :=
  let F : Expr [.prod (.list lfT) (.list condT)] (.list lfT) := fst v0
  let C : Expr [.prod (.list lfT) (.list condT)] (.list condT) := snd v0
  brBind (topBE F) <| brBind (botBE F.weaken) <|
  brBind (sqfreeBE (prodLFE F.weaken.weaken)) <|
  brBind (rootBE C.weaken.weaken.weaken F.weaken.weaken.weaken v0) <|
  brBind (sqfreeBE (derivLFE (prodLFE F.weaken.weaken.weaken.weaken))) <|
  brBind (rootBE C.weaken.weaken.weaken.weaken.weaken F.weaken.weaken.weaken.weaken.weaken v0) <|
  brPure (or (or (or (condsHoldZE C.weaken.weaken.weaken.weaken.weaken.weaken
      (.var (.there (.there (.there (.there (.there .here))))))) (condsHoldZE
      C.weaken.weaken.weaken.weaken.weaken.weaken (.var (.there (.there (.there (.there .here)))))))
    (.var (.there (.there .here)))) v0)

/-- The program `decideNZP` evaluates to `decideNZ env.1.1 env.1.2`. -/
@[simp] theorem eval_decideNZP (env : Env [.prod (.list lfT) (.list condT)]) :
    decideNZP.eval env = decideNZ env.1.1 env.1.2 := by
  simp [decideNZP, decideNZ]
  rfl

/-- `splitStep`. -/
def splitStepP : Expr [.prod (.prod lfT condT) (.option (.prod (.list lfT) (.list condT)))]
    (brT (.option (.prod (.list lfT) (.list condT)))) :=
  .optCase (snd v0) (brPure (.const none))
    (brBind (trimBE (fst (fst v1)))
      (.cond (natEq (length v0) (.const 0))
        (.cond (fst (snd (snd (fst v2)))) (brPure (some v1)) (brPure (.const none)))
        (brPure (some (.pair (cons v0 (fst v1)) (cons (snd (fst v2)) (snd v1)))))))

/-- The program `splitStepP` evaluates to `splitStep env.1.1 env.1.2`. -/
@[simp] theorem eval_splitStepP
    (env : Env [.prod (.prod lfT condT) (.option (.prod (.list lfT) (.list condT)))]) :
    splitStepP.eval env = splitStep env.1.1 env.1.2 := by
  obtain ⟨⟨pc, acc⟩, u⟩ := env
  cases acc with
  | none => rfl
  | some r =>
    simp only [splitStepP, splitStep, eval_optCase, eval_snd, eval_v0, eval_brBind, eval_trimBE,
      eval_fst, eval_v1]
    congr 1; funext t
    by_cases ht : t = [] <;> simp [ht]

/-- `splitZeroB`. -/
def splitZeroBE (ps : Expr Γ (.list lfT)) (cs : Expr Γ (.list condT)) :
    Expr Γ (brT (.option (.prod (.list lfT) (.list condT)))) :=
  .cond (natEq (length ps) (length cs))
    (foldr (zip ps cs) (brPure (.const (some ([], []))))
      (brBind v1 (call splitStepP (.pair v1 v0))))
    (brPure (.const none))

/-- The program `splitZeroBE` evaluates to `splitZeroB (ps.eval env) (cs.eval env)`. -/
@[simp] theorem eval_splitZeroBE (env : Env Γ) (ps : Expr Γ (.list lfT)) (cs : Expr Γ (.list condT)) :
    (splitZeroBE ps cs).eval env = splitZeroB (ps.eval env) (cs.eval env) := by
  simp only [splitZeroBE, splitZeroB, eval_cond, eval_natEq, eval_length]
  split_ifs with h <;> simp [h]

/-- `decideSignsB`. -/
def decideSignsBE (ps : Expr Γ (.list lfT)) (cs : Expr Γ (.list condT)) : Expr Γ (brT .bool) :=
  brBind (splitZeroBE ps cs) (.optCase v0 (brPure (.const false)) (call decideNZP v0))

/-- The program `decideSignsBE` evaluates to `decideSignsB (ps.eval env) (cs.eval env)`. -/
@[simp] theorem eval_decideSignsBE (env : Env Γ) (ps : Expr Γ (.list lfT)) (cs : Expr Γ (.list condT)) :
    (decideSignsBE ps cs).eval env = decideSignsB (ps.eval env) (cs.eval env) := by
  simp only [decideSignsBE, decideSignsB, eval_brBind, eval_splitZeroBE]
  congr 1; funext o
  cases o <;> simp

end SymPlGH.Decision.RealTest.Prog
