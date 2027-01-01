module

public import SymPlGH.Decision.Compile.Bal.ListTok
public import SymPlGH.Decision.Compile.Bal.ProgEnc

/-!
# The listed terms as programs

Lemma 43.1 (computing the list), Lemma 43.2 and Theorem 45.2. Programs
computing, from a shape, the symbolic value of the diagram of a token list (`stvTok_computable`, the
stack fold of `Shape.stvAlg` with the operations of the algebra as computable primitives), the
symbolic listed values of two token words (`slvalsT_computable`) and the symbolic listed terms of
`H(iU, jV)` (`shtermsT_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {Γ : List Ty}

/-- Variables `4` to `8`. -/
abbrev y4 {a b c d τ : Ty} : Expr (a :: b :: c :: d :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there .here))))
/-- The sixth variable of a context. -/
abbrev y5 {a b c d e τ : Ty} : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there .here)))))
/-- The seventh variable of a context. -/
abbrev y6 {a b c d e f τ : Ty} : Expr (a :: b :: c :: d :: e :: f :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there (.there .here))))))
/-- The eighth variable of a context. -/
abbrev y7 {a b c d e f g τ : Ty} : Expr (a :: b :: c :: d :: e :: f :: g :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there (.there (.there .here)))))))
/-- The ninth variable of a context. -/
abbrev y8 {a b c d e f g h τ : Ty} : Expr (a :: b :: c :: d :: e :: f :: g :: h :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))

/-- The variable `y4` evaluates to the fifth entry of the environment. -/
@[simp] theorem eval_y4 {a b c d τ : Ty} (env : Env (a :: b :: c :: d :: τ :: Γ)) :
    (y4 : Expr (a :: b :: c :: d :: τ :: Γ) τ).eval env = env.2.2.2.2.1 := rfl
/-- The variable `y5` evaluates to the sixth entry of the environment. -/
@[simp] theorem eval_y5 {a b c d e τ : Ty} (env : Env (a :: b :: c :: d :: e :: τ :: Γ)) :
    (y5 : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ).eval env = env.2.2.2.2.2.1 := rfl
/-- The variable `y6` evaluates to the seventh entry of the environment. -/
@[simp] theorem eval_y6 {a b c d e f τ : Ty} (env : Env (a :: b :: c :: d :: e :: f :: τ :: Γ)) :
    (y6 : Expr (a :: b :: c :: d :: e :: f :: τ :: Γ) τ).eval env = env.2.2.2.2.2.2.1 := rfl
/-- The variable `y7` evaluates to the eighth entry of the environment. -/
@[simp] theorem eval_y7 {a b c d e f g τ : Ty} (env : Env (a :: b :: c :: d :: e :: f :: g :: τ :: Γ)) :
    (y7 : Expr (a :: b :: c :: d :: e :: f :: g :: τ :: Γ) τ).eval env = env.2.2.2.2.2.2.2.1 := rfl
/-- The variable `y8` evaluates to the ninth entry of the environment. -/
@[simp] theorem eval_y8 {a b c d e f g h τ : Ty} (env : Env (a :: b :: c :: d :: e :: f :: g :: h :: τ :: Γ)) :
    (y8 : Expr (a :: b :: c :: d :: e :: f :: g :: h :: τ :: Γ) τ).eval env = env.2.2.2.2.2.2.2.2.1 := rfl

/-- Words on data, symbolic values on data, and the stacks of their fold. -/
abbrev ewT : Ty := .prod (.list .nat) (.list .nat)
/-- The language type of stack values: two encoded words and a symbolic matrix. -/
abbrev svT : Ty := .prod ewT (.prod ewT smT)
/-- The language type of optional stack values. -/
abbrev bvT : Ty := .option svT
/-- The language type of stacks: a list of encoded words and a list of optional values. -/
abbrev stkT : Ty := .prod (.list ewT) (.list bvT)

example : ewT.denote = EW := rfl

/-- Equality of token lists. -/
def tokEqE (a b : Expr Γ (.list .nat)) : Expr Γ .bool :=
  prim₂ (α := .list .nat) (β := .list .nat) (τ := .bool) (fun a b => decide (a = b)) Primrec.eq.decide a b

/-- The program `tokEqE` evaluates to `decide (a.eval env = b.eval env)`. -/
@[simp] theorem eval_tokEqE (env : Env Γ) (a b : Expr Γ (.list .nat)) :
    (tokEqE a b).eval env = decide (a.eval env = b.eval env) := rfl

/-- `tensW`. -/
def tensWE (a b : Expr Γ ewT) : Expr Γ ewT :=
  .pair (append (append (fst a) (fst b)) (cons (.const 1) nil)) (append (snd a) (snd b))

/-- The program `tensWE` evaluates to `tensW (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_tensWE (env : Env Γ) (a b : Expr Γ ewT) :
    (tensWE a b).eval env = tensW (a.eval env) (b.eval env) := by
  simp [tensWE, tensW]

/-! ### The word algebra -/

/-- The word token of a letter is computable. -/
theorem wtokL_computable : TComputable (.prod shapeT .nat) ewT fun x => Shape.wtokL x.1 x.2 :=
  tcomp_of (.pair (.cond (natLt (snd v0) (nsymE (fst v0))) (cons (natAdd (snd v0) (.const 2)) nil) (.const [0]))
      (.cond (natLt (snd v0) (nsymE (fst v0))) (cons (natAdd (snd v0) (.const 1)) nil) (.const [0]))) rfl _
    fun x => by by_cases h : x.2 < Shape.nsym x.1 <;> simp [Shape.wtokL, slLeaf, h]

/-- The token tensor of words is computable. -/
theorem tensW_computable : TComputable (.prod shapeT (.prod ewT ewT)) ewT fun x => tensW x.2.1 x.2.2 :=
  tcomp_of (tensWE (fst (snd v0)) (snd (snd v0))) rfl _ fun x => by simp

/-- One step of the word stack. -/
def astepW (x : shapeT.denote × (Option (List EW) × ℕ)) : Option (List EW) :=
  astep eW (fun c => Shape.wtokL x.1 c) tensW x.2.1 x.2.2

/-- The word step on tokens is computable. -/
theorem astepW_computable : TComputable (.prod shapeT (.prod (.option (.list ewT)) .nat)) (.option (.list ewT))
    astepW :=
  astepP_computable (P := shapeT) (B := ewT) (fun _ => eW) (Computable.const _)
    (fun x => Shape.wtokL x.1 x.2) wtokL_computable (fun x => tensW x.2.1 x.2.2) tensW_computable

/-! ### The operations of the algebra of symbolic values -/

/-- `Shape.allSym` in a program. -/
def allSymBE (S : Expr Γ shapeT) : Expr Γ (.list genT) :=
  append (symGensE S) (flatMap (range (nsymE S)) (map (range (nsymE S.weaken))
    (.pair (cons (natAdd v1 (.const 2)) (cons (natAdd v0 (.const 2)) (cons (.const 1) nil)))
      (.pair (cons (natAdd v0 (.const 2)) (cons (natAdd v1 (.const 2)) (cons (.const 1) nil)))
        (swapIdxE S.weaken.weaken v1 v0)))))

/-- The program `allSymBE` evaluates to `Shape.allSym (S.eval env)`. -/
@[simp] theorem eval_allSymBE (env : Env Γ) (S : Expr Γ shapeT) :
    (allSymBE S).eval env = Shape.allSym (S.eval env) := by
  simp [allSymBE, Shape.allSym, Shape.swapGens, encW]

/-- `Shape.gen` in a program. -/
def genBE (S : Expr Γ shapeT) (k : Expr Γ .nat) : Expr Γ genT := getD (allSymBE S) k ([], [], 0)

/-- The program `genBE` evaluates to `Shape.gen (S.eval env) (k.eval env)`. -/
@[simp] theorem eval_genBE (env : Env Γ) (S : Expr Γ shapeT) (k : Expr Γ .nat) :
    (genBE S k).eval env = Shape.gen (S.eval env) (k.eval env) := by
  simp [genBE, Shape.gen]

/-- The algebra of symbolic values at the unknown matrices of a shape. -/
abbrev SA (s : Shape) : TAlg EW (Option (EW × EW × SM)) := s.stvAlg s.mvar

set_option maxHeartbeats 1000000 in
/-- The identity term is computable. -/
theorem idT_computable : TComputable (.prod shapeT ewT) bvT fun x => (SA x.1).idT x.2 :=
  tcomp_of (some (.pair (snd v0) (.pair (snd v0) (sPE (fst v0) (snd (snd v0)))))) rfl _ fun x => by
    simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The composite term is computable. -/
theorem compT_computable : TComputable (.prod shapeT (.prod bvT bvT)) bvT fun x => (SA x.1).compT x.2.1 x.2.2 :=
  tcomp_of (.optCase (fst (snd v0)) (.const none) (.optCase (snd (snd v1)) (.const none)
    (.cond (tokEqE (fst (fst (snd v1))) (fst (fst v0)))
      (some (.pair (fst v1) (.pair (fst (snd v0))
        (scompE (fst v2) (snd (fst v1)) (snd (fst (snd v1))) (snd (fst (snd v0))) (snd (snd v0)) (snd (snd v1))))))
      (.const none)))) rfl _ fun x => by
    obtain ⟨S, F, G⟩ := x
    rcases F with _ | ⟨U, V, F⟩ <;> rcases G with _ | ⟨V', W, G⟩
    · rfl
    · rfl
    · rfl
    · by_cases h : V.1 = V'.1 <;> simp [Shape.stvAlg, h]

set_option maxHeartbeats 1000000 in
/-- The tensor term is computable. -/
theorem tensT_computable : TComputable (.prod shapeT (.prod bvT bvT)) bvT fun x => (SA x.1).tensT x.2.1 x.2.2 :=
  tcomp_of (.optCase (fst (snd v0)) (.const none) (.optCase (snd (snd v1)) (.const none)
    (some (.pair (tensWE (fst v1) (fst v0)) (.pair (tensWE (fst (snd v1)) (fst (snd v0)))
      (stensE (fst v2) (snd (fst v1)) (snd (fst (snd v1))) (snd (fst v0)) (snd (fst (snd v0)))
        (snd (snd v1)) (snd (snd v0)))))))) rfl _ fun x => by
    obtain ⟨S, F, G⟩ := x
    rcases F with _ | ⟨U, V, F⟩ <;> rcases G with _ | ⟨U', V', G⟩
    · rfl
    · rfl
    · rfl
    · simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The adjoint term is computable. -/
theorem adjT_computable : TComputable (.prod shapeT bvT) bvT fun x => (SA x.1).adjT x.2 :=
  tcomp_of (.optCase (snd v0) (.const none)
    (some (.pair (fst (snd v0)) (.pair (fst v0) (sadjE (fst v1) (snd (fst v0)) (snd (fst (snd v0))) (snd (snd v0)))))))
    rfl _ fun x => by
    obtain ⟨S, F⟩ := x
    rcases F with _ | ⟨U, V, F⟩
    · rfl
    · simp [Shape.stvAlg]

/-- Arguments of the associators: a shape and three words on data. -/
abbrev a3T : Ty := .prod shapeT (.prod ewT (.prod ewT ewT))

set_option maxHeartbeats 1000000 in
/-- The associator term is computable. -/
theorem assocT_computable : TComputable a3T bvT fun x => (SA x.1).assocT x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of (some (.pair (tensWE (tensWE (fst (snd v0)) (fst (snd (snd v0)))) (snd (snd (snd v0))))
    (.pair (tensWE (fst (snd v0)) (tensWE (fst (snd (snd v0))) (snd (snd (snd v0)))))
      (sAE (fst v0) (snd (fst (snd v0))) (snd (fst (snd (snd v0)))) (snd (snd (snd (snd v0))))))))
    rfl _ fun x => by simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The inverse associator term is computable. -/
theorem assocIT_computable : TComputable a3T bvT fun x => (SA x.1).assocIT x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of (some (.pair (tensWE (fst (snd v0)) (tensWE (fst (snd (snd v0))) (snd (snd (snd v0)))))
    (.pair (tensWE (tensWE (fst (snd v0)) (fst (snd (snd v0)))) (snd (snd (snd v0))))
      (sAIE (fst v0) (snd (fst (snd v0))) (snd (fst (snd (snd v0)))) (snd (snd (snd (snd v0))))))))
    rfl _ fun x => by simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The left unitor term is computable. -/
theorem luT_computable : TComputable (.prod shapeT ewT) bvT fun x => (SA x.1).luT x.2 :=
  tcomp_of (some (.pair (tensWE (.const eW) (snd v0)) (.pair (snd v0) (sluE (fst v0) (snd (snd v0))))))
    rfl _ fun x => by simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The inverse left unitor term is computable. -/
theorem luIT_computable : TComputable (.prod shapeT ewT) bvT fun x => (SA x.1).luIT x.2 :=
  tcomp_of (some (.pair (snd v0) (.pair (tensWE (.const eW) (snd v0)) (sluIE (fst v0) (snd (snd v0))))))
    rfl _ fun x => by simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The right unitor term is computable. -/
theorem ruT_computable : TComputable (.prod shapeT ewT) bvT fun x => (SA x.1).ruT x.2 :=
  tcomp_of (some (.pair (tensWE (snd v0) (.const eW)) (.pair (snd v0) (sruE (fst v0) (snd (snd v0))))))
    rfl _ fun x => by simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The inverse right unitor term is computable. -/
theorem ruIT_computable : TComputable (.prod shapeT ewT) bvT fun x => (SA x.1).ruIT x.2 :=
  tcomp_of (some (.pair (snd v0) (.pair (tensWE (snd v0) (.const eW)) (sruIE (fst v0) (snd (snd v0))))))
    rfl _ fun x => by simp [Shape.stvAlg]

set_option maxHeartbeats 1000000 in
/-- The generator term is computable. -/
theorem genT_computable : TComputable (.prod shapeT .nat) bvT fun x => (SA x.1).genT x.2 :=
  tcomp_of (.cond (natLt (snd v0) (length (allSymBE (fst v0))))
    (some (.pair (.pair (nrmE (fst v0) (fst (genBE (fst v0) (snd v0)))) (slTE (fst v0) (fst (genBE (fst v0) (snd v0)))))
      (.pair (.pair (nrmE (fst v0) (fst (snd (genBE (fst v0) (snd v0)))))
          (slTE (fst v0) (fst (snd (genBE (fst v0) (snd v0))))))
        (mvarE (fst v0) (snd (snd (genBE (fst v0) (snd v0))))))))
    (.const none)) rfl _ fun x => by
    by_cases h : x.2 < (Shape.allSym x.1).length <;> simp [Shape.stvAlg, h]

/-! ### The stack fold -/

/-- The arguments of a step: shape, stacks, token. -/
abbrev tArgT : Ty := .prod shapeT (.prod (.option stkT) .nat)

/-- The operation of an odd token: context the operation, the stacks, the arguments. -/
def ostepP : Expr [.nat, stkT, tArgT] (.option stkT) :=
  .cond (natEq v0 (.const 0))
    (.listCase (fst v1) (.const none)
      (some (.pair v1 (cons (.comp (σ := .prod shapeT ewT) (τ := bvT) _ idT_computable (.pair (fst y4) v0)) (snd v3)))))
  (.cond (natEq v0 (.const 1))
    (.listCase (snd v1) (.const none) (.listCase v1 (.const none)
      (some (.pair (fst y5) (cons (.comp (σ := .prod shapeT (.prod bvT bvT)) (τ := bvT) _ compT_computable
        (.pair (fst y6) (.pair v0 v2))) v1)))))
  (.cond (natEq v0 (.const 2))
    (.listCase (snd v1) (.const none) (.listCase v1 (.const none)
      (some (.pair (fst y5) (cons (.comp (σ := .prod shapeT (.prod bvT bvT)) (τ := bvT) _ tensT_computable
        (.pair (fst y6) (.pair v0 v2))) v1)))))
  (.cond (natEq v0 (.const 3))
    (.listCase (snd v1) (.const none)
      (some (.pair (fst v3) (cons (.comp (σ := .prod shapeT bvT) (τ := bvT) _ adjT_computable (.pair (fst y4) v0)) v1))))
  (.cond (natEq v0 (.const 4))
    (.listCase (fst v1) (.const none) (.listCase v1 (.const none) (.listCase v1 (.const none)
      (some (.pair v1 (cons (.comp (σ := a3T) (τ := bvT) _ assocT_computable (.pair (fst y8) (.pair v0 (.pair v2 y4))))
        (snd y7)))))))
  (.cond (natEq v0 (.const 5))
    (.listCase (fst v1) (.const none) (.listCase v1 (.const none) (.listCase v1 (.const none)
      (some (.pair v1 (cons (.comp (σ := a3T) (τ := bvT) _ assocIT_computable (.pair (fst y8) (.pair v0 (.pair v2 y4))))
        (snd y7)))))))
  (.cond (natEq v0 (.const 6))
    (.listCase (fst v1) (.const none)
      (some (.pair v1 (cons (.comp (σ := .prod shapeT ewT) (τ := bvT) _ luT_computable (.pair (fst y4) v0)) (snd v3)))))
  (.cond (natEq v0 (.const 7))
    (.listCase (fst v1) (.const none)
      (some (.pair v1 (cons (.comp (σ := .prod shapeT ewT) (τ := bvT) _ luIT_computable (.pair (fst y4) v0)) (snd v3)))))
  (.cond (natEq v0 (.const 8))
    (.listCase (fst v1) (.const none)
      (some (.pair v1 (cons (.comp (σ := .prod shapeT ewT) (τ := bvT) _ ruT_computable (.pair (fst y4) v0)) (snd v3)))))
  (.cond (natEq v0 (.const 9))
    (.listCase (fst v1) (.const none)
      (some (.pair v1 (cons (.comp (σ := .prod shapeT ewT) (τ := bvT) _ ruIT_computable (.pair (fst y4) v0)) (snd v3)))))
    (some (.pair (fst v1) (cons (.comp (σ := .prod shapeT .nat) (τ := bvT) _ genT_computable
      (.pair (fst v2) (natSub v0 (.const 10)))) (snd v1)))))))))))))

set_option maxHeartbeats 4000000 in
/-- The program `ostepP` evaluates to `(SA x.1).ostep o ws ts`. -/
theorem eval_ostepP (o : ℕ) (ws : List EW) (ts : List (Option (EW × EW × SM))) (x : tArgT.denote) :
    ostepP.eval (o, (ws, ts), x, ()) = (SA x.1).ostep o ws ts := by
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;>
    rcases ws with _ | ⟨W, _ | ⟨V, _ | ⟨U, ws⟩⟩⟩ <;> rcases ts with _ | ⟨g, _ | ⟨f, ts⟩⟩ <;> rfl

/-- One step of the fold of the algebra of symbolic values. -/
def tstepP : Expr [tArgT] (.option stkT) :=
  .optCase (fst (snd v0)) (.const none)
    (.cond (natEq (natModE (snd (snd v1)) (.const 2)) (.const 0))
      (.optCase (.comp (σ := .prod shapeT (.prod (.option (.list ewT)) .nat)) (τ := .option (.list ewT)) astepW
          astepW_computable (.pair (fst v1) (.pair (some (fst v0)) (natDiv (snd (snd v1)) (.const 2)))))
        (.const none) (some (.pair v0 (snd v1))))
      (.let_ (natDiv (natSub (snd (snd v1)) (.const 1)) (.const 2)) ostepP))

/-- The program `tstepP` evaluates to `(SA x.1).step eW (Shape.wtokL x.1) tensW x.2.1 x.2.2`. -/
theorem eval_tstepP (x : tArgT.denote) :
    tstepP.eval (x, ()) = (SA x.1).step eW (Shape.wtokL x.1) tensW x.2.1 x.2.2 := by
  obtain ⟨S, st, t⟩ := x
  rcases st with _ | ⟨ws, ts⟩
  · rfl
  · by_cases h : t % 2 = 0
    · simp only [tstepP, eval_optCase, eval_cond, eval_natEq, eval_natModE, eval_snd, eval_v0, eval_v1,
        eval_const, h, decide_true, Bool.cond_true, eval_compE, eval_pair, eval_fst, eval_some, eval_natDiv]
      first | rw [TAlg.step, ite_of h] | (rw [TAlg.step]; dsimp only; rw [ite_of h])
      rcases hB : astep eW (Shape.wtokL S) tensW (some ws) (t / 2) with _ | ws' <;>
        simp only [astepW, hB, Option.map_none, Option.map_some]
    · simp only [tstepP, eval_optCase, eval_cond, eval_natEq, eval_natModE, eval_snd, eval_v0, eval_v1,
        eval_const, h, decide_false, Bool.cond_false, eval_let, eval_natDiv, eval_natSub]
      first | rw [TAlg.step, ite_of_not h] | (rw [TAlg.step]; dsimp only; rw [ite_of_not h])
      exact eval_ostepP ((t - 1) / 2) ws ts (S, some (ws, ts), t)

/-- The listing step is computable. -/
theorem step_computable : TComputable tArgT (.option stkT) fun x => (SA x.1).step eW (Shape.wtokL x.1) tensW x.2.1 x.2.2 :=
  tcomp_of tstepP rfl _ eval_tstepP

/-- `Shape.stvTok` at the unknown matrices. -/
def stvTokP : Expr [.prod shapeT (.list .nat)] bvT :=
  .optCase (.fold (snd v0) (.const (Option.some (([] : List EW), ([] : List (Option (EW × EW × SM))))))
      (.comp (σ := tArgT) (τ := .option stkT) _ step_computable (.pair (fst v2) (.pair v1 v0))))
    (.const none)
    (.listCase (fst v0) (.listCase (snd v0) (.const none) (.listCase v1 v0 (.const none))) (.const none))

/-- The program `stvTokP` evaluates to `Shape.stvTok x.1 (Shape.mvar x.1) x.2`. -/
theorem eval_stvTokP (x : (Ty.prod shapeT (.list .nat)).denote) :
    stvTokP.eval (x, ()) = Shape.stvTok x.1 (Shape.mvar x.1) x.2 := by
  obtain ⟨S, l⟩ := x
  unfold Shape.stvTok TAlg.decA
  change (fun F : Option stkT.denote => Option.casesOn (motive := fun _ => bvT.denote) F none
      fun st => List.casesOn (motive := fun _ => bvT.denote) st.1
        (List.casesOn (motive := fun _ => bvT.denote) st.2 none fun x xs =>
          List.casesOn (motive := fun _ => bvT.denote) xs x fun _ _ => none) fun _ _ => none)
    (l.foldl (fun acc t => (SA S).step eW (Shape.wtokL S) tensW acc t) (Option.some ([], []))) = _
  generalize l.foldl (fun acc t => (SA S).step eW (Shape.wtokL S) tensW acc t) (Option.some ([], [])) = F
  rcases F with _ | ⟨_ | ⟨w, ws⟩, _ | ⟨b, _ | ⟨b', bs⟩⟩⟩ <;> rfl

/-- **The symbolic value of the diagram of a token list is computable.** -/
theorem stvTok_computable :
    TComputable (.prod shapeT (.list .nat)) bvT fun x => Shape.stvTok x.1 (Shape.mvar x.1) x.2 :=
  tcomp_of stvTokP rfl _ eval_stvTokP

/-- `Shape.stvTok` in a program. -/
def stvTokE (S : Expr Γ shapeT) (t : Expr Γ (.list .nat)) : Expr Γ bvT :=
  .comp (σ := .prod shapeT (.list .nat)) (τ := bvT) _ stvTok_computable (.pair S t)

/-- The program `stvTokE` evaluates to `Shape.stvTok (S.eval env) (Shape.mvar (S.eval env)) (t.eval
    env)`. -/
@[simp] theorem eval_stvTokE (env : Env Γ) (S : Expr Γ shapeT) (t : Expr Γ (.list .nat)) :
    (stvTokE S t).eval env = Shape.stvTok (S.eval env) (Shape.mvar (S.eval env)) (t.eval env) := rfl

/-! ### Listed values and listed terms -/

/-- A filter map is the flat map of the optional values as lists. -/
theorem filterMap_eq_flatMap' {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filterMap_cons, h, ih]

/-- `Shape.slvalsT` at the unknown matrices: arguments shape and two token words. -/
def slvalsTP : Expr [.prod shapeT (.prod (.list .nat) (.list .nat))] (.list smT) :=
  flatMap (queriesE (fst v0))
    (.cond (and (tokEqE (nrmE (fst v1) (fst v0)) (nrmE (fst v1) (fst (snd v1))))
        (tokEqE (nrmE (fst v1) (fst (snd v0))) (nrmE (fst v1) (snd (snd v1)))))
      (flatMap (snd (snd v0))
        (.optCase (stvTokE (fst v2) v0) nil
          (.cond (and (tokEqE (fst (fst v0)) (nrmE (fst v3) (fst (snd v3))))
              (tokEqE (fst (fst (snd v0))) (nrmE (fst v3) (snd (snd v3)))))
            (cons (snd (snd v0)) nil) nil)))
      nil)

set_option maxHeartbeats 1000000 in
/-- The program `slvalsTP` evaluates to `Shape.slvalsT x.1 (Shape.mvar x.1) x.2.1 x.2.2`. -/
theorem eval_slvalsTP (x : (Ty.prod shapeT (.prod (.list .nat) (.list .nat))).denote) :
    slvalsTP.eval (x, ()) = Shape.slvalsT x.1 (Shape.mvar x.1) x.2.1 x.2.2 := by
  obtain ⟨S, u, v⟩ := x
  simp only [slvalsTP, Shape.slvalsT, eval_flatMap, eval_queriesE, eval_fst, eval_v0]
  refine List.flatMap_congr fun e _ => ?_
  by_cases h : nrm S e.1 = nrm S u ∧ nrm S e.2.1 = nrm S v
  · rw [ite_of h, filterMap_eq_flatMap']
    simp only [eval_cond, eval_and, eval_tokEqE, eval_nrmE, eval_fst, eval_snd, eval_v0, eval_v1, h.1, h.2,
      decide_true, Bool.and_self, Bool.cond_true, eval_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    simp only [eval_optCase, eval_stvTokE, eval_v0, eval_v2, eval_fst]
    rcases Shape.stvTok S (Shape.mvar S) t with _ | ⟨U, V, F⟩
    · rfl
    · by_cases h' : U.1 = nrm S u ∧ V.1 = nrm S v
      · simp [Shape.satT, h'.1, h'.2]
      · simp only [Shape.satT, ite_of_not h']
        by_cases h₁ : U.1 = nrm S u
        · have h₂ : ¬ V.1 = nrm S v := fun h₂ => h' ⟨h₁, h₂⟩
          simp [h₁, h₂]
        · simp [h₁]
  · rw [ite_of_not h]
    by_cases h₁ : nrm S e.1 = nrm S u
    · have h₂ : ¬ nrm S e.2.1 = nrm S v := fun h₂ => h ⟨h₁, h₂⟩
      simp [h₁, h₂]
    · simp [h₁]

/-- **The symbolic listed values of two token words are computable.** -/
theorem slvalsT_computable : TComputable (.prod shapeT (.prod (.list .nat) (.list .nat))) (.list smT)
    fun x => Shape.slvalsT x.1 (Shape.mvar x.1) x.2.1 x.2.2 :=
  tcomp_of slvalsTP rfl _ eval_slvalsTP

/-- `Shape.slvalsT` in a program. -/
def slvalsTE (S : Expr Γ shapeT) (u v : Expr Γ (.list .nat)) : Expr Γ (.list smT) :=
  .comp (σ := .prod shapeT (.prod (.list .nat) (.list .nat))) (τ := .list smT) _ slvalsT_computable
    (.pair S (.pair u v))

/-- The program `slvalsTE` evaluates to `Shape.slvalsT` at the values of its arguments. -/
@[simp] theorem eval_slvalsTE (env : Env Γ) (S : Expr Γ shapeT) (u v : Expr Γ (.list .nat)) :
    (slvalsTE S u v).eval env = Shape.slvalsT (S.eval env) (Shape.mvar (S.eval env)) (u.eval env) (v.eval env) := rfl

/-- The arguments of the listed terms: shape, remainder codes `i`, `j`, token words `u`, `v`. -/
abbrev htT : Ty := .prod shapeT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))

/-- `Shape.shtermsT` at the unknown matrices. -/
def shtermsTP : Expr [htT] (.list smT) :=
  let S := fst v0
  let ki := fst (snd v0)
  let kj := fst (snd (snd v0))
  let u := fst (snd (snd (snd v0)))
  let v := snd (snd (snd (snd v0)))
  append
    (flatMap (bmapsE S)
      (.cond (and (natEq (fst v0) (ocodeNE (fst v1) (fst (snd v1))))
          (natEq (fst (snd v0)) (ocodeNE (fst v1) (fst (snd (snd v1))))))
        (map (slvalsTE (fst v1) (fst (snd (snd (snd v1))))
            (append (append (nrmE (fst v1) (fst (snd (snd v0)))) (nrmE (fst v1) (snd (snd (snd (snd v1))))))
              (cons (.const 1) nil)))
          (stermE (fst v2) (rlNE (fst v2) (fst (snd v2))) (slTE (fst v2) (fst (snd (snd (snd v2)))))
            (slTE (fst v2) (fst (snd (snd v1)))) (slTE (fst v2) (snd (snd (snd (snd v2)))))
            (rlNE (fst v2) (fst (snd (snd v2)))) (mvarE (fst v2) (snd (snd (snd v1)))) v0))
        nil))
    (.cond (natEq (ocodeNE S ki) (ocodeNE S kj))
      (map (slvalsTE S u (append (append (cons (.const 0) nil) (nrmE S v)) (cons (.const 1) nil)))
        (stermE (fst v1) (rlNE (fst v1) (fst (snd v1))) (slTE (fst v1) (fst (snd (snd (snd v1)))))
          (cons (.const 0) nil) (slTE (fst v1) (snd (snd (snd (snd v1))))) (rlNE (fst v1) (fst (snd (snd v1))))
          (sruE (fst v1) (rlNE (fst v1) (fst (snd v1)))) v0))
      nil)

set_option maxHeartbeats 1000000 in
/-- The program `shtermsTP` evaluates to `Shape.shtermsT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1
    x.2.2.2.1 x.2.2.2.2`. -/
theorem eval_shtermsTP (x : htT.denote) :
    shtermsTP.eval (x, ()) = Shape.shtermsT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  obtain ⟨S, ki, kj, u, v⟩ := x
  simp only [shtermsTP, Shape.shtermsT, eval_append, eval_flatMap, eval_bmapsE, eval_fst, eval_v0]
  congr 1
  · refine List.flatMap_congr fun b _ => ?_
    by_cases h : b.1 = Shape.ocode S (Shape.odec S ki) ∧ b.2.1 = Shape.ocode S (Shape.odec S kj)
    · rw [ite_of h]
      simp [h.1, h.2]
    · rw [ite_of_not h]
      by_cases h₁ : b.1 = Shape.ocode S (Shape.odec S ki)
      · have h₂ : ¬ b.2.1 = Shape.ocode S (Shape.odec S kj) := fun h₂ => h ⟨h₁, h₂⟩
        simp [h₁, h₂]
      · simp [h₁]
  · by_cases h : Shape.ocode S (Shape.odec S ki) = Shape.ocode S (Shape.odec S kj)
    · rw [ite_of h]; simp [h]
    · rw [ite_of_not h]; simp [h]

set_option maxHeartbeats 1000000 in
/-- **The symbolic listed terms of `H(iU, jV)` on data are computable.** -/
theorem shtermsT_computable : TComputable htT (.list smT)
    fun x => Shape.shtermsT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  tcomp_of shtermsTP rfl _ eval_shtermsTP

/-- `Shape.shtermsT` in a program. -/
def shtermsTE (S : Expr Γ shapeT) (ki kj : Expr Γ .nat) (u v : Expr Γ (.list .nat)) : Expr Γ (.list smT) :=
  .comp (σ := htT) (τ := .list smT) _ shtermsT_computable (.pair S (.pair ki (.pair kj (.pair u v))))

/-- The program `shtermsTE` evaluates to `Shape.shtermsT` at the values of its arguments. -/
@[simp] theorem eval_shtermsTE (env : Env Γ) (S : Expr Γ shapeT) (ki kj : Expr Γ .nat) (u v : Expr Γ (.list .nat)) :
    (shtermsTE S ki kj u v).eval env =
      Shape.shtermsT (S.eval env) (Shape.mvar (S.eval env)) (ki.eval env) (kj.eval env) (u.eval env) (v.eval env) := rfl

end SymPlGH.Decision.Compile.Bal.Prog
