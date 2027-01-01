module

public import SymPlGH.Decision.Compile.Bal.Univ.ProgSent1

/-!
# Programs for the codes of the formulas of the sentence of a spanning prefix

Lemma 43.1, computing the list, and Theorem 45.2. The codes of the unitary
checks, of carrying a reading, of the compatibility condition for a pair and for a dimension sequence, and of the
conclusion of the sentence are computable (`pairC_computable`, `hypC_computable`, `concC_computable`).
Throughout the two words of the query are given by word tokens `u`, `v`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Compile.Bal.Prog

/-- The program applying a computable function evaluates to the function at the value of its
    argument. -/
@[simp] theorem eval_compX {Γ : List Ty} {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Computable f)
    (a : Expr Γ σ) (env : Env Γ) : (Expr.comp f hf a).eval env = f (a.eval env) := rfl

/-! ### Codes of connectives -/

/-- The code of `.not`. -/
def notCode (c : List Token) : List Token := c ++ [(5, noAtom)]
/-- The code of `impF`. -/
def impCode (a b : List Token) : List Token := a ++ [(5, noAtom)] ++ b ++ [(4, noAtom)]
/-- The code of `.and`. -/
def and2Code (a b : List Token) : List Token := a ++ b ++ [(3, noAtom)]
/-- The code of `allN`. -/
def allNCode (m : ℕ) (c : List Token) : List Token := notCode (exTokens m (notCode c))

/-- The code of an implication is the implication code of the codes. -/
theorem code_impF (φ ψ : RFormula) : (impF φ ψ).code = impCode φ.code ψ.code := by
  simp [impF, RFormula.code, impCode]

/-- The code of `allN m φ` is the universal code of `m` and the code of `φ`. -/
theorem code_allN (m : ℕ) (φ : RFormula) : (allN m φ).code = allNCode m φ.code := by
  simp [allN, RFormula.code, code_exN, allNCode, notCode]

variable {Γ : List Ty}

/-- The code of the negation of a formula. -/
def notCodeE (c : Expr Γ (.list tokenT)) : Expr Γ (.list tokenT) := append c (.const [(5, noAtom)])
/-- The code of an implication. -/
def impCodeE (a b : Expr Γ (.list tokenT)) : Expr Γ (.list tokenT) :=
  append (append (append a (.const [(5, noAtom)])) b) (.const [(4, noAtom)])
/-- The code of a conjunction. -/
def and2CodeE (a b : Expr Γ (.list tokenT)) : Expr Γ (.list tokenT) := append (append a b) (.const [(3, noAtom)])
/-- The code of a universal quantification over `m` variables, as `¬ ∃ ¬`. -/
def allNCodeE (m : Expr Γ .nat) (c : Expr Γ (.list tokenT)) : Expr Γ (.list tokenT) :=
  notCodeE (exTokensE m (notCodeE c))

/-- The program `impCodeE` evaluates to `impCode (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_impCodeE (env : Env Γ) (a b : Expr Γ (.list tokenT)) :
    (impCodeE a b).eval env = impCode (a.eval env) (b.eval env) := by simp [impCodeE, impCode]
/-- The program `and2CodeE` evaluates to `and2Code (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_and2CodeE (env : Env Γ) (a b : Expr Γ (.list tokenT)) :
    (and2CodeE a b).eval env = and2Code (a.eval env) (b.eval env) := by simp [and2CodeE, and2Code]
/-- The program `allNCodeE` evaluates to `allNCode (m.eval env) (c.eval env)`. -/
@[simp] theorem eval_allNCodeE (env : Env Γ) (m : Expr Γ .nat) (c : Expr Γ (.list tokenT)) :
    (allNCodeE m c).eval env = allNCode (m.eval env) (c.eval env) := by
  simp [allNCodeE, allNCode, notCodeE, notCode]

/-! ### Symbolic matrices of unknowns -/

/-- `uS` in a program. -/
def uSE (n : Expr Γ .nat) : Expr Γ smT := tabE n n (cpVar (npairE v1 v0))
/-- The program `uSE` evaluates to `uS (n.eval env)`. -/
@[simp] theorem eval_uSE (env : Env Γ) (n : Expr Γ .nat) : (uSE n).eval env = uS (n.eval env) := by
  simp [uSE, uS, tabV]

/-- `wS` with the word sizes given. -/
def wSE (rY cX o i : Expr Γ .nat) : Expr Γ smT :=
  tabE rY cX (cpVar (natAdd o.weaken.weaken (iWE i.weaken.weaken v1 v0)))
/-- The program `wSE` evaluates to `tabV` at the values of its arguments. -/
@[simp] theorem eval_wSE (env : Env Γ) (rY cX o i : Expr Γ .nat) :
    (wSE rY cX o i).eval env = tabV (rY.eval env) (cX.eval env) fun r c => o.eval env + iW (i.eval env) r c := by
  simp [wSE, tabV]

/-- The symbolic matrix `wS` is the table of unknowns at the indices `o + iW i r c`. -/
theorem wS_eq (X Y : Word Bool) (o n i : ℕ) :
    wS X Y o n i = tabV (sz n Y) (sz n X) fun r c => o + iW i r c := rfl

/-! ### The unitary checks and carrying -/

/-- `factT` in a program. -/
def factTE (n : Expr Γ .nat) (U : Expr Γ smT) (u : Expr Γ (.list .nat)) : Expr Γ (.prod .nat smT) :=
  .comp (σ := .prod (.prod .nat smT) (.list .nat)) (τ := .prod .nat smT) _ factT_computable (.pair (.pair n U) u)
/-- The program `factTE` evaluates to `factT (n.eval env) (U.eval env) (u.eval env)`. -/
@[simp] theorem eval_factTE (env : Env Γ) (n : Expr Γ .nat) (U : Expr Γ smT) (u : Expr Γ (.list .nat)) :
    (factTE n U u).eval env = factT (n.eval env) (U.eval env) (u.eval env) := rfl

/-- The code of the unit formula is a total computable program. -/
theorem unitC_computable : TComputable .nat (.list tokenT) fun n => (unitF n).code :=
  tcomp_of (and2CodeE (eqCodeE v0 v0 (mulSE v0 v0 v0 (uSE v0) (adjSE v0 v0 (uSE v0))) (idSE v0))
    (eqCodeE v0 v0 (mulSE v0 v0 v0 (adjSE v0 v0 (uSE v0)) (uSE v0)) (idSE v0))) rfl _ fun n => by
    simp [unitF, RFormula.code, and2Code]

/-- Arguments of carrying: generators, offset, dimension, two readings. -/
abbrev cArg : Ty := .prod (.list genT) (.prod .nat (.prod .nat (.prod .nat .nat)))

/-- The carrying formula is the conjunction of the intertwining equations at the generators of kind
    zero. -/
theorem carriesF_eq (gs : GenL) (o n i j : ℕ) : carriesF gs o n i j =
    andF ((List.range gs.length).flatMap fun g => if gkind gs g = 0 then
      [eqF (sz n (gtgt gs g)) (sz n (gsrc gs g))
        (mulS (sz n (gtgt gs g)) (sz n (gtgt gs g)) (sz n (gsrc gs g)) (factS n (uS n) (gtgt gs g)) (tS gs o n i g))
        (mulS (sz n (gtgt gs g)) (sz n (gsrc gs g)) (sz n (gsrc gs g)) (tS gs o n j g) (factS n (uS n) (gsrc gs g)))]
      else []) := by
  unfold carriesF
  congr 1
  rw [List.filterMap_eq_flatMap_toList]
  congr 1; funext g
  split_ifs <;> rfl

/-- The codes of the carrying formulas are computable. -/
theorem carriesC_computable : TComputable cArg (.list tokenT)
    fun x => (carriesF x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).code := by
  refine tcomp_of (andCodeE (flatMap (range (length (fst v0)))
    (.let_ (fst (getD (fst v1) v0 ([], [], 0))) (.let_ (fst (snd (getD (fst v2) v1 ([], [], 0))))
      (.cond (natEq (snd (snd (getD (fst v3) v2 ([], [], 0)))) (.const 0))
        (cons (eqCodeE (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v0))
            (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v1))
          (mulSE (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v0))
            (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v0))
            (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v1))
            (snd (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v0))
            (.comp (σ := tArg) (τ := smT) _ tSf_computable (.pair (fst v3) (.pair (fst (snd v3))
              (.pair (fst (snd (snd v3))) (.pair (fst (snd (snd (snd v3)))) v2))))))
          (mulSE (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v0))
            (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v1))
            (fst (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v1))
            (.comp (σ := tArg) (τ := smT) _ tSf_computable (.pair (fst v3) (.pair (fst (snd v3))
              (.pair (fst (snd (snd v3))) (.pair (snd (snd (snd (snd v3)))) v2)))))
            (snd (factTE (fst (snd (snd v3))) (uSE (fst (snd (snd v3)))) v1)))) nil)
        nil))))) rfl _ fun x => ?_
  obtain ⟨gs, o, n, i, j⟩ := x
  rw [carriesF_eq, code_andF]
  simp only [eval_andCodeE, eval_flatMap, eval_range, eval_length, eval_let, eval_cond, eval_natEq,
    eval_getD, eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_v3, eval_const, eval_cons, eval_eqCodeE,
    eval_mulSE, eval_factTE, eval_uSE, eval_pair, factT_eq, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun g _ => ?_
  simp only [gkind, gtgt, gsrc, List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp only [h, decide_true, Bool.cond_true, List.map_cons, List.map_nil, Expr.eval]
    rfl
  · simp [h]

/-! ### The compatibility condition for a pair -/

/-- Arguments of a pair: generators, word tokens of the two words, dimension, two readings. -/
abbrev prArg : Ty := .prod (.list genT) (.prod (.list .nat) (.prod (.list .nat) (.prod .nat (.prod .nat .nat))))

/-- The codes of the pair formulas are computable. -/
theorem pairC_computable : TComputable prArg (.list tokenT)
    fun x => (pairF x.1 (wB (decW x.2.1)) (wB (decW x.2.2.1)) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).code := by
  refine tcomp_of
    (allNCodeE (natMul (.const 2) (npairE (fst (snd (snd (snd v0)))) (fst (snd (snd (snd v0))))))
      (impCodeE (and2CodeE (.comp (σ := .nat) (τ := .list tokenT) _ unitC_computable (fst (snd (snd (snd v0)))))
          (.comp (σ := cArg) (τ := .list tokenT) _ carriesC_computable
            (.pair (fst v0) (.pair (npairE (fst (snd (snd (snd v0)))) (fst (snd (snd (snd v0)))))
              (.pair (fst (snd (snd (snd v0)))) (snd (snd (snd (snd v0)))))))))
        (eqCodeE (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
          (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))
          (mulSE (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
            (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
            (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))
            (snd (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
            (wSE (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
              (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))
              (npairE (fst (snd (snd (snd v0)))) (fst (snd (snd (snd v0)))))
              (fst (snd (snd (snd (snd v0)))))))
          (mulSE (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
            (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))
            (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))
            (wSE (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd (snd v0)))))
              (fst (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))
              (npairE (fst (snd (snd (snd v0)))) (fst (snd (snd (snd v0)))))
              (snd (snd (snd (snd (snd v0))))))
            (snd (factTE (fst (snd (snd (snd v0)))) (uSE (fst (snd (snd (snd v0))))) (fst (snd v0))))))))
    rfl _ fun x => ?_
  obtain ⟨gs, u, v, n, i, j⟩ := x
  simp only [pairF, code_allN, code_impF, RFormula.code, mU, wS_eq, eval_allNCodeE, eval_impCodeE,
    eval_and2CodeE, eval_compX, eval_eqCodeE, eval_mulSE, eval_factTE, eval_uSE, eval_wSE, eval_natMul,
    eval_npairE, eval_const, eval_fst, eval_snd, eval_v0, eval_pair, factT_eq, and2Code]

/-! ### The compatibility condition for a dimension sequence -/

/-- Arguments of the hypothesis: generators, word tokens of the two words, dimension sequence. -/
abbrev hArg : Ty := .prod (.list genT) (.prod (.list .nat) (.prod (.list .nat) (.list .nat)))

/-- The hypothesis formula is the conjunction of the pair formulas at the pairs of equal
    dimensions. -/
theorem hypF_eq (gs : GenL) (X Y : Word Bool) (ns : List ℕ) : hypF gs X Y ns =
    andF ((List.range ns.length).flatMap fun i => (List.range ns.length).flatMap fun j =>
      if ns.getD i 0 = ns.getD j 0 then [pairF gs X Y (ns.getD i 0) i j] else []) := by
  unfold hypF
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filterMap_eq_flatMap_toList]
  congr 1; funext j
  split_ifs <;> rfl

/-- The code of the hypothesis formula is a total computable program. -/
theorem hypC_computable : TComputable hArg (.list tokenT)
    fun x => (hypF x.1 (wB (decW x.2.1)) (wB (decW x.2.2.1)) x.2.2.2).code := by
  refine tcomp_of (andCodeE (flatMap (range (length (snd (snd (snd v0)))))
    (flatMap (range (length (snd (snd (snd v1)))))
      (.cond (natEq (getD (snd (snd (snd v2))) v1 0) (getD (snd (snd (snd v2))) v0 0))
        (cons (.comp (σ := prArg) (τ := .list tokenT) _ pairC_computable
          (.pair (fst v2) (.pair (fst (snd v2)) (.pair (fst (snd (snd v2)))
            (.pair (getD (snd (snd (snd v2))) v1 0) (.pair v1 v0)))))) nil) nil)))) rfl _ fun x => ?_
  obtain ⟨gs, u, v, ns⟩ := x
  rw [hypF_eq, code_andF]
  simp only [eval_andCodeE, eval_flatMap, eval_range, eval_length, eval_cond, eval_natEq, eval_getD,
    eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_cons, eval_pair, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => ?_
  split_ifs with h
  · simp only [h, decide_true, Bool.cond_true, List.map_cons, List.map_nil, eval_compX, eval_pair,
      eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_getD, eval_cons]
    rfl
  · have h' := h
    simp only [List.getD_eq_getElem?_getD] at h'
    simp [h']

end SymPlGH.Decision.Compile.Bal.Univ
