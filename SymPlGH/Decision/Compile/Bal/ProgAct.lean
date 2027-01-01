module

public import SymPlGH.Decision.Compile.Bal.ProgTop
public import SymPlGH.Decision.Compile.Bal.SlotData
/-!
# The sentence with the action checks is computable

See Section 35. Programs computing the codes of the formulas of the
action checks (`actC_computable`) and the code of the sentence with the action checks
(`compileAT_computable`, `Shape.compileA_code_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile

variable {Γ : List Ty}

/-- `strS`. -/
def strSE (n : Expr Γ .nat) (S : Expr Γ smT) : Expr Γ cpT := sumCPE (map (range n) (getEE S.weaken v0 v0))

/-- The program `strSE` evaluates to `strS (n.eval env) (S.eval env)`. -/
@[simp] theorem eval_strSE (env : Env Γ) (n : Expr Γ .nat) (S : Expr Γ smT) :
    (strSE n S).eval env = strS (n.eval env) (S.eval env) := by
  simp [strSE, strS]

/-- `sc`. -/
def scE (a : Expr Γ cpT) : Expr Γ smT := tabE (.const 1) (.const 1) a.weaken.weaken

/-- The program `scE` evaluates to `Shape.sc (a.eval env)`. -/
@[simp] theorem eval_scE (env : Env Γ) (a : Expr Γ cpT) : (scE a).eval env = Shape.sc (a.eval env) := by
  simp [scE, Shape.sc]

/-- `Shape.scst` at the unknown matrices. -/
def scstE (S : Expr Γ shapeT) (l i j : Expr Γ .nat) : Expr Γ cpT :=
  strSE (kdimE S) (mulSE (kdimE S) (kdimE S) (kdimE S)
    (mulSE (kdimE S) (kdimE S) (kdimE S) (sL1E S (.const 0) l) (sL1E S (.const 0) i)) (sL1E S (.const 0) j))

/-- The program `scstE` evaluates to `Shape.scst` at the values of its arguments. -/
@[simp] theorem eval_scstE (env : Env Γ) (S : Expr Γ shapeT) (l i j : Expr Γ .nat) :
    (scstE S l i j).eval env = Shape.scst (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) (i.eval env) (j.eval env) := by
  simp [scstE, Shape.scst]

/-! ### The pieces of the checks of a letter -/

end SymPlGH.Decision.Compile.Bal.Prog

namespace SymPlGH.Decision.Compile.Bal.Shape

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile

variable (s : Shape) (Ms : ℕ → SM) (g : ℕ)

/-- The products of the left actions on the letter `g`. -/
def lfMulL : List RFormula :=
  (List.range s.kdim).flatMap fun i => (List.range s.kdim).map fun j =>
    eqF (s.cdim (g + 1)) (s.cdim (g + 1))
      (mulS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.cdim (g + 1)) (s.sL1 Ms (g + 1) i) (s.sL1 Ms (g + 1) j))
      (sumS (s.cdim (g + 1)) (s.cdim (g + 1)) ((List.range s.kdim).map fun l =>
        scaleS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.scst Ms l i j) (s.sL1 Ms (g + 1) l)))

/-- The unit of the left actions on the letter `g`. -/
def lfUnitL : List RFormula :=
  [eqF (s.cdim (g + 1)) (s.cdim (g + 1)) (sumS (s.cdim (g + 1)) (s.cdim (g + 1)) ((List.range s.kdim).map fun i =>
    scaleS (s.cdim (g + 1)) (s.cdim (g + 1)) (strS s.kdim (s.sL1 Ms 0 i)) (s.sL1 Ms (g + 1) i))) (idS (s.cdim (g + 1)))]

/-- The adjoints of the left actions on the letter `g`. -/
def lfSaL : List RFormula :=
  (List.range s.kdim).map fun i =>
    eqF (s.cdim (g + 1)) (s.cdim (g + 1)) (adjS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.sL1 Ms (g + 1) i)) (s.sL1 Ms (g + 1) i)

/-- The products of the right actions on the letter `g`. -/
def lfMulR : List RFormula :=
  (List.range s.kdim).flatMap fun i => (List.range s.kdim).map fun j =>
    eqF (s.cdim (g + 1)) (s.cdim (g + 1))
      (mulS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.cdim (g + 1)) (s.sR1 Ms (g + 1) i) (s.sR1 Ms (g + 1) j))
      (sumS (s.cdim (g + 1)) (s.cdim (g + 1)) ((List.range s.kdim).map fun l =>
        scaleS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.scst Ms l j i) (s.sR1 Ms (g + 1) l)))

/-- The unit of the right actions on the letter `g`. -/
def lfUnitR : List RFormula :=
  [eqF (s.cdim (g + 1)) (s.cdim (g + 1)) (sumS (s.cdim (g + 1)) (s.cdim (g + 1)) ((List.range s.kdim).map fun i =>
    scaleS (s.cdim (g + 1)) (s.cdim (g + 1)) (strS s.kdim (s.sL1 Ms 0 i)) (s.sR1 Ms (g + 1) i))) (idS (s.cdim (g + 1)))]

/-- The adjoints of the right actions on the letter `g`. -/
def lfSaR : List RFormula :=
  (List.range s.kdim).map fun i =>
    eqF (s.cdim (g + 1)) (s.cdim (g + 1)) (adjS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.sR1 Ms (g + 1) i)) (s.sR1 Ms (g + 1) i)

/-- The commutation of the actions on the letter `g`. -/
def lfComm : List RFormula :=
  (List.range s.kdim).flatMap fun i => (List.range s.kdim).map fun j =>
    eqF (s.cdim (g + 1)) (s.cdim (g + 1))
      (mulS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.cdim (g + 1)) (s.sL1 Ms (g + 1) i) (s.sR1 Ms (g + 1) j))
      (mulS (s.cdim (g + 1)) (s.cdim (g + 1)) (s.cdim (g + 1)) (s.sR1 Ms (g + 1) j) (s.sL1 Ms (g + 1) i))

/-- The letter formulas are the seven families of letter checks. -/
theorem letF_split : s.letF Ms g = s.lfMulL Ms g ++ s.lfUnitL Ms g ++ s.lfSaL Ms g ++ s.lfMulR Ms g ++
    s.lfUnitR Ms g ++ s.lfSaR Ms g ++ s.lfComm Ms g := rfl

/-- The adjoints of the regular matrices. -/
def afSa : List RFormula :=
  (List.range s.kdim).map fun i => eqF s.kdim s.kdim (adjS s.kdim s.kdim (s.sL1 Ms 0 i)) (s.sL1 Ms 0 i)

/-- The orthonormality of the regular matrices. -/
def afOrth : List RFormula :=
  (List.range s.kdim).flatMap fun i => (List.range s.kdim).map fun j =>
    eqF 1 1 (sc (strS s.kdim (mulS s.kdim s.kdim s.kdim (s.sL1 Ms 0 i) (s.sL1 Ms 0 j))))
      (sc (if i = j then CP.int 1 else CP.int 0))

/-- The sum of squares of the regular matrices. -/
def afSq : List RFormula :=
  [eqF s.kdim s.kdim (sumS s.kdim s.kdim ((List.range s.kdim).map fun i =>
    mulS s.kdim s.kdim s.kdim (s.sL1 Ms 0 i) (s.sL1 Ms 0 i))) (idS s.kdim)]

/-- The products of the regular matrices. -/
def afMul : List RFormula :=
  (List.range s.kdim).flatMap fun i => (List.range s.kdim).map fun j =>
    eqF s.kdim s.kdim (mulS s.kdim s.kdim s.kdim (s.sL1 Ms 0 i) (s.sL1 Ms 0 j))
      (sumS s.kdim s.kdim ((List.range s.kdim).map fun l => scaleS s.kdim s.kdim (s.scst Ms l i j) (s.sL1 Ms 0 l)))

/-- The left regular representation. -/
def afRegL : List RFormula :=
  (List.range s.kdim).map fun i => eqF s.kdim s.kdim (s.sL1 Ms 0 i) (tab s.kdim s.kdim fun m n => s.scst Ms m i n)

/-- The right regular representation. -/
def afRegR : List RFormula :=
  (List.range s.kdim).map fun i => eqF s.kdim s.kdim (s.sR1 Ms 0 i) (tab s.kdim s.kdim fun m n => s.scst Ms m n i)

/-- The checks of all letters. -/
def afLet : List RFormula := (List.range s.dims.length).flatMap fun g => s.letF Ms g

/-- The action formulas are the seven families of action checks. -/
theorem actF_split : s.actF Ms = s.afSa Ms ++ s.afOrth Ms ++ s.afSq Ms ++ s.afMul Ms ++ s.afRegL Ms ++
    s.afRegR Ms ++ s.afLet Ms := rfl

end SymPlGH.Decision.Compile.Bal.Shape

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile

/-- The letter argument: shape and letter. -/
abbrev sgT : Ty := .prod shapeT .nat

/-- `Shape.sL1` at the unknown matrices as a primitive. -/
theorem sL1_computable : TComputable (.prod shapeT (.prod .nat .nat)) smT
    fun x => Shape.sL1 x.1 (Shape.mvar x.1) x.2.1 x.2.2 :=
  tcomp_of (sL1E (fst v0) (fst (snd v0)) (snd (snd v0))) rfl _ fun x => by simp

/-- `Shape.sR1` at the unknown matrices as a primitive. -/
theorem sR1_computable : TComputable (.prod shapeT (.prod .nat .nat)) smT
    fun x => Shape.sR1 x.1 (Shape.mvar x.1) x.2.1 x.2.2 :=
  tcomp_of (sR1E (fst v0) (fst (snd v0)) (snd (snd v0))) rfl _ fun x => by simp

/-- `Shape.scst` at the unknown matrices as a primitive. -/
theorem scst_computable : TComputable (.prod shapeT (.prod .nat (.prod .nat .nat))) cpT
    fun x => Shape.scst x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of (scstE (fst v0) (fst (snd v0)) (fst (snd (snd v0))) (snd (snd (snd v0)))) rfl _ fun x => by simp

/-- `Shape.sL1` in a program, through its primitive. -/
def sL1W {Γ : List Ty} (S : Expr Γ shapeT) (c i : Expr Γ .nat) : Expr Γ smT :=
  .comp (σ := .prod shapeT (.prod .nat .nat)) (τ := smT) _ sL1_computable (.pair S (.pair c i))
/-- `Shape.sR1` in a program, through its primitive. -/
def sR1W {Γ : List Ty} (S : Expr Γ shapeT) (c i : Expr Γ .nat) : Expr Γ smT :=
  .comp (σ := .prod shapeT (.prod .nat .nat)) (τ := smT) _ sR1_computable (.pair S (.pair c i))
/-- `Shape.scst` in a program, through its primitive. -/
def scstW {Γ : List Ty} (S : Expr Γ shapeT) (l i j : Expr Γ .nat) : Expr Γ cpT :=
  .comp (σ := .prod shapeT (.prod .nat (.prod .nat .nat))) (τ := cpT) _ scst_computable (.pair S (.pair l (.pair i j)))

/-- The program `sL1W` evaluates to `Shape.sL1` at the values of its arguments. -/
@[simp] theorem eval_sL1W {Γ : List Ty} (env : Env Γ) (S : Expr Γ shapeT) (c i : Expr Γ .nat) :
    (sL1W S c i).eval env = Shape.sL1 (S.eval env) (Shape.mvar (S.eval env)) (c.eval env) (i.eval env) := rfl
/-- The program `sR1W` evaluates to `Shape.sR1` at the values of its arguments. -/
@[simp] theorem eval_sR1W {Γ : List Ty} (env : Env Γ) (S : Expr Γ shapeT) (c i : Expr Γ .nat) :
    (sR1W S c i).eval env = Shape.sR1 (S.eval env) (Shape.mvar (S.eval env)) (c.eval env) (i.eval env) := rfl
/-- The program `scstW` evaluates to `Shape.scst` at the values of its arguments. -/
@[simp] theorem eval_scstW {Γ : List Ty} (env : Env Γ) (S : Expr Γ shapeT) (l i j : Expr Γ .nat) :
    (scstW S l i j).eval env =
      Shape.scst (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) (i.eval env) (j.eval env) := rfl

/-- `cdim (g + 1)` in a program. -/
def dE {Γ : List Ty} (x : Expr Γ sgT) : Expr Γ .nat := cdimE (fst x) (succE (snd x))

/-- The program `dE` evaluates to the code dimension of the next letter. -/
@[simp] theorem eval_dE {Γ : List Ty} (env : Env Γ) (x : Expr Γ sgT) :
    (dE x).eval env = Shape.cdim (x.eval env).1 ((x.eval env).2 + 1) := by simp [dE]

/-- The program of `Shape.lfMulL`. -/
def lfMulLP : Expr [sgT] famT :=
  flatMap (range (kdimE (fst v0))) (map (range (kdimE (fst v1)))
    (eqCodeE (dE v2) (dE v2) (mulSE (dE v2) (dE v2) (dE v2) (sL1W (fst v2) (succE (snd v2)) v1) (sL1W (fst v2) (succE (snd v2)) v0))
      (sumSE (dE v2) (dE v2) (map (range (kdimE (fst v2)))
        (scaleSE (dE v3) (dE v3) (scstW (fst v3) v0 v2 v1) (sL1W (fst v3) (succE (snd v3)) v0))))))

/-- The codes of the left multiplicativity formulas are computable. -/
theorem lfMulL_computable : TComputable sgT famT fun x => (Shape.lfMulL x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfMulLP rfl _ fun x => by simp [lfMulLP, Shape.lfMulL, List.map_flatMap, Function.comp_def]

/-- The program of `Shape.lfUnitL`. -/
def lfUnitLP : Expr [sgT] famT :=
  cons (eqCodeE (dE v0) (dE v0) (sumSE (dE v0) (dE v0) (map (range (kdimE (fst v0)))
    (scaleSE (dE v1) (dE v1) (strSE (kdimE (fst v1)) (sL1W (fst v1) (.const 0) v0)) (sL1W (fst v1) (succE (snd v1)) v0))))
    (idSE (dE v0))) nil

/-- The codes of the left unit formulas are computable. -/
theorem lfUnitL_computable : TComputable sgT famT fun x => (Shape.lfUnitL x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfUnitLP rfl _ fun x => by simp [lfUnitLP, Shape.lfUnitL, Function.comp_def]

/-- The program of `Shape.lfSaL`. -/
def lfSaLP : Expr [sgT] famT :=
  map (range (kdimE (fst v0)))
    (eqCodeE (dE v1) (dE v1) (adjSE (dE v1) (dE v1) (sL1W (fst v1) (succE (snd v1)) v0)) (sL1W (fst v1) (succE (snd v1)) v0))

/-- The codes of the left self-adjointness formulas are computable. -/
theorem lfSaL_computable : TComputable sgT famT fun x => (Shape.lfSaL x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfSaLP rfl _ fun x => by simp [lfSaLP, Shape.lfSaL, Function.comp_def]

/-- The program of `Shape.lfMulR`. -/
def lfMulRP : Expr [sgT] famT :=
  flatMap (range (kdimE (fst v0))) (map (range (kdimE (fst v1)))
    (eqCodeE (dE v2) (dE v2) (mulSE (dE v2) (dE v2) (dE v2) (sR1W (fst v2) (succE (snd v2)) v1) (sR1W (fst v2) (succE (snd v2)) v0))
      (sumSE (dE v2) (dE v2) (map (range (kdimE (fst v2)))
        (scaleSE (dE v3) (dE v3) (scstW (fst v3) v0 v1 v2) (sR1W (fst v3) (succE (snd v3)) v0))))))

/-- The codes of the right multiplicativity formulas are computable. -/
theorem lfMulR_computable : TComputable sgT famT fun x => (Shape.lfMulR x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfMulRP rfl _ fun x => by simp [lfMulRP, Shape.lfMulR, List.map_flatMap, Function.comp_def]

/-- The program of `Shape.lfUnitR`. -/
def lfUnitRP : Expr [sgT] famT :=
  cons (eqCodeE (dE v0) (dE v0) (sumSE (dE v0) (dE v0) (map (range (kdimE (fst v0)))
    (scaleSE (dE v1) (dE v1) (strSE (kdimE (fst v1)) (sL1W (fst v1) (.const 0) v0)) (sR1W (fst v1) (succE (snd v1)) v0))))
    (idSE (dE v0))) nil

/-- The codes of the right unit formulas are computable. -/
theorem lfUnitR_computable : TComputable sgT famT fun x => (Shape.lfUnitR x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfUnitRP rfl _ fun x => by simp [lfUnitRP, Shape.lfUnitR, Function.comp_def]

/-- The program of `Shape.lfSaR`. -/
def lfSaRP : Expr [sgT] famT :=
  map (range (kdimE (fst v0)))
    (eqCodeE (dE v1) (dE v1) (adjSE (dE v1) (dE v1) (sR1W (fst v1) (succE (snd v1)) v0)) (sR1W (fst v1) (succE (snd v1)) v0))

/-- The codes of the right self-adjointness formulas are computable. -/
theorem lfSaR_computable : TComputable sgT famT fun x => (Shape.lfSaR x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfSaRP rfl _ fun x => by simp [lfSaRP, Shape.lfSaR, Function.comp_def]

/-- The program of `Shape.lfComm`. -/
def lfCommP : Expr [sgT] famT :=
  flatMap (range (kdimE (fst v0))) (map (range (kdimE (fst v1)))
    (eqCodeE (dE v2) (dE v2) (mulSE (dE v2) (dE v2) (dE v2) (sL1W (fst v2) (succE (snd v2)) v1) (sR1W (fst v2) (succE (snd v2)) v0))
      (mulSE (dE v2) (dE v2) (dE v2) (sR1W (fst v2) (succE (snd v2)) v0) (sL1W (fst v2) (succE (snd v2)) v1))))

/-- The codes of the commutation formulas are computable. -/
theorem lfComm_computable : TComputable sgT famT fun x => (Shape.lfComm x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of lfCommP rfl _ fun x => by simp [lfCommP, Shape.lfComm, List.map_flatMap, Function.comp_def]

/-- A family of codes of a letter as a primitive. -/
def lfE (f : sgT.denote → List (List Token)) (hf : TComputable sgT famT f) {Γ : List Ty} (x : Expr Γ sgT) :
    Expr Γ famT := .comp (σ := sgT) (τ := famT) f hf x

/-- The program `lfE` evaluates to `f (x.eval env)`. -/
@[simp] theorem eval_lfE (f : sgT.denote → List (List Token)) (hf : TComputable sgT famT f) {Γ : List Ty}
    (env : Env Γ) (x : Expr Γ sgT) : (lfE f hf x).eval env = f (x.eval env) := rfl

/-- The codes of `Shape.letF` at the unknown matrices: arguments shape and letter. -/
def letFP : Expr [sgT] famT :=
  append (append (append (append (append (append (lfE _ lfMulL_computable v0) (lfE _ lfUnitL_computable v0))
    (lfE _ lfSaL_computable v0)) (lfE _ lfMulR_computable v0)) (lfE _ lfUnitR_computable v0))
    (lfE _ lfSaR_computable v0)) (lfE _ lfComm_computable v0)

/-- The program `letFP` evaluates to `(Shape.letF x.1 (Shape.mvar x.1) x.2).map RFormula.code`. -/
theorem eval_letFP (x : sgT.denote) :
    letFP.eval (x, ()) = (Shape.letF x.1 (Shape.mvar x.1) x.2).map RFormula.code := by
  simp only [letFP, eval_append, eval_lfE, eval_v0, Shape.letF_split, List.map_append]

/-- The codes of the letter formulas are computable. -/
theorem letFC_computable : TComputable sgT famT
    fun x => (Shape.letF x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of letFP rfl _ eval_letFP

/-! ### The pieces of the action checks -/

/-- The codes of the self-adjointness action formulas are computable. -/
theorem afSa_computable : TComputable shapeT famT fun s => (Shape.afSa s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (map (range (kdimE v0))
      (eqCodeE (kdimE v1) (kdimE v1) (adjSE (kdimE v1) (kdimE v1) (sL1W v1 (.const 0) v0)) (sL1W v1 (.const 0) v0)))
    rfl _ fun s => by simp [Shape.afSa, Function.comp_def]

/-- The codes of the orthogonality action formulas are computable. -/
theorem afOrth_computable : TComputable shapeT famT fun s => (Shape.afOrth s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (flatMap (range (kdimE v0)) (map (range (kdimE v1))
      (eqCodeE (.const 1) (.const 1)
        (scE (strSE (kdimE v2) (mulSE (kdimE v2) (kdimE v2) (kdimE v2) (sL1W v2 (.const 0) v1) (sL1W v2 (.const 0) v0))))
        (scE (.cond (natEq v1 v0) (.const (CP.int 1)) (.const (CP.int 0)))))))
    rfl _ fun s => by
      simp only [Shape.afOrth, Function.comp_def, List.map_flatMap, List.map_map]
      simp
      refine List.flatMap_congr fun a _ => List.map_congr_left fun x _ => ?_
      by_cases h : a = x
      · subst h; simp
      · simp [h]

/-- The codes of the square action formulas are computable. -/
theorem afSq_computable : TComputable shapeT famT fun s => (Shape.afSq s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (cons (eqCodeE (kdimE v0) (kdimE v0)
      (sumSE (kdimE v0) (kdimE v0) (map (range (kdimE v0))
        (mulSE (kdimE v1) (kdimE v1) (kdimE v1) (sL1W v1 (.const 0) v0) (sL1W v1 (.const 0) v0))))
      (idSE (kdimE v0))) nil)
    rfl _ fun s => by simp [Shape.afSq, Function.comp_def]

/-- The codes of the multiplicativity action formulas are computable. -/
theorem afMul_computable : TComputable shapeT famT fun s => (Shape.afMul s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (flatMap (range (kdimE v0)) (map (range (kdimE v1))
      (eqCodeE (kdimE v2) (kdimE v2)
        (mulSE (kdimE v2) (kdimE v2) (kdimE v2) (sL1W v2 (.const 0) v1) (sL1W v2 (.const 0) v0))
        (sumSE (kdimE v2) (kdimE v2) (map (range (kdimE v2))
          (scaleSE (kdimE v3) (kdimE v3) (scstW v3 v0 v2 v1) (sL1W v3 (.const 0) v0)))))))
    rfl _ fun s => by simp [Shape.afMul, Function.comp_def, List.map_flatMap]

/-- The codes of the left regular action formulas are computable. -/
theorem afRegL_computable : TComputable shapeT famT fun s => (Shape.afRegL s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (map (range (kdimE v0))
      (eqCodeE (kdimE v1) (kdimE v1) (sL1W v1 (.const 0) v0) (tabE (kdimE v1) (kdimE v1) (scstW v3 v1 v2 v0))))
    rfl _ fun s => by simp [Shape.afRegL, Function.comp_def]

/-- The codes of the right regular action formulas are computable. -/
theorem afRegR_computable : TComputable shapeT famT fun s => (Shape.afRegR s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (map (range (kdimE v0))
      (eqCodeE (kdimE v1) (kdimE v1) (sR1W v1 (.const 0) v0) (tabE (kdimE v1) (kdimE v1) (scstW v3 v1 v0 v2))))
    rfl _ fun s => by simp [Shape.afRegR, Function.comp_def]

/-- The codes of the action formulas of the letters are computable. -/
theorem afLet_computable : TComputable shapeT famT fun s => (Shape.afLet s (Shape.mvar s)).map RFormula.code :=
  tcomp_of (flatMap (range (length (dimsE v0))) (.comp (σ := sgT) (τ := famT) _ letFC_computable (.pair v1 v0)))
    rfl _ fun s => by simp [Shape.afLet, List.map_flatMap, Function.comp_def]

/-- The codes of `Shape.actF`. -/
def actP : Expr [shapeT] famT :=
  append (append (append (append (append (append (famE _ afSa_computable v0) (famE _ afOrth_computable v0))
    (famE _ afSq_computable v0)) (famE _ afMul_computable v0)) (famE _ afRegL_computable v0))
    (famE _ afRegR_computable v0)) (famE _ afLet_computable v0)

/-- The program `actP` evaluates to `(s.actF s.mvar).map RFormula.code`. -/
theorem eval_actP (s : Shape) : actP.eval (s, ()) = (s.actF s.mvar).map RFormula.code := by
  simp only [actP, eval_append, eval_famE, eval_v0, Shape.actF_split, List.map_append]

/-- **The codes of the action checks are computable.** -/
theorem actC_computable : TComputable shapeT famT fun s => (Shape.actF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of actP rfl _ eval_actP

end SymPlGH.Decision.Compile.Bal.Prog

namespace SymPlGH.Decision.Compile.Bal.Shape

end SymPlGH.Decision.Compile.Bal.Shape
