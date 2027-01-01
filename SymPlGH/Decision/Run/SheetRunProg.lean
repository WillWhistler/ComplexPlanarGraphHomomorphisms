module

public import SymPlGH.Decision.Run.SheetProg

/-!
# The run of the sheet stage as a program

The label tests, the lists of shapes, the search, the zero code,
the gate and the run of the sheet stage (`Sheet.run`, `Sheet.gate`) are
programs of the embedded language, hence computable.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog
  SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog SymPlGH.Decision.Run.M1.Prog

namespace Prog

variable {Γ : List Ty} {a b c d e : Ty} {τ : Ty}

/-- The fifth variable of a context. -/
abbrev v4 : Expr (a :: b :: c :: d :: τ :: Γ) τ := .var (.there (.there (.there (.there .here))))
/-- The sixth variable of a context. -/
abbrev v5 : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there .here)))))

/-- The fifth variable of an environment evaluates to the fifth stored value. -/
@[simp] theorem eval_v4 (env : Env (a :: b :: c :: d :: τ :: Γ)) :
    (v4 : Expr (a :: b :: c :: d :: τ :: Γ) τ).eval env = env.2.2.2.2.1 := rfl
/-- The sixth variable of an environment evaluates to the sixth stored value. -/
@[simp] theorem eval_v5 (env : Env (a :: b :: c :: d :: e :: τ :: Γ)) :
    (v5 : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ).eval env = env.2.2.2.2.2.1 := rfl

/-- `cntL`. -/
def cntLE (n : Expr Γ .nat) (f : Expr (.nat :: Γ) .nat) (x : Expr Γ .nat) : Expr Γ .nat :=
  .fold (range n) (.const 0) (natAdd v1 (.cond (natEq f.weaken1 x.weaken.weaken) (.const 1) (.const 0)))

/-- The program `cntLE` evaluates to `cntL (n.eval env) (fun i => f.eval (i, env)) (x.eval env)`. -/
@[simp] theorem eval_cntLE (env : Env Γ) (n : Expr Γ .nat) (f : Expr (.nat :: Γ) .nat) (x : Expr Γ .nat) :
    (cntLE n f x).eval env = cntL (n.eval env) (fun i => f.eval (i, env)) (x.eval env) := by
  simp only [cntLE, cntL, eval_fold, eval_range, eval_const, eval_natAdd, eval_v1, eval_cond,
    eval_natEq, eval_weaken1, eval_weaken, List.sum_eq_foldl, List.foldl_map, Bool.cond_decide]

/-- `discB`. Input `(l, (r, (ord, g)))`. -/
def discBP : Expr [.prod .nat (.prod .nat (.prod .bool shapeT))] .bool :=
  and (and (and (natLt (.const 0) (gmE (snd (snd (snd v0)))))
      (all (range (gmE (snd (snd (snd v0))))) (all (range (natPow (.const 2) (geE (snd (snd (snd v1))))))
        (any (range (fst v2)) (and (natEq (lcE (snd (snd (snd v3))) v0) v2)
          (natEq (lwE (snd (snd (snd v3))) v0) v1))))))
    (all (range (gmE (snd (snd (snd v0))))) (all (range (natPow (.const 2) (geE (snd (snd (snd v1))))))
      (any (range (fst (snd v2))) (and (natEq (rcE (snd (snd (snd v3))) v0) v2)
        (natEq (rwE (snd (snd (snd v3))) v0) v1))))))
    (or (not (fst (snd (snd v0)))) (and (and (natEq (gn3E (snd (snd (snd v0)))) (gn1E (snd (snd (snd v0)))))
      (natEq (gn4E (snd (snd (snd v0)))) (gn2E (snd (snd (snd v0)))))) (natEq (fst (snd v0)) (fst v0))))

/-- `discB` is computable as a function of the tuple of its arguments. -/
theorem discB_computable :
    Computable fun p : (Ty.prod .nat (.prod .nat (.prod .bool shapeT))).denote =>
      discB p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed discBP rfl).of_eq fun p => by
    simp [discBP, discB]
    rfl

/-- `uniB`. Input `(l, (r, g))`. -/
def uniBP : Expr [.prod .nat (.prod .nat shapeT)] .bool :=
  and (all (range (gmE (snd (snd v0))))
      (natEq (cntLE (fst v1) (lcE (snd (snd v1)).weaken v0) v0)
        (cntLE (fst v1) (lcE (snd (snd v1)).weaken v0) (.const 0))))
    (all (range (gmE (snd (snd v0))))
      (natEq (cntLE (fst (snd v1)) (rcE (snd (snd v1)).weaken v0) v0)
        (cntLE (fst (snd v1)) (rcE (snd (snd v1)).weaken v0) (.const 0))))

/-- `uniB` is computable as a function of the tuple of its arguments. -/
theorem uniB_computable :
    Computable fun p : (Ty.prod .nat (.prod .nat shapeT)).denote => uniB p.1 p.2.1 p.2.2 :=
  (computable_closed uniBP rfl).of_eq fun p => by
    simp [uniBP, uniB]

/-- `shapes`. Input `(l, r)`. -/
def shapesP : Expr [.prod .nat .nat] (.list shapeT) :=
  flatMap (range (natAdd (fst v0) (.const 1))) (flatMap (range (natAdd (fst v1) (.const 1)))
    (flatMap (range (natPow v1 (fst v2))) (flatMap (range (natPow (natPow (.const 2) v1) (fst v3)))
      (flatMap (range (natPow v3 (snd v4))) (map (range (natPow (natPow (.const 2) v3) (snd v5)))
        (.pair v5 (.pair v4 (.pair v3 (.pair v2 (.pair v1 v0))))))))))

/-- `shapes` is computable as a function of the tuple of its arguments. -/
theorem shapes_computable : Computable fun p : ℕ × ℕ => shapes p.1 p.2 :=
  (computable_closed shapesP rfl).of_eq fun p => by
    simp [shapesP, shapes]

/-- `gateShapes`. Input `(l, r)`. -/
def gateShapesP : Expr [.prod .nat .nat] (.list shapeT) :=
  flatMap (range (natAdd (fst v0) (.const 1))) (flatMap (range (natPow v0 (fst v1)))
    (map (range (natPow v1 (snd v2))) (.pair v2 (.pair (.const 0) (.pair v1 (.pair (.const 0)
      (.pair v0 (.const 0))))))))

/-- `gateShapes` is computable as a function of the tuple of its arguments. -/
theorem gateShapes_computable : Computable fun p : ℕ × ℕ => gateShapes p.1 p.2 :=
  (computable_closed gateShapesP rfl).of_eq fun p => by
    simp [gateShapesP, gateShapes]

/-- `Nt`. -/
def ntE (c : Expr Γ sheetT) : Expr Γ .nat :=
  natMul (.const 2) (fn (σ := sheetT) (τ := .nat) Spec.tExp tExp_computable c)

/-- The program `ntE` evaluates to `Nt (c.eval env)`. -/
@[simp] theorem eval_ntE (env : Env Γ) (c : Expr Γ sheetT) : (ntE c).eval env = Nt (c.eval env) := rfl

/-- `sentB` at `Nt`. -/
def sentNE (c : Expr Γ sheetT) (g : Expr Γ shapeT) : Expr Γ .bool :=
  fn (σ := ctxT) (τ := .bool) (fun p => sentB p.1 p.2.1 p.2.2) sentB_computable
    (.pair c (.pair (ntE c) g))

/-- The program `sentNE` evaluates to `sentB (c.eval env) (Nt (c.eval env)) (g.eval env)`. -/
@[simp] theorem eval_sentNE (env : Env Γ) (c : Expr Γ sheetT) (g : Expr Γ shapeT) :
    (sentNE c g).eval env = sentB (c.eval env) (Nt (c.eval env)) (g.eval env) := by
  simp only [sentNE, eval_fn, eval_pair, eval_ntE]

/-- `passB`. -/
def passBE (c : Expr Γ sheetT) (g : Expr Γ shapeT) : Expr Γ .bool :=
  and (fn (σ := .prod .nat (.prod .nat (.prod .bool shapeT))) (τ := .bool)
    (fun p => discB p.1 p.2.1 p.2.2.1 p.2.2.2) discB_computable
    (.pair (rowsE c) (.pair (colsE c) (.pair (fst c) g)))) (sentNE c g)

/-- The program `passBE` evaluates to `passB (c.eval env) (g.eval env)`. -/
@[simp] theorem eval_passBE (env : Env Γ) (c : Expr Γ sheetT) (g : Expr Γ shapeT) :
    (passBE c g).eval env = passB (c.eval env) (g.eval env) := by
  simp only [passBE, eval_and, eval_fn, eval_pair, eval_rowsE, eval_colsE, eval_fst, eval_sentNE,
    passB, SheetCode.ordinary]

/-- `findShape`. -/
def findShapeP : Expr [sheetT] (.option shapeT) :=
  .let_ (fn (σ := .prod .nat .nat) (τ := .list shapeT) (fun p => shapes p.1 p.2) shapes_computable
    (.pair (rowsE v0) (colsE v0)))
    (.optCase (findRangeE (length v0) (passBE v2 (getD v1 v0 default)))
      (.const none) (some (getD v1 v0 default)))

/-- The function `findShape` is computable. -/
theorem findShape_computable : Computable findShape :=
  (computable_closed findShapeP rfl).of_eq fun c => by
    simp only [findShapeP, eval_let, eval_fn, eval_pair, eval_rowsE, eval_colsE, eval_v0,
      eval_optCase, eval_findRangeE, eval_length, eval_passBE, eval_v1, eval_v2, eval_getD,
      eval_const, eval_some, findShape]
    cases (List.range (shapes (SheetCode.rows c) (SheetCode.cols c)).length).find?
      (fun i => passB c ((shapes (SheetCode.rows c) (SheetCode.cols c)).getD i default)) <;> rfl

/-- The rows of word zero. -/
def zRowsE (c : Expr Γ sheetT) (g : Expr Γ shapeT) : Expr Γ (.list .nat) :=
  filter (range (rowsE c)) (natEq (lwE g.weaken v0) (.const 0))

/-- The program `zRowsE` evaluates to `zRows (SheetCode.rows (c.eval env)) (g.eval env)`. -/
@[simp] theorem eval_zRowsE (env : Env Γ) (c : Expr Γ sheetT) (g : Expr Γ shapeT) :
    (zRowsE c g).eval env = zRows (SheetCode.rows (c.eval env)) (g.eval env) := by
  simp [zRowsE, zRows, fl]

/-- The columns of word zero. -/
def zColsE (c : Expr Γ sheetT) (g : Expr Γ shapeT) : Expr Γ (.list .nat) :=
  filter (range (colsE c)) (natEq (rwE g.weaken v0) (.const 0))

/-- The program `zColsE` evaluates to `zCols (SheetCode.cols (c.eval env)) (g.eval env)`. -/
@[simp] theorem eval_zColsE (env : Env Γ) (c : Expr Γ sheetT) (g : Expr Γ shapeT) :
    (zColsE c g).eval env = zCols (SheetCode.cols (c.eval env)) (g.eval env) := by
  simp [zColsE, zCols, fl]

/-- `zeroCode`. Input `(c, g)`. -/
def zeroCodeP : Expr [.prod sheetT shapeT] sheetT :=
  .pair (fst (fst v0)) (.pair (.pair (length (zRowsE (fst v0) (snd v0)))
    (length (zColsE (fst v0) (snd v0)))) (.pair (varsE (fst v0))
      (map (zRowsE (fst v0) (snd v0)) (map (zColsE (fst v1) (snd v1)) (entryE (fst v2) v1 v0)))))

/-- `zeroCode` is computable as a function of the tuple of its arguments. -/
theorem zeroCode_computable :
    Computable fun p : (Ty.prod sheetT shapeT).denote => zeroCode p.1 p.2 :=
  (computable_closed zeroCodeP rfl).of_eq fun p => by
    simp [zeroCodeP, zeroCode, SheetCode.ordinary]

/-- `gatePassB`. Input `(d, g)`. -/
def gatePassBE (d : Expr Γ sheetT) (g : Expr Γ shapeT) : Expr Γ .bool :=
  and (and (fn (σ := .prod .nat (.prod .nat (.prod .bool shapeT))) (τ := .bool)
      (fun p => discB p.1 p.2.1 p.2.2.1 p.2.2.2) discB_computable
      (.pair (rowsE d) (.pair (colsE d) (.pair (fst d) g))))
    (fn (σ := .prod .nat (.prod .nat shapeT)) (τ := .bool) (fun p => uniB p.1 p.2.1 p.2.2)
      uniB_computable (.pair (rowsE d) (.pair (colsE d) g))))
    (sentNE d g)

/-- The program `gatePassBE` evaluates to `gatePassB (d.eval env) (g.eval env)`. -/
@[simp] theorem eval_gatePassBE (env : Env Γ) (d : Expr Γ sheetT) (g : Expr Γ shapeT) :
    (gatePassBE d g).eval env = gatePassB (d.eval env) (g.eval env) := by
  simp only [gatePassBE, eval_and, eval_fn, eval_pair, eval_rowsE, eval_colsE, eval_fst,
    eval_sentNE, gatePassB, SheetCode.ordinary]

/-- `gate`. -/
def gateP : Expr [sheetT] .bool :=
  any (fn (σ := .prod .nat .nat) (τ := .list shapeT) (fun p => gateShapes p.1 p.2)
      gateShapes_computable (.pair (rowsE v0) (colsE v0)))
    (gatePassBE v1 v0)

/-- The function `gate` is computable. -/
theorem gate_computable : Computable gate :=
  (computable_closed gateP rfl).of_eq fun d => by
    simp only [gateP, eval_any, eval_fn, eval_pair, eval_rowsE, eval_colsE, eval_v0, eval_v1,
      eval_gatePassBE, gate]

/-- `run`. -/
def runP : Expr [sheetT] (.option sheetT) :=
  .optCase (fn (σ := sheetT) (τ := .option shapeT) findShape findShape_computable v0) (.const none)
    (.let_ (fn (σ := .prod sheetT shapeT) (τ := sheetT) (fun p => zeroCode p.1 p.2)
        zeroCode_computable (.pair v1 v0))
      (.cond (fn (σ := sheetT) (τ := .bool) gate gate_computable v0) (some v0) (.const none)))

/-- **The run of the sheet stage is computable.** -/
theorem run_computable : Computable run :=
  (computable_closed runP rfl).of_eq fun c => by
    simp only [runP, eval_optCase, eval_fn, eval_v0, eval_const, eval_let, eval_pair, eval_v1,
      eval_cond, eval_some, run]
    cases findShape c <;> rfl

end Prog

end SymPlGH.Decision.Run.Sheet
