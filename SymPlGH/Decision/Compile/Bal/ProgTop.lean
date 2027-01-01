module

public import SymPlGH.Decision.Compile.Bal.ProgFam2

/-!
# The compiled sentence of a shape over a reference is computable

Theorem 45.2: a finite real sentence over algebraic constants, computed from the
shape. Programs computing the codes of the constant matrices (`litP`), of the further identities
(`extraP`, through the stack machine `mstepP`), the number of unknowns (`nUE`), and the code of the
whole sentence (`compileP`) from the codes of the check families. `Shape.compile_code_computable`:
the code of `Shape.compile` is a computable function of the shape.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile

variable {Γ : List Ty}

/-! ### Further identities -/

/-- Stack entries of the matrix-expression machine. -/
abbrev entT : Ty := .prod .nat (.prod .nat smT)

/-- The arguments of a step of the machine: shape, stack, token. -/
abbrev mArgT : Ty := .prod shapeT (.prod (.option (.list entT)) mtokT)

/-- The operation of the token of a step. -/
def opE (x : Expr Γ mArgT) : Expr Γ .nat := fst (snd (snd x))
/-- The index of the token of a step. -/
def kE (x : Expr Γ mArgT) : Expr Γ .nat := fst (snd (snd (snd x)))

/-- The two-entry part of a step: `b` on top of `a`. -/
def mstep2 (x : Expr Γ mArgT) (b a : Expr Γ entT) (st : Expr Γ (.list entT)) : Expr Γ (.option (.list entT)) :=
  .cond (natEq (opE x) (.const 2))
    (.cond (natEq (fst (snd a)) (fst b))
      (some (cons (.pair (fst a) (.pair (fst (snd b))
        (mulSE (fst a) (fst (snd a)) (fst (snd b)) (snd (snd a)) (snd (snd b))))) st))
      (.const none))
  (.cond (natEq (opE x) (.const 3))
    (some (cons (.pair (natMul (fst a) (fst b)) (.pair (natMul (fst (snd a)) (fst (snd b)))
      (kronSE (fst a) (fst (snd a)) (fst b) (fst (snd b)) (snd (snd a)) (snd (snd b))))) st))
  (.cond (natEq (opE x) (.const 5))
    (.cond (and (natEq (fst a) (fst b)) (natEq (fst (snd a)) (fst (snd b))))
      (some (cons (.pair (fst a) (.pair (fst (snd a)) (addSE (fst a) (fst (snd a)) (snd (snd a)) (snd (snd b))))) st))
      (.const none))
    (.const none)))

/-- One step of the stack machine for the unknown matrices. -/
def mstepP : Expr [mArgT] (.option (.list entT)) :=
  .optCase (fst (snd v0)) (.const none)
    (.cond (natEq (opE v1) (.const 0))
      (some (cons (.pair (rowsE (fst v1) (kE v1)) (.pair (colsE (fst v1) (kE v1)) (mvarE (fst v1) (kE v1)))) v0))
    (.cond (natEq (opE v1) (.const 1))
      (some (cons (.pair (kE v1) (.pair (kE v1) (idSE (kE v1)))) v0))
    (.cond (natEq (opE v1) (.const 4))
      (.listCase v0 (.const none)
        (some (cons (.pair (fst (snd v0)) (.pair (fst v0) (adjSE (fst v0) (fst (snd v0)) (snd (snd v0))))) v1)))
    (.cond (natEq (opE v1) (.const 6))
      (.listCase v0 (.const none)
        (some (cons (.pair (fst v0) (.pair (fst (snd v0))
          (scaleSE (fst v0) (fst (snd v0)) (.const (CP.int (-1))) (snd (snd v0))))) v1)))
      (.listCase v0 (.const none) (.listCase v1 (.const none) (mstep2 y5 v2 v0 v1)))))))

/-- The program `mstepP` evaluates to `Bal.mstep` at the values of its arguments. -/
theorem eval_mstepP (x : mArgT.denote) :
    mstepP.eval (x, ()) = Bal.mstep (Bal.sOps (Shape.mvar x.1)) (Shape.rows x.1) (Shape.cols x.1) x.2.1 x.2.2 := by
  obtain ⟨S, st, op, k, z⟩ := x
  rcases st with _ | st
  · rfl
  rcases op with _ | _ | _ | _ | _ | _ | _ | op <;> rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩ <;>
    simp [mstepP, mstep2, Bal.mstep, opE, kE, Bal.sOps] <;> split_ifs <;> simp_all [decide_eq_true_eq]
  all_goals (rename_i h₁ h₂; exact h₂ (of_decide_eq_true h₁.1) (of_decide_eq_true h₁.2))

/-- One step of the symbolic matrix machine is computable. -/
theorem mstep_computable : TComputable mArgT (.option (.list entT))
    fun x => Bal.mstep (Bal.sOps (Shape.mvar x.1)) (Shape.rows x.1) (Shape.cols x.1) x.2.1 x.2.2 :=
  tcomp_of mstepP rfl _ eval_mstepP

/-- `mres` for the unknown matrices: arguments shape, tokens. -/
def mresP : Expr [.prod shapeT (.list mtokT)] (.option entT) :=
  .optCase (.fold (snd v0) (.const (Option.some []))
      (.comp (σ := mArgT) (τ := .option (.list entT)) _ mstep_computable (.pair (fst v2) (.pair v1 v0))))
    (.const none) (.listCase v0 (.const none) (.listCase v1 (some v0) (.const none)))

/-- The program `mresP` evaluates to `Bal.mres` at the values of its arguments. -/
theorem eval_mresP (x : (Ty.prod shapeT (.list mtokT)).denote) :
    mresP.eval (x, ()) = Bal.mres (Bal.sOps (Shape.mvar x.1)) (Shape.rows x.1) (Shape.cols x.1) x.2 := by
  simp only [mresP, eval_optCase, eval_fold, eval_snd, eval_v0, eval_const, Bal.mres, eval_compE, eval_pair,
    eval_fst, eval_v1, eval_v2]
  rcases List.foldl (Bal.mstep (Bal.sOps (Shape.mvar x.1)) (Shape.rows x.1) (Shape.cols x.1)) (Option.some [])
    x.2 with _ | _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- The symbolic matrix machine is computable. -/
theorem mres_computable : TComputable (.prod shapeT (.list mtokT)) (.option entT)
    fun x => Bal.mres (Bal.sOps (Shape.mvar x.1)) (Shape.rows x.1) (Shape.cols x.1) x.2 :=
  tcomp_of mresP rfl _ eval_mresP

/-- `mres` in a program. -/
def mresE (S : Expr Γ shapeT) (ts : Expr Γ (.list mtokT)) : Expr Γ (.option entT) :=
  .comp (σ := .prod shapeT (.list mtokT)) (τ := .option entT) _ mres_computable (.pair S ts)

/-- The program `mresE` evaluates to `Bal.mres` at the values of its arguments. -/
@[simp] theorem eval_mresE (env : Env Γ) (S : Expr Γ shapeT) (ts : Expr Γ (.list mtokT)) :
    (mresE S ts).eval env =
      Bal.mres (Bal.sOps (Shape.mvar (S.eval env))) (Shape.rows (S.eval env)) (Shape.cols (S.eval env))
        (ts.eval env) := rfl

/-- The codes of `Shape.extraF`. -/
def extraP : Expr [shapeT] famT :=
  map (extraE v0)
    (.optCase (mresE v1 (fst v0)) (.const RFormula.ff.code)
      (.optCase (mresE v2 (snd v1)) (.const RFormula.ff.code)
        (.cond (and (natEq (fst v1) (fst v0)) (natEq (fst (snd v1)) (fst (snd v0))))
          (eqCodeE (fst v1) (fst (snd v1)) (snd (snd v1)) (snd (snd v0)))
          (.const RFormula.ff.code))))

set_option maxHeartbeats 2000000 in
/-- The program `extraP` evaluates to `(s.extraF s.mvar).map RFormula.code`. -/
theorem eval_extraP (s : Shape) : extraP.eval (s, ()) = (s.extraF s.mvar).map RFormula.code := by
  simp only [extraP, Shape.extraF, List.map_map, eval_map, eval_extraE, eval_v0]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, Shape.extraOne, eval_optCase, eval_mresE, eval_v0, eval_v1, eval_v2,
    eval_fst, eval_snd]
  rcases Bal.mres (Bal.sOps s.mvar) s.rows s.cols e.1 with _ | ⟨r, c, S⟩ <;>
    rcases Bal.mres (Bal.sOps s.mvar) s.rows s.cols e.2 with _ | ⟨r', c', T⟩
  · rfl
  · rfl
  · rfl
  · by_cases h₁ : r = r' <;> by_cases h₂ : c = c' <;> simp [h₁, h₂]

set_option maxHeartbeats 2000000 in
/-- **The codes of the further identities are computable.** -/
theorem extraC_computable : TComputable shapeT famT fun s => (Shape.extraF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of extraP rfl _ eval_extraP

/-! ### Constant matrices -/

/-- `Shape.nU`. -/
def nUE (S : Expr Γ shapeT) : Expr Γ .nat :=
  foldr (flatMap (range (length (matsE S))) (flatMap (range (rowsE S.weaken v0))
      (map (range (colsE S.weaken.weaken v1)) (natAdd (npairE v2 (npairE v1 v0)) (.const 1)))))
    (.const 0) (natMax v0 v1)

/-- The program `nUE` evaluates to `Shape.nU (S.eval env)`. -/
@[simp] theorem eval_nUE (env : Env Γ) (S : Expr Γ shapeT) : (nUE S).eval env = Shape.nU (S.eval env) := by
  simp [nUE, Shape.nU]

/-- `neAtom`. -/
def neAtomE (p : Expr Γ cpT) : Expr Γ atomT :=
  .pair (mpAdd (mpMul (fst p) (fst p)) (mpMul (snd p) (snd p))) (.const neC)

/-- The program `neAtomE` evaluates to `Bal.neAtom (p.eval env)`. -/
@[simp] theorem eval_neAtomE (env : Env Γ) (p : Expr Γ cpT) : (neAtomE p).eval env = Bal.neAtom (p.eval env) := by
  simp [neAtomE, Bal.neAtom]

/-- `Shape.litAtoms`. -/
def litAtomsE (S : Expr Γ shapeT) (k i j : Expr Γ .nat) (a : Expr Γ numT) : Expr Γ (.list atomT) :=
  append (zeroAtomsE (cpSub (cpMul (cpVar (npairE k (npairE i j)))
      (cpShiftE (natMul (.const 2) (nUE S)) (snd a))) (cpShiftE (natMul (.const 2) (nUE S)) (fst a))))
    (cons (neAtomE (cpShiftE (natMul (.const 2) (nUE S)) (snd a))) (.const []))

/-- The program `litAtomsE` evaluates to `Shape.litAtoms` at the values of its arguments. -/
@[simp] theorem eval_litAtomsE (env : Env Γ) (S : Expr Γ shapeT) (k i j : Expr Γ .nat) (a : Expr Γ numT) :
    (litAtomsE S k i j a).eval env =
      Shape.litAtoms (S.eval env) (k.eval env) (i.eval env) (j.eval env) (a.eval env) := by
  simp [litAtomsE, Shape.litAtoms]

/-- The codes of `Shape.litF`. -/
def litP : Expr [shapeT] famT :=
  flatMap (range (length (matsE v0)))
    (.optCase (snd (snd (getD (matsE v1) v0 (0, 0, none)))) (.const [])
      (cons (conjCodeE (flatMap (range (rowsE v2 v1)) (flatMap (range (colsE v3 v2))
        (litAtomsE y4 v3 v1 v0 (getD (getD v2 v1 []) v0 (CP.int 0, CP.int 1)))))) (.const [])))

set_option maxHeartbeats 2000000 in
/-- The program `litP` evaluates to `s.litF.map RFormula.code`. -/
theorem eval_litP (s : Shape) : litP.eval (s, ()) = s.litF.map RFormula.code := by
  simp only [litP, Shape.litF, List.map_flatMap, eval_flatMap, eval_range, eval_length, eval_matsE, eval_v0]
  refine List.flatMap_congr fun k _ => ?_
  simp only [eval_optCase, eval_snd, eval_getD, eval_matsE, eval_v1, eval_v0]
  simp only [Shape.litOf, List.getD_eq_getElem?_getD]
  rcases h : (s.mats[k]?.getD (0, 0, Option.none)).2.2 with _ | lit <;>
    simp [h, code_conjF, Shape.lnum]

set_option maxHeartbeats 2000000 in
/-- **The codes of the constant matrices are computable.** -/
theorem litC_computable : TComputable shapeT famT fun s => (Shape.litF s).map RFormula.code :=
  tcomp_of litP rfl _ eval_litP

/-! ### The sentence -/

/-- A family of codes of a shape as a primitive. -/
def famE (f : Shape → List (List Token)) (hf : TComputable shapeT famT f) (S : Expr Γ shapeT) : Expr Γ famT :=
  .comp (σ := shapeT) (τ := famT) f hf S

/-- The program `famE` evaluates to `f (S.eval env)`. -/
@[simp] theorem eval_famE (env : Env Γ) (f : Shape → List (List Token)) (hf : TComputable shapeT famT f)
    (S : Expr Γ shapeT) : (famE f hf S).eval env = f (S.eval env) := rfl

end SymPlGH.Decision.Compile.Bal.Prog

namespace SymPlGH.Decision.Compile.Bal.Shape

open SymPlGH.Algorithm.Language

/-- Shapes over a reference are codes of the embedded language. -/
instance instPrimcodable : Primcodable Shape := Prog.shapeT.instPrimcodable

end SymPlGH.Decision.Compile.Bal.Shape
