module

public import SymPlGH.Decision.Run.M1Power
public import SymPlGH.Decision.Run.SpecProg

/-!
# The class tests as programs

The computed tests of Section 40, Stage 2, on a code with
moduli (`M1.propB`, `M1.repN`, `M1.profB`, `M1.countN`, `M1.depB`,
`M1.powB`) are programs of the embedded language, hence computable.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog
  SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog

namespace M1

namespace Prog

variable {Γ : List Ty}

/-- Moduli. -/
abbrev modT : Ty := .list (.list (.prod .nat .nat))

/-- The entry of a code. -/
def entryE (c : Expr Γ sheetT) (x y : Expr Γ .nat) : Expr Γ numT :=
  getD (getD (snd (snd (snd c))) x []) y (CP.int 0, CP.int 1)

/-- The program `entryE` evaluates to `SheetCode.entry (c.eval env) (x.eval env) (y.eval env)`. -/
@[simp] theorem eval_entryE (env : Env Γ) (c : Expr Γ sheetT) (x y : Expr Γ .nat) :
    (entryE c x y).eval env = SheetCode.entry (c.eval env) (x.eval env) (y.eval env) := rfl

/-- Rows and columns. -/
def rowsE (c : Expr Γ sheetT) : Expr Γ .nat := fst (fst (snd c))
/-- The expression for the column count of a sheet. -/
def colsE (c : Expr Γ sheetT) : Expr Γ .nat := snd (fst (snd c))

/-- The program `rowsE` evaluates to `SheetCode.rows (c.eval env)`. -/
@[simp] theorem eval_rowsE (env : Env Γ) (c : Expr Γ sheetT) :
    (rowsE c).eval env = SheetCode.rows (c.eval env) := rfl
/-- The program `colsE` evaluates to `SheetCode.cols (c.eval env)`. -/
@[simp] theorem eval_colsE (env : Env Γ) (c : Expr Γ sheetT) :
    (colsE c).eval env = SheetCode.cols (c.eval env) := rfl

/-- `modAt`. -/
def modAtE (m : Expr Γ modT) (x y : Expr Γ .nat) : Expr Γ (.prod .nat .nat) :=
  getD (getD m x []) y (1, 1)

/-- The program `modAtE` evaluates to `modAt (m.eval env) (x.eval env) (y.eval env)`. -/
@[simp] theorem eval_modAtE (env : Env Γ) (m : Expr Γ modT) (x y : Expr Γ .nat) :
    (modAtE m x y).eval env = modAt (m.eval env) (x.eval env) (y.eval env) := rfl

/-- `minorAtoms`. -/
def minorAtomsP : Expr [.prod (.list numT) (.list numT)] (.list atomT) :=
  flatMap (range (length (fst v0))) (flatMap (range (length (fst v1)))
    (eqAtomsE (numMul (getD (fst v2) v1 (CP.int 0, CP.int 1)) (getD (snd v2) v0 (CP.int 0, CP.int 1)))
      (numMul (getD (fst v2) v0 (CP.int 0, CP.int 1)) (getD (snd v2) v1 (CP.int 0, CP.int 1)))))

/-- `minorAtoms` is computable as a function of the tuple of its arguments. -/
theorem minorAtoms_computable :
    Computable fun p : (Ty.prod (.list numT) (.list numT)).denote => minorAtoms p.1 p.2 :=
  (computable_closed minorAtomsP rfl).of_eq fun p => by simp [minorAtomsP, minorAtoms]

/-- `propB`. -/
def propBP : Expr [.prod sheetT (.prod .nat .nat)] .bool :=
  decideAtE (varsE (fst v0)) (fn (σ := .prod (.list numT) (.list numT)) _ minorAtoms_computable
    (.pair (map (range (colsE (fst v0))) (entryE (fst v1) (fst (snd v1)) v0))
      (map (range (colsE (fst v0))) (entryE (fst v1) (snd (snd v1)) v0))))

set_option maxHeartbeats 1000000 in
/-- `propB` is computable as a function of the tuple of its arguments. -/
theorem propB_computable :
    Computable fun p : (Ty.prod sheetT (.prod .nat .nat)).denote => propB p.1 p.2.1 p.2.2 :=
  (computable_closed propBP rfl).of_eq fun p => by
    simp only [propBP, eval_decideAtE, eval_varsE, eval_fst, eval_snd, eval_v0, eval_v1, eval_fn,
      eval_pair, eval_map, eval_range, eval_colsE, eval_entryE, propB, rowN]

/-- `propB` in a program. -/
def propBE (c : Expr Γ sheetT) (x x' : Expr Γ .nat) : Expr Γ .bool :=
  fn (σ := .prod sheetT (.prod .nat .nat)) _ propB_computable (.pair c (.pair x x'))

/-- The program `propBE` evaluates to `propB (c.eval env) (x.eval env) (x'.eval env)`. -/
@[simp] theorem eval_propBE (env : Env Γ) (c : Expr Γ sheetT) (x x' : Expr Γ .nat) :
    (propBE c x x').eval env = propB (c.eval env) (x.eval env) (x'.eval env) := by
  simp only [propBE, eval_fn, eval_pair]

/-- `(List.range n).find? p`. -/
def findRangeE (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) : Expr Γ (.option .nat) :=
  .fold (range n) (.const (none : Option ℕ))
    (.optCase v1 (.cond p.weaken1 (some v0) (.const none)) (some v0))

/-- The left fold keeping the first match over a range is `find?`. -/
theorem foldl_find (p : ℕ → Bool) (n : ℕ) :
    (List.range n).foldl (fun acc x => Option.casesOn (motive := fun _ => Option ℕ) acc
      (bif p x then Option.some x else none) fun y => Option.some y) none =
      (List.range n).find? p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.find?_append]
    cases h : (List.range n).find? p with
    | none => cases hp : p n <;> simp [hp]
    | some y => simp

/-- The program `findRangeE` evaluates to `(List.range (n.eval env)).find? fun x => p.eval (x,
    env)`. -/
@[simp] theorem eval_findRangeE (env : Env Γ) (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) :
    (findRangeE n p).eval env = (List.range (n.eval env)).find? fun x => p.eval (x, env) := by
  simp only [findRangeE, eval_fold, eval_range, eval_const, eval_optCase, eval_v1, eval_cond,
    eval_weaken1, eval_some, eval_v0]
  exact foldl_find _ _

/-- `repN`. -/
def repNP : Expr [.prod sheetT .nat] .nat :=
  .optCase (findRangeE (rowsE (fst v0)) (propBE (fst v1) (snd v1) v0)) (snd v0) v0

/-- `repN` is computable as a function of the tuple of its arguments. -/
theorem repN_computable : Computable fun p : (Ty.prod sheetT .nat).denote => repN p.1 p.2 :=
  (computable_closed repNP rfl).of_eq fun p => by
    simp only [repNP, eval_optCase, eval_findRangeE, eval_rowsE, eval_fst, eval_v0, eval_v1,
      eval_propBE, eval_snd, repN]
    cases (List.range (SheetCode.rows p.1)).find? (propB p.1 p.2) <;> rfl

/-- `repN` in a program. -/
def repNE (c : Expr Γ sheetT) (x : Expr Γ .nat) : Expr Γ .nat :=
  fn (σ := .prod sheetT .nat) _ repN_computable (.pair c x)

/-- The program `repNE` evaluates to `repN (c.eval env) (x.eval env)`. -/
@[simp] theorem eval_repNE (env : Env Γ) (c : Expr Γ sheetT) (x : Expr Γ .nat) :
    (repNE c x).eval env = repN (c.eval env) (x.eval env) := rfl

/-- `ofPair`. -/
def ofPairE (p : Expr Γ (.prod .nat .nat)) : Expr Γ numT :=
  .pair (cpInt (intOfNat (fst p))) (cpInt (intOfNat (snd p)))

/-- The program `ofPairE` evaluates to `ofPair (p.eval env)`. -/
@[simp] theorem eval_ofPairE (env : Env Γ) (p : Expr Γ (.prod .nat .nat)) :
    (ofPairE p).eval env = ofPair (p.eval env) := rfl

/-- `sumN` of a mapped range. -/
def sumNE (n : Expr Γ .nat) (f : Expr (.nat :: Γ) numT) : Expr Γ numT :=
  .fold (range n) (.const zeroN) (numAdd v1 f.weaken1)

/-- The program `sumNE` evaluates to `sumN ((List.range (n.eval env)).map fun x => f.eval (x,
    env))`. -/
@[simp] theorem eval_sumNE (env : Env Γ) (n : Expr Γ .nat) (f : Expr (.nat :: Γ) numT) :
    (sumNE n f).eval env = sumN ((List.range (n.eval env)).map fun x => f.eval (x, env)) := by
  simp [sumNE, sumN, List.foldl_map]

/-- `levN`. -/
def levNP : Expr [.prod sheetT (.prod modT .nat)] numT :=
  sumNE (colsE (fst v0)) (fn (σ := .prod numT .nat) _ npow_computable
    (.pair (ofPairE (modAtE (fst (snd v1)) (snd (snd v1)) v0)) (.const 2)))

/-- `levN` is computable as a function of the tuple of its arguments. -/
theorem levN_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => levN p.1 p.2.1 p.2.2 :=
  (computable_closed levNP rfl).of_eq fun p => by simp [levNP, levN]

/-- The expression for the level of row `x`. -/
def levNE (c : Expr Γ sheetT) (m : Expr Γ modT) (x : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod modT .nat)) _ levN_computable (.pair c (.pair m x))

/-- The program `levNE` evaluates to `levN (c.eval env) (m.eval env) (x.eval env)`. -/
@[simp] theorem eval_levNE (env : Env Γ) (c : Expr Γ sheetT) (m : Expr Γ modT) (x : Expr Γ .nat) :
    (levNE c m x).eval env = levN (c.eval env) (m.eval env) (x.eval env) := rfl

/-- `phN`. -/
def phNP : Expr [.prod sheetT (.prod modT .nat)] numT :=
  numMul (numMul (entryE (fst v0) (snd (snd v0)) (.const 0))
      (ofPairE (modAtE (fst (snd v0)) (repNE (fst v0) (snd (snd v0))) (.const 0))))
    (numInv (numMul (entryE (fst v0) (repNE (fst v0) (snd (snd v0))) (.const 0))
      (ofPairE (modAtE (fst (snd v0)) (snd (snd v0)) (.const 0)))))

/-- `phN` is computable as a function of the tuple of its arguments. -/
theorem phN_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => phN p.1 p.2.1 p.2.2 :=
  (computable_closed phNP rfl).of_eq fun p => by simp [phNP, phN]

/-- The expression for the phase of row `x`. -/
def phNE (c : Expr Γ sheetT) (m : Expr Γ modT) (x : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod modT .nat)) _ phN_computable (.pair c (.pair m x))

/-- The program `phNE` evaluates to `phN (c.eval env) (m.eval env) (x.eval env)`. -/
@[simp] theorem eval_phNE (env : Env Γ) (c : Expr Γ sheetT) (m : Expr Γ modT) (x : Expr Γ .nat) :
    (phNE c m x).eval env = phN (c.eval env) (m.eval env) (x.eval env) := rfl

/-- `isE`. -/
def isEE (c : Expr Γ sheetT) (a b : Expr Γ numT) : Expr Γ .bool :=
  decideAtE (varsE c) (eqAtomsE a b)

/-- The program `isEE` evaluates to `isE (c.eval env) (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_isEE (env : Env Γ) (c : Expr Γ sheetT) (a b : Expr Γ numT) :
    (isEE c a b).eval env = isE (c.eval env) (a.eval env) (b.eval env) := by
  simp [isEE, isE]

/-- `profN`. Input `(c, (m, (n, (x, x''))))`. -/
def profNP : Expr [.prod sheetT (.prod modT (.prod .nat (.prod .nat .nat)))] numT :=
  sumNE (rowsE (fst v0))
    (.cond (and (propBE (fst v1) v0 (fst (snd (snd (snd v1)))))
        (isEE (fst v1) (levNE (fst v1) (fst (snd v1)) v0)
          (levNE (fst v1) (fst (snd v1)) (snd (snd (snd (snd v1)))))))
      (fn (σ := .prod numT .nat) _ npow_computable
        (.pair (phNE (fst v1) (fst (snd v1)) v0) (fst (snd (snd v1)))))
      (.const zeroN))

/-- `profN` is computable as a function of the tuple of its arguments. -/
theorem profN_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT (.prod .nat (.prod .nat .nat)))).denote =>
      profN p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed profNP rfl).of_eq fun p => by
    simp only [profNP, profN, eval_sumNE, eval_rowsE, eval_fst, eval_snd, eval_v0, eval_v1,
      eval_cond, eval_and, eval_propBE, eval_isEE, eval_levNE, eval_fn, eval_pair, eval_phNE,
      eval_const, Bool.cond_eq_ite]

/-- The expression for the profile number at a degree and two rows. -/
def profNE (c : Expr Γ sheetT) (m : Expr Γ modT) (n x x'' : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod modT (.prod .nat (.prod .nat .nat)))) _ profN_computable
    (.pair c (.pair m (.pair n (.pair x x''))))

/-- The program `profNE` evaluates to `profN` at the values of its arguments. -/
@[simp] theorem eval_profNE (env : Env Γ) (c : Expr Γ sheetT) (m : Expr Γ modT)
    (n x x'' : Expr Γ .nat) :
    (profNE c m n x x'').eval env =
      profN (c.eval env) (m.eval env) (n.eval env) (x.eval env) (x''.eval env) := rfl

/-- `isZ`. -/
def isZE (c : Expr Γ sheetT) (a : Expr Γ numT) : Expr Γ .bool := isEE c a (.const zeroN)

/-- The program `isZE` evaluates to `isZ (c.eval env) (a.eval env)`. -/
@[simp] theorem eval_isZE (env : Env Γ) (c : Expr Γ sheetT) (a : Expr Γ numT) :
    (isZE c a).eval env = isZ (c.eval env) (a.eval env) := by simp [isZE, isZ]

/-- `lawB`. Input `(c, (m, (N, n)))`. -/
def lawBP : Expr [.prod sheetT (.prod modT (.prod .nat .nat))] .bool :=
  or (all (range (rowsE (fst v0))) (all (range (rowsE (fst v1)))
      (isZE (fst v2) (profNE (fst v2) (fst (snd v2)) (snd (snd (snd v2))) v1 v0))))
    (any (range (rowsE (fst v0))) (any (range (rowsE (fst v1)))
      (and (not (isZE (fst v2) (profNE (fst v2) (fst (snd v2)) (snd (snd (snd v2))) v1 v0)))
        (all (range (rowsE (fst v2)))
          (and (all (range (rowsE (fst v3)))
              (isEE (fst v4)
                (numMul (profNE (fst v4) (fst (snd v4)) (snd (snd (snd v4))) v1 v0)
                  (profNE (fst v4) (fst (snd v4)) (snd (snd (snd v4))) v3 v2))
                (numMul (profNE (fst v4) (fst (snd v4)) (snd (snd (snd v4))) v1 v2)
                  (profNE (fst v4) (fst (snd v4)) (snd (snd (snd v4))) v3 v0))))
            (or (isZE (fst v3) (profNE (fst v3) (fst (snd v3)) (snd (snd (snd v3))) v0 v1))
              (isEE (fst v3) (fn (σ := .prod numT .nat) _ npow_computable
                  (.pair (numMul (profNE (fst v3) (fst (snd v3)) (snd (snd (snd v3))) v0 v1)
                    (numInv (profNE (fst v3) (fst (snd v3)) (snd (snd (snd v3))) v2 v1)))
                    (fst (snd (snd v3)))))
                (.const NumC.one))))))))

/-- `lawB` is computable as a function of the tuple of its arguments. -/
theorem lawB_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT (.prod .nat .nat))).denote =>
      lawB p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed lawBP rfl).of_eq fun p => by
    simp only [lawBP, lawB, eval_or, eval_and, eval_not, eval_all, eval_any, eval_range,
      eval_rowsE, eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_v3, eval_v4, eval_isZE,
      eval_isEE, eval_profNE, eval_numMul, eval_numInv, eval_fn, eval_pair, eval_const]

/-- `profB`. -/
def profBP : Expr [.prod sheetT modT] .bool :=
  all (range (fn _ tExp_computable (fst v0)))
    (fn (σ := .prod sheetT (.prod modT (.prod .nat .nat))) _ lawB_computable
      (.pair (fst v1) (.pair (snd v1) (.pair (fn _ tExp_computable (fst v1)) v0))))

/-- `profB` is computable as a function of the tuple of its arguments. -/
theorem profB_computable :
    Computable fun p : (Ty.prod sheetT modT).denote => profB p.1 p.2 :=
  (computable_closed profBP rfl).of_eq fun p => by
    simp only [profBP, profB, eval_all, eval_range, eval_fn, eval_fst, eval_snd, eval_v0, eval_v1,
      eval_pair]

/-- `countN`. -/
def countNP : Expr [sheetT] .nat :=
  length (filter (range (rowsE v0)) (natEq (repNE v1 v0) v0))

/-- `countN` is computable as a function of the tuple of its arguments. -/
theorem countN_computable : Computable fun c : sheetT.denote => countN c :=
  (computable_closed countNP rfl).of_eq fun c => by
    simp only [countNP, countN, eval_length, eval_filter, eval_range, eval_rowsE, eval_v0,
      eval_v1, eval_natEq, eval_repNE]
    rfl

/-- `MPoly.shift`. -/
def mpShiftE (k : Expr Γ .nat) (p : Expr Γ mpolyT) : Expr Γ mpolyT :=
  map p (.pair (fst v0) (append (replicate k.weaken (.const 0)) (snd v0)))

/-- The program `mpShiftE` evaluates to `MPoly.shift (k.eval env) (p.eval env)`. -/
@[simp] theorem eval_mpShiftE (env : Env Γ) (k : Expr Γ .nat) (p : Expr Γ mpolyT) :
    (mpShiftE k p).eval env = MPoly.shift (k.eval env) (p.eval env) := by
  simp [mpShiftE, MPoly.shift]

/-- `NumC.shift`. -/
def numShiftE (k : Expr Γ .nat) (a : Expr Γ numT) : Expr Γ numT :=
  .pair (.pair (mpShiftE k (fst (fst a))) (mpShiftE k (snd (fst a))))
    (.pair (mpShiftE k (fst (snd a))) (mpShiftE k (snd (snd a))))

/-- The program `numShiftE` evaluates to `NumC.shift (k.eval env) (a.eval env)`. -/
@[simp] theorem eval_numShiftE (env : Env Γ) (k : Expr Γ .nat) (a : Expr Γ numT) :
    (numShiftE k a).eval env = NumC.shift (k.eval env) (a.eval env) := by
  simp [numShiftE, NumC.shift, CP.shift]

/-- `rankAtoms`. -/
def rankAtomsP : Expr [sheetT] (.list atomT) :=
  append (append
    (flatMap (range (rowsE v0)) (.cond (natEq (repNE v1 v0) v0) nil (zeroAtomsE (cpVar v0))))
    (flatMap (range (colsE v0)) (zeroAtomsE (fst (sumNE (rowsE v1)
      (numMul (.pair (cpVar v0) (.const (CP.int 1)))
        (numShiftE (natMul (.const 2) (rowsE v2)) (entryE v2 v0 v1))))))))
    (cons (.pair (flatMap (range (rowsE v0)) (fst (cpMul (cpVar v0) (cpConj (cpVar v0)))))
      (.const neC)) nil)

set_option linter.unusedSimpArgs false in
/-- `rankAtoms` is computable as a function of the tuple of its arguments. -/
theorem rankAtoms_computable : Computable fun c : sheetT.denote => rankAtoms c :=
  (computable_closed rankAtomsP rfl).of_eq fun c => by
    simp only [rankAtomsP, rankAtoms, eval_append, RealTest.Prog.eval_flatMap, eval_range,
      eval_rowsE, eval_colsE, eval_v0, eval_v1, eval_v2, eval_cond, eval_natEq, eval_repNE,
      eval_zeroAtomsE, eval_cpVar, eval_fst, eval_sumNE, eval_numMul, eval_pair, eval_const,
      eval_numShiftE, eval_natMul, eval_entryE, eval_cons, eval_cpMul, eval_cpConj,
      Bool.cond_eq_ite, nzPoly, NumC.var]
    erw [show (fun x => if decide (repN c x = x) = true then
        (RealTest.Prog.nil : Expr [.nat, sheetT] (.list atomT)).eval (x, c, ())
        else zeroAtoms (CP.var x)) = (fun x => if repN c x = x then [] else zeroAtoms (CP.var x)) from by
      funext x
      by_cases h : repN c x = x <;> simp [h, RealTest.Prog.nil]]
    rfl

/-- `depB`. -/
def depBP : Expr [sheetT] .bool :=
  decideE (describeE (varsE v0) (fn (σ := .prod .nat (.list tokenT)) _ exTokens_computable
    (.pair (natMul (.const 2) (rowsE v0)) (conjCodeE (fn _ rankAtoms_computable v0)))))

/-- `depB` is computable as a function of the tuple of its arguments. -/
theorem depB_computable : Computable fun c : sheetT.denote => depB c :=
  (computable_closed depBP rfl).of_eq fun c => by
    simp only [depBP, depB, eval_decideE, eval_describeE, eval_varsE, eval_v0, eval_fn,
      eval_pair, eval_natMul, eval_const, eval_rowsE, eval_conjCodeE, code_exC]

/-- `valN`. Input `(c, (m, (n, (k, x))))`. -/
def valNP : Expr [.prod sheetT (.prod modT (.prod .nat (.prod .nat .nat)))] numT :=
  sumNE (rowsE (fst v0))
    (.cond (propBE (fst v1) v0 (snd (snd (snd (snd v1)))))
      (numMul (fn (σ := .prod numT .nat) _ npow_computable
          (.pair (phNE (fst v1) (fst (snd v1)) v0) (fst (snd (snd v1)))))
        (fn (σ := .prod numT .nat) _ npow_computable
          (.pair (levNE (fst v1) (fst (snd v1)) v0) (fst (snd (snd (snd v1)))))))
      (.const zeroN))

/-- `valN` is computable as a function of the tuple of its arguments. -/
theorem valN_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT (.prod .nat (.prod .nat .nat)))).denote =>
      valN p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed valNP rfl).of_eq fun p => by
    simp only [valNP, valN, eval_sumNE, eval_rowsE, eval_fst, eval_snd, eval_v0, eval_v1,
      eval_cond, eval_propBE, eval_numMul, eval_fn, eval_pair, eval_phNE, eval_levNE, eval_const,
      Bool.cond_eq_ite]

/-- `powB`. Input `(c, (m, k))`. -/
def powBP : Expr [.prod sheetT (.prod modT .nat)] .bool :=
  all (range (fn _ tExp_computable (fst v0))) (all (range (rowsE (fst v1)))
    (or (not (any (range (rowsE (fst v2)))
        (not (isZE (fst v3) (profNE (fst v3) (fst (snd v3)) v2 v1 v0)))))
      (not (isZE (fst v2) (fn (σ := .prod sheetT (.prod modT (.prod .nat (.prod .nat .nat)))) _
        valN_computable (.pair (fst v2) (.pair (fst (snd v2)) (.pair v1 (.pair (snd (snd v2)) v0)))))))))

/-- `powB` is computable as a function of the tuple of its arguments. -/
theorem powB_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => powB p.1 p.2.1 p.2.2 :=
  (computable_closed powBP rfl).of_eq fun p => by
    simp only [powBP, powB, activeB, eval_all, eval_range, eval_fn, eval_fst, eval_snd, eval_v0,
      eval_v1, eval_v2, eval_v3, eval_rowsE, eval_or, eval_not, eval_any, eval_isZE, eval_profNE,
      eval_pair]

end Prog

end M1

end SymPlGH.Decision.Run
