module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Code
public import SymPlGH.Decision.Branch.ChoiceProg

/-!
# The ordinary palette is computable

Section 43 and Theorem 45.2 (a finite real sentence over algebraic
constants): the palette, the period, the number of digits and the digit exponents of the ordinary branch are
computed from the code. Each function of `OrdPal/Code` is a program of the embedded language
(`ordPal_computable`, `ordL_computable`, `ordDeg_computable`, `ordExp_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic
open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog

namespace Prog

variable {Γ : List Ty}

/-- Natural division. -/
def natDivE (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) (· / ·) Primrec.nat_div a b

/-- The program `natDivE` evaluates to `(a.eval env : ℕ) / b.eval env`. -/
@[simp] theorem eval_natDivE (env : Env Γ) (a b : Expr Γ .nat) :
    (natDivE a b).eval env = (a.eval env : ℕ) / b.eval env := rfl

/-- `List.drop`. -/
def dropE (n : Expr Γ .nat) (l : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  prim₂ (α := .nat) (β := .list .nat) (τ := .list .nat) List.drop Primrec.list_drop n l

/-- The program `dropE` evaluates to `(l.eval env : List ℕ).drop (n.eval env)`. -/
@[simp] theorem eval_dropE (env : Env Γ) (n : Expr Γ .nat) (l : Expr Γ (.list .nat)) :
    (dropE n l).eval env = (l.eval env : List ℕ).drop (n.eval env) := rfl

/-- `List.take`. -/
def takeE (n : Expr Γ .nat) (l : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  prim₂ (α := .nat) (β := .list .nat) (τ := .list .nat) List.take Primrec.list_take n l

/-- The program `takeE` evaluates to `(l.eval env : List ℕ).take (n.eval env)`. -/
@[simp] theorem eval_takeE (env : Env Γ) (n : Expr Γ .nat) (l : Expr Γ (.list .nat)) :
    (takeE n l).eval env = (l.eval env : List ℕ).take (n.eval env) := rfl

/-- `List.append`. -/
def appE (a b : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  prim₂ (α := .list .nat) (β := .list .nat) (τ := .list .nat) (· ++ ·) Primrec.list_append a b

/-- The program `appE` evaluates to `(a.eval env : List ℕ) ++ b.eval env`. -/
@[simp] theorem eval_appE (env : Env Γ) (a b : Expr Γ (.list .nat)) :
    (appE a b).eval env = (a.eval env : List ℕ) ++ b.eval env := rfl

/-- Twin rows. -/
def twinE (c : Expr Γ sheetT) (x y : Expr Γ .nat) : Expr Γ .bool :=
  sameE c (.const false) (colsCE c) x y

/-- The program `twinE` evaluates to `twinB (c.eval env) (x.eval env) (y.eval env)`. -/
@[simp] theorem eval_twinE (env : Env Γ) (c : Expr Γ sheetT) (x y : Expr Γ .nat) :
    (twinE c x y).eval env = twinB (c.eval env) (x.eval env) (y.eval env) := by
  simp [twinE, twinB, colsCE, SheetCode.cols, entryT_false]

/-- `reps`. -/
def repsP : Expr [sheetT] (.list .nat) :=
  filter (range (rowsCE v0)) (all (range v0) (not (twinE v2 v0 v1)))

/-- The function `reps` is computable. -/
theorem reps_computable : Computable reps :=
  (computable_closed repsP rfl).of_eq fun c => by
    simp [repsP, reps, rowsCE, SheetCode.rows]

/-- The expression for the representatives of a sheet. -/
def repsE (c : Expr Γ sheetT) : Expr Γ (.list .nat) := fn _ reps_computable c

/-- The program `repsE` evaluates to `reps (c.eval env)`. -/
@[simp] theorem eval_repsE (env : Env Γ) (c : Expr Γ sheetT) : (repsE c).eval env = reps (c.eval env) :=
  rfl

/-- `rep`. -/
def repE (c : Expr Γ sheetT) (C : Expr Γ .nat) : Expr Γ .nat := getD (repsE c) C 0

/-- The program `repE` evaluates to `rep (c.eval env) (C.eval env)`. -/
@[simp] theorem eval_repE (env : Env Γ) (c : Expr Γ sheetT) (C : Expr Γ .nat) :
    (repE c C).eval env = rep (c.eval env) (C.eval env) := by simp [repE, rep]

/-- `clsN`. -/
def clsP : Expr [.prod sheetT .nat] .nat :=
  foldr (range (length (repsE (fst v0)))) (length (repsE (fst v0)))
    (.cond (twinE (fst v2) (snd v2) (repE (fst v2) v0)) v0 v1)

/-- `clsN` is computable as a function of the tuple of its arguments. -/
theorem cls_computable : Computable fun p : SheetCode × ℕ => clsN p.1 p.2 :=
  (computable_closed clsP rfl).of_eq fun p => by
    simp only [clsP, eval_foldr, eval_range, eval_length, eval_repsE, eval_fst, eval_v0, eval_cond,
      eval_twinE, eval_snd, eval_v2, eval_repE, eval_v1, clsN, nCls]
    congr 1; funext C acc; cases twinB _ _ _ <;> rfl

/-- The expression for the class of `x` in a sheet. -/
def clsE (c : Expr Γ sheetT) (x : Expr Γ .nat) : Expr Γ .nat :=
  fn (σ := .prod sheetT .nat) _ cls_computable (.pair c x)

/-- The program `clsE` evaluates to `clsN (c.eval env) (x.eval env)`. -/
@[simp] theorem eval_clsE (env : Env Γ) (c : Expr Γ sheetT) (x : Expr Γ .nat) :
    (clsE c x).eval env = clsN (c.eval env) (x.eval env) := rfl

/-- `hN`. -/
def hE (c : Expr Γ sheetT) (C D : Expr Γ .nat) : Expr Γ numT :=
  numMul (entE c (repE c C) (repE c D)) (numInv (entE c (repE c (.const 0)) (repE c (.const 0))))

/-- The program `hE` evaluates to `hN` at the evaluated arguments. -/
@[simp] theorem eval_hE (env : Env Γ) (c : Expr Γ sheetT) (C D : Expr Γ .nat) :
    (hE c C D).eval env = hN (c.eval env) (C.eval env) (D.eval env) := by
  simp [hE, hN, c0N]

/-- `alphaN`. -/
def alphaE (c : Expr Γ sheetT) (x : Expr Γ .nat) : Expr Γ numT :=
  numMul (entE c x (repE c (.const 0))) (numInv (entE c (repE c (clsE c x)) (repE c (.const 0))))

/-- The program `alphaE` evaluates to `alphaN (c.eval env) (x.eval env)`. -/
@[simp] theorem eval_alphaE (env : Env Γ) (c : Expr Γ sheetT) (x : Expr Γ .nat) :
    (alphaE c x).eval env = alphaN (c.eval env) (x.eval env) := by
  simp [alphaE, alphaN]

/-- `momN`, on `(c, a, n, C)`. -/
def momP : Expr [.prod sheetT (.prod .nat (.prod .nat .nat))] numT :=
  foldr (map (filter (range (rowsCE (fst v0))) (twinE (fst v1) v0 (repE (fst v1) (snd (snd (snd v1))))))
      (npowE (npowE (alphaE (fst v1) v0) (fst (snd v1))) (fst (snd (snd v1)))))
    (.const (NumC.ofInt 0)) (numAdd v0 v1)

/-- `momN` is computable as a function of the tuple of its arguments. -/
theorem mom_computable : Computable fun p : SheetCode × ℕ × ℕ × ℕ => momN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed momP rfl).of_eq fun p => by
    simp [momP, momN, sumC, rowsCE, SheetCode.rows, List.foldr_map]

/-- `wN`, on `(c, a, n, C)`. -/
def wP : Expr [.prod sheetT (.prod .nat (.prod .nat .nat))] numT :=
  numMul (npowE (npowE (hE (fst v0) (snd (snd (snd v0))) (snd (snd (snd v0)))) (fst (snd v0)))
      (natDivE (natAdd (fst (snd (snd v0))) (.const 1)) (.const 2)))
    (fn (σ := .prod sheetT (.prod .nat (.prod .nat .nat))) _ mom_computable v0)

/-- The weight `wN` is computable as a function of the tuple of its arguments. -/
theorem w_computable : Computable fun p : SheetCode × ℕ × ℕ × ℕ => wN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed wP rfl).of_eq fun p => by simp [wP, wN]

/-- `allEqB`. -/
def allEqE (L : Expr Γ (.list .nat)) : Expr Γ .bool :=
  all L (natEq v0 (getD L.weaken (.const 0) 0))

/-- The program `allEqE` evaluates to `allEqB (L.eval env)`. -/
@[simp] theorem eval_allEqE (env : Env Γ) (L : Expr Γ (.list .nat)) :
    (allEqE L).eval env = allEqB (L.eval env) := by
  simp [allEqE, allEqB]

/-- `tensN`, on `(c, a, i, y, x)`. -/
def tensP : Expr [.prod sheetT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))] numT :=
  .cond (natLt (fst (snd (snd v0))) (.const 4))
    (.cond (allEqE (appE (snd (snd (snd (snd v0)))) (fst (snd (snd (snd v0))))))
      (.cond (natEq (fst (snd (snd v0))) (.const 3))
        (numConj (npowE (hE (fst v0) (getD (fst (snd (snd (snd v0)))) (.const 0) 0)
          (getD (fst (snd (snd (snd v0)))) (.const 0) 0)) (fst (snd v0))))
        (.const oneN))
      (.const zeroN))
    (.cond (natEq (fst (snd (snd v0))) (.const 4)) (.const oneN)
      (.cond (natEq (fst (snd (snd v0))) (.const 5))
        (npowE (hE (fst v0) (getD (fst (snd (snd (snd v0)))) (.const 0) 0)
          (getD (fst (snd (snd (snd v0)))) (.const 1) 0)) (fst (snd v0)))
        (.cond (natLt (fst (snd (snd v0))) (.const 8))
          (.cond (allEqE (appE (snd (snd (snd (snd v0)))) (fst (snd (snd (snd v0)))))) (.const oneN) (.const zeroN))
          (fn (σ := .prod sheetT (.prod .nat (.prod .nat .nat))) _ w_computable
            (.pair (fst v0) (.pair (fst (snd v0)) (.pair (natSub (fst (snd (snd v0))) (.const 8))
              (getD (fst (snd (snd (snd v0)))) (.const 0) 0))))))))

/-- `tensN` is computable as a function of the tuple of its arguments. -/
theorem tens_computable :
    Computable fun p : SheetCode × ℕ × ℕ × List ℕ × List ℕ => tensN p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed tensP rfl).of_eq fun p => by
    simp only [tensP, eval_cond, eval_natLt, eval_natEq, eval_allEqE, Bool.cond_eq_ite, decide_eq_true_eq]
    simp only [eval_fst, eval_snd, eval_v0, eval_const, eval_appE, eval_numConj, eval_hE, eval_npowE, eval_getD,
      eval_fn, eval_pair, eval_natSub, tensN, mN]
    split_ifs <;> first | (simp_all; done) | (simp_all; congr 1)

/-- The function `srcB` is computable. -/
theorem src_computable : Computable srcB := by
  have h : Primrec srcB :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 4))
      (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
          (Primrec.const 1))
        (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 1)) (Primrec.const [])))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 6)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 7)) (Primrec.const _) (Primrec.const _)))
  exact h.to_comp

/-- The function `tgtLen` is computable. -/
theorem tgtLen_computable : Computable tgtLen :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5)) (Primrec.const 2) (Primrec.const 1)).to_comp

/-- The function `xor` is primitive recursive. -/
theorem xor_primrec : Primrec₂ xor :=
  (Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq fun p => by
    cases p.1 <;> cases p.2 <;> rfl

/-- The function `tgtB` is computable. -/
theorem tgtB_computable : Computable tgtB := by
  have h : Primrec tgtB :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 4))
      (Primrec.list_cons.comp (xor_primrec.comp
          (Primrec.eq.decide.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
          (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)))
        (Primrec.const []))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5)) (Primrec.const _)
          (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 6)) (Primrec.const _)
            (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 7)) (Primrec.const _)
              (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.nat_mod.comp
                (Primrec.nat_sub.comp Primrec.id (Primrec.const 8)) (Primrec.const 2)) (Primrec.const 1))
                (Primrec.const []))))))
  exact h.to_comp

/-- The function `srcSA` is computable. -/
theorem srcSA_computable : Computable srcSA := by
  have hs := src_computable; have ht := tgtB_computable
  refine (Computable.cond (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 1)).to_comp (ht.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)
    (hs.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)).of_eq fun j => ?_
  unfold srcSA
  by_cases h : j % 2 = 1 <;> simp [h]

/-- The function `lenI` is computable. -/
theorem lenI_computable : Computable lenI :=
  (Primrec.nat_add.to_comp.comp ((Computable.list_length.comp src_computable).comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)
    (tgtLen_computable.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)).of_eq fun _ => rfl

/-- The conjugate class tensor with swapped arguments at half the number, on `(c, a, j, y, x)`. -/
def tensConjP : Expr [.prod sheetT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))] numT :=
  numConj (fn (σ := .prod sheetT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))) _ tens_computable
    (.pair (fst v0) (.pair (fst (snd v0)) (.pair (natDivE (fst (snd (snd v0))) (.const 2))
      (.pair (snd (snd (snd (snd v0)))) (fst (snd (snd (snd v0)))))))))

/-- `NumC.conj` is computable as a function of the tuple of its arguments. -/
theorem tensConj_computable : Computable fun p : SheetCode × ℕ × ℕ × List ℕ × List ℕ =>
    NumC.conj (tensN p.1 p.2.1 (p.2.2.1 / 2) p.2.2.2.2 p.2.2.2.1) :=
  (computable_closed tensConjP rfl).of_eq fun p => by simp [tensConjP]

/-- The class tensor at half the number, on `(c, a, j, y, x)`. -/
def tensHalfP : Expr [.prod sheetT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))] numT :=
  fn (σ := .prod sheetT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))) _ tens_computable
    (.pair (fst v0) (.pair (fst (snd v0)) (.pair (natDivE (fst (snd (snd v0))) (.const 2)) (snd (snd (snd v0))))))

/-- `tensN` is computable as a function of the tuple of its arguments. -/
theorem tensHalf_computable : Computable fun p : SheetCode × ℕ × ℕ × List ℕ × List ℕ =>
    tensN p.1 p.2.1 (p.2.2.1 / 2) p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed tensHalfP rfl).of_eq fun p => by simp [tensHalfP]

/-- The test that the third component of the tuple is odd is computable. -/
theorem oddIdx_computable :
    Computable fun p : SheetCode × ℕ × ℕ × List ℕ × List ℕ => decide (p.2.2.1 % 2 = 1) :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const 2)) (Primrec.const 1)).to_comp

/-- `tensAN` is computable as a function of the tuple of its arguments. -/
theorem tensA_computable : Computable fun p : SheetCode × ℕ × ℕ × List ℕ × List ℕ =>
    tensAN p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (Computable.cond oddIdx_computable tensConj_computable tensHalf_computable).of_eq fun p => by
    unfold tensAN
    by_cases h : p.2.2.1 % 2 = 1 <;> simp [h]

/-- `cwLN`, on `(c, a, ss, cs)`. -/
def cwLP : Expr [.prod sheetT (.prod .nat (.prod (.list .bool) (.list .nat)))] numT :=
  foldr (zip (fst (snd (snd v0))) (snd (snd (snd v0)))) (.const oneN)
    (numMul (.cond (fst v0) (npowE (hE (fst v2) (snd v0) (snd v0)) (fst (snd v2))) (.const oneN)) v1)

/-- `zipWith f` is the map of `f` over the zipped lists. -/
theorem zipWith_eq_map_zip {α β γ : Type} (f : α → β → γ) (a : List α) (b : List β) :
    List.zipWith f a b = (List.zip a b).map fun p => f p.1 p.2 := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih => cases b with
    | nil => simp
    | cons y b => simp [ih]

/-- `cwLN` is computable as a function of the tuple of its arguments. -/
theorem cwL_computable : Computable fun p : SheetCode × ℕ × List Bool × List ℕ =>
    cwLN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed cwLP rfl).of_eq fun p => by
    simp only [cwLP, eval_foldr, eval_zip, eval_fst, eval_snd, eval_v0, eval_const, eval_numMul,
      eval_cond, eval_hE, eval_npowE, eval_v2, eval_v1, cwLN, zipWith_eq_map_zip, List.foldr_map, cwN]
    congr 1; funext x acc; cases x.1 <;> rfl

/-- `sigmaN`, on `(c, a, j, ys)`. -/
def sigmaP : Expr [.prod sheetT (.prod .nat (.prod .nat (.list .nat)))] numT :=
  .let_ (length (fn (σ := .nat) (τ := .list .bool) _ srcSA_computable (fst (snd (snd v0)))))
    (numMul
      (fn (σ := .prod sheetT (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat))))) _ tensA_computable
        (.pair (fst v1) (.pair (fst (snd v1)) (.pair (fst (snd (snd v1)))
          (.pair (dropE v0 (snd (snd (snd v1)))) (reverse (takeE v0 (snd (snd (snd v1))))))))))
      (fn (σ := .prod sheetT (.prod .nat (.prod (.list .bool) (.list .nat)))) _ cwL_computable
        (.pair (fst v1) (.pair (fst (snd v1))
          (.pair (fn (σ := .nat) (τ := .list .bool) _ srcSA_computable (fst (snd (snd v1))))
            (reverse (takeE v0 (snd (snd (snd v1))))))))))

/-- `sigmaN` is computable as a function of the tuple of its arguments. -/
theorem sigma_computable : Computable fun p : SheetCode × ℕ × ℕ × List ℕ => sigmaN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed sigmaP rfl).of_eq fun p => by
    simp [sigmaP, sigmaN]

/-- The function `degBound` is primitive recursive. -/
theorem degBound_primrec : Primrec degBound := by
  have h : Primrec fun ds : List SymPlGH.Decision.RealTest.Iso => (ds.map fun d => d.1.length).foldr (· * ·) 1 :=
    Primrec.list_foldr (Primrec.list_map Primrec.id (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂)
      (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_mul.comp (Primrec.const 2) h).of_eq fun ds => ?_
  simp [degBound, List.prod_eq_foldr]

/-- The function `torsionExp` is primitive recursive. -/
theorem torsionExp_primrec : Primrec torsionExp :=
  Primrec.list_foldl (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
      (Primrec.succ.comp Primrec.snd).to₂)
    (Primrec.const 1) (lcm_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- The function `ordL` is computable. -/
theorem ordL_computableAt : Computable (ordLAt pf) := pf.computable

/-- `ordL_computableAt` at the period of the procedure. -/
theorem ordL_computable : Computable ordL :=
  ordL_computableAt codePeriod

/-- The function `nCls` is computable. -/
theorem nCls_computable : Computable nCls := Computable.list_length.comp reps_computable

/-- **The number of digits is computable.** -/
theorem ordDeg_computableAt : Computable (ordDegAt pf) :=
  Computable.succ.comp (mixedPrefix_primrec.to_comp.comp (ordL_computableAt pf))

/-- **The digit exponents are computable.** -/
theorem ordExp_computableAt : Computable fun p : SheetCode × ℕ => ordExpAt pf p.1 p.2 :=
  (Primrec.list_getD 1).to_comp.comp (mixedList_primrec.to_comp.comp ((ordL_computableAt pf).comp Computable.fst))
    Computable.snd

/-- `entryN`, on `(c, d, k, i, idx)`: the digit `t` at the exponent `ordExp c t`. -/
def entryPAt : Expr [.prod sheetT (.prod .nat (.prod .nat (.prod .nat .nat)))] numT :=
  foldr (range (fst (snd v0))) (.const oneN)
    (numMul
      (fn (σ := .prod sheetT (.prod .nat (.prod .nat (.list .nat)))) _ sigma_computable
        (.pair (fst v2) (.pair (fn (σ := .prod sheetT .nat) (τ := .nat) _ (ordExp_computableAt pf) (.pair (fst v2) v0))
          (.pair (fst (snd (snd (snd v2))))
          (map (range (fn (σ := .nat) (τ := .nat) _ lenI_computable (fst (snd (snd (snd v2))))))
            (natMod (natDivE (snd (snd (snd (snd v3))))
                (natPow (fst (snd (snd v3)))
                  (natSub (natSub (natMul (fn (σ := .nat) (τ := .nat) _ lenI_computable (fst (snd (snd (snd v3)))))
                    (fst (snd v3))) (.const 1)) (natAdd (natMul v0 (fst (snd v3))) v1))))
              (fst (snd (snd v3)))))))))
      v1)

/-- `entryPAt` at the period of the procedure. -/
abbrev entryP := @entryPAt codePeriod

/-- `entryN` is computable as a function of the tuple of its arguments. -/
theorem entry_computableAt :
    Computable fun p : SheetCode × ℕ × ℕ × ℕ × ℕ => entryNAt pf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed (entryPAt pf) rfl).of_eq fun p => by
    simp [entryPAt, entryNAt, classAt, digitN]

/-- `palState`, on `(c, i)`. -/
def palStatePAt : Expr [.prod sheetT .nat] (.prod .nat (.prod .nat (.list (.list numT)))) :=
  .let_ (fn (σ := sheetT) (τ := .nat) _ (ordDeg_computableAt pf) (fst v0))
    (.let_ (natPow (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v1))
        (natMul v0 (fn (σ := .nat) (τ := .nat) _ lenI_computable (snd v1))))
      (.pair v0 (.pair (.const 1) (map (range v0)
        (cons (fn (σ := .prod sheetT (.prod .nat (.prod .nat (.prod .nat .nat)))) _ (entry_computableAt pf)
          (.pair (fst v3) (.pair v2 (.pair (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v3))
            (.pair (snd v3) v0))))) (.const []))))))

/-- `palStatePAt` at the period of the procedure. -/
abbrev palStateP := @palStatePAt codePeriod

/-- `palState` is computable as a function of the tuple of its arguments. -/
theorem palState_computableAt : Computable fun p : SheetCode × ℕ => palStateAt pf p.1 p.2 :=
  (computable_closed (palStatePAt pf) rfl).of_eq fun p => by
    simp [palStatePAt, palStateAt]

/-- **The ordinary palette is computable.** -/
theorem ordPal_computableAt : Computable (ordPalAt pf) :=
  (computable_closed (σ := sheetT) (τ := .list (.prod .nat (.prod .nat (.list (.list numT)))))
    (map (range (natMul (.const 2) (natAdd (fn (σ := sheetT) (τ := .nat) _ (ordL_computableAt pf) v0) (.const 8))))
      (fn (σ := .prod sheetT .nat) _ (palState_computableAt pf) (.pair v1 v0))) rfl).of_eq fun c => by
    simp [ordPalAt]

end Prog

end SymPlGH.Decision.Compile.Bal.OrdPal
