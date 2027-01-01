module

public import SymPlGH.Decision.Branch.Rel
public import SymPlGH.Decision.Branch.ChoiceProg
public import SymPlGH.Decision.RealTest.Programs.Arith

/-!
# The check of the reduction is computable

Lemma 45.1. Every part of `relB` (the padding, the six families of
atoms, the denominators and the prefix test) is a program of the embedded
language (`relB_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog SymPlGH.Decision.Run.Spec

namespace Prog

variable {Γ : List Ty}

/-- `maxLenMP`. -/
def maxLenMPE (p : Expr Γ mpolyT) : Expr Γ .nat :=
  .fold (map p (length (snd v0))) (.const 0) (natMax v1 v0)

/-- The program `maxLenMPE` evaluates to `maxLenMP (p.eval env)`. -/
@[simp] theorem eval_maxLenMPE (env : Env Γ) (p : Expr Γ mpolyT) :
    (maxLenMPE p).eval env = maxLenMP (p.eval env) := by
  simp only [maxLenMPE, eval_fold, eval_map, eval_length, eval_snd, eval_v0, eval_natMax, eval_v1,
    eval_const, maxLenMP, List.foldl_map]

/-- `maxLenN`. -/
def maxLenNP : Expr [numT] .nat :=
  natMax (natMax (maxLenMPE (fst (fst v0))) (maxLenMPE (snd (fst v0))))
    (natMax (maxLenMPE (fst (snd v0))) (maxLenMPE (snd (snd v0))))

/-- The function `maxLenN` is computable. -/
theorem maxLenN_computable : Computable maxLenN :=
  (computable_closed maxLenNP rfl).of_eq fun a => by simp [maxLenNP, maxLenN]

/-- `usedBound`. -/
def usedBoundP : Expr [sheetT] .nat :=
  .fold (flatMap (range (rowsCE v0)) (map (range (colsCE v1))
      (fn (σ := numT) (τ := .nat) _ maxLenN_computable (entE v2 v1 v0))))
    (.const 0) (natMax v1 v0)

/-- The bound `usedBound` on the variables used by the reduction check is computable. -/
theorem usedBound_computable : Computable usedBound :=
  (computable_closed usedBoundP rfl).of_eq fun c => by
    simp only [usedBoundP, eval_fold, eval_flatMap, eval_map, eval_range, eval_fn, eval_entE,
      eval_v0, eval_v1, eval_v2, eval_natMax, eval_const, rowsCE, colsCE, eval_fst, eval_snd,
      usedBound, SheetCode.rows, SheetCode.cols]

/-- `MPoly.var`. -/
def mpVarE (j : Expr Γ .nat) : Expr Γ mpolyT :=
  cons (.pair (.const 1) (append (replicate j (.const 0)) (cons (.const 1) nil))) nil

/-- The program `mpVarE` evaluates to `MPoly.var (j.eval env)`. -/
@[simp] theorem eval_mpVarE (env : Env Γ) (j : Expr Γ .nat) :
    (mpVarE j).eval env = MPoly.var (j.eval env) := by
  simp [mpVarE, MPoly.var]

/-- `padAtoms`. -/
def padP : Expr [sheetT] (.list atomT) :=
  map (filter (range (fn (σ := sheetT) (τ := .nat) _ usedBound_computable v0))
      (not (natLt v0 (length (varsE v1)))))
    (.pair (mpVarE v0) (.const zeroC))

/-- The function `padAtoms` is computable. -/
theorem padAtoms_computable : Computable padAtoms :=
  (computable_closed padP rfl).of_eq fun c => by
    simp only [padP, padAtoms, eval_map, eval_filter, eval_range, eval_fn, eval_v0, eval_v1,
      eval_not, eval_natLt, eval_length, eval_varsE, eval_pair, eval_mpVarE, eval_const]
    congr 1
    exact List.filter_congr fun j _ => by
      by_cases h : j < (SheetCode.vars c).length
      · simp [h, Nat.not_le.2 h]
      · simp [h, Nat.le_of_not_lt h]

/-- The input of the check: the code, the sorted code and `ν`. -/
abbrev relInT : Ty := .prod sheetT (.prod sheetT numT)

/-- `gN`. -/
def gNP : Expr [.prod relInT (.prod .nat .nat)] numT :=
  numMul (snd (snd (fst v0)))
    (numMul (entE (fst (snd (fst v0))) (fst (snd v0)) (snd (snd v0)))
      (numInv (entE (fst (fst v0)) (fst (snd v0)) (fst (snd v0)))))

/-- `gN` is computable as a function of the tuple of its arguments. -/
theorem gN_computable : Computable fun p : (SheetCode × SheetCode × NumC) × ℕ × ℕ =>
    gN p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 :=
  (computable_closed gNP rfl).of_eq fun p => by simp [gNP, gN]

/-- `gN` inside a program. -/
def gNE (r : Expr Γ relInT) (x α : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod relInT (.prod .nat .nat)) (τ := numT) _ gN_computable (.pair r (.pair x α))

/-- The program `gNE` evaluates to `gN` at the evaluated arguments. -/
@[simp] theorem eval_gNE (env : Env Γ) (r : Expr Γ relInT) (x α : Expr Γ .nat) :
    (gNE r x α).eval env = gN (r.eval env).1 (r.eval env).2.1 (r.eval env).2.2 (x.eval env)
      (α.eval env) := by
  simp only [gNE, eval_fn, eval_pair]

/-- `sumC` of a mapped list inside a program. -/
def sumNE {σ : Ty} (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) numT) : Expr Γ numT :=
  foldr (map l f) (.const (NumC.ofInt 0)) (numAdd v0 v1)

/-- The program `sumNE` evaluates to the described sum of the values of its body over the list. -/
@[simp] theorem eval_sumNE {σ : Ty} (env : Env Γ) (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) numT) :
    (sumNE l f).eval env = sumC ((l.eval env : List σ.denote).map fun x => f.eval (x, env)) := by
  simp [sumNE, sumC, List.foldr_map]

/-- `indN`. -/
def indNE (b : Expr Γ .bool) : Expr Γ numT := ofIntE (.cond b (.const 1) (.const 0))

/-- The program `indNE` evaluates to `indN (b.eval env)`. -/
@[simp] theorem eval_indNE (env : Env Γ) (b : Expr Γ .bool) :
    (indNE b).eval env = indN (b.eval env) := by
  simp [indNE, indN]

/-- `famConst`. -/
def constP : Expr [relInT] (.list atomT) :=
  flatMap (range (rowsCE (fst v0))) (flatMap (range (rowsCE (fst v1)))
    (.cond (sameE (fst v2) (.const false) (rowsCE (fst v2)) v1 v0)
      (flatMap (range (colsCE (fst (snd v2))))
        (eqAtomsE (numMul (entE (fst (snd v3)) v2 v0) (entE (fst v3) v1 v1))
          (numMul (entE (fst (snd v3)) v1 v0) (entE (fst v3) v2 v2))))
      nil))

/-- `famRows`. -/
def rowsP : Expr [relInT] (.list atomT) :=
  flatMap (range (rowsCE (fst v0))) (flatMap (range (rowsCE (fst v1)))
    (eqAtomsE (sumNE (range (colsCE (fst (snd v2))))
        (numMul (gNE v3 v2 v0) (numConj (gNE v3 v1 v0))))
      (indNE (sameE (fst v2) (.const false) (rowsCE (fst v2)) v1 v0))))

/-- `famCols`. -/
def colsP : Expr [relInT] (.list atomT) :=
  flatMap (range (colsCE (fst (snd v0)))) (flatMap (range (colsCE (fst (snd v1))))
    (eqAtomsE (numMul (ofIntE (intOfNat (colsCE (fst (snd v2)))))
        (sumNE (range (rowsCE (fst v2))) (numMul (numConj (gNE v3 v0 v2)) (gNE v3 v0 v1))))
      (ofIntE (.cond (natEq v1 v0) (intOfNat (rowsCE (fst v2))) (.const 0)))))

/-- `famSums`. -/
def sumsP : Expr [relInT] (.list atomT) :=
  flatMap (range (colsCE (fst (snd v0))))
    (eqAtomsE (numMul (ofIntE (intOfNat (colsCE (fst (snd v1)))))
        (sumNE (range (rowsCE (fst v1))) (gNE v2 v0 v1)))
      (ofIntE (intOfNat (rowsCE (fst v1)))))

/-- `famTri`. -/
def triP : Expr [relInT] (.list atomT) :=
  flatMap (range (rowsCE (fst v0))) (flatMap (range (rowsCE (fst v1)))
    (flatMap (range (rowsCE (fst v2)))
      (eqAtomsE (numMul (numMul (entE (fst v3) v2 v1) (entE (fst v3) v2 v0))
          (numConj (entE (fst v3) v1 v0)))
        (numMul (numMul (ofIntE (intOfNat (colsCE (fst (snd v3)))))
            (numMul (numMul (entE (fst v3) v2 v2) (numConj (entE (fst v3) v2 v2)))
              (entE (fst v3) v2 v2)))
          (sumNE (range (colsCE (fst (snd v3))))
            (numMul (numMul (numConj (gNE v4 v3 v0)) (gNE v4 v2 v0)) (gNE v4 v1 v0)))))))

/-- `Spec.tExp` inside a program. -/
def tExpE (c : Expr Γ sheetT) : Expr Γ .nat :=
  fn (σ := sheetT) (τ := .nat) _ tExp_computable c

/-- `famTors`. -/
def torsP : Expr [relInT] (.list atomT) :=
  flatMap (range (rowsCE (fst v0))) (flatMap (range (colsCE (fst (snd v1))))
    (eqAtomsE (npowE (gNE v2 v1 v0) (tExpE (fst (snd v2))))
      (npowE (gNE v2 (.const 0) (.const 0)) (tExpE (fst (snd v2))))))

end Prog

open Prog in
/-- `famConst` is computable as a function of the tuple of its arguments. -/
theorem famConst_computable : Computable fun r : SheetCode × SheetCode × NumC => famConst r.1 r.2.1 :=
  (computable_closed constP rfl).of_eq fun r => by
    simp [constP, famConst, entryT_false, rowsCE, colsCE, SheetCode.rows, SheetCode.cols]

open Prog in
/-- `famRows` is computable as a function of the tuple of its arguments. -/
theorem famRows_computable : Computable fun r : SheetCode × SheetCode × NumC =>
    famRows r.1 r.2.1 r.2.2 :=
  (computable_closed rowsP rfl).of_eq fun r => by
    simp [rowsP, famRows, sumR, entryT_false, rowsCE, colsCE, SheetCode.rows, SheetCode.cols]

open Prog in
/-- `famCols` is computable as a function of the tuple of its arguments. -/
theorem famCols_computable : Computable fun r : SheetCode × SheetCode × NumC =>
    famCols r.1 r.2.1 r.2.2 :=
  (computable_closed colsP rfl).of_eq fun r => by
    simp [colsP, famCols, sumR, rowsCE, colsCE, SheetCode.rows, SheetCode.cols, beq_eq_decide]
    congr 1; funext α; congr 1; funext β
    by_cases h : α = β <;> simp [h]

open Prog in
/-- `famSums` is computable as a function of the tuple of its arguments. -/
theorem famSums_computable : Computable fun r : SheetCode × SheetCode × NumC =>
    famSums r.1 r.2.1 r.2.2 :=
  (computable_closed sumsP rfl).of_eq fun r => by
    simp [sumsP, famSums, sumR, rowsCE, colsCE, SheetCode.rows, SheetCode.cols]

open Prog in
/-- `famTri` is computable as a function of the tuple of its arguments. -/
theorem famTri_computable : Computable fun r : SheetCode × SheetCode × NumC =>
    famTri r.1 r.2.1 r.2.2 :=
  (computable_closed triP rfl).of_eq fun r => by
    simp [triP, famTri, sumR, rowsCE, colsCE, SheetCode.rows, SheetCode.cols]

open Prog in
/-- `famTors` is computable as a function of the tuple of its arguments. -/
theorem famTors_computable : Computable fun r : SheetCode × SheetCode × NumC =>
    famTors r.1 r.2.1 r.2.2 :=
  (computable_closed torsP rfl).of_eq fun r => by
    simp [torsP, famTors, tExpE, rowsCE, colsCE, SheetCode.rows, SheetCode.cols]

end SymPlGH.Decision.Branch

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog SymPlGH.Decision.Run.Spec

/-- `relAtoms` is computable as a function of the tuple of its arguments. -/
theorem relAtoms_computable : Computable fun r : SheetCode × SheetCode × NumC =>
    relAtoms r.1 r.2.1 r.2.2 := by
  have hp : Computable fun r : SheetCode × SheetCode × NumC => padAtoms r.1 :=
    padAtoms_computable.comp Computable.fst
  have ap : Computable₂ fun (a b : List Atom) => a ++ b := Primrec.list_append.to_comp
  exact (ap.comp (ap.comp (ap.comp (ap.comp (ap.comp (ap.comp hp famConst_computable)
    famRows_computable) famCols_computable) famSums_computable) famTri_computable)
    famTors_computable).of_eq fun r => rfl

namespace Prog

/-- `relB`. -/
def relBP : Expr [relInT] .bool :=
  Expr.and (Expr.and (Expr.and (Expr.and (Expr.and (not (fst (fst (snd v0))))
    (natEq (rowsCE (fst (snd v0))) (rowsCE (fst v0))))
    (prim₂ (α := .list isoT) (β := .list isoT) (τ := .bool) (fun a b => decide (a = b))
      (Primrec.eq.decide)
      (prim₂ (α := .nat) (β := .list isoT) (τ := .list isoT) List.take Primrec.list_take
        (length (varsE (fst v0))) (varsE (fst (snd v0))))
      (varsE (fst v0))))
    (not (decideAtE (varsE (fst (snd v0))) (zeroAtomsE (snd (snd (snd v0)))))))
    (all (range (rowsCE (fst v0))) (all (range (colsCE (fst (snd v1))))
      (not (decideAtE (varsE (fst (snd v2))) (zeroAtomsE (snd (entE (fst (snd v2)) v1 v0))))))))
    (decideAtE (varsE (fst (snd v0)))
      (fn (σ := relInT) (τ := .list atomT) _ relAtoms_computable v0))

end Prog

open Prog in
/-- **The check of the reduction is computable.** -/
theorem relB_computable : Computable fun r : SheetCode × SheetCode × NumC => relB r.1 r.2.1 r.2.2 :=
  (computable_closed relBP rfl).of_eq fun r => by
    simp [relBP, relB, goodB, Spec.decideAt, rowsCE, colsCE, SheetCode.rows, SheetCode.cols,
      SheetCode.ordinary, SheetCode.vars]
    rfl

end SymPlGH.Decision.Branch
