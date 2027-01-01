module

public import SymPlGH.Paper.Section45SecondListCode
public import SymPlGH.Decision.Branch.RelCandsProg

/-!
# Lemma 45.1(c): the list and its check are computable

The list `secondCodeList c b` of Lemma 45.1(c) and its check `secondCheck c b k` are programs of
the embedded language in the code and the degree `b` (`secondCodeList_computable`,
`secondCheck_computable`): the twin classes, `n'_tor`, the descriptions, the entries `ω^k` and the
identities are built from the exact arithmetic of the decision procedure.
-/

@[expose] public section

namespace SymPlGH.Paper.SecondListCode

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog SymPlGH.Decision.Run.Spec
open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Branch

namespace Prog

/-- `secondReps`. -/
def secondRepsP : Expr [sheetT] (.list .nat) :=
  filter (range (rowsCE v0)) (all (range v0) (not (sameE v2 (.const false) (rowsCE v2) v0 v1)))

end Prog

open Prog in
theorem secondReps_computable : Computable secondReps :=
  (computable_closed secondRepsP rfl).of_eq fun c => by
    simp [secondRepsP, secondReps, classReps, secondSame, entryT_false, rowsCE, SheetCode.rows]

theorem secondClasses_computable : Computable secondClasses :=
  (Primrec.list_length.to_comp.comp secondReps_computable).of_eq fun _ => rfl

theorem secondOrd_computable : Computable fun p : SheetCode × ℕ => secondOrd p.1 p.2 := by
  have h : Computable fun p : SheetCode × ℕ => p.2 * secondClasses p.1 ^ 2 :=
    (Primrec.nat_mul.to_comp.comp Computable.snd
      (Primrec.nat_mul.to_comp.comp (secondClasses_computable.comp Computable.fst)
        (secondClasses_computable.comp Computable.fst))).of_eq fun p => by simp only [sq]
  exact (torsionExp_computable.comp h).of_eq fun _ => rfl

namespace Prog

variable {Γ : List Ty}

/-- `secondClasses` inside a program. -/
def classesE (c : Expr Γ sheetT) : Expr Γ .nat :=
  fn (σ := sheetT) (τ := .nat) _ secondClasses_computable c

@[simp] theorem eval_classesE (env : Env Γ) (c : Expr Γ sheetT) :
    (classesE c).eval env = secondClasses (c.eval env) := by
  simp only [classesE, eval_fn]

/-- `secondOrd` inside a program. -/
def secondOrdE (c : Expr Γ sheetT) (b : Expr Γ .nat) : Expr Γ .nat :=
  fn (σ := .prod sheetT .nat) (τ := .nat) _ secondOrd_computable (.pair c b)

@[simp] theorem eval_secondOrdE (env : Env Γ) (c : Expr Γ sheetT) (b : Expr Γ .nat) :
    (secondOrdE c b).eval env = secondOrd (c.eval env) (b.eval env) := by
  simp only [secondOrdE, eval_fn, eval_pair]

/-- `rNum`. -/
def rNumE (c : Expr Γ sheetT) (k : Expr Γ (.list (.list .nat))) (a α : Expr Γ .nat) :
    Expr Γ numT :=
  npowE (omegaNumE c) (natMul (.const 16) (kAtE k a α))

@[simp] theorem eval_rNumE (env : Env Γ) (c : Expr Γ sheetT) (k : Expr Γ (.list (.list .nat)))
    (a α : Expr Γ .nat) :
    (rNumE c k a α).eval env = rNum (c.eval env) (k.eval env) (a.eval env) (α.eval env) := by
  simp [rNumE, rNum]

/-- `secondVars`. -/
def secondVarsP : Expr [.prod sheetT .nat] (.list isoT) :=
  append (append (varsE (fst v0)) (replicate (natSub (natMul (.const 2)
      (fn (σ := sheetT) (τ := .nat) _ omegaVar_computable (fst v0))) (length (varsE (fst v0))))
        (.const zeroIso)))
    (cons (fst (fn (σ := .nat) (τ := .prod isoT isoT) _ omegaIsos_computable
        (natMul (.const 16) (secondOrdE (fst v0) (snd v0)))))
      (cons (snd (fn (σ := .nat) (τ := .prod isoT isoT) _ omegaIsos_computable
        (natMul (.const 16) (secondOrdE (fst v0) (snd v0))))) nil))

/-- The input of the atoms of a table: the code and the table. -/
abbrev tabInT : Ty := .prod sheetT (.list (.list .nat))

/-- `hadAtoms`. -/
def secondHadP : Expr [tabInT] (.list atomT) :=
  flatMap (range (classesE (fst v0))) (flatMap (range (classesE (fst v1)))
    (eqAtomsE (sumNE (range (classesE (fst v2)))
        (numMul (rNumE (fst v3) (snd v3) v2 v0) (numConj (rNumE (fst v3) (snd v3) v1 v0))))
      (ofIntE (.cond (natEq v1 v0) (intOfNat (classesE (fst v2))) (.const 0)))))

/-- `normAtoms`. -/
def secondNormP : Expr [tabInT] (.list atomT) :=
  eqAtomsE (numMul (sumNE (range (classesE (fst v0))) (rNumE (fst v1) (snd v1) (.const 0) v0))
      (numConj (sumNE (range (classesE (fst v0))) (rNumE (fst v1) (snd v1) (.const 0) v0))))
    (ofIntE (intOfNat (classesE (fst v0))))

/-- `secondRepAt`. -/
def repAtE (c : Expr Γ sheetT) (a : Expr Γ .nat) : Expr Γ .nat :=
  getD (fn (σ := sheetT) (τ := .list .nat) _ secondReps_computable c) a 0

@[simp] theorem eval_repAtE (env : Env Γ) (c : Expr Γ sheetT) (a : Expr Γ .nat) :
    (repAtE c a).eval env = secondRepAt (c.eval env) (a.eval env) := by
  simp [repAtE, secondRepAt]

/-- `htNum`. -/
def htNumE (c : Expr Γ sheetT) (x x' x'' : Expr Γ .nat) : Expr Γ numT :=
  numMul (numMul (numMul (entE c x'' x) (entE c x'' x')) (numConj (entE c x x')))
    (numInv (numMul (entE c x'' x'') (numMul (entE c x x) (numConj (entE c x x)))))

@[simp] theorem eval_htNumE (env : Env Γ) (c : Expr Γ sheetT) (x x' x'' : Expr Γ .nat) :
    (htNumE c x x' x'').eval env = htNum (c.eval env) (x.eval env) (x'.eval env) (x''.eval env) := by
  simp [htNumE, htNum]

/-- `triAtoms`. -/
def secondTriP : Expr [tabInT] (.list atomT) :=
  flatMap (range (classesE (fst v0))) (flatMap (range (classesE (fst v1)))
    (flatMap (range (classesE (fst v2)))
      (eqAtomsE (numMul (sumNE (range (classesE (fst v3))) (rNumE (fst v4) (snd v4) (.const 0) v0))
          (htNumE (fst v3) (repAtE (fst v3) v2) (repAtE (fst v3) v1) (repAtE (fst v3) v0)))
        (sumNE (range (classesE (fst v3)))
          (numMul (numMul (numConj (rNumE (fst v4) (snd v4) v1 v0)) (rNumE (fst v4) (snd v4) v3 v0))
            (rNumE (fst v4) (snd v4) v2 v0))))))

end Prog

open Prog in
theorem secondVars_computable : Computable fun p : SheetCode × ℕ => secondVars p.1 p.2 :=
  (computable_closed secondVarsP rfl).of_eq fun p => by
    simp [secondVarsP, secondVars]

open Prog in
theorem hadAtoms_computable : Computable fun p : SheetCode × List (List ℕ) => hadAtoms p.1 p.2 :=
  (computable_closed secondHadP rfl).of_eq fun p => by
    simp [secondHadP, hadAtoms, sumR]
    congr 1; funext a; congr 1; funext a'
    by_cases h : a = a' <;> simp [h]

open Prog in
theorem normAtoms_computable :
    Computable fun p : SheetCode × List (List ℕ) => normAtoms p.1 p.2 :=
  (computable_closed secondNormP rfl).of_eq fun p => by
    simp [secondNormP, normAtoms, sNum, sumR]

open Prog in
theorem triAtoms_computable : Computable fun p : SheetCode × List (List ℕ) => triAtoms p.1 p.2 :=
  (computable_closed secondTriP rfl).of_eq fun p => by
    simp [secondTriP, triAtoms, sNum, sumR]

namespace Prog

/-- `secondCodeList`. -/
def secondCodeListP : Expr [.prod sheetT .nat] (.list (.list (.list .nat))) :=
  filter (sectionsE (replicate (classesE (fst v0)) (sectionsE (replicate (classesE (fst v0))
      (range (secondOrdE (fst v0) (snd v0)))))))
    (and (natEq (kAtE v0 (.const 0) (.const 0)) (.const 0))
      (decideAtE (fn (σ := .prod sheetT .nat) (τ := .list isoT) _ secondVars_computable v1)
        (append (fn (σ := tabInT) (τ := .list atomT) _ hadAtoms_computable (.pair (fst v1) v0))
          (fn (σ := tabInT) (τ := .list atomT) _ normAtoms_computable (.pair (fst v1) v0)))))

/-- `secondCheck`. -/
def secondCheckP : Expr [.prod (.prod sheetT .nat) (.list (.list .nat))] .bool :=
  decideAtE (fn (σ := .prod sheetT .nat) (τ := .list isoT) _ secondVars_computable (fst v0))
    (fn (σ := tabInT) (τ := .list atomT) _ triAtoms_computable (.pair (fst (fst v0)) (snd v0)))

end Prog

open Prog in
/-- **The list of Lemma 45.1(c) is computable from the code and the degree.** -/
theorem secondCodeList_computable :
    Computable fun p : SheetCode × ℕ => secondCodeList p.1 p.2 :=
  (computable_closed secondCodeListP rfl).of_eq fun p => by
    simp [secondCodeListP, secondCodeList, relTables]
    congr 1

open Prog in
/-- **The check of Lemma 45.1(c) is computable from the code, the degree and the table.** -/
theorem secondCheck_computable :
    Computable fun p : (SheetCode × ℕ) × List (List ℕ) => secondCheck p.1.1 p.1.2 p.2 :=
  (computable_closed secondCheckP rfl).of_eq fun p => by
    simp [secondCheckP, secondCheck]

end SymPlGH.Paper.SecondListCode
