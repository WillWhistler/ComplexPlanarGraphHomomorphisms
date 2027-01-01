module

public import SymPlGH.Decision.Branch.RelCands
public import SymPlGH.Decision.Branch.RelProg

/-!
# The candidates of the reduction of Lemma 45.1 are computed

Theorem 45.2. The order `omegaOrd`, the descriptions of a candidate, its entries and
fraction, the choice lists (`sectionsL`) and the list of all candidates are programs of the embedded
language (`relCands_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog SymPlGH.Decision.Run.Spec
open SymPlGH.Decision.Arithmetic

/-- The function `omegaOrd` is computable. -/
theorem omegaOrd_computable : Computable omegaOrd := by
  have h : Computable fun c : SheetCode => degBound c.vars * c.rows ^ 2 :=
    Primrec.nat_mul.to_comp.comp (degBound_computable.comp (Computable.fst.comp
      (Computable.snd.comp Computable.snd)))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))
        (Computable.fst.comp (Computable.fst.comp Computable.snd)))
      |>.of_eq fun c => by simp only [SheetCode.rows, SheetCode.vars, sq]
  exact (torsionExp_computable.comp h).of_eq fun _ => rfl

/-- The function `omegaVar` is computable. -/
theorem omegaVar_computable : Computable omegaVar :=
  (Primrec.nat_add.to_comp.comp (Primrec.list_length.to_comp.comp (Computable.fst.comp
    (Computable.snd.comp Computable.snd))) usedBound_computable).of_eq fun _ => rfl

namespace Prog

variable {Γ : List Ty}

/-- `kAt`. -/
def kAtE (k : Expr Γ (.list (.list .nat))) (x α : Expr Γ .nat) : Expr Γ .nat := getD (getD k x []) α 0

/-- The program `kAtE` evaluates to `kAt (k.eval env) (x.eval env) (α.eval env)`. -/
@[simp] theorem eval_kAtE (env : Env Γ) (k : Expr Γ (.list (.list .nat))) (x α : Expr Γ .nat) :
    (kAtE k x α).eval env = kAt (k.eval env) (x.eval env) (α.eval env) := rfl

/-- `omegaNum`. -/
def omegaNumE (c : Expr Γ sheetT) : Expr Γ numT :=
  .pair (.pair (mpVarE (natMul (.const 2) (fn (σ := sheetT) (τ := .nat) _ omegaVar_computable c)))
      (mpVarE (natAdd (natMul (.const 2) (fn (σ := sheetT) (τ := .nat) _ omegaVar_computable c))
        (.const 1)))) (.const (CP.int 1))

/-- The program `omegaNumE` evaluates to `omegaNum (c.eval env)`. -/
@[simp] theorem eval_omegaNumE (env : Env Γ) (c : Expr Γ sheetT) :
    (omegaNumE c).eval env = omegaNum (c.eval env) := by
  simp [omegaNumE, omegaNum, NumC.ofCP, CP.var]

/-- `relVars`. -/
def relVarsE (c : Expr Γ sheetT) : Expr Γ (.list isoT) :=
  append (append (varsE c) (replicate (natSub (natMul (.const 2)
      (fn (σ := sheetT) (τ := .nat) _ omegaVar_computable c)) (length (varsE c))) (.const zeroIso)))
    (cons (fst (fn (σ := .nat) (τ := .prod isoT isoT) _ omegaIsos_computable
        (fn (σ := sheetT) (τ := .nat) _ omegaOrd_computable c)))
      (cons (snd (fn (σ := .nat) (τ := .prod isoT isoT) _ omegaIsos_computable
        (fn (σ := sheetT) (τ := .nat) _ omegaOrd_computable c))) nil))

/-- The program `relVarsE` evaluates to `relVars (c.eval env)`. -/
@[simp] theorem eval_relVarsE (env : Env Γ) (c : Expr Γ sheetT) :
    (relVarsE c).eval env = relVars (c.eval env) := by
  simp [relVarsE, relVars]

/-- The input of a candidate: the code, the columns, the table and the choice. -/
abbrev candInT : Ty := .prod sheetT (.prod .nat (.prod (.list (.list .nat)) (.list .bool)))

/-- `relCand`. -/
def relCandP : Expr [candInT] (.prod sheetT numT) :=
  .pair (.pair (.const false) (.pair (.pair (rowsCE (fst v0)) (fst (snd v0)))
      (.pair (relVarsE (fst v0))
        (map (range (rowsCE (fst v0))) (map (range (fst (snd v1)))
          (numMul (entE (fst v2) v1 v1) (npowE (omegaNumE (fst v2)) (kAtE (fst (snd (snd v2))) v1 v0))))))))
    (numInv (sumNE (range (rowsCE (fst v0)))
      (.cond (getD (snd (snd (snd v1))) v0 false)
        (npowE (omegaNumE (fst v1)) (kAtE (fst (snd (snd v1))) v0 (.const 0)))
        (ofIntE (.const 0)))))

/-- `relCand` is computable as a function of the tuple of its arguments. -/
theorem relCand_computable :
    Computable fun x : SheetCode × ℕ × List (List ℕ) × List Bool => relCand x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (computable_closed relCandP rfl).of_eq fun x => by
    simp [relCandP, relCand, relEntry, relNu, sumR, rowsCE, SheetCode.rows]

/-- `sectionsL`. -/
def sectionsE {σ : Ty} (L : Expr Γ (.list (.list σ))) : Expr Γ (.list (.list σ)) :=
  foldr L (cons nil nil) (flatMap v1 (map v1 (cons v0 v1)))

/-- The program `sectionsE` evaluates to `sectionsL (L.eval env)`. -/
@[simp] theorem eval_sectionsE {σ : Ty} (env : Env Γ) (L : Expr Γ (.list (.list σ))) :
    (sectionsE L).eval env = sectionsL (L.eval env) := by
  simp [sectionsE, sectionsL]

/-- `relCands`. -/
def relCandsP : Expr [sheetT] (.list (.prod sheetT numT)) :=
  flatMap (range (natAdd (rowsCE v0) (.const 1)))
    (flatMap (sectionsE (replicate (rowsCE v1) (sectionsE (replicate v0
        (range (fn (σ := sheetT) (τ := .nat) _ omegaOrd_computable v1))))))
      (map (sectionsE (replicate (rowsCE v2) (.const [false, true])))
        (fn (σ := candInT) (τ := .prod sheetT numT) _ relCand_computable
          (.pair v3 (.pair v2 (.pair v1 v0))))))

end Prog

open Prog in
/-- **The candidates of the reduction of Lemma 45.1 are computed.** -/
theorem relCands_computable : Computable relCands :=
  (computable_closed relCandsP rfl).of_eq fun c => by
    simp [relCandsP, relCands, relTables, relBools, rowsCE, SheetCode.rows]

end SymPlGH.Decision.Branch
