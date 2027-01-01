module

public import SymPlGH.Decision.Negative.Modes
public import SymPlGH.Decision.Run.SpecProg
public import SymPlGH.Decision.Lists

/-!
# The witness test is computable

See Lemma 39.6. The table entry of a candidate at a code (`tableN`) and the witness test
(`witnessB`) are programs of the embedded language, hence computable (`tableN_computable`,
`witnessB_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Negative

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog
open SymPlGH.Decision.Run.Spec.Prog

namespace Prog

/-- Candidates. -/
abbrev candT : Ty := .prod .nat (.prod (.list (.prod .nat .nat)) (.prod (.list .bool)
  (.prod (.list .nat) (.prod (.prod .nat .nat) (.prod .nat .nat)))))

example : candT.denote = Cand := rfl

/-- The input of a table entry: code, candidate, two colours. -/
abbrev tabT : Ty := .prod sheetT (.prod candT (.prod .nat .nat))

variable {Γ : List Ty}

/-- `SheetCode.entry`. -/
def entryE (c : Expr Γ sheetT) (i j : Expr Γ .nat) : Expr Γ numT :=
  getD (getD (snd (snd (snd c))) i []) j (CP.int 0, CP.int 1)

@[simp] theorem eval_entryE (env : Env Γ) (c : Expr Γ sheetT) (i j : Expr Γ .nat) :
    (entryE c i j).eval env = SheetCode.entry (c.eval env) (i.eval env) (j.eval env) := rfl

/-- The rows of a code. -/
def rowsE (c : Expr Γ sheetT) : Expr Γ .nat := fst (fst (snd c))

@[simp] theorem eval_rowsE (env : Env Γ) (c : Expr Γ sheetT) :
    (rowsE c).eval env = SheetCode.rows (c.eval env) := rfl

/-- The columns of a code. -/
def colsE (c : Expr Γ sheetT) : Expr Γ .nat := snd (fst (snd c))

@[simp] theorem eval_colsE (env : Env Γ) (c : Expr Γ sheetT) :
    (colsE c).eval env = SheetCode.cols (c.eval env) := rfl

/-- `colourOf`. -/
def colourOfE (x y : Expr Γ .nat) (col : Expr Γ (.list .nat)) (v : Expr Γ .nat) : Expr Γ .nat :=
  .cond (natEq v (.const 0)) x (.cond (natEq v (.const 1)) y (getD col (natSub v (.const 2)) 0))

@[simp] theorem eval_colourOfE (env : Env Γ) (x y : Expr Γ .nat) (col : Expr Γ (.list .nat))
    (v : Expr Γ .nat) : (colourOfE x y col v).eval env =
      colourOf (x.eval env) (y.eval env) (col.eval env) (v.eval env) := by
  simp only [colourOfE, colourOf, eval_cond, eval_natEq, eval_const, eval_getD, eval_natSub]
  by_cases h0 : v.eval env = 0
  · simp [h0]
  · by_cases h1 : v.eval env = 1 <;> simp [h0, h1]

/-- `sortedEn`. -/
def sortedEnE (c : Expr Γ sheetT) (a b : Expr Γ .nat) : Expr Γ numT :=
  .cond (and (natLt a (rowsE c)) (not (natLt b (rowsE c)))) (entryE c a (natSub b (rowsE c)))
    (.cond (and (not (natLt a (rowsE c))) (natLt b (rowsE c))) (entryE c b (natSub a (rowsE c)))
      (.const (NumC.ofInt 0)))

theorem sortedEn_cond (c : SheetCode) (a b : ℕ) : sortedEn c a b =
    bif decide (a < c.rows) && !decide (b < c.rows) then c.entry a (b - c.rows)
    else bif !decide (a < c.rows) && decide (b < c.rows) then c.entry b (a - c.rows)
    else NumC.ofInt 0 := by
  unfold sortedEn
  by_cases h1 : a < c.rows <;> by_cases h2 : b < c.rows
  · simp [h1, h2, show ¬ c.rows ≤ b by omega, show ¬ c.rows ≤ a by omega]
  · simp [h1, h2, show c.rows ≤ b by omega]
  · simp [h1, h2, show c.rows ≤ a by omega]
  · simp [h1, h2]

@[simp] theorem eval_sortedEnE (env : Env Γ) (c : Expr Γ sheetT) (a b : Expr Γ .nat) :
    (sortedEnE c a b).eval env = sortedEn (c.eval env) (a.eval env) (b.eval env) := by
  rw [sortedEn_cond]
  rfl

/-- `sortedOk`. -/
def sortedOkE (l : Expr Γ .nat) (sorts : Expr Γ (.list .bool)) (j a : Expr Γ .nat) : Expr Γ .bool :=
  prim₂ (α := .bool) (β := .bool) (τ := .bool) (· == ·) Primrec.beq (natLt a l)
    (not (getD sorts j false))

@[simp] theorem eval_sortedOkE (env : Env Γ) (l : Expr Γ .nat) (sorts : Expr Γ (.list .bool))
    (j a : Expr Γ .nat) : (sortedOkE l sorts j a).eval env =
      sortedOk (l.eval env) (sorts.eval env) (j.eval env) (a.eval env) := by
  simp [sortedOkE, sortedOk]

/-- `colourings`. -/
def colouringsE (n k : Expr Γ .nat) : Expr Γ (.list (.list .nat)) :=
  .prim (σ := .list (.list .nat)) (τ := .list (.list .nat)) List.sections Primrec.list_sections
    (prim₂ (α := .nat) (β := .list .nat) (τ := .list (.list .nat)) List.replicate
      Primrec.list_replicate k (range n))

@[simp] theorem eval_colouringsE (env : Env Γ) (n k : Expr Γ .nat) :
    (colouringsE n k).eval env = colourings (n.eval env) (k.eval env) := rfl

/-- The table entry in ordinary mode. -/
def ordP : Expr [tabT] numT :=
  foldr (map (colouringsE (rowsE (fst v0)) (fst (fst (snd v0))))
      (.cond (all (range (fst (fst (snd v1)))) (.const true))
        (foldr (map (fst (snd (fst (snd v1))))
            (entryE (fst v2)
              (colourOfE (fst (snd (snd v2))) (snd (snd (snd v2))) v1 (fst v0))
              (colourOfE (fst (snd (snd v2))) (snd (snd (snd v2))) v1 (snd v0))))
          (.const NumC.one) (numMul v0 v1))
        (.const (NumC.ofInt 0))))
    (.const (NumC.ofInt 0)) (numAdd v0 v1)

/-- The table entry in sorted mode. -/
def sortP : Expr [tabT] numT :=
  foldr (map (colouringsE (natAdd (rowsE (fst v0)) (colsE (fst v0))) (fst (fst (snd v0))))
      (.cond (all (range (fst (fst (snd v1))))
          (sortedOkE (rowsE (fst v2)) (fst (snd (snd (fst (snd v2))))) v0 (getD v1 v0 0)))
        (foldr (map (fst (snd (fst (snd v1))))
            (sortedEnE (fst v2)
              (colourOfE (fst (snd (snd v2))) (snd (snd (snd v2))) v1 (fst v0))
              (colourOfE (fst (snd (snd v2))) (snd (snd (snd v2))) v1 (snd v0))))
          (.const NumC.one) (numMul v0 v1))
        (.const (NumC.ofInt 0))))
    (.const (NumC.ofInt 0)) (numAdd v0 v1)

/-- The table entry. -/
def tableP : Expr [tabT] numT := .cond (fst (fst v0)) (call ordP v0) (call sortP v0)

theorem eval_tableP (c : SheetCode) (cand : Cand) (x y : ℕ) :
    tableP.eval ((c, (cand, (x, y))), ()) = tableN c cand x y := by
  simp only [tableP, ordP, sortP, eval_cond, eval_call, eval_fst, eval_snd, eval_v0, eval_v1,
    eval_v2, eval_foldr, eval_map, eval_colouringsE, eval_rowsE, eval_colsE, eval_all,
    eval_range, eval_const, eval_entryE, eval_colourOfE, eval_numMul, eval_numAdd,
    eval_sortedOkE, eval_sortedEnE, eval_getD, eval_natAdd, tableN, candN, sumN, prodN,
    List.foldr_map, Bool.cond_eq_ite]
  rfl

theorem tableP_total : tableP.isTotal = true := rfl

end Prog

open Prog in
theorem tableN_computable : Computable fun p : SheetCode × Cand × ℕ × ℕ =>
    tableN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed tableP tableP_total).of_eq fun _ => eval_tableP _ _ _ _

namespace Prog

variable {Γ : List Ty}

/-- `tableN` in a program. -/
def tableE (c : Expr Γ sheetT) (cand : Expr Γ candT) (x y : Expr Γ .nat) : Expr Γ numT :=
  .comp (σ := tabT) (τ := numT) (fun p => tableN p.1 p.2.1 p.2.2.1 p.2.2.2) tableN_computable
    (.pair c (.pair cand (.pair x y)))

@[simp] theorem eval_tableE (env : Env Γ) (c : Expr Γ sheetT) (cand : Expr Γ candT)
    (x y : Expr Γ .nat) : (tableE c cand x y).eval env =
      tableN (c.eval env) (cand.eval env) (x.eval env) (y.eval env) := rfl

/-- The colours of a candidate. -/
def candColsE (cand : Expr Γ candT) : Expr Γ (.prod (.prod .nat .nat) (.prod .nat .nat)) :=
  snd (snd (snd (snd cand)))

/-- The first table entry of the witness test. -/
def firstE : Expr [.prod sheetT candT] numT :=
  tableE (fst v0) (snd v0) (fst (fst (candColsE (snd v0)))) (snd (fst (candColsE (snd v0))))

/-- The second table entry of the witness test. -/
def secondE : Expr [.prod sheetT candT] numT :=
  tableE (fst v0) (snd v0) (fst (snd (candColsE (snd v0)))) (snd (snd (candColsE (snd v0))))

/-- The power of the witness test. -/
def powE (a : Expr [.prod sheetT candT] numT) : Expr [.prod sheetT candT] numT :=
  .comp (σ := .prod numT .nat) (τ := numT) (fun p => NumC.npow p.1 p.2) npow_computable
    (.pair a (.comp (σ := sheetT) (τ := .nat) Spec.tExp tExp_computable (fst v0)))

/-- The witness test. -/
def witnessP : Expr [.prod sheetT candT] .bool :=
  Expr.and (Expr.and (Expr.not (decideAtE (varsE (fst v0)) (zeroAtomsE (fst firstE))))
      (Expr.not (decideAtE (varsE (fst v0)) (zeroAtomsE (fst secondE)))))
    (Expr.not (decideAtE (varsE (fst v0)) (eqAtomsE (powE firstE) (powE secondE))))

end Prog

open Prog in
theorem witnessB_computable : Computable fun p : SheetCode × Cand => witnessB p.1 p.2 :=
  (computable_closed witnessP rfl).of_eq fun p => by
    simp only [witnessP, firstE, secondE, powE, candColsE, eval_and, eval_not, eval_decideAtE,
      eval_varsE, eval_zeroAtomsE, eval_fst, eval_snd, eval_v0, eval_tableE, eval_eqAtomsE,
      witnessB, decF, Spec.decideAt, eval_comp', eval_pair, Spec.tExp]
    rfl

end SymPlGH.Decision.Negative
