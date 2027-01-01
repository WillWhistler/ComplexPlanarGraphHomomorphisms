module

public import SymPlGH.Decision.Run.M1Prog
public import SymPlGH.Decision.Run.LiftCode

/-!
# The code of the lift as a program

The transposition of a code, the reference rows, the inverse bases, the copy
lists and the code of the lift (`Lift.liftCode`, Lemma 20.5) are
programs of the embedded language.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog
  SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog SymPlGH.Decision.Run.M1.Prog

namespace Lift

namespace Prog

variable {Γ : List Ty}

/-- `transC`. -/
def transCP : Expr [sheetT] sheetT :=
  .pair (fst v0) (.pair (.pair (colsE v0) (rowsE v0)) (.pair (varsE v0)
    (map (range (colsE v0)) (map (range (rowsE v1)) (entryE v2 v0 v1)))))

/-- `transC` is computable as a function of the tuple of its arguments. -/
theorem transC_computable : Computable fun c : sheetT.denote => transC c :=
  (computable_closed transCP rfl).of_eq fun c => by
    simp only [transCP, transC, eval_pair, eval_fst, eval_v0, eval_colsE, eval_rowsE, eval_varsE,
      eval_map, eval_range, eval_v1, eval_v2, eval_entryE]

/-- `transM`. Input `(m, (rows, cols))`. -/
def transMP : Expr [.prod modT (.prod .nat .nat)] modT :=
  map (range (snd (snd v0))) (map (range (fst (snd v1))) (modAtE (fst v2) v0 v1))

/-- `transM` is computable as a function of the tuple of its arguments. -/
theorem transM_computable :
    Computable fun p : (Ty.prod modT (.prod .nat .nat)).denote => transM p.1 p.2.1 p.2.2 :=
  (computable_closed transMP rfl).of_eq fun p => by
    simp only [transMP, transM, eval_map, eval_range, eval_snd, eval_fst, eval_v0, eval_v1,
      eval_v2, eval_modAtE]

/-- `refRow`. Input `(c, (m, x))`. -/
def refRowP : Expr [.prod sheetT (.prod modT .nat)] .nat :=
  .optCase (findRangeE (rowsE (fst v0))
      (and (propBE (fst v1) v0 (.const 0))
        (isEE (fst v1) (levNE (fst v1) (fst (snd v1)) v0) (levNE (fst v1) (fst (snd v1)) (snd (snd v1))))))
    (snd (snd v0)) v0

/-- `refRow` is computable as a function of the tuple of its arguments. -/
theorem refRow_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => refRow p.1 p.2.1 p.2.2 :=
  (computable_closed refRowP rfl).of_eq fun p => by
    simp only [refRowP, refRow, eval_optCase, eval_findRangeE, eval_rowsE, eval_fst, eval_snd,
      eval_v0, eval_v1, eval_and, eval_propBE, eval_const, eval_isEE, eval_levNE]
    cases (List.range (SheetCode.rows p.1)).find? (fun x' =>
      M1.propB p.1 x' 0 && M1.isE p.1 (M1.levN p.1 p.2.1 x') (M1.levN p.1 p.2.1 p.2.2)) <;> rfl

/-- `wN`. Input `(c, (m, x))`. -/
def wNP : Expr [.prod sheetT (.prod modT .nat)] numT :=
  .let_ (fn (σ := .prod sheetT (.prod modT .nat)) _ refRow_computable v0)
    (.pair (cpInt (intOfNat (natMul (fst (modAtE (fst (snd v1)) (.const 0) (.const 0)))
        (snd (modAtE (fst (snd v1)) v0 (.const 0))))))
      (cpInt (intOfNat (natMul (snd (modAtE (fst (snd v1)) (.const 0) (.const 0)))
        (fst (modAtE (fst (snd v1)) v0 (.const 0)))))))

/-- `wN` is computable as a function of the tuple of its arguments. -/
theorem wN_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => wN p.1 p.2.1 p.2.2 :=
  (computable_closed wNP rfl).of_eq fun p => by
    simp only [wNP, wN, eval_let, eval_fn, eval_v0, eval_v1, eval_pair, eval_cpInt, eval_intOfNat,
      eval_natMul, eval_fst, eval_snd, eval_modAtE, eval_const]
    push_cast
    rfl

/-- `copyList`. Input `(m, ((rows, cols), k))`. -/
def copyListP : Expr [.prod modT (.prod (.prod .nat .nat) .nat)] (.list .nat) :=
  RealTest.Prog.flatMap (range (fst (fst (snd v0))))
    (replicate (.comp (σ := .prod modT (.prod (.prod .nat .nat) (.prod .nat .nat))) (τ := .nat) _
      LiftRat.Prog.nu_computable (.pair (fst v1) (.pair (fst (snd v1)) (.pair (snd (snd v1)) v0))))
      v0)

set_option linter.unusedSimpArgs false in
/-- `LiftRat.copyList` is computable as a function of the tuple of its arguments. -/
theorem copyList_computable :
    Computable fun p : (Ty.prod modT (.prod (.prod .nat .nat) .nat)).denote =>
      LiftRat.copyList p.1 p.2.1.1 p.2.1.2 p.2.2 :=
  (computable_closed copyListP rfl).of_eq fun p => by
    simp only [copyListP, LiftRat.copyList, RealTest.Prog.eval_flatMap, eval_range, eval_fst,
      eval_snd, eval_v0, eval_v1, eval_replicate, eval_pair]
    rfl

/-- `rowsL`. Input `(c, (m, k))`. -/
def rowsLP : Expr [.prod sheetT (.prod modT .nat)] (.list .nat) :=
  fn (σ := .prod modT (.prod (.prod .nat .nat) .nat)) _ copyList_computable
    (.pair (fst (snd v0)) (.pair (.pair (rowsE (fst v0)) (colsE (fst v0))) (snd (snd v0))))

/-- `rowsL` is computable as a function of the tuple of its arguments. -/
theorem rowsL_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => rowsL p.1 p.2.1 p.2.2 :=
  (computable_closed rowsLP rfl).of_eq fun p => by
    simp only [rowsLP, rowsL, eval_fn, eval_pair, eval_fst, eval_snd, eval_v0, eval_rowsE,
      eval_colsE]

/-- `colsL`. -/
def colsLP : Expr [.prod sheetT (.prod modT .nat)] (.list .nat) :=
  .cond (fst (fst v0)) (fn (σ := .prod sheetT (.prod modT .nat)) _ rowsL_computable v0)
    (fn (σ := .prod modT (.prod (.prod .nat .nat) .nat)) _ copyList_computable
      (.pair (fn (σ := .prod modT (.prod .nat .nat)) _ transM_computable
          (.pair (fst (snd v0)) (.pair (rowsE (fst v0)) (colsE (fst v0)))))
        (.pair (.pair (colsE (fst v0)) (rowsE (fst v0))) (snd (snd v0)))))

/-- `colsL` is computable as a function of the tuple of its arguments. -/
theorem colsL_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => colsL p.1 p.2.1 p.2.2 :=
  (computable_closed colsLP rfl).of_eq fun p => by
    simp only [colsLP, colsL, eval_cond, eval_fn, eval_pair, eval_fst, eval_snd, eval_v0,
      eval_rowsE, eval_colsE, Bool.cond_eq_ite]

/-- `wC`. -/
def wCP : Expr [.prod sheetT (.prod modT .nat)] numT :=
  .cond (fst (fst v0)) (fn (σ := .prod sheetT (.prod modT .nat)) _ wN_computable v0)
    (fn (σ := .prod sheetT (.prod modT .nat)) _ wN_computable
      (.pair (fn _ transC_computable (fst v0)) (.pair (fn (σ := .prod modT (.prod .nat .nat)) _
        transM_computable (.pair (fst (snd v0)) (.pair (rowsE (fst v0)) (colsE (fst v0)))))
        (snd (snd v0)))))

/-- `wC` is computable as a function of the tuple of its arguments. -/
theorem wC_computable :
    Computable fun p : (Ty.prod sheetT (.prod modT .nat)).denote => wC p.1 p.2.1 p.2.2 :=
  (computable_closed wCP rfl).of_eq fun p => by
    simp only [wCP, wC, eval_cond, eval_fn, eval_pair, eval_fst, eval_snd, eval_v0,
      eval_rowsE, eval_colsE, Bool.cond_eq_ite]

/-- The entries of the lift. Input `((c, m), (rows, cols))`. -/
def entriesP : Expr [.prod (.prod sheetT modT) (.prod (.list .nat) (.list .nat))] (.list (.list numT)) :=
  map (fst (snd v0)) (map (snd (snd v1))
    (numMul (numMul (entryE (fst (fst v2)) v1 v0)
        (fn (σ := .prod sheetT (.prod modT .nat)) (τ := numT) _ wN_computable
          (.pair (fst (fst v2)) (.pair (snd (fst v2)) v1))))
      (fn (σ := .prod sheetT (.prod modT .nat)) (τ := numT) _ wC_computable
        (.pair (fst (fst v2)) (.pair (snd (fst v2)) v0)))))

/-- The table of lifted entries, each entry multiplied by its row weight `wN` and column weight
    `wC`, is computable from the code, the moduli and the row and column lists. -/
theorem entries_computable :
    Computable fun p : (Ty.prod (.prod sheetT modT) (.prod (.list .nat) (.list .nat))).denote =>
      p.2.1.map fun x => p.2.2.map fun y =>
        NumC.mul (NumC.mul (SheetCode.entry p.1.1 x y) (wN p.1.1 p.1.2 x)) (wC p.1.1 p.1.2 y) :=
  (computable_closed entriesP rfl).of_eq fun p => by
    simp only [entriesP, eval_map, eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_numMul,
      eval_entryE, eval_fn, eval_pair]

/-- `liftCode`. Input `((c, m), k)`. -/
def liftCodeP : Expr [.prod (.prod sheetT modT) .nat] sheetT :=
  .pair (fst (fst (fst v0))) (.pair
    (.pair (length (fn (σ := .prod sheetT (.prod modT .nat)) (τ := .list .nat) _ rowsL_computable
        (.pair (fst (fst v0)) (.pair (snd (fst v0)) (snd v0)))))
      (length (fn (σ := .prod sheetT (.prod modT .nat)) (τ := .list .nat) _ colsL_computable
        (.pair (fst (fst v0)) (.pair (snd (fst v0)) (snd v0))))))
    (.pair (varsE (fst (fst v0)))
      (fn (σ := .prod (.prod sheetT modT) (.prod (.list .nat) (.list .nat))) (τ := .list (.list numT)) _
        entries_computable (.pair (fst v0) (.pair
          (fn (σ := .prod sheetT (.prod modT .nat)) (τ := .list .nat) _ rowsL_computable
            (.pair (fst (fst v0)) (.pair (snd (fst v0)) (snd v0))))
          (fn (σ := .prod sheetT (.prod modT .nat)) (τ := .list .nat) _ colsL_computable
            (.pair (fst (fst v0)) (.pair (snd (fst v0)) (snd v0)))))))))

/-- `liftCode` is computable as a function of the tuple of its arguments. -/
theorem liftCode_computable :
    Computable fun p : (Ty.prod (.prod sheetT modT) .nat).denote => liftCode p.1 p.2 :=
  (computable_closed liftCodeP rfl).of_eq fun p => by
    simp only [liftCodeP, eval_pair, eval_fst, eval_snd, eval_v0, eval_length, eval_varsE, eval_fn]
    rfl

end Prog

end Lift

end SymPlGH.Decision.Run
