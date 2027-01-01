module

public import SymPlGH.Statement.FieldFeasibleProgram
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Evaluation.Summation.Labelling

/-!
# Independent columns over a presented field

Lemma 15.24: independent columns of this product are kept, with their original ambient
labels, and the elimination stays of polynomial size.

For a matrix `B` over a presented field, given by its rows and one marker per column, the program
flags column `k` exactly when it is not in the span of the columns before it. The test for column `k`
is the solvability of the system whose columns are a zero column and the first `k` columns of `B`, with
column `k` as right-hand side (`FieldSolve.fieldFeasibleProgram`). The zero column keeps the number of
unknowns positive.

* `prefixMat B k`: the zero column followed by the first `k` columns.
* `columnFlagsProgram P`: the flags.
* `columnFlagsProgram_run`: flag `k` is `!` (column `k` lies in the span of the columns before it).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (notProgram notProgram_run)
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "UL" => listBitEncoding unitBitEncoding

/-- The zero column followed by the first `k` columns of `B`. -/
def prefixMat {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) (k : ℕ) (hk : k ≤ c) :
    Matrix (Fin m) (Fin (k + 1)) P.K :=
  fun i j => Fin.cases 0 (fun j' : Fin k => B i (Fin.castLE hk j')) j

/-- The test system of one column: rows `0 :: take k row`, right-hand side the entries at `k`,
markers `() :: take k markers`. -/
def columnSystemProgram :
    Program (ℕ × (List (List P.K) × List Unit)) ((List (List P.K) × List P.K) × List Unit)
      (prodBitEncoding natBitEncoding (prodBitEncoding KLL UL)) (fieldSystemBits P) := by
  let k := projectFirst natBitEncoding (prodBitEncoding KLL UL)
  let rows := (projectFirst KLL UL).comp (projectSecond natBitEncoding (prodBitEncoding KLL UL))
  let marks := (projectSecond KLL UL).comp (projectSecond natBitEncoding (prodBitEncoding KLL UL))
  -- pairs (k, row)
  let pairs := (mapFramedList ((projectSecond KL natBitEncoding).fanout (projectFirst KL natBitEncoding))).comp
    ((attachRetainedToFramedList KL natBitEncoding).comp (rows.fanout k))
  let zero := constant (prodBitEncoding natBitEncoding KL) KB (0 : P.K)
  let newRow : Program (ℕ × List P.K) (List P.K) (prodBitEncoding natBitEncoding KL) KL :=
    (consFramedList P.bitEncoding).comp (zero.fanout (takeFramedList P.bitEncoding))
  let coeff := (mapFramedList newRow).comp pairs
  let rhs := (mapFramedList (selectFramedListGetD P.bitEncoding 0)).comp pairs
  let mk := (consFramedList unitBitEncoding).comp
    ((constant (prodBitEncoding natBitEncoding (prodBitEncoding KLL UL)) unitBitEncoding ()).fanout
      ((takeFramedList unitBitEncoding).comp (k.fanout marks)))
  exact (coeff.fanout rhs).fanout mk

/-- The column system program prepends a zero column to the first `k` columns, takes column `k` as
    right hand side, and extends the markers. -/
theorem columnSystemProgram_run (k : ℕ) (rows : List (List P.K)) (marks : List Unit) :
    (columnSystemProgram P).run (k, (rows, marks)) =
      ((rows.map (fun row => 0 :: row.take k), rows.map (fun row => row[k]?.getD 0)),
        () :: marks.take k) := by
  simp [columnSystemProgram]

/-- **The flags of the independent columns.** -/
def columnFlagsProgram :
    Program (List (List P.K) × List Unit) (List Bool) (prodBitEncoding KLL UL) (listBitEncoding boolBitEncoding) := by
  let ks := (framedPrefixRange unitBitEncoding).comp
    (((lengthFramedList unitBitEncoding).comp (projectSecond KLL UL)).fanout (projectSecond KLL UL))
  let attached := (attachRetainedToFramedList natBitEncoding (prodBitEncoding KLL UL)).comp
    (ks.fanout (Program.identity (prodBitEncoding KLL UL)))
  exact (mapFramedList (notProgram.comp ((fieldFeasibleProgram P).comp (columnSystemProgram P)))).comp attached

/-- A column is flagged exactly when its column system is infeasible. -/
theorem columnFlagsProgram_run (rows : List (List P.K)) (marks : List Unit) :
    (columnFlagsProgram P).run (rows, marks) =
      (List.range marks.length).map fun k =>
        !((fieldFeasibleProgram P).run (columnSystemProgram P |>.run (k, (rows, marks)))) := by
  simp [columnFlagsProgram, notProgram_run, Function.comp_def]

open scoped Classical in
/-- **The flag of a column**: it is set exactly when the column is not in the span of the columns
before it (through the zero column, which does not change the span). -/
theorem columnFlagsProgram_eq {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) :
    (columnFlagsProgram P).run (List.ofFn fun i => List.ofFn (B i), List.replicate c ()) =
      List.ofFn fun k : Fin c =>
        !(decide (∃ z : Fin (k.val + 1) → P.K,
          (prefixMat P B k.val k.isLt.le).mulVec z = fun i => B i k)) := by
  classical
  rw [columnFlagsProgram_run, List.length_replicate]
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hn : n < c := by simpa using h1
    congr 1
    have hsys : (columnSystemProgram P).run (n, (List.ofFn fun i => List.ofFn (B i), List.replicate c ())) =
        ((List.ofFn fun i => List.ofFn (prefixMat P B n hn.le i), List.ofFn fun i => B i ⟨n, hn⟩),
          List.replicate (n + 1) ()) := by
      rw [columnSystemProgram_run]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp only [List.map_ofFn, Function.comp_def]
        refine congrArg List.ofFn (funext fun i => ?_)
        apply List.ext_getElem
        · simp [Nat.min_eq_left hn.le]
        · intro j hj1 hj2
          cases j with
          | zero => simp [prefixMat]
          | succ j => simp [prefixMat, List.getElem_take]
      · simp only [List.map_ofFn, Function.comp_def]
        refine congrArg List.ofFn (funext fun i => ?_)
        simp [hn]
      · simp [List.take_replicate, Nat.min_eq_left hn.le, List.replicate_succ]
    rw [hsys]
    rw [Bool.eq_iff_iff, fieldFeasibleProgram_iff, decide_eq_true_iff]

end SymPlGH.Statement.FieldSolve
