module

public import SymPlGH.Problem.Binary.BinaryLowDegreeMatrixFoldProgram
public import SymPlGH.Core.LabelledPathMatrixProduct
/-!
# Paid two-colour cycle contraction

The input is an ordered list of exact two-by-two edge transfers. A
standard-TM2 matrix fold multiplies them in that order and a fixed
two-cell circuit takes the trace. This evaluates a closed component,
including a one-edge loop and a two-edge parallel cycle.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- Fixed-size exact-field circuit for the trace of a two-colour
transfer matrix. -/
def binaryTransferTraceProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program (Matrix (Fin 2) (Fin 2) P.K) P.K
      (binaryTransferMatrixBits P) P.bitEncoding := by
  let rowBits := homogeneousFinitePiEncoding P.bitEncoding 2
  let firstRow : Program _ _ (binaryTransferMatrixBits P) rowBits :=
    finitePiGet (fun _ : Fin 2 => rowBits) 0
  let secondRow : Program _ _ (binaryTransferMatrixBits P) rowBits :=
    finitePiGet (fun _ : Fin 2 => rowBits) 1
  let first : Program _ _ (binaryTransferMatrixBits P) P.bitEncoding :=
    (finitePiGet (fun _ : Fin 2 => P.bitEncoding) 0).comp firstRow
  let second : Program _ _ (binaryTransferMatrixBits P) P.bitEncoding :=
    (finitePiGet (fun _ : Fin 2 => P.bitEncoding) 1).comp secondRow
  exact P.additionProgram.comp (first.fanout second)

/-- Running `binaryTransferTraceProgram` on `M` returns `∑ i : Fin 2, M i i`. -/
@[simp] theorem binaryTransferTraceProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) :
    (binaryTransferTraceProgram P).run M =
      ∑ i : Fin 2, M i i := by
  change M 0 0 + M 1 1 = _
  simp only [Fin.sum_univ_two]

/-- A paid exact cycle evaluator on a physically framed ordered
matrix row. -/
def binaryTransferCycleProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program (List (Matrix (Fin 2) (Fin 2) P.K)) P.K
      (listBitEncoding (binaryTransferMatrixBits P))
      P.bitEncoding :=
  (binaryTransferTraceProgram P).comp
    (binaryTransferMatrixListProductProgram P)

/-- Running `binaryTransferCycleProgram` on `matrices` returns `∑ i : Fin 2, matrices.prod i i`. -/
@[simp] theorem binaryTransferCycleProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (matrices : List (Matrix (Fin 2) (Fin 2) P.K)) :
    (binaryTransferCycleProgram P).run matrices =
      ∑ i : Fin 2, matrices.prod i i := by
  simp [binaryTransferCycleProgram]

/-- The recursive path product is the ordinary left-to-right list
product of the same ordered transfers. -/
theorem labelledPathProduct_eq_listProd
    {K : Type*} [CommSemiring K]
    (n : ℕ) (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) K) :
    labelledPathProduct n W = (List.ofFn W).prod := by
  induction n with
  | zero => simp [labelledPathProduct]
  | succ n ih =>
      rw [labelledPathProduct]
      rw [List.ofFn_succ, List.prod_cons]
      rw [ih]

end SymPlGH.GHStatement
