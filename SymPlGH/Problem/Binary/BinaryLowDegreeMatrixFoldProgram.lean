module

public import SymPlGH.Problem.Binary.BinaryLowDegreeMatrixFactorSize
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Paid products of variable two-colour transfer matrices

Each prefix of a two-by-two product has polynomial encoded size by the
shared coordinate bounds. The standard framed-list fold therefore turns
the fixed four-cell matrix multiplication step into a uniform TM2
program for an input-length sequence of transfer matrices.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

/-- A presentation-dependent linear budget for the two shared
coordinate factors after a variable-length transfer product. -/
def binaryMatrixFoldHeightCost {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) : ℕ :=
  10 + 8 * P.dimension + 2 * binaryMatrixFactorCost P

/-- A presentation-dependent linear bit budget for the full four-entry
transfer accumulator. -/
def binaryMatrixFoldCost {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) : ℕ :=
  16 * (2 * (P.dimension *
    (3 * (binaryMatrixFoldHeightCost P + 1) + 4) + 1)) + 30

/-- The matrix fold cost is positive. -/
theorem binaryMatrixFoldCost_pos {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    0 < binaryMatrixFoldCost P := by
  unfold binaryMatrixFoldCost
  omega

/-- Every matrix-product prefix is linear in the initial matrix word
and the consumed framed matrix words. -/
theorem binaryMatrixFold_size_le {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (initial : Matrix (Fin 2) (Fin 2) P.K)
    (entries : List (Matrix (Fin 2) (Fin 2) P.K)) :
    (binaryTransferMatrixBits P).size
        (entries.foldl (fun state entry => state * entry) initial) ≤
      binaryMatrixFoldCost P *
        ((binaryTransferMatrixBits P).size initial +
          listEncodingTokenCount (binaryTransferMatrixBits P) entries) := by
  let E := binaryTransferMatrixBits P
  let S := E.size initial
  let T := listEncodingTokenCount E entries
  let A := binaryMatrixFoldHeightCost P
  let D := commonDenominator (binaryMatrixCoordinateValues P initial) *
    (entries.map (binaryMatrixDenFactor P)).prod
  let B := commonNumeratorBound (binaryMatrixCoordinateValues P initial) *
    (entries.map (binaryMatrixNumFactor P)).prod
  let result := entries.foldl (fun state entry => state * entry) initial
  have hfactor : Nat.size D + Nat.size B ≤
      6 + (8 * P.dimension + 1) * S +
        2 * binaryMatrixFactorCost P * T :=
    binaryMatrixFold_boundSizes P initial entries
  have hT : 1 ≤ T := by
    dsimp [T]
    induction entries with
    | nil => simp [listEncodingTokenCount]
    | cons entry tail ih =>
        simp only [listEncodingTokenCount]
        omega
  have hfactor' : Nat.size D + Nat.size B ≤ A * (S + T) := by
    dsimp [A, binaryMatrixFoldHeightCost]
    nlinarith
  have hentry (i j : Fin 2) :
      P.bitEncoding.size (result i j) ≤
        2 * (P.dimension *
          (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) := by
    exact P.fieldSize_le_of_coordinateBound
      (binaryMatrixFold_coordinateBound P initial entries
        (commonDenominator (binaryMatrixCoordinateValues P initial))
        (commonNumeratorBound (binaryMatrixCoordinateValues P initial))
        (binaryMatrix_coordinateBound_self P initial) i j)
  let Q := 2 * (P.dimension *
    (3 * (Nat.size B + Nat.size D + 1) + 4) + 1)
  have hmatrix :=
    binaryTransferMatrixBits_size_le_of_entryBound P result Q hentry
  have hST : 1 ≤ S + T := by omega
  have hlinear :
      3 * (Nat.size B + Nat.size D + 1) + 4 ≤
        (3 * (A + 1) + 4) * (S + T) := by
    nlinarith
  have hscaled := Nat.mul_le_mul_left P.dimension hlinear
  dsimp [binaryMatrixFoldCost]
  dsimp [E, S, T, A, D, B, result, Q] at *
  nlinarith

/-- Every prefix state of the physical matrix fold fits a linear
polynomial in the complete initial-matrix and framed-list word. -/
theorem binaryMatrixStep_prefixBound {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    IntermediateStateSizeBound
      (binaryTransferMatrixBits P) (binaryTransferMatrixBits P)
      (fun pair : Matrix (Fin 2) (Fin 2) P.K ×
          Matrix (Fin 2) (Fin 2) P.K => pair.1 * pair.2)
      (monomialMajorant (binaryMatrixFoldCost P) 1) := by
  intro initial entries consumed remaining hsplit
  let E := binaryTransferMatrixBits P
  have hprefix :
      listEncodingTokenCount E consumed ≤
        listEncodingTokenCount E entries := by
    have happend := listBitEncoding_size_append E consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining : 1 ≤ listEncodingTokenCount E remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry tail ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hstate := binaryMatrixFold_size_le P initial consumed
  simp only [stateAfter] at hstate ⊢
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  have hcost := binaryMatrixFoldCost_pos P
  dsimp [E] at hprefix
  nlinarith

/-- Standard-TM2 fold of an input-length list of exact two-colour
transfer matrices. -/
def binaryTransferMatrixFoldProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program
      (Matrix (Fin 2) (Fin 2) P.K ×
        List (Matrix (Fin 2) (Fin 2) P.K))
      (Matrix (Fin 2) (Fin 2) P.K)
      (inputEncoding (binaryTransferMatrixBits P)
        (binaryTransferMatrixBits P))
      (binaryTransferMatrixBits P) :=
  threadedListFold
    (binaryTransferMatrixBits P) (binaryTransferMatrixBits P)
    (binaryTransferMatrixMulProgram P)
    (binaryMatrixFoldCost P) 1
    (binaryMatrixStep_prefixBound P)

/-- Running `binaryTransferMatrixFoldProgram` on `(initial, entries)` returns `entries.foldl (fun
    state entry => state * entry) initial`. -/
@[simp] theorem binaryTransferMatrixFoldProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (initial : Matrix (Fin 2) (Fin 2) P.K)
    (entries : List (Matrix (Fin 2) (Fin 2) P.K)) :
    (binaryTransferMatrixFoldProgram P).run (initial, entries) =
      entries.foldl (fun state entry => state * entry) initial := rfl

/-- A paid matrix product from only the physically framed matrix list. -/
def binaryTransferMatrixListProductProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program
      (List (Matrix (Fin 2) (Fin 2) P.K))
      (Matrix (Fin 2) (Fin 2) P.K)
      (listBitEncoding (binaryTransferMatrixBits P))
      (binaryTransferMatrixBits P) := by
  let E := listBitEncoding (binaryTransferMatrixBits P)
  let initial := constant E (binaryTransferMatrixBits P) 1
  let input := initial.fanout (Program.identity E)
  exact (binaryTransferMatrixFoldProgram P).comp input

/-- Running `binaryTransferMatrixListProductProgram` on `entries` returns `entries.prod`. -/
@[simp] theorem binaryTransferMatrixListProductProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (entries : List (Matrix (Fin 2) (Fin 2) P.K)) :
    (binaryTransferMatrixListProductProgram P).run entries =
      entries.prod := by
  change entries.foldl (fun state entry => state * entry) 1 = entries.prod
  exact List.prod_eq_foldl.symm

end SymPlGH.GHStatement
