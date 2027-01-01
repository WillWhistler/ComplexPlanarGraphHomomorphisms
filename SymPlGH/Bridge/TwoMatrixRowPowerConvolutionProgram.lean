module

public import SymPlGH.Bridge.PositionalRowPowerClient

/-!
# Costed two-factor matrix row-power convolution

Two fixed matrix rows give two direct linear-power coefficient
clients. Their changing factor degrees are unary in the retained
source context, and the split-grid bound is separately unary. The
standard-TM2 split-sum program computes the exact two-factor
coefficient convolution on every bounded target exponent.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A fixed matrix row coefficient client with one of two retained
unary degree programs. -/
noncomputable def twoMatrixRowPowerClient
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K) (matrixRow : X)
    (degree : Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding) :
    Program ((ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding := by
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let Ctx := prodBitEncoding U U
  let context := projectFirst Ctx N
  let row := projectSecond Ctx N
  exact (exactPositionalMatrixRowPowerProgram P G matrixRow).comp
    (row.fanout (degree.comp context))

/-- The row power client computes the row power of one matrix row. -/
@[simp] theorem twoMatrixRowPowerClient_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K) (matrixRow : X)
    (degree : Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding)
    (context : ℕ × ℕ) (row : List ℕ) :
    (twoMatrixRowPowerClient P G matrixRow degree).run
      (context, row) =
      (exactPositionalMatrixRowPowerProgram P G matrixRow).run
        (row, degree.run context) := by
  simp [twoMatrixRowPowerClient]

end SymPlGH.Bridge
