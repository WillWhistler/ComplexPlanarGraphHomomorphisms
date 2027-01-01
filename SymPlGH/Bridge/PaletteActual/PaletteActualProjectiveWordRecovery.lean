module

public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid correction of a projective word scalar

The source includes the complete list of exact projective factors in
the fixed presentation and the oracle's exact field value. A standard
TM2 multiplies the factors and divides the oracle value by their
product. The correctness theorem requires their product to be
nonzero; it does not infer the factors from gadget bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Exact correction from a framed field-factor list and an oracle
answer, both encoded in one fixed number-field presentation. -/
noncomputable def projectiveWordRecoveryProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K × P.K) P.K
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        P.bitEncoding) P.bitEncoding := by
  let L := listBitEncoding P.bitEncoding
  let source := projectFirst L P.bitEncoding
  let answer := projectSecond L P.bitEncoding
  let factors := P.fieldListProduct.comp source
  exact P.divisionProgram.comp (answer.fanout factors)

/-- The recovery program divides the answer by the product of the factors. -/
@[simp] theorem projectiveWordRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (factors : List P.K) (answer : P.K) :
    (projectiveWordRecoveryProgram P).run (factors, answer) =
      answer / factors.prod := by
  rfl

end SymPlGH.Bridge
