module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDiagonalSandwichProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalPaddingProgram

/-!
# Public one-constraint placement program

This standard TM2 pads a source-paid actual narrow operator with unary
identity wires, computes a source-paid permutation-table route, and
forms the physical diagonal sandwich with a source-paid actual inverse
code. The companion theorem gives the exact matrix under typed width
and projective inverse hypotheses.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The public input consists of a table route source, a complete actual
narrow operator plus unary padding width, and a complete actual
inverse. Every physical gadget byte in the output is source-paid. -/
noncomputable def actualPermutationTableConstraintPlacementProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (((((FinitePermutationTable × ℕ) ×
            ActualPaletteAnyWidthOperator palette) × ℕ) ×
          (ActualPaletteAnyWidthOperator palette × ℕ)) ×
        ActualPaletteAnyWidthOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding
            (prodBitEncoding
              (prodBitEncoding finitePermutationTableBitEncoding
                unaryNatBitEncoding)
              (actualPaletteAnyWidthOperatorBitEncoding palette
                signatureEncoding))
            unaryNatBitEncoding)
          (prodBitEncoding
            (actualPaletteAnyWidthOperatorBitEncoding palette
              signatureEncoding) unaryNatBitEncoding))
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let TN := prodBitEncoding finitePermutationTableBitEncoding N
  let TNA := prodBitEncoding TN A
  let R := prodBitEncoding TNA N
  let P := prodBitEncoding A N
  let RP := prodBitEncoding R P
  let Input := prodBitEncoding RP A
  let source : Program _ _ Input RP := projectFirst RP A
  let routeSource : Program _ _ Input R :=
    (projectFirst R P).comp source
  let paddingSource : Program _ _ Input P :=
    (projectSecond R P).comp source
  let inverse : Program _ _ Input A := projectSecond RP A
  let padded := (actualDiagonalRightPaddingProgram palette
    signatureEncoding).comp paddingSource
  exact (actualPermutationTableDiagonalSandwichProgram palette
    signatureEncoding).comp
      ((routeSource.fanout padded).fanout inverse)

/-- The first stage really pads the narrow code; the two subsequent
stages are the table-route sandwich. -/
theorem actualPermutationTableConstraintPlacementProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (routeSource : ((FinitePermutationTable × ℕ) ×
      ActualPaletteAnyWidthOperator palette) × ℕ)
    (narrow inverse : ActualPaletteAnyWidthOperator palette)
    (padding : ℕ) :
    (actualPermutationTableConstraintPlacementProgram palette
      signatureEncoding).run
        ((routeSource, (narrow, padding)), inverse) =
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
        ((routeSource,
          (actualDiagonalRightPaddingProgram palette
            signatureEncoding).run (narrow, padding)),
          inverse) := by
  rfl

end SymPlGH.Bridge
