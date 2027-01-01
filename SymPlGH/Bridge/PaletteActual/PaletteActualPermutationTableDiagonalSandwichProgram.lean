module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDirectProgram

/-!
# Costed diagonal sandwich around a public permutation route

The input contains a complete actual diagonal gadget and a complete
actual projective-inverse gadget in addition to the permutation-table
route resources. The two extra gadget codes are source-paid. The program
uses the total checked-width composition machine; its exact diagonal
matrix law is proved separately under equal-width and inverse equations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- A public standard TM2 computes the permutation route and physically
glues a supplied actual diagonal and supplied actual inverse after it.
All three complete gadget codes are present in the source or written by
the preceding route machine. -/
noncomputable def actualPermutationTableDiagonalSandwichProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (((((FinitePermutationTable × ℕ) ×
            ActualPaletteAnyWidthOperator palette) × ℕ) ×
          ActualPaletteAnyWidthOperator palette) ×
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
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let TN := prodBitEncoding finitePermutationTableBitEncoding N
  let TNA := prodBitEncoding TN A
  let TNAN := prodBitEncoding TNA N
  let TNANA := prodBitEncoding TNAN A
  let Input := prodBitEncoding TNANA A
  let firstTwo : Program _ _ Input TNANA := projectFirst TNANA A
  let routeSource : Program _ _ Input TNAN :=
    (projectFirst TNAN A).comp firstTwo
  let diagonal : Program _ _ Input A :=
    (projectSecond TNAN A).comp firstTwo
  let inverse : Program _ _ Input A := projectSecond TNANA A
  let route : Program _ _ Input A :=
    (projectSecond N A).comp
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).comp routeSource)
  let first := (actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding).comp (route.fanout diagonal)
  exact (actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding).comp (first.fanout inverse)

/-- The program glues the routed gadget first, the supplied diagonal
second, and the supplied inverse third. -/
theorem actualPermutationTableDiagonalSandwichProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : ((FinitePermutationTable × ℕ) ×
      ActualPaletteAnyWidthOperator palette) × ℕ)
    (diagonal inverse : ActualPaletteAnyWidthOperator palette) :
    (actualPermutationTableDiagonalSandwichProgram palette
      signatureEncoding).run ((source, diagonal), inverse) =
      (actualPaletteAnyWidthWordStepProgram palette
        signatureEncoding).run
        ((actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run
          (((actualPermutationTableDirectProgram palette
              signatureEncoding).run source).2, diagonal),
          inverse) := by
  rfl

end SymPlGH.Bridge
