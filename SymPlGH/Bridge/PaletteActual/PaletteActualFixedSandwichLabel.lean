module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedPaddingLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDiagonalSandwichProgram

/-!
# Chosen labels through the physical route–diagonal–inverse sandwich

This is a label calculation for the literal two-step physical writer.
The route, padded diagonal, and inverse must already be realized as
chosen actual operators at the same width.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- Every route–diagonal–inverse sandwich has a chosen labelled realisation with the same actual
    operator. -/
theorem exists_chosenPermutationSandwich
    {palette : Palette F d} {width : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : ((FinitePermutationTable × ℕ) ×
      ActualPaletteAnyWidthOperator palette) × ℕ)
    (route diagonal inverse :
      ChosenActualFixedWidthOperator palette width)
    (hroute :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run source).2 =
          route.actual.asAnyWidth) :
    ∃ result : ChosenActualFixedWidthOperator palette width,
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
          ((source, diagonal.actual.asAnyWidth),
            inverse.actual.asAnyWidth) =
        result.actual.asAnyWidth ∧
      result.labelWords =
        route.labelWords ++ diagonal.labelWords ++
          inverse.labelWords := by
  let result := (route.verticalCompose diagonal).verticalCompose inverse
  refine ⟨result, ?_, ?_⟩
  · rw [actualPermutationTableDiagonalSandwichProgram_run, hroute]
    have hfirst := actualPaletteAnyWidthWordStepProgram_run_sameWidth
      palette signatureEncoding width
      route.actual.val diagonal.actual.val
      route.actual.property diagonal.actual.property
    have hfirst' :
        (actualPaletteAnyWidthWordStepProgram palette
          signatureEncoding).run
          (route.actual.asAnyWidth, diagonal.actual.asAnyWidth) =
        (route.verticalCompose diagonal).actual.asAnyWidth := by
      apply Subtype.ext
      change _ = (⟨width,
        (route.verticalCompose diagonal).actual.val⟩ :
          AnyWidthOperator F d)
      rw [ChosenActualFixedWidthOperator.verticalCompose_actual]
      exact hfirst
    rw [hfirst']
    have hsecond := actualPaletteAnyWidthWordStepProgram_run_sameWidth
      palette signatureEncoding width
      (route.verticalCompose diagonal).actual.val inverse.actual.val
      (route.verticalCompose diagonal).actual.property
      inverse.actual.property
    apply Subtype.ext
    change _ = (⟨width, result.actual.val⟩ :
      AnyWidthOperator F d)
    change _ = (⟨width,
      ((route.verticalCompose diagonal).verticalCompose inverse).actual.val⟩ :
      AnyWidthOperator F d)
    rw [ChosenActualFixedWidthOperator.verticalCompose_actual]
    exact hsecond
  · rw [ChosenActualFixedWidthOperator.verticalCompose_labelWords,
      ChosenActualFixedWidthOperator.verticalCompose_labelWords]

end SymPlGH.Bridge
