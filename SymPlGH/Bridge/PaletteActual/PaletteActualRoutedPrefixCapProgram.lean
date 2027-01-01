module

public import SymPlGH.Bridge.PaletteActual.PaletteActualGenericPrefixCapProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedUniformBudgetProgram

/-!
# Unary source-width cap for a complete physical route

This standard TM2 composes the fixed-resource route item budget with
the general encoded-size polynomial cap. Its three unary inputs are
the source width, initial physical item budget, and route-table count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Compute the exact prefix cap for the physical routed fold from
three unary source quantities. -/
noncomputable def FixedActualCSPRoutingResources.routedPrefixCapProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program ((ℕ × ℕ) × ℕ) ℕ
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
        unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let U := unaryNatBitEncoding
  let UU := prodBitEncoding U U
  let Input := prodBitEncoding UU U
  let widthInitial : Program _ _ Input UU := projectFirst UU U
  let width : Program _ _ Input U :=
    (projectFirst U U).comp widthInitial
  let initial : Program _ _ Input U :=
    (projectSecond U U).comp widthInitial
  let steps : Program _ _ Input U := projectSecond UU U
  let generator := R.routedUniformItemBudgetProgram.comp width
  let full := ((width.fanout initial).fanout generator).fanout steps
  exact (actualPaletteWordPrefixCapProgram palette
    signatureEncoding).comp full

/-- The routed prefix cap program computes the prefix cap. -/
theorem FixedActualCSPRoutingResources.routedPrefixCapProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (sourceWidth initialBudget stepCount : ℕ) :
    (R.routedPrefixCapProgram signatureEncoding).run
        ((sourceWidth, initialBudget), stepCount) =
      actualPaletteWordPrefixCap palette signatureEncoding
        sourceWidth initialBudget
        (R.routedUniformItemBudget sourceWidth) stepCount := by
  simp only [routedPrefixCapProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    R.routedUniformItemBudgetProgram_run,
    actualPaletteWordPrefixCapProgram_run]

end SymPlGH.Bridge
