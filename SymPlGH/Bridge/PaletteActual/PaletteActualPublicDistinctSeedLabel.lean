module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedSandwichLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctScopeSeed

/-!
# Public distinct-scope seed with chosen palette labels

The public arity equals the first-scope width when the source scope
has no repeated variable IDs. Transporting the fixed chosen seed
along that equality preserves both the actual code and label words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d : ℕ}

private theorem castChosenSeed_actual
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (seed : ChosenActualFixedWidthOperator palette first) :
    (h ▸ seed).actual.asAnyWidth = seed.actual.asAnyWidth := by
  cases h
  rfl

private theorem castChosenSeed_labelWords
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (seed : ChosenActualFixedWidthOperator palette first) :
    (h ▸ seed).labelWords = seed.labelWords := by
  cases h
  rfl

/-- A public distinct-scope input has a chosen labelled seed realising its first constraint. -/
theorem PublicDistinctScopeInput.exists_chosenSeed
    {palette : Palette F d} {L : WeightedLanguage F d}
    (input : PublicDistinctScopeInput L)
    (seeds : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    ∃ chosen : ChosenActualFixedWidthOperator palette
        input.val.val.1.firstScope.length,
      (seeds.publicSeedProgram signatureEncoding).run
          input.val.val.1 = chosen.actual.asAnyWidth ∧
      (seeds.seedLabelWordsProgram).run input.val.val.1.label =
        chosen.labelWords := by
  let item := input.val.val.1
  let label : Fin L.signatureCount :=
    ⟨item.label, input.property.1.label_lt⟩
  have hwidth : L.arity label = item.firstScope.length := by
    rw [publicFirstScope_eq_scope_of_nodup item input.property.2]
    exact input.property.1.scopeLength.symm
  let chosen : ChosenActualFixedWidthOperator palette
      item.firstScope.length := hwidth ▸ seeds.chosenSeed label
  refine ⟨chosen, ?_, ?_⟩
  · rw [FixedActualCSPSeedResources.publicSeedProgram_run,
      seeds.seedCodeProgram_run_valid signatureEncoding
        item.label input.property.1.label_lt]
    exact (castChosenSeed_actual hwidth (seeds.chosenSeed label)).symm
  · rw [seeds.seedLabelWordsProgram_run_valid
      item.label input.property.1.label_lt]
    exact (castChosenSeed_labelWords hwidth
      (seeds.chosenSeed label)).symm

end SymPlGH.Bridge
