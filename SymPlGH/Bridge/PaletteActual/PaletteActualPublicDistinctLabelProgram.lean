module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctSeedLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Bare public distinct-scope factor label program

The source pays for its literal constraint and unary cable width.
The compiler derives both canonical route tables and the fixed seed
label, then concatenates their chosen palette-label streams.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The program printing the label words of a distinct-scope factor. -/
noncomputable def FixedActualCSPRoutingResources.distinctScopeLabelWordsProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program (PublicDistinctScopeInput L) (List (List Bool))
      (publicDistinctScopeInputBitEncoding L)
      (listBitEncoding bitstringEncoding) := by
  let scope : Program _ _ (publicDistinctScopeInputBitEncoding L)
      publicScopeRouteInputBitEncoding :=
    Program.eraseSubtype publicScopeRouteInputBitEncoding _
  let table := publicScopeFinitePermutationTableProgram.comp scope
  let item : Program _ _ (publicDistinctScopeInputBitEncoding L)
      RawConstraint.bitEncoding :=
    ((projectFirst RawConstraint.bitEncoding unaryNatBitEncoding).restrictInput
      (predicate := fun pair : RawConstraint × ℕ =>
        ∀ value ∈ pair.1.scope, value < pair.2 + 1)).comp scope
  let label := RawConstraint.labelProgram.comp item
  let direct := R.directRouteLabelWordsProgram.comp table
  let seed := R.seed.seedLabelWordsProgram.comp label
  let inverse := R.inverseRouteLabelWordsProgram.comp table
  let first := (appendFramedList bitstringEncoding).comp
    (direct.fanout seed)
  exact (appendFramedList bitstringEncoding).comp
    (first.fanout inverse)

/-- The scope label words program computes the label words of a constraint scope. -/
@[simp] theorem FixedActualCSPRoutingResources.distinctScopeLabelWordsProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicDistinctScopeInput L) :
    let item := input.val.val.1
    let n := input.val.val.2
    let table : FinitePermutationTable :=
      ⟨n, (publicScopeRoutePerm item (n + 1)
        input.val.property : Fin (n + 1) → Fin (n + 1))⟩
    (R.distinctScopeLabelWordsProgram).run input =
      (R.directRouteLabelWordsProgram).run table ++
      (R.seed.seedLabelWordsProgram).run item.label ++
      (R.inverseRouteLabelWordsProgram).run table := by
  rfl

end SymPlGH.Bridge
