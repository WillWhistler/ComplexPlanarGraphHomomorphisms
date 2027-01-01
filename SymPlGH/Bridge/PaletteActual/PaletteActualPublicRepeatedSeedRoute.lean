module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedSeedLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicCertifiedRouteTranscript
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicScopeRouteTableProgram

/-!
# Public repeated-scope seed and physical identification route

One well-formed CSP constraint supplies its original ordered scope,
including repeated variables. Its label selects a fixed actual diagonal
seed at the occurrence width. A separate source-paid compiler prints the
permutation tables for the shrinking identification schedule. The unary
initial item budget is also selected from a fixed finite table; no physical
gadget or budget is provided as part of the CSP input.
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

private theorem castRepeatedChosen_actual
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (seed : ChosenActualFixedWidthOperator palette first) :
    (h ▸ seed).actual.asAnyWidth = seed.actual.asAnyWidth := by
  cases h
  rfl

private theorem castRepeatedChosen_labelWords
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (seed : ChosenActualFixedWidthOperator palette first) :
    (h ▸ seed).labelWords = seed.labelWords := by
  cases h
  rfl

private theorem castRepeatedChosen_itemCount
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (seed : ChosenActualFixedWidthOperator palette first) :
    (h ▸ seed).actual.val.itemCount = seed.actual.val.itemCount := by
  cases h
  rfl

private theorem castRepeatedChosen_diagonal
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (seed : ChosenActualFixedWidthOperator palette first)
    (table : (Fin first → Domain d) → F)
    (hmatrix : seed.actual.val.operatorMatrix =
      Matrix.diagonal table) :
    (h ▸ seed).actual.val.operatorMatrix =
      Matrix.diagonal (fun assignment : Fin second → Domain d =>
        table (assignment ∘ Fin.cast h)) := by
  cases h
  exact hmatrix

/-- A public constraint and unary global-width tag, with validity
erased from the machine encoding. Repeated scope entries are allowed. -/
abbrev PublicRepeatedScopeInput (L : WeightedLanguage F d) :=
  { route : PublicScopeRouteInput //
    route.val.1.WellFormed L.toIndexedArityFamily
      (route.val.2 + 1) }

/-- The bit encoding of `PublicRepeatedScopeInput L`. -/
noncomputable def publicRepeatedScopeInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicRepeatedScopeInput L) :=
  BitEncoding.restrict publicScopeRouteInputBitEncoding _

/-- Read the literal CSP constraint from a valid public route source. -/
noncomputable def publicRepeatedRawConstraintProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedScopeInput L) RawConstraint
      (publicRepeatedScopeInputBitEncoding L)
      RawConstraint.bitEncoding := by
  let route : Program _ _
      (publicRepeatedScopeInputBitEncoding L)
      publicScopeRouteInputBitEncoding :=
    Program.eraseSubtype publicScopeRouteInputBitEncoding _
  let item : Program _ _ publicScopeRouteInputBitEncoding
      RawConstraint.bitEncoding :=
    (projectFirst RawConstraint.bitEncoding unaryNatBitEncoding).restrictInput
      (predicate := fun pair : RawConstraint × ℕ =>
        ∀ value ∈ pair.1.scope, value < pair.2 + 1)
  exact item.comp route

omit [Field F] in
/-- The raw constraint program returns the constraint of the input. -/
@[simp] theorem publicRepeatedRawConstraintProgram_run
    (L : WeightedLanguage F d)
    (input : PublicRepeatedScopeInput L) :
    (publicRepeatedRawConstraintProgram L).run input =
      input.val.val.1 := rfl

/-- The fixed table pays the exact number of items in each seed.
Invalid labels use zero; valid labels are the only semantic case. -/
noncomputable def FixedActualCSPSeedResources.seedItemCountAt
    {palette : Palette F d} {L : WeightedLanguage F d}
    (seeds : FixedActualCSPSeedResources palette L)
    (key : ℕ) : ℕ :=
  if h : key < L.signatureCount then
    (seeds.seed ⟨key, h⟩).val.itemCount
  else 0

/-- Fixed finite lookup with unary output, suitable for the actual
shrinking-fold input. -/
noncomputable def FixedActualCSPSeedResources.seedItemCountProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (seeds : FixedActualCSPSeedResources palette L) :
    Program ℕ ℕ natBitEncoding unaryNatBitEncoding :=
  fixedFiniteValueTableProgram natBitEncoding unaryNatBitEncoding
    (List.range L.signatureCount) seeds.seedItemCountAt 0

/-- The seed item count program computes the item count of each seed. -/
theorem FixedActualCSPSeedResources.seedItemCountProgram_run_valid
    {palette : Palette F d} {L : WeightedLanguage F d}
    (seeds : FixedActualCSPSeedResources palette L)
    (key : ℕ) (hkey : key < L.signatureCount) :
    seeds.seedItemCountProgram.run key =
      (seeds.seed ⟨key, hkey⟩).val.itemCount := by
  unfold FixedActualCSPSeedResources.seedItemCountProgram
  rw [fixedFiniteValueTableProgram_mem
    (hmem := List.mem_range.mpr hkey)]
  simp [FixedActualCSPSeedResources.seedItemCountAt, hkey]

/-- The initial unary item budget is computed from the public label. -/
noncomputable def FixedActualCSPSeedResources.publicSeedItemBudgetProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (seeds : FixedActualCSPSeedResources palette L) :
    Program RawConstraint ℕ RawConstraint.bitEncoding
      unaryNatBitEncoding :=
  seeds.seedItemCountProgram.comp RawConstraint.labelProgram

/-- The seed budget program computes the item budget of the seeds. -/
@[simp] theorem FixedActualCSPSeedResources.publicSeedItemBudgetProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (seeds : FixedActualCSPSeedResources palette L)
    (item : RawConstraint) :
    seeds.publicSeedItemBudgetProgram.run item =
      seeds.seedItemCountProgram.run item.label := rfl

/-- Reindex a fixed language signature from its declared arity to the
literal ordered occurrence width. -/
noncomputable def PublicRepeatedScopeInput.seedTable
    {L : WeightedLanguage F d}
    (input : PublicRepeatedScopeInput L) :
    (Fin input.val.val.1.scope.length → Domain d) → F :=
  let item := input.val.val.1
  let label : Fin L.signatureCount :=
    ⟨item.label, input.property.label_lt⟩
  fun assignment =>
    L.signature label
      (assignment ∘ Fin.cast input.property.scopeLength.symm)

/-- The public label picks an actual chosen seed with the exact
occurrence-width diagonal, code, labels, and unary item budget. -/
theorem PublicRepeatedScopeInput.exists_chosenSeed
    {palette : Palette F d} {L : WeightedLanguage F d}
    (input : PublicRepeatedScopeInput L)
    (seeds : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    ∃ chosen : ChosenActualFixedWidthOperator palette
        input.val.val.1.scope.length,
      (seeds.publicSeedProgram signatureEncoding).run
          input.val.val.1 = chosen.actual.asAnyWidth ∧
      seeds.seedLabelWordsProgram.run input.val.val.1.label =
        chosen.labelWords ∧
      chosen.actual.val.operatorMatrix =
        Matrix.diagonal input.seedTable ∧
      seeds.publicSeedItemBudgetProgram.run input.val.val.1 =
        chosen.actual.val.itemCount := by
  let item := input.val.val.1
  let label : Fin L.signatureCount :=
    ⟨item.label, input.property.label_lt⟩
  have hwidth : L.arity label = item.scope.length :=
    input.property.scopeLength.symm
  let chosen : ChosenActualFixedWidthOperator palette
      item.scope.length := hwidth ▸ seeds.chosenSeed label
  refine ⟨chosen, ?_, ?_, ?_, ?_⟩
  · rw [FixedActualCSPSeedResources.publicSeedProgram_run,
      seeds.seedCodeProgram_run_valid signatureEncoding
        item.label input.property.label_lt]
    exact (castRepeatedChosen_actual hwidth
      (seeds.chosenSeed label)).symm
  · rw [seeds.seedLabelWordsProgram_run_valid
      item.label input.property.label_lt]
    exact (castRepeatedChosen_labelWords hwidth
      (seeds.chosenSeed label)).symm
  · change chosen.actual.val.operatorMatrix =
      Matrix.diagonal (fun assignment =>
        L.signature label
          (assignment ∘ Fin.cast hwidth))
    exact castRepeatedChosen_diagonal hwidth
      (seeds.chosenSeed label) (L.signature label)
      (seeds.seedMatrix label)
  · rw [FixedActualCSPSeedResources.publicSeedItemBudgetProgram_run,
      seeds.seedItemCountProgram_run_valid
        item.label input.property.label_lt]
    exact (castRepeatedChosen_itemCount hwidth
      (seeds.chosenSeed label)).symm

/-- A single source-paid program prints the actual seed code, its unary
initial item budget, and the complete physical shrinking-table list. -/
noncomputable def publicRepeatedSeedRouteProgram
    (palette : Palette F d) (L : WeightedLanguage F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (seeds : FixedActualCSPSeedResources palette L) :
    Program (PublicRepeatedScopeInput L)
      ((ℕ × ActualPaletteAnyWidthOperator palette) ×
        List FinitePermutationTable)
      (publicRepeatedScopeInputBitEncoding L)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        (listBitEncoding finitePermutationTableBitEncoding)) := by
  let item := publicRepeatedRawConstraintProgram L
  let budget := seeds.publicSeedItemBudgetProgram.comp item
  let seed := (seeds.publicSeedProgram signatureEncoding).comp item
  let route := (publicConstraintPermutationTablesProgram F d).comp item
  exact (budget.fanout seed).fanout route

/-- The seed route program prints the seed and the physical identification route of the first
    constraint. -/
@[simp] theorem publicRepeatedSeedRouteProgram_run
    (palette : Palette F d) (L : WeightedLanguage F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (seeds : FixedActualCSPSeedResources palette L)
    (input : PublicRepeatedScopeInput L) :
    (publicRepeatedSeedRouteProgram palette L
      signatureEncoding seeds).run input =
      ((seeds.publicSeedItemBudgetProgram.run input.val.val.1,
        (seeds.publicSeedProgram signatureEncoding).run
          input.val.val.1),
        (publicConstraintPermutationTablesProgram F d).run
          input.val.val.1) := rfl

/-- The printed source has a typed route and the exact chosen initial
diagonal. Its route pullback identifies repeated scope occurrences. -/
theorem PublicRepeatedScopeInput.exists_chosenSeedRoute
    {palette : Palette F d} {L : WeightedLanguage F d}
    (input : PublicRepeatedScopeInput L)
    (seeds : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    ∃ (chosen : ChosenActualFixedWidthOperator palette
          input.val.val.1.scope.length)
      (schedule : DiagonalIdentificationSchedule
          input.val.val.1.scope.length
          input.val.val.1.firstScope.length),
      (publicRepeatedSeedRouteProgram palette L
        signatureEncoding seeds).run input =
        ((chosen.actual.val.itemCount, chosen.actual.asAnyWidth),
          schedule.stepRouteTables) ∧
      seeds.seedLabelWordsProgram.run input.val.val.1.label =
        chosen.labelWords ∧
      chosen.actual.val.operatorMatrix =
        Matrix.diagonal input.seedTable ∧
      ∀ table :
          (Fin input.val.val.1.scope.length → Domain d) → F,
        schedule.applyTable table =
          fun assignment => table
            (assignment ∘ input.val.val.1.occurrenceToFirst) := by
  obtain ⟨chosen, hcode, hlabels, hmatrix, hbudget⟩ :=
    input.exists_chosenSeed seeds signatureEncoding
  obtain ⟨schedule, hroute, htable⟩ :=
    exists_publicConstraintPermutationTables F d input.val.val.1
  refine ⟨chosen, schedule, ?_, hlabels, hmatrix, htable⟩
  rw [publicRepeatedSeedRouteProgram_run, hcode, hroute,
    hbudget]

end SymPlGH.Bridge
