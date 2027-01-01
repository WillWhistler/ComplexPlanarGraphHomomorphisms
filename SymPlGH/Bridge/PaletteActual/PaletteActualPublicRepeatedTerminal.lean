module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSeedRoute
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairTerminalTable

/-!
# Source-paid terminal table for a public repeated scope

At positive first-occurrence width, the numeric identification
transcript already prints the final bijective row. Its erased schedule
certificate allows the fixed table writer to turn those same bytes into
the dependent physical permutation table needed for actual closure.
The zero-width route has no physical terminal table.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

abbrev N_paletteActualPublicRepeatedTerminal := natBitEncoding
abbrev PaletteActualPublicRepeatedTerminal.NL := listBitEncoding N_paletteActualPublicRepeatedTerminal
open PaletteActualPublicRepeatedTerminal
abbrev PaletteActualPublicRepeatedTerminal.NLL := listBitEncoding NL
abbrev PaletteActualPublicRepeatedTerminal.Transcript :=
  prodBitEncoding (prodBitEncoding N_paletteActualPublicRepeatedTerminal NL) NLL

/-- Project the exact final numeric row of the public identification
transcript using a standard TM2. -/
noncomputable def publicConstraintTerminalRowProgram :
    Program RawConstraint (List ℕ)
      RawConstraint.bitEncoding NL := by
  let first : Program _ _ Transcript (prodBitEncoding N_paletteActualPublicRepeatedTerminal NL) :=
    projectFirst (prodBitEncoding N_paletteActualPublicRepeatedTerminal NL) NLL
  let row : Program _ _ (prodBitEncoding N_paletteActualPublicRepeatedTerminal NL) NL :=
    projectSecond N_paletteActualPublicRepeatedTerminal NL
  exact (row.comp first).comp
    publicConstraintIdentificationScheduleProgram

/-- The terminal row program computes the terminal row of the identification schedule. -/
@[simp] theorem publicConstraintTerminalRowProgram_run
    (item : RawConstraint) :
    publicConstraintTerminalRowProgram.run item =
      (publicConstraintIdentificationScheduleProgram.run item).1.2 := rfl

theorem terminalRow_eq_permutation
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    schedule.terminalRow =
      List.ofFn (fun index : Fin target =>
        (schedule.terminalPermutation index).val) := by
  induction schedule with
  | done width =>
      simp only [DiagonalIdentificationSchedule.terminalRow,
        DiagonalIdentificationSchedule.terminalPermutation,
        Equiv.refl_apply]
      rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range]
  | relabel n permutation =>
      rfl
  | step permutation tail ih =>
      exact ih

theorem permutationRow_cast
    {first second : ℕ} (h : first = second)
    (permutation : Equiv.Perm (Fin first)) :
    List.ofFn (fun index : Fin first =>
        (permutation index).val) =
      List.ofFn (fun index : Fin second =>
        ((h ▸ permutation) index).val) := by
  cases h
  rfl

/-- A positive distinct-variable width admits a physical terminal
permutation. Its positivity proof contributes no encoded bytes. -/
abbrev PublicRepeatedPositiveInput (L : WeightedLanguage F d) :=
  { input : PublicRepeatedScopeInput L //
    0 < input.val.val.1.firstScope.length }

/-- The bit encoding of `PublicRepeatedPositiveInput L`. -/
noncomputable def publicRepeatedPositiveInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicRepeatedPositiveInput L) :=
  BitEncoding.restrict (publicRepeatedScopeInputBitEncoding L) _

/-- The terminal numeric row with an erased finite-permutation
certificate. The schedule is the same canonical one used for the
shrinking rows. -/
noncomputable def PublicRepeatedPositiveInput.certifiedTerminalRow
    {L : WeightedLanguage F d}
    (input : PublicRepeatedPositiveInput L) :
    CertifiedNumericRouteRow := by
  let item := input.val.val.val.1
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    Classical.choose
      (exists_publicConstraintIdentificationSchedule
        (F := F) (d := d) item)
  have hwidth : item.firstScope.length =
      (item.firstScope.length - 1) + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let terminal : Equiv.Perm
      (Fin ((item.firstScope.length - 1) + 1)) :=
    hwidth ▸ schedule.terminalPermutation
  exact ⟨schedule.terminalRow,
    ⟨item.firstScope.length - 1, terminal,
      (terminalRow_eq_permutation schedule).trans
        (permutationRow_cast hwidth
          schedule.terminalPermutation)⟩⟩

/-- The certified terminal row is exactly the numeric row printed by
the public source-paid identification machine. -/
theorem PublicRepeatedPositiveInput.certifiedTerminalRow_val
    {L : WeightedLanguage F d}
    (input : PublicRepeatedPositiveInput L) :
    input.certifiedTerminalRow.val =
      publicConstraintTerminalRowProgram.run input.val.val.val.1 := by
  let item := input.val.val.val.1
  let schedule := Classical.choose
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)
  have hspec := Classical.choose_spec
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)
  change schedule.terminalRow =
    (publicConstraintIdentificationScheduleProgram.run item).1.2
  rw [hspec.2]

/-- Erase only the positivity proof, then read the public raw
constraint using the source-paid projection. -/
noncomputable def publicRepeatedPositiveRawConstraintProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedPositiveInput L) RawConstraint
      (publicRepeatedPositiveInputBitEncoding L)
      RawConstraint.bitEncoding :=
  (publicRepeatedRawConstraintProgram L).comp
    (Program.eraseSubtype (publicRepeatedScopeInputBitEncoding L) _)

omit [Field F] in
/-- The raw constraint program returns the constraint of the input. -/
@[simp] theorem publicRepeatedPositiveRawConstraintProgram_run
    (L : WeightedLanguage F d)
    (input : PublicRepeatedPositiveInput L) :
    (publicRepeatedPositiveRawConstraintProgram L).run input =
      input.val.val.val.1 := rfl

theorem publicRepeatedCertifiedTerminalRow_encode
    {L : WeightedLanguage F d}
    (input : PublicRepeatedPositiveInput L) :
    NL.encode
        (publicConstraintTerminalRowProgram.run
          input.val.val.val.1) =
      certifiedNumericRouteRowBitEncoding.encode
        input.certifiedTerminalRow := by
  change NL.encode
      (publicConstraintTerminalRowProgram.run
        input.val.val.val.1) =
      NL.encode input.certifiedTerminalRow.val
  rw [input.certifiedTerminalRow_val]

/-- Transfer the raw row compiler to a certified row: certificate
erasure makes the output bits literally identical. -/
noncomputable def publicRepeatedCertifiedTerminalRowProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedPositiveInput L)
      CertifiedNumericRouteRow
      (publicRepeatedPositiveInputBitEncoding L)
      certifiedNumericRouteRowBitEncoding := by
  let raw := publicConstraintTerminalRowProgram.comp
    (publicRepeatedPositiveRawConstraintProgram L)
  exact {
    run := PublicRepeatedPositiveInput.certifiedTerminalRow
    outputSize := PolynomialOutputSize.transport_encoding
      id PublicRepeatedPositiveInput.certifiedTerminalRow
      (fun _ => rfl)
      publicRepeatedCertifiedTerminalRow_encode
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id PublicRepeatedPositiveInput.certifiedTerminalRow
      (fun _ => rfl)
      publicRepeatedCertifiedTerminalRow_encode
      raw.polytime }

/-- The complete source-paid physical terminal table, at positive
target width only. -/
noncomputable def publicRepeatedTerminalTableProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedPositiveInput L)
      FinitePermutationTable
      (publicRepeatedPositiveInputBitEncoding L)
      finitePermutationTableBitEncoding :=
  certifiedNumericRouteRowTableProgram.comp
    (publicRepeatedCertifiedTerminalRowProgram L)

/-- The public terminal writer outputs the exact final permutation
of the same typed schedule used by the shrinking transcript. -/
theorem PublicRepeatedPositiveInput.terminalTable_eq_schedule
    {L : WeightedLanguage F d}
    (input : PublicRepeatedPositiveInput L) :
    let item := input.val.val.val.1
    let schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length :=
      Classical.choose
        (exists_publicConstraintIdentificationSchedule
          (F := F) (d := d) item)
    let hwidth : item.firstScope.length =
        (item.firstScope.length - 1) + 1 :=
          (Nat.sub_add_cancel input.property).symm
    (publicRepeatedTerminalTableProgram L).run input =
      ⟨item.firstScope.length - 1,
        ((hwidth ▸ schedule.terminalPermutation :
          Equiv.Perm (Fin ((item.firstScope.length - 1) + 1))) :
          Fin ((item.firstScope.length - 1) + 1) →
          Fin ((item.firstScope.length - 1) + 1))⟩ := by
  dsimp only
  let item := input.val.val.val.1
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    Classical.choose
      (exists_publicConstraintIdentificationSchedule
        (F := F) (d := d) item)
  have hwidth : item.firstScope.length =
      (item.firstScope.length - 1) + 1 :=
    (Nat.sub_add_cancel input.property).symm
  change input.certifiedTerminalRow.toFinitePermutationTable = _
  apply CertifiedNumericRouteRow.toFinitePermutationTable_eq
  exact (terminalRow_eq_permutation schedule).trans
    (permutationRow_cast hwidth schedule.terminalPermutation)

end SymPlGH.Bridge
