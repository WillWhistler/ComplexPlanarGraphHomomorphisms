module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoTerminalItemBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedPlacementItemBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedNarrowMatrix

/-!
# Uniform item budget for a positive repeated-scope narrow factor

The public label selects one fixed actual seed at occurrence width.
The exact source-paid shrinking and terminal code therefore has a
uniform structural bound in that width, with constants determined by
the fixed finite physical resource bundle.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

private theorem castBudgetSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

private theorem castBudgetSchedule_terminal
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).terminalPermutation =
      (h ▸ schedule.terminalPermutation :
        Equiv.Perm (Fin second)) := by
  cases h
  rfl

/-- A source-width bound shared by the positive and zero shrinking
branches. The two route terms pay for the positive terminal; at zero
width they are harmless slack. -/
noncomputable def FixedActualCSPRoutingResources.repeatedNarrowItemBudget
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (sourceWidth : ℕ) : ℕ :=
  R.seedItemBudget +
    sourceWidth * R.routedUniformItemBudget sourceWidth +
    (16 + 3 * R.crossing.val.itemCount) *
      (sourceWidth + 1) ^ 3 +
    (16 + 3 * R.inverseCrossing.val.itemCount) *
      (sourceWidth + 1) ^ 3

/-- The positive public narrow printer has the checked matrix and
fits the uniform occurrence-width item budget. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositiveNarrowBudget
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    ∃ narrow : ActualPaletteFixedWidthOperator P.palette
        input.val.val.val.1.firstScope.length,
      (R.publicRepeatedPositiveNarrowProgram P
        signatureEncoding).run input = narrow.asAnyWidth ∧
      narrow.val.itemCount ≤
        R.repeatedNarrowItemBudget
          input.val.val.val.1.scope.length := by
  let item := input.val.val.val.1
  let m := item.scope.length
  let n := item.firstScope.length - 1
  let hwidth : item.firstScope.length = n + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      m item.firstScope.length :=
    publicCompiledIdentificationSchedule
      (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      m (n + 1) := hwidth ▸ schedule
  obtain ⟨chosen, hcode, _, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedPositiveSeedRouteProgram P
        signatureEncoding).run input =
          ((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedPositiveSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hcode, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((chosen.actual.val.itemCount,
          chosen.actual.asAnyWidth), tables))
      (castBudgetSchedule_tables hwidth schedule).symm
  have hterminal :
      (publicRepeatedTerminalTableProgram L).run input =
        (⟨n, (routed.terminalPermutation :
          Fin (n + 1) → Fin (n + 1))⟩ :
          FinitePermutationTable) := by
    have h := input.terminalTable_eq_schedule
    dsimp only at h
    have hperm : routed.terminalPermutation =
        (hwidth ▸ schedule.terminalPermutation :
          Equiv.Perm (Fin (n + 1))) :=
      castBudgetSchedule_terminal hwidth schedule
    rw [hperm]
    exact h
  obtain ⟨final, hrun, hcount⟩ :=
    R.routedAutoCappedTerminal_itemCount_le
      signatureEncoding n routed input.val.seedTable
      chosen.actual hdiagonal
  obtain ⟨narrow, hnarrow, _⟩ :=
    R.exists_publicRepeatedPositiveNarrowMatrix P
      signatureEncoding input
  have hprogram :
      (R.publicRepeatedPositiveNarrowProgram P
        signatureEncoding).run input =
      (R.routedAutoCappedTerminalProgram
        signatureEncoding).run
          ((R.publicRepeatedPositiveSeedRouteProgram P
            signatureEncoding).run input,
            (publicRepeatedTerminalTableProgram L).run input) := rfl
  have hargs :
      ((R.publicRepeatedPositiveSeedRouteProgram P
          signatureEncoding).run input,
        (publicRepeatedTerminalTableProgram L).run input) =
      (((chosen.actual.val.itemCount,
          chosen.actual.asAnyWidth),
        routed.stepRouteTables),
        (⟨n, (routed.terminalPermutation :
          Fin (n + 1) → Fin (n + 1))⟩ :
          FinitePermutationTable)) := by
    exact Prod.ext hsource hterminal
  have hterminalCode :
      (R.routedAutoCappedTerminalProgram
        signatureEncoding).run
          ((R.publicRepeatedPositiveSeedRouteProgram P
            signatureEncoding).run input,
            (publicRepeatedTerminalTableProgram L).run input) =
      (R.routedAutoCappedTerminalProgram
        signatureEncoding).run
          (((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables),
            (⟨n, (routed.terminalPermutation :
              Fin (n + 1) → Fin (n + 1))⟩ :
                FinitePermutationTable)) :=
    congrArg (R.routedAutoCappedTerminalProgram
      signatureEncoding).run hargs
  let count : ActualPaletteAnyWidthOperator P.palette → ℕ :=
    fun code => code.val.2.itemCount
  have hcodeCount : count narrow.asAnyWidth =
      count final.asAnyWidth := by
    have h0 := congrArg count hnarrow
    have h1 := congrArg count hprogram
    have h2 := congrArg count hterminalCode
    have h3 := congrArg count hrun
    omega
  have hcountEq : narrow.val.itemCount = final.val.itemCount := by
    exact hcodeCount
  have hseedEq : chosen.actual.val.itemCount =
      (R.seed.seed
        ⟨item.label, input.val.property.label_lt⟩).val.itemCount := by
    rw [← hbudget,
      R.seed.publicSeedItemBudgetProgram_run,
      R.seed.seedItemCountProgram_run_valid
        item.label input.val.property.label_lt]
  have hseedLe : chosen.actual.val.itemCount ≤
      R.seedItemBudget := by
    rw [hseedEq]
    exact R.seed_itemCount_le_budget
      ⟨item.label, input.val.property.label_lt⟩
  have hident : routed.identificationCount ≤ m := by
    have h := routed.identificationCount_eq
    omega
  have hfirst : n + 1 ≤ m := by
    have h := routed.identificationCount_eq
    omega
  have hstep := Nat.mul_le_mul_right
    (R.routedUniformItemBudget m) hident
  have hcross := actualTableRouteItemBound_le_sourceCube
    (n + 1) R.crossing.val.itemCount m hfirst
  have hinverse := actualTableRouteItemBound_le_sourceCube
    (n + 1) R.inverseCrossing.val.itemCount m hfirst
  refine ⟨narrow, hnarrow, ?_⟩
  rw [hcountEq]
  change final.val.itemCount ≤
    R.seedItemBudget + m * R.routedUniformItemBudget m +
      (16 + 3 * R.crossing.val.itemCount) * (m + 1) ^ 3 +
      (16 + 3 * R.inverseCrossing.val.itemCount) * (m + 1) ^ 3
  omega

end SymPlGH.Bridge
