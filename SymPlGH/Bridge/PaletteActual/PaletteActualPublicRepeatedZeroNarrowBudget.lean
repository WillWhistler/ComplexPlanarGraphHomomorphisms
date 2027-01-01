module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveNarrowBudget

/-!
# Uniform item budget for a zero-width repeated-scope factor

The zero-width branch stops immediately after the source-paid
shrinking fold. It uses the same occurrence-width budget as the
positive branch, with no terminal route to charge.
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

private theorem castZeroBudgetSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

/-- The zero-width public narrow printer fits the same uniform
occurrence-width budget as the positive terminal branch. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedZeroNarrowBudget
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    ∃ narrow : ActualPaletteFixedWidthOperator P.palette
        input.val.val.val.1.firstScope.length,
      (R.publicRepeatedZeroNarrowProgram P
        signatureEncoding).run input = narrow.asAnyWidth ∧
      narrow.val.itemCount ≤
        R.repeatedNarrowItemBudget
          input.val.val.val.1.scope.length := by
  let item := input.val.val.val.1
  let m := item.scope.length
  let schedule : DiagonalIdentificationSchedule
      m item.firstScope.length :=
    publicCompiledIdentificationSchedule
      (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      m 0 := input.property ▸ schedule
  obtain ⟨chosen, hcode, _, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedZeroSeedRouteProgram P
        signatureEncoding).run input =
          ((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedZeroSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hcode, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((chosen.actual.val.itemCount,
          chosen.actual.asAnyWidth), tables))
      (castZeroBudgetSchedule_tables input.property schedule).symm
  obtain ⟨final, hrun, _, hcount⟩ :=
    R.routedAutoCappedScheduleFold_itemCount_le
      signatureEncoding routed input.val.seedTable
      chosen.actual hdiagonal
  obtain ⟨narrow, hnarrow, _⟩ :=
    R.exists_publicRepeatedZeroNarrowMatrix P
      signatureEncoding input
  have hprogram :
      (R.publicRepeatedZeroNarrowProgram P
        signatureEncoding).run input =
      ((R.routedAutoCappedFoldProgram
        signatureEncoding).run
          ((R.publicRepeatedZeroSeedRouteProgram P
            signatureEncoding).run input)).2 := rfl
  have hargs := congrArg
    (R.routedAutoCappedFoldProgram
      signatureEncoding).run hsource
  let count : ActualPaletteAnyWidthOperator P.palette → ℕ :=
    fun code => code.val.2.itemCount
  have hcountEq : narrow.val.itemCount = final.val.itemCount := by
    have h0 := congrArg count hnarrow
    have h1 := congrArg count hprogram
    have h2 := congrArg (fun pair : ℕ ×
      ActualPaletteAnyWidthOperator P.palette => count pair.2) hargs
    have h3 := congrArg (fun pair : ℕ ×
      ActualPaletteAnyWidthOperator P.palette => count pair.2) hrun
    simp only at h3
    change count narrow.asAnyWidth = count final.asAnyWidth
    omega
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
  have hstep := Nat.mul_le_mul_right
    (R.routedUniformItemBudget m) hident
  refine ⟨narrow, hnarrow, ?_⟩
  rw [hcountEq]
  change final.val.itemCount ≤
    R.seedItemBudget + m * R.routedUniformItemBudget m +
      (16 + 3 * R.crossing.val.itemCount) * (m + 1) ^ 3 +
      (16 + 3 * R.inverseCrossing.val.itemCount) * (m + 1) ^ 3
  omega

end SymPlGH.Bridge
