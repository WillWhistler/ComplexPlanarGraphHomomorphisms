module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedScalarBridge

/-!
# Costed exact scalar of either repeated-scope physical factor

The compiled-placement scalar TM2 computes precisely the
annotation of the source-paid physical factor in both nullary and
positive first-scope branches. The comparison holds even when the
selected signature table vanishes everywhere.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

private theorem castRepeatedSchedule_fixedScalar
    {F : Type} [Field F] {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first)
    (routeUnit curlUnit : Fˣ) :
    ((h ▸ schedule).fixedScalar routeUnit curlUnit : F) =
      (schedule.fixedScalar routeUnit curlUnit : F) := by
  cases h
  rfl

/-- The factor scalar of a zero-width repeated scope is the program output. -/
theorem FixedActualCSPRoutingResources.publicRepeatedZero_factorScalar_eq_program
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedZeroInput L) :
    (publicPlacedConstraintScalarProgram P
      R.inverseCrossingScalar R.inverseCurlScalar).run
        input.val.val = input.factorScalar R := by
  let item := input.val.val.val.1
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length 0 := input.property ▸ schedule
  have hcast :
      (schedule.fixedScalar
        R.inverseCrossingScalar R.inverseCurlScalar : P.K) =
      (routed.fixedScalar
        R.inverseCrossingScalar R.inverseCurlScalar : P.K) :=
    (castRepeatedSchedule_fixedScalar input.property schedule
      R.inverseCrossingScalar R.inverseCurlScalar).symm
  have hterminal : routed.terminalRouteWordLength = 0 :=
    routed.terminalRouteWordLength_zero rfl
  rw [publicPlacedConstraintScalarProgram_run,
    publicConstraintIdentificationScalarProgram_run]
  change (schedule.fixedScalar
      R.inverseCrossingScalar R.inverseCurlScalar : P.K) *
      ((R.inverseCrossingScalar : P.K) ^
        (adjacentWordOfTable input.val.val.val.2
          (publicScopeRoutePerm item (input.val.val.val.2 + 1)
            input.val.val.property)).length) = _
  rw [hcast, R.fixedScalar_eq_terminal_physical routed,
    hterminal]
  simp only [pow_zero, Units.val_one, one_mul]
  unfold PublicRepeatedZeroInput.factorScalar
  simp only [Units.val_pow_eq_pow_val]
  ring

/-- The factor scalar of a positive-width repeated scope is the program output. -/
theorem FixedActualCSPRoutingResources.publicRepeatedPositive_factorScalar_eq_program
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedPositiveInput L) :
    (publicPlacedConstraintScalarProgram P
      R.inverseCrossingScalar R.inverseCurlScalar).run
        input.val.val = input.factorScalar R := by
  let item := input.val.val.val.1
  let globalN := input.val.val.val.2
  let firstN := item.firstScope.length - 1
  let hwidth : item.firstScope.length = firstN + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length (firstN + 1) := hwidth ▸ schedule
  have hcast :
      (schedule.fixedScalar
        R.inverseCrossingScalar R.inverseCurlScalar : P.K) =
      (routed.fixedScalar
        R.inverseCrossingScalar R.inverseCurlScalar : P.K) :=
    (castRepeatedSchedule_fixedScalar hwidth schedule
      R.inverseCrossingScalar R.inverseCurlScalar).symm
  have hterminal : routed.terminalRouteWordLength =
      (adjacentWordOfTable firstN
        routed.terminalPermutation).length :=
    routed.terminalRouteWordLength_positive firstN rfl
  rw [publicPlacedConstraintScalarProgram_run,
    publicConstraintIdentificationScalarProgram_run]
  change (schedule.fixedScalar
      R.inverseCrossingScalar R.inverseCurlScalar : P.K) *
      ((R.inverseCrossingScalar : P.K) ^
        (adjacentWordOfTable globalN
          (publicScopeRoutePerm item (globalN + 1)
            input.val.val.property)).length) = _
  rw [hcast, R.fixedScalar_eq_terminal_physical routed,
    hterminal]
  unfold PublicRepeatedPositiveInput.factorScalar
  simp only [Units.val_pow_eq_pow_val]
  ring

end SymPlGH.Bridge
