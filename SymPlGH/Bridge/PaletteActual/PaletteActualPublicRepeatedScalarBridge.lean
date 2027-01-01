module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPPlacedScalarProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceSemanticWord

/-!
# Exact scalar comparison for the repeated physical route

The older compiled-schedule scalar includes the terminal permutation.
The direct physical factor annotation separates that terminal route
from the shrinking fold. This file compares the two formulas without
reading a scalar from a potentially zero matrix entry.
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

variable {F : Type} [Field F] {d : ℕ}

/-- Number of adjacent swaps in the final permutation only. -/
def DiagonalIdentificationSchedule.terminalRouteWordLength
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) : ℕ :=
  match schedule with
  | .done _ => 0
  | .relabel n permutation =>
      (adjacentWordOfTable n permutation).length
  | .step _ tail => tail.terminalRouteWordLength

/-- The fixed-schedule unit is the terminal-route unit times the
physical shrinking-fold scalar. -/
theorem FixedActualCSPRoutingResources.fixedScalar_eq_terminal_physical
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    (schedule.fixedScalar
      R.inverseCrossingScalar R.inverseCurlScalar : F) =
      ((R.inverseCrossingScalar ^
        schedule.terminalRouteWordLength : Fˣ) : F) *
        schedule.physicalStepScalar R := by
  induction schedule with
  | done width =>
      simp [DiagonalIdentificationSchedule.fixedScalar,
        DiagonalIdentificationSchedule.terminalRouteWordLength,
        DiagonalIdentificationSchedule.physicalStepScalar]
  | relabel n permutation =>
      simp [DiagonalIdentificationSchedule.fixedScalar,
        DiagonalIdentificationSchedule.terminalRouteWordLength,
        DiagonalIdentificationSchedule.physicalStepScalar]
  | step permutation tail ih =>
      simp only [DiagonalIdentificationSchedule.fixedScalar,
        DiagonalIdentificationSchedule.terminalRouteWordLength,
        DiagonalIdentificationSchedule.physicalStepScalar,
        FixedActualCSPRoutingResources.routedIdentifyStepScalar,
        Units.val_mul, Units.val_pow_eq_pow_val]
      rw [ih]
      simp only [Units.val_pow_eq_pow_val]
      ac_rfl

private theorem adjacentWordAuxOfTable_identity
    (n : ℕ) (xs : List (Fin (n + 1))) :
    adjacentWordAuxOfTable n xs id = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp [adjacentWordAuxOfTable, ih]

private theorem adjacentWordOfTable_identity (n : ℕ) :
    (adjacentWordOfTable n (id : Fin (n + 1) → Fin (n + 1))).length = 0 := by
  rw [adjacentWordOfTable,
    adjacentWordAuxOfTable_identity]
  rfl

/-- For a schedule with target `n + 1`, the terminal route word length is the length of the
    adjacent word of the terminal permutation. -/
theorem DiagonalIdentificationSchedule.terminalRouteWordLength_positive
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    ∀ (n : ℕ) (h : target = n + 1),
      schedule.terminalRouteWordLength =
        (adjacentWordOfTable n
          (h ▸ schedule.terminalPermutation)).length := by
  induction schedule with
  | done width =>
      intro n h
      subst width
      simp [DiagonalIdentificationSchedule.terminalRouteWordLength,
        DiagonalIdentificationSchedule.terminalPermutation,
        adjacentWordOfTable_identity]
  | relabel m permutation =>
      intro n h
      have hm : m = n := by omega
      subst n
      rfl
  | step permutation tail ih =>
      intro n h
      exact ih n h

/-- A schedule with zero target has terminal route word length zero. -/
theorem DiagonalIdentificationSchedule.terminalRouteWordLength_zero
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    target = 0 → schedule.terminalRouteWordLength = 0 := by
  induction schedule with
  | done width => intro _; rfl
  | relabel n permutation => intro h; omega
  | step permutation tail ih => intro h; exact ih h

end SymPlGH.Bridge
