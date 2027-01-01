module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairTerminalTable
public import Mathlib.Tactic.Ring

/-!
# Projective scalar of the physical routed identification fold

Each inverse crossing contributes one fixed scalar per adjacent swap;
each inverse curl contributes one more fixed scalar. These scalars
factor uniformly from the abstract diagonal identification, while the
terminal same-width permutation is kept separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- The scalar incurred by one physical routed identification. -/
def FixedActualCSPRoutingResources.routedIdentifyStepScalar
    (R : FixedActualCSPRoutingResources palette L)
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2))) : F :=
  (R.inverseCurlScalar : F) *
    ((R.inverseCrossingScalar ^
      (adjacentWordOfTable (left + 1) permutation).length : Fˣ) : F)

/-- The physical step table factors as a scalar times the pure
permutation-and-repetition pullback. -/
theorem FixedActualCSPRoutingResources.routedIdentifyStepTable_eq_scalar
    (R : FixedActualCSPRoutingResources palette L)
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : (Fin (left + 2) → Domain d) → F) :
    R.routedIdentifyStepTable left permutation table =
      fun assignment =>
        R.routedIdentifyStepScalar left permutation *
          table ((Fin.snoc assignment
            (assignment (Fin.last left))) ∘ permutation) := by
  funext assignment
  simp only [routedIdentifyStepTable, routedIdentifyStepScalar,
    diagonalIdentifyLastTable]
  ring

/-- Product of all physical step scalars; terminal relabeling has
scalar one here, since it is not realized as a gadget. -/
def DiagonalIdentificationSchedule.physicalStepScalar
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) : F :=
  match schedule with
  | .done _ => 1
  | .relabel _ _ => 1
  | .step permutation tail =>
      tail.physicalStepScalar R *
        R.routedIdentifyStepScalar _ permutation

/-- Pure repeated-coordinate pullback commutes with a common scalar. -/
theorem DiagonalIdentificationSchedule.applyStepTable_smul
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (scalar : F)
    (table : (Fin source → Domain d) → F) :
    schedule.applyStepTable
        (fun assignment => scalar * table assignment) =
      fun assignment => scalar * schedule.applyStepTable table assignment := by
  induction schedule with
  | done width => rfl
  | relabel n permutation => rfl
  | step permutation tail ih =>
      change tail.applyStepTable
        (fun assignment => scalar * table
          ((Fin.snoc assignment
            (assignment (Fin.last _))) ∘ permutation)) = _
      rw [ih]
      rfl

/-- The physical fold's diagonal is the abstract shrinking pullback
multiplied by its explicit product of route and curl scalars. -/
theorem DiagonalIdentificationSchedule.physicalStepTable_eq_scalar
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F) :
    schedule.physicalStepTable R table =
      fun assignment =>
        schedule.physicalStepScalar R *
          schedule.applyStepTable table assignment := by
  induction schedule with
  | done width =>
      funext assignment
      simp [physicalStepTable, physicalStepScalar,
        applyStepTable]
  | relabel n permutation =>
      funext assignment
      simp [physicalStepTable, physicalStepScalar,
        applyStepTable]
  | step permutation tail ih =>
      rename_i left target
      change tail.physicalStepTable R
        (R.routedIdentifyStepTable left permutation table) = _
      rw [ih]
      rw [R.routedIdentifyStepTable_eq_scalar]
      rw [tail.applyStepTable_smul]
      funext assignment
      simp only [physicalStepScalar, applyStepTable]
      ring

/-- The shrinking physical table is the complete abstract schedule,
precomposed by the inverse terminal relabeling, up to its explicit
scalar. -/
theorem DiagonalIdentificationSchedule.physicalStepTable_eq_applyTable_terminal
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F) :
    schedule.physicalStepTable R table =
      fun assignment =>
        schedule.physicalStepScalar R *
          schedule.applyTable table
            (assignment ∘ schedule.terminalPermutation.symm) := by
  rw [schedule.physicalStepTable_eq_scalar R table]
  funext assignment
  have hterminal := congrFun
    (schedule.applyTable_eq_step_terminal table)
      (assignment ∘ schedule.terminalPermutation.symm)
  have hcomp :
      (assignment ∘ schedule.terminalPermutation.symm) ∘
        schedule.terminalPermutation = assignment := by
    funext index
    simp [Function.comp_def]
  rw [hcomp] at hterminal
  exact congrArg (fun value =>
    schedule.physicalStepScalar R * value) hterminal.symm

/-- Feeding the remaining terminal permutation into the physical table
recovers the full abstract identified table pointwise. -/
theorem DiagonalIdentificationSchedule.physicalStepTable_terminal_comp
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (assignment : Fin target → Domain d) :
    schedule.physicalStepTable R table
        (assignment ∘ schedule.terminalPermutation) =
      schedule.physicalStepScalar R *
        schedule.applyTable table assignment := by
  rw [schedule.physicalStepTable_eq_applyTable_terminal]
  have hcomp :
      (assignment ∘ schedule.terminalPermutation) ∘
        schedule.terminalPermutation.symm = assignment := by
    funext index
    simp [Function.comp_def]
  change schedule.physicalStepScalar R *
    schedule.applyTable table
      ((assignment ∘ schedule.terminalPermutation) ∘
        schedule.terminalPermutation.symm) = _
  rw [hcomp]

/-- Every physical shrinking-step scalar is invertible, since both
fixed route and fixed curl scalars are units. -/
theorem DiagonalIdentificationSchedule.physicalStepScalar_ne_zero
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    schedule.physicalStepScalar R ≠ 0 := by
  induction schedule with
  | done width => simp [physicalStepScalar]
  | relabel n permutation => simp [physicalStepScalar]
  | step permutation tail ih =>
      simp only [physicalStepScalar, FixedActualCSPRoutingResources.routedIdentifyStepScalar]
      exact mul_ne_zero ih
        (mul_ne_zero R.inverseCurlScalar.ne_zero
          (R.inverseCrossingScalar ^
            (adjacentWordOfTable _ permutation).length).ne_zero)

end SymPlGH.Bridge
