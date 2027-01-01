module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyRoutedPair

/-!
# Finite routed-identification schedules

A step chooses a permutation of the current wires, moves one repeated
pair to the final two positions, then identifies those positions. The
schedule is finite and strictly decreases its width. This file records
its exact table semantics independently of physical gadget resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- A finite sequence of permitted width-decreasing argument
identifications. The permutation is the ordered route preceding each
last-pair identification. -/
inductive DiagonalIdentificationSchedule : ℕ → ℕ → Type
  | done (width : ℕ) :
      DiagonalIdentificationSchedule width width
  | relabel (n : ℕ)
      (permutation : Equiv.Perm (Fin (n + 1))) :
      DiagonalIdentificationSchedule (n + 1) (n + 1)
  | step {left target : ℕ}
      (permutation : Equiv.Perm (Fin (left + 2)))
      (tail : DiagonalIdentificationSchedule (left + 1) target) :
      DiagonalIdentificationSchedule (left + 2) target

/-- Apply the finite schedule to a diagonal table, with no scalar
correction. Scalars from physical route inverses are accounted for by
the physical realization theorem. -/
def DiagonalIdentificationSchedule.applyTable
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F) :
    (Fin target → Domain d) → F :=
  match schedule with
  | .done _ => table
  | .relabel _ permutation =>
      fun assignment => table (assignment ∘ permutation)
  | .step permutation tail =>
      tail.applyTable (fun assignment =>
        table ((Fin.snoc assignment
          (assignment (Fin.last _))) ∘ permutation))

/-- Pure argument identification commutes with multiplying every table
entry by a fixed scalar. -/
theorem DiagonalIdentificationSchedule.applyTable_smul
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (scalar : F)
    (table : (Fin source → Domain d) → F) :
    schedule.applyTable (fun assignment => scalar * table assignment) =
      fun assignment => scalar * schedule.applyTable table assignment := by
  induction schedule with
  | done width => rfl
  | relabel n permutation => rfl
  | step permutation tail ih =>
      change tail.applyTable
          (fun assignment => scalar *
            table ((Fin.snoc assignment
              (assignment (Fin.last _))) ∘ permutation)) = _
      rw [ih]
      rfl

/-- The number of physical curl identifications in a schedule. A
terminal relabelling changes no width. -/
def DiagonalIdentificationSchedule.identificationCount
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) : ℕ :=
  match schedule with
  | .done _ => 0
  | .relabel _ _ => 0
  | .step _ tail => tail.identificationCount + 1

/-- The schedule performs exactly one identification per removed
argument. In particular, a public `k`-occurrence constraint uses at
most `k` such steps. -/
theorem DiagonalIdentificationSchedule.identificationCount_eq
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    schedule.identificationCount + target = source := by
  induction schedule with
  | done width => simp [identificationCount]
  | relabel n permutation => simp [identificationCount]
  | step permutation tail ih =>
      simp only [identificationCount]
      omega

/-- The number of source-paid permutation tables, including one
possible terminal relabelling. -/
def DiagonalIdentificationSchedule.routeCount
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) : ℕ :=
  match schedule with
  | .done _ => 0
  | .relabel _ _ => 1
  | .step _ tail => tail.routeCount + 1

end SymPlGH.Bridge
