module

public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationSchedule

/-!
# Exact unit accumulated by a physical identification schedule

The route and curl resource equations each contain a specified unit.
Their ordered product determines the output diagonal even if the
input table is identically zero, when a scalar cannot be recovered by
comparing matrix entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The scalar to be printed from a finite numeric schedule when each
adjacent reciprocal crossing contributes `routeUnit` and each curl
contributes `curlUnit`. The route exponent is the exact adjacent word
length for that permutation, including a terminal relabelling. -/
def DiagonalIdentificationSchedule.fixedScalar
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (routeUnit curlUnit : Fˣ) : Fˣ :=
  match schedule with
  | .done _ => 1
  | .relabel n permutation =>
      routeUnit ^ (adjacentWordOfTable n permutation).length
  | .step (left := left) permutation tail =>
      tail.fixedScalar routeUnit curlUnit *
        (curlUnit *
          routeUnit ^ (adjacentWordOfTable (left + 1)
            permutation).length)

/-- The total number of adjacent reciprocal crossing gadgets in the
canonical routes specified by a finite identification schedule. -/
def DiagonalIdentificationSchedule.routeWordLength
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) : ℕ :=
  match schedule with
  | .done _ => 0
  | .relabel n permutation =>
      (adjacentWordOfTable n permutation).length
  | .step (left := left) permutation tail =>
      (adjacentWordOfTable (left + 1) permutation).length +
        tail.routeWordLength

/-- The complete projective factor requires only two source-paid
natural exponents: the sum of the exact adjacent route lengths and the
number of removed arguments. -/
theorem DiagonalIdentificationSchedule.fixedScalar_eq_powers
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (routeUnit curlUnit : Fˣ) :
    schedule.fixedScalar routeUnit curlUnit =
      routeUnit ^ schedule.routeWordLength *
        curlUnit ^ schedule.identificationCount := by
  induction schedule with
  | done width =>
      simp [fixedScalar, routeWordLength,
        DiagonalIdentificationSchedule.identificationCount]
  | relabel n permutation =>
      simp [fixedScalar, routeWordLength,
        DiagonalIdentificationSchedule.identificationCount]
  | step permutation tail ih =>
      simp only [fixedScalar, routeWordLength,
        DiagonalIdentificationSchedule.identificationCount,
        ih, pow_add, pow_succ]
      ac_rfl

end SymPlGH.Bridge
