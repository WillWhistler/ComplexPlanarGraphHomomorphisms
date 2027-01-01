module

public import SymPlGH.Complexity.Structured.RationalNormalizedColumnDeletionProgram
public import SymPlGH.Encoding.FinRemovalList
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-!
# Typed rational LP column deletion and zero insertion

The source-paid deletion printer agrees with the increasing survivor
map `Fin.succAbove`. A feasible vector for the shortened matrix lifts
to the original matrix by inserting zero at the deleted coordinate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- Insert zero at the deleted coordinate, preserving the order of
all surviving coordinates. -/
def rationalNormalizedZeroInsert
    {n : ℕ} (deleted : Fin (n + 1))
    (reduced : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  Fin.insertNth deleted 0 reduced

/-- Inserting zero puts zero at the deleted column. -/
@[simp] theorem rationalNormalizedZeroInsert_deleted
    {n : ℕ} (deleted : Fin (n + 1))
    (reduced : Fin n → ℚ) :
    rationalNormalizedZeroInsert deleted reduced deleted = 0 := by
  simp [rationalNormalizedZeroInsert]

/-- Inserting zero keeps the reduced values at the surviving columns. -/
@[simp] theorem rationalNormalizedZeroInsert_survivor
    {n : ℕ} (deleted : Fin (n + 1))
    (reduced : Fin n → ℚ) (column : Fin n) :
    rationalNormalizedZeroInsert deleted reduced
      (deleted.succAbove column) = reduced column := by
  simp [rationalNormalizedZeroInsert]

end SymPlGH.Bridge
