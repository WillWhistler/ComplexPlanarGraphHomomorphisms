module

public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.NoncommRing
public import SymPlGH.Core.Rational.RationalNormalizedSupportThreshold
/-!
# Canonical unit row for normalized rational systems

The normalization equation is appended as an actual rational row and
right-hand side. The source-relative positive-coordinate threshold is
then measured against this complete augmented matrix.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Append the explicit all-one normalization row to the rational
equality matrix. -/
def rationalWithUnitRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin (m + 1)) (Fin n) ℚ :=
  fun row column =>
    Fin.snoc (α := fun _ => ℚ) (fun old => A old column) 1 row

/-- Append the corresponding unit right-hand side. -/
def rationalWithUnitRHS
    {m : ℕ} (b : Fin m → ℚ) : Fin (m + 1) → ℚ :=
  Fin.snoc (α := fun _ => ℚ) b 1

/-- Adding a unit row keeps the old rows. -/
@[simp] theorem rationalWithUnitRow_old
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (row : Fin m) (column : Fin n) :
    rationalWithUnitRow A (Fin.castSucc row) column = A row column := by
  simp [rationalWithUnitRow]

/-- The appended unit row has every entry one. -/
@[simp] theorem rationalWithUnitRow_last
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (column : Fin n) :
    rationalWithUnitRow A (Fin.last m) column = 1 := by
  simp [rationalWithUnitRow]

/-- Adding a unit row keeps the old right-hand sides. -/
@[simp] theorem rationalWithUnitRHS_old
    {m : ℕ} (b : Fin m → ℚ) (row : Fin m) :
    rationalWithUnitRHS b (Fin.castSucc row) = b row := by
  simp [rationalWithUnitRHS]

/-- The appended right-hand side entry is one. -/
@[simp] theorem rationalWithUnitRHS_last
    {m : ℕ} (b : Fin m → ℚ) :
    rationalWithUnitRHS b (Fin.last m) = 1 := by
  simp [rationalWithUnitRHS]

/-- The finite row word of the unit-augmented matrix is the old
matrix word followed by one all-one row. -/
theorem rationalWithUnitRow_word
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (List.ofFn fun row : Fin (m + 1) =>
      List.ofFn (rationalWithUnitRow A row)) =
      (List.ofFn fun row : Fin m => List.ofFn (A row)) ++
        [List.replicate n (1 : ℚ)] := by
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append]
  congr 1
  · apply List.ofFn_inj.mpr
    funext row
    apply List.ofFn_inj.mpr
    funext column
    exact rationalWithUnitRow_old A row column
  · rw [← List.ofFn_const (n := n) (1 : ℚ)]
    simp only [List.singleton_inj]
    apply List.ofFn_inj.mpr
    funext column
    exact rationalWithUnitRow_last A column

/-- The finite RHS word appends the unit normalization value. -/
theorem rationalWithUnitRHS_word
    {m : ℕ} (b : Fin m → ℚ) :
    List.ofFn (rationalWithUnitRHS b) =
      List.ofFn b ++ [1] := by
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append]
  congr 1
  · apply List.ofFn_inj.mpr
    funext row
    exact rationalWithUnitRHS_old b row
  · simpa only [List.singleton_inj] using
      rationalWithUnitRHS_last b

/-- Solving the explicitly augmented system is equivalent to solving
the original equations with total mass one. -/
theorem rationalWithUnitRow_mulVec_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x : Fin n → ℚ) :
    rationalWithUnitRow A *ᵥ x = rationalWithUnitRHS b ↔
      A *ᵥ x = b ∧ (∑ column : Fin n, x column) = 1 := by
  constructor
  · intro h
    constructor
    · funext row
      have hrow := congrFun h (Fin.castSucc row)
      simpa [Matrix.mulVec, dotProduct] using hrow
    · have hrow := congrFun h (Fin.last m)
      simpa [Matrix.mulVec, dotProduct] using hrow
  · rintro ⟨hsolve, hsum⟩
    funext row
    refine Fin.lastCases ?_ ?_ row
    · simpa [Matrix.mulVec, dotProduct] using hsum
    · intro old
      have hrow := congrFun hsolve old
      simpa [Matrix.mulVec, dotProduct] using hrow

end SymPlGH.Core
