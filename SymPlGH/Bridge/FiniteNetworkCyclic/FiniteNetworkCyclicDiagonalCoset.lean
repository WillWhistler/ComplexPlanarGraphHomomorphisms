module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicScalarCosetLookup

/-!
# Coordinatewise cosets for diagonal cyclic systems

After Smith elimination, each nonzero diagonal equation is a scalar
congruence. A successful fixed-modulus lookup at every coordinate
therefore describes the full diagonal solution set with one independent
parameter per coordinate. The output is still a finite vector here;
printing it as the public `CosetWord` is a separate construction.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- Canonical numeric solutions of a diagonal system over one fixed
cyclic modulus. -/
def DiagonalSolution
    (modulus count : ℕ)
    (coefficients targets values : Fin count → Fin modulus) : Prop :=
  ∀ coordinate : Fin count,
    (coefficients coordinate).val * (values coordinate).val % modulus =
      (targets coordinate).val

/-- An affine product of the scalar cosets, with one independent
canonical multiplier at each coordinate. -/
def DiagonalCosetContains
    (modulus count : ℕ)
    (offsets generators values : Fin count → Fin modulus) : Prop :=
  ∃ multipliers : Fin count → Fin modulus,
    ∀ coordinate : Fin count,
      (values coordinate).val =
        ((offsets coordinate).val +
          (multipliers coordinate).val *
            (generators coordinate).val) % modulus

/-- The product of successful scalar lookups is exactly the diagonal
solution set, including the zero-dimensional case. -/
theorem diagonalCosetContains_iff_solution
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets offsets generators values :
      Fin count → Fin modulus)
    (hlookups : ∀ coordinate : Fin count,
      scalarEquationCoset modulus hpositive
        (coefficients coordinate) (targets coordinate) =
          some (offsets coordinate, generators coordinate)) :
    DiagonalCosetContains modulus count offsets generators values ↔
      DiagonalSolution modulus count coefficients targets values := by
  constructor
  · rintro ⟨multipliers, hcoset⟩ coordinate
    exact (scalarEquationCosetProgram_numeric_exact modulus hpositive
      (coefficients coordinate) (targets coordinate)
      (offsets coordinate) (generators coordinate)
      (by simpa using hlookups coordinate)
      (values coordinate)).2
        ⟨multipliers coordinate, hcoset coordinate⟩
  · intro hsolution
    have hmultipliers : ∀ coordinate : Fin count,
        ∃ multiplier : Fin modulus,
          (values coordinate).val =
            ((offsets coordinate).val + multiplier.val *
              (generators coordinate).val) % modulus := by
      intro coordinate
      exact (scalarEquationCosetProgram_numeric_exact modulus
        hpositive (coefficients coordinate) (targets coordinate)
        (offsets coordinate) (generators coordinate)
        (by simpa using hlookups coordinate)
        (values coordinate)).1 (hsolution coordinate)
    exact ⟨fun coordinate => Classical.choose
      (hmultipliers coordinate),
        fun coordinate => Classical.choose_spec
          (hmultipliers coordinate)⟩

/-- A failed scalar lookup rules out every diagonal solution. -/
theorem diagonal_no_solution_of_scalar_none
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets : Fin count → Fin modulus)
    (coordinate : Fin count)
    (hlookup : scalarEquationCoset modulus hpositive
      (coefficients coordinate) (targets coordinate) = none) :
    ¬ ∃ values : Fin count → Fin modulus,
      DiagonalSolution modulus count coefficients targets values := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  intro ⟨values, hsolution⟩
  have hnone :=
    (scalarEquationCoset_none_iff modulus hpositive
      (coefficients coordinate) (targets coordinate)).1 hlookup
  apply hnone
  refine ⟨((values coordinate).val : ZMod modulus), ?_⟩
  have htargetMod :
      (targets coordinate).val % modulus =
        (targets coordinate).val :=
    Nat.mod_eq_of_lt (targets coordinate).isLt
  have hcast :=
    (ZMod.natCast_eq_natCast_iff'
      ((coefficients coordinate).val *
        (values coordinate).val)
      (targets coordinate).val modulus).2
      (by simpa [htargetMod] using hsolution coordinate)
  simpa only [Nat.cast_mul] using hcast

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
