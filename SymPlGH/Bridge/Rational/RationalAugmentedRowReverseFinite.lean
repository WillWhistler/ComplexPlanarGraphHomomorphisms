module

public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows

/-!
# Finite row reversal of rational augmented systems

Reversing a physically framed finite row list reindexes the typed
coefficient matrix and right-hand side by `Fin.rev`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

/-- Exact finite interpretation of physical augmented-row reversal. -/
theorem rationalAugmentedRows_reverse_finite
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row)).reverse =
      List.ofFn fun row : Fin m =>
        List.ofFn
          (rationalAugmentedMatrix
            (A.submatrix Fin.rev id) (b ∘ Fin.rev) row) := by
  rw [reverse_of_fn_rev]
  apply List.ofFn_inj.mpr
  funext row
  congr 1

/-- Reindexing every equation by `Fin.rev` preserves the rational
solution set. -/
theorem rationalSystem_rowReverse_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : Fin n → ℚ) :
    RationalSystem (A.submatrix Fin.rev id)
        (b ∘ Fin.rev) x ↔
      RationalSystem A b x := by
  constructor
  · intro h row
    have hrow := h (Fin.rev row)
    simpa [RationalSystem, rationalRowDot,
      Matrix.submatrix_apply] using hrow
  · intro h row
    simpa [RationalSystem, rationalRowDot,
      Matrix.submatrix_apply] using h (Fin.rev row)

end SymPlGH.Bridge
