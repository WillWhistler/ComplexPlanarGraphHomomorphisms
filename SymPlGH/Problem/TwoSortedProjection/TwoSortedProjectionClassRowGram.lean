module

public import SymPlGH.Core.Finite.FiniteUniformEquivalenceFibres
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Problem.TwoSorted.TwoSortedSelectedRowProjection
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
/-!
# Row Gram matrix after quotienting uniform support classes

If the columns of a rectangular matrix differ from class
representatives by unit phases, a row Gram sum over all columns is the
common class width times the row Gram sum over representatives. For
the selected-row unitary projection, this gives
exact row orthogonality on the support quotient. The rank-one minor,
flatness and unitarity assumptions are explicit in the specialization.
-/

@[expose] public section

open scoped Classical BigOperators

namespace SymPlGH.TwoSorted

variable {X Y : Type*} [Fintype Y]

/-- A complex unit phase cancels against its conjugate. -/
theorem unitPhase_mul_star (w : ℂ) (hw : ‖w‖ = 1) :
    w * star w = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]

/-- Uniform phase fibres turn a full row Gram sum into the class-width
multiple of the representative row Gram sum. -/
theorem classPhase_rowGram
    (S : Setoid Y) (n : ℕ)
    (hcard : ∀ c : Quotient S,
      Fintype.card {y : Y // Quotient.mk S y = c} = n)
    (A : X → Y → ℂ) (Λ : X → Quotient S → ℂ)
    (ω : Y → ℂ) (hω : ∀ y, ω y * star (ω y) = 1)
    (hA : ∀ x y, A x y = Λ x (Quotient.mk S y) * ω y)
    (x x' : X) :
    (∑ y : Y, A x y * star (A x' y)) =
      (n : ℂ) * ∑ c : Quotient S, Λ x c * star (Λ x' c) := by
  calc
    _ = ∑ y : Y,
        Λ x (Quotient.mk S y) * star (Λ x' (Quotient.mk S y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hA x y, hA x' y, star_mul]
      calc
        _ = (Λ x (Quotient.mk S y) *
          star (Λ x' (Quotient.mk S y))) * (ω y * star (ω y)) := by ring
        _ = _ := by rw [hω y]; ring
    _ = _ := SymPlGH.Core.sum_uniformQuotient S n hcard
      (fun c => Λ x c * star (Λ x' c))

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

variable {X Y : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

end SymPlGH.TwoSorted
