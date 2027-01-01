module

public import SymPlGH.Problem.Paid.PaidBilateralCapCycle
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Basic.Complex.Basic
/-!
# Read the paid cap cycle on the bilateral chart

The physical phases cancel at all four sites because each sees one
full degree period. The remaining common scalar is the square of
the period power of the edge amplitude.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

/-- For an `n`-th root of unity `z` of modulus one, `z^(n-1)` is the conjugate of `z`. -/
theorem complementArm (n : ℕ) (pos : 0 < n) (z : ℂ)
    (periodic : z^n = 1) (unit : z * star z = 1) : z^(n-1) = star z := by
  have nz : z ≠ 0 := by
    rintro rfl
    simp at unit
  apply mul_left_cancel₀ nz
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt pos), periodic, unit]

variable {I α X U J β Y V : Type} [Fintype J] [Fintype β] [Fintype Y] [Fintype V]

namespace TwinPhaseCompletionData

open PlanarCounting.Statement

variable {F : ExactFieldPresentation} {l r c d : ℕ} {D : TwinPhaseCompletionData F l r c d}
variable {tag outer : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

local notation "Dom" => crossDomains l r

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
