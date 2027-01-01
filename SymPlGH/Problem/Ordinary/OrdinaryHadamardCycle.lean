module

public import SymPlGH.Problem.Native.NativeChargedFourCyclePassage
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# The symmetric Hadamard four-cycle at its alternating cut

The ordinary four-cycle matrix uses the same colour set at every
site. Its mixed-shore representative keeps the alternating colours
on the literal graph. The exact factor records both the matrix
normalization and all replicated occurrences of the original edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

/-- The ordered ordinary four-cycle from `(a,b)` to `(c,d)`. -/
def ordinaryHadamardFourCycle {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun y x => H y.1 y.2 * H x.1 x.2 * star (H y.1 x.1 * H y.2 x.2) / (q : ℂ)

namespace TwoSorted.AllBoundaryFourCycle

open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix

variable {q period : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  (large : 2 ≤ period) (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "L" => one[false]
local notation "W" => one[true]
local notation "leftPin" => fun i : Fin q => one[Sum.inl (β := Fin q) i]
local notation "rightPin" => fun i : Fin q => one[Sum.inr (α := Fin q) i]

private theorem zeroWord : Fin.append one[(0 : R.PortCurrent)] one[0] = 0 := by
  funext i
  fin_cases i <;> rfl

end TwoSorted.AllBoundaryFourCycle
end SymPlGH
