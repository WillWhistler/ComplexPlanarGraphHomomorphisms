module

public import SymPlGH.Core.KoszulPhase

/-!
# From binary edge masks to scalar parity deposits

The binary linear phase has the same sign as the product of ordinary
parity operators on the selected edges. This is independent of
planarity; the separate planar task is to prove additivity of the
Koszul phase on even edge flows.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Statement

variable {K : Type} [Field K]

/-- The multiplicative scalar sign of one binary-field bit. -/
def binaryPhaseSign (bit : ZMod 2) : K :=
  if bit = 0 then 1 else -1

/-- The sign of phase zero is one. -/
@[simp] theorem binaryPhaseSign_zero :
    binaryPhaseSign (K := K) 0 = 1 := by
  simp [binaryPhaseSign]

/-- The sign of phase one is `-1`. -/
@[simp] theorem binaryPhaseSign_one :
    binaryPhaseSign (K := K) 1 = -1 := by
  simp [binaryPhaseSign]

/-- The binary phase sign is multiplicative. -/
theorem binaryPhaseSign_add (first second : ZMod 2) :
    binaryPhaseSign (K := K) (first + second) =
      binaryPhaseSign first * binaryPhaseSign second := by
  have hcases (bit : ZMod 2) : bit = 0 ∨ bit = 1 := by
    fin_cases bit
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases first with rfl | rfl <;>
    rcases hcases second with rfl | rfl <;>
      simp [binaryPhaseSign,
        show (1 : ZMod 2) + 1 = 0 by decide]

/-- The binary phase sign of a sum is the product of the signs. -/
theorem binaryPhaseSign_sum
    {ι : Type} [Fintype ι]
    (bits : ι → ZMod 2) :
    binaryPhaseSign (K := K) (∑ i, bits i) =
      ∏ i, binaryPhaseSign (bits i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      rw [binaryPhaseSign_add, ih]

end SymPlGH.Core
