module

public import SymPlGH.Problem.Marked.MarkedSourceBundle
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLeaf

/-!
# The two cyclic source arms of the checkerboard leaf

The two inputs share the original right colour. The physical primal
arm is one source edge and the dual arm is its terminal-period
complement. Both retain their charges on the literal ordered cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- The single incoming source edge of the right host inclusion. -/
def checkerboardCyclicPrimal : MarkedRectangularOperator R one[true] one[false] one[-1] one[1] where
  gadget := (markedSourceTurnBundle R 1).gadget
  entry i := by simpa only [Nat.cast_one] using (markedSourceTurnBundle R 1).entry i
  exit i := by simpa only [Nat.cast_one] using (markedSourceTurnBundle R 1).exit i

/-- The cyclic primal arm has the corresponding block entry as its table. -/
theorem checkerboardCyclicPrimal_table (x : Fin l) (y : Fin r) :
    (checkerboardCyclicPrimal R).table one[Sum.inl x] one[Sum.inr y] = P.block x y :=
  (markedSourceTurnBundle_table R 1 x y).trans (pow_one _)

variable (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)

include positive leftPeriod rightPeriod in
theorem cyclicPredecessor_current : ((period-1 : ℕ) : R.PortCurrent) = -1 := by
  have whole : (period : R.PortCurrent) = 0 := by
    apply Prod.ext
    · exact (ZMod.natCast_eq_zero_iff period R.leftOrder).mpr leftPeriod
    · exact (ZMod.natCast_eq_zero_iff period R.rightOrder).mpr rightPeriod
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_one (R := R.PortCurrent),← Nat.cast_add,Nat.sub_add_cancel positive,whole]

/-- The complementary bundle with the opposite input and output
charges. Its graph and ports are exactly those of the parallel bundle. -/
def checkerboardCyclicDual :
    MarkedRectangularOperator R one[true] one[false] one[-(-1 : R.PortCurrent)] one[-1] where
  gadget := (markedSourceTurnBundle R (period-1)).gadget
  entry i := by
    have current := (markedSourceTurnBundle R (period-1)).entry i
    simpa only [cyclicPredecessor_current R period positive leftPeriod rightPeriod] using current
  exit i := by
    have current := (markedSourceTurnBundle R (period-1)).exit i
    simpa only [cyclicPredecessor_current R period positive leftPeriod rightPeriod] using current

/-- The cyclic dual leaf has entry `P.block x y ^ (period - 1)` from the left colour `x` to the
    right colour `y`. -/
theorem checkerboardCyclicDual_table (x : Fin l) (y : Fin r) :
    (checkerboardCyclicDual R period positive leftPeriod rightPeriod).table one[Sum.inl x] one[Sum.inr y] =
      P.block x y ^ (period-1) :=
  markedSourceTurnBundle_table R (period-1) x y

variable {H : Presentation l r} (embed : H.field.K →+* P.field.K) (scale : P.field.K)
    (block : ∀ x y, P.block x y = scale * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)

end SymPlGH.TwoSorted
