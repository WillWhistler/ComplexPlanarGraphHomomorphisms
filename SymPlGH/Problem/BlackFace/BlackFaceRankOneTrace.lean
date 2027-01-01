module

public import SymPlGH.Core.LabelledCycleMatrixProduct
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A cyclic product of rank-one host coupons

Tracing the rank-one factors leaves one ordered inner pairing at
each step of the walk. The last factor pairs back to the first.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH Matrix
open scoped BigOperators

private theorem cycleNext_finRotate (n : ℕ) (i : Fin (n+1)) :
    labelledCycleNext n i = finRotate (n+1) i := by
  by_cases last : i.val = n
  · have atLast : i = Fin.last n := Fin.ext last
    rw [atLast,finRotate_last]
    simp [labelledCycleNext]
  · have before : i.val < n := by omega
    have step := finRotate_of_lt before
    simpa only [labelledCycleNext,dite_eq_right last] using step.symm

/-- The host trace factors into the pairings of consecutive
rank-one leaves, with no assumption on whether a label repeats. -/
theorem blackFace_rankOneTrace {C K : Type} [Fintype C] [DecidableEq C] [CommSemiring K]
    (n : ℕ) (left right : Fin (n+1) → C → K) :
    Matrix.trace ((List.ofFn (fun i => Matrix.vecMulVec (left i) (right i))).prod) =
      ∏ i : Fin (n+1), ∑ x : C, right i x * left (labelledCycleNext n i) x := by
  rw [← labelledCycleContraction_eq_trace]
  simp only [Matrix.vecMulVec_apply]
  calc
    _ = ∑ colours : Fin (n+1) → C, ∏ i : Fin (n+1),
          right i (colours (labelledCycleNext n i)) * left (labelledCycleNext n i) (colours (labelledCycleNext n i)) := by
      apply Finset.sum_congr rfl
      intro colours _
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,mul_comm]
      congr 1
      simpa only [cycleNext_finRotate] using (Equiv.prod_comp (finRotate (n+1))
        (fun i => left i (colours i))).symm
    _ = ∑ colours : Fin (n+1) → C, ∏ i : Fin (n+1),
          right i (colours i) * left (labelledCycleNext n i) (colours i) := by
      let shift := ((finRotate (n+1)).symm.arrowCongr (Equiv.refl C))
      apply Fintype.sum_equiv shift
      intro colours
      apply Finset.prod_congr rfl
      intro i _
      rw [cycleNext_finRotate]
      rfl
    _ = _ := (Fintype.prod_sum (fun i x => right i x * left (labelledCycleNext n i) x)).symm

end SymPlGH.Record
