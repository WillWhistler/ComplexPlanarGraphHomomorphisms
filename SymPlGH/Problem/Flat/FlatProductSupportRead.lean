module

public import SymPlGH.Problem.WeightedSupportHadamard
public import SymPlGH.Literature.LamLeungPrimePower
public import SymPlGH.Problem.WeightedCharacterSupport
public import SymPlGH.Problem.WeightedHadamardKernel

/-!
# Support marginals of a mixed indicator read

At equal pins in one coordinate, its Hadamard entries cancel and
sum to the size of the support fibre. Equal pins in both coordinates
therefore normalize both marginal pairings by the same total mass.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] in
private theorem weightedSupportPairing_diagonal_norm
    (H : Matrix Y Y ℂ) (hadamard : H.IsHadamard) (T : Finset Y) (w : T → ℝ)
    (nonnegative : ∀ a, 0 ≤ w a) (i : Y) :
    ‖weightedSupportPairing H T w i i‖ = ∑ a : T, w a := by
  simp only [weightedSupportPairing, fun a : T => Unitary.mul_star_self_of_mem (hadamard.apply_mem a.val i),
    mul_one, ← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (Finset.sum_nonneg (fun a _ => nonnegative a))

/-- An indicator-weighted kernel is the unit-weight pairing on
that support. -/
theorem indicatorHadamardKernel_eq_supportPairing
    (H : Matrix Y Y ℂ) (T : Finset Y) (i j : Y) :
    weightedHadamardKernel H (fun b => if b ∈ T then 1 else 0) i j =
      weightedSupportPairing H T (fun _ => 1) i j := by
  simp only [weightedHadamardKernel_apply, weightedSupportPairing, ite_mul, one_mul, zero_mul, Complex.ofReal_one]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_subtype T (fun _ => Iff.rfl) _

/-- The normalized diagonal scale is the number of selected rows. -/
theorem indicatorHadamardKernel_diagonal_norm
    (H : Matrix Y Y ℂ) (hadamard : H.IsHadamard) (T : Finset Y) (i : Y) :
    ‖weightedHadamardKernel H (fun b => if b ∈ T then 1 else 0) i i‖ = (T.card : ℝ) := by
  rw [indicatorHadamardKernel_eq_supportPairing, weightedSupportPairing_diagonal_norm H hadamard T (fun _ => 1)
    (fun _ => zero_le_one) i]
  simp

end SymPlGH.TwoSorted
