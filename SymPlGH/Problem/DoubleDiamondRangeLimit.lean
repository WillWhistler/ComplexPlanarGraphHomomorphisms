module

public import SymPlGH.Problem.DoubleDiamondExactLimit
public import SymPlGH.Core.Matrix.MatrixClassProjection

/-!
# Range preservation in the pinching limit

The normalized operator is positive on matrix differences and
fixes the class projector. Bounds by positive multiples of that
projector therefore persist and determine the kernel of the limit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix Filter SymPlGH.Core
open scoped Classical Matrix Topology BigOperators

variable {q : ℕ}

private theorem doubleDiamondStep_iterate_read (H : Matrix (Fin q) (Fin q) ℂ)
    (S : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) : ∀ i j,
    ((doubleDiamondStep H)^[n]) S i j = ((doubleDiamondPinching H)^n *ᵥ fun p => S p.1 p.2) (i,j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i j
    rw [Function.iterate_succ_apply']
    have table : (fun p : Fin q × Fin q => ((doubleDiamondStep H)^[n]) S p.1 p.2) =
        (doubleDiamondPinching H)^n *ᵥ fun p => S p.1 p.2 :=
      funext fun p => ih p.1 p.2
    change (doubleDiamondPinching H *ᵥ fun p => ((doubleDiamondStep H)^[n]) S p.1 p.2) (i,j) = _
    rw [table,Matrix.mulVec_mulVec,← pow_succ']

/-- Entrywise convergence of the normalized physical double diamonds
gives convergence of the corresponding linear iterates. -/
theorem tendsto_doubleDiamondStep_of_normalized (H : Matrix (Fin q) (Fin q) ℂ)
    (q_pos : 0 < q) (S A : Matrix (Fin q) (Fin q) ℝ)
    (positive : S.PosSemidef) (nonnegative : ∀ i j, 0 ≤ S i j)
    (converges : ∀ i j, Tendsto (fun n : ℕ => (((q : ℝ)^3)^n)⁻¹ *
      realDoubleDiamondIterate H S n i j) atTop (𝓝 (A i j))) :
    Tendsto (fun n : ℕ => ((doubleDiamondStep H)^[n]) S) atTop (𝓝 A) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun n : ℕ => ((doubleDiamondStep H)^[n]) S i j) atTop (𝓝 (A i j))
  have normalized (n : ℕ) : (((q : ℝ)^3)^n)⁻¹ * realDoubleDiamondIterate H S n i j =
      ((doubleDiamondStep H)^[n]) S i j := by
    have read := congrFun (realDoubleDiamondIterate_vector H q_pos S positive nonnegative n) (i,j)
    change realDoubleDiamondIterate H S n i j = ((q : ℝ)^3)^n *
      ((doubleDiamondPinching H)^n *ᵥ fun p => S p.1 p.2) (i,j) at read
    rw [read,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q_pos.ne'))),
      one_mul,doubleDiamondStep_iterate_read]
  simpa only [normalized] using converges i j

end SymPlGH.TwoSorted
