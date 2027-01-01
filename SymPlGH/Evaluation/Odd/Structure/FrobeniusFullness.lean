module

public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Positions.Ranks

/-!
# Fullness of the corners from the one-leg identity (Section 15)

Lemma 15.16: every `z_(l,r)` is nonzero in every simple block of `z^L_l N`, hence a full projection there, so
`z_c N z_d` is a full Morita equivalence between `z_c N z_c = calA_c` and `calA_d`.

Block-free and constructive form. In a special dagger Frobenius algebra with coproduct
`m^*(1) = ∑_{p,q} κ(p,q) e_p ⊗ e_q`, the one-leg identity `m (R_z ⊗ I) m^* = h^{-1} I` evaluated at
the unit reads `∑_{p,q} κ(p,q) (e_p z) e_q = h^{-1} 1` (`oneLeg_unit`). Hence for every `x`, `y`
and idempotent `z`, `x y = h ∑_{p,q} κ(p,q) (x e_p z)(z e_q y)` (`mul_eq_sum_through`): the product
`x y` factors through `z`. At `x = y = z_c` this writes `z_c` as a sum of products of elements of
`z_c N z` and `z N z_c`, which is the fullness of the corner context.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The Frobenius left action is additive over finite sums. -/
theorem frobeniusLeftAction_sum (m : Matrix X (X × X) ℂ) {ι : Type} (s : Finset ι)
    (w : ι → Matrix X Unit ℂ) :
    frobeniusLeftAction m (∑ i ∈ s, w i) = ∑ i ∈ s, frobeniusLeftAction m (w i) := by
  ext a b
  simp only [frobeniusLeftAction_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The Frobenius left action is homogeneous. -/
theorem frobeniusLeftAction_smul (m : Matrix X (X × X) ℂ) (c : ℂ) (w : Matrix X Unit ℂ) :
    frobeniusLeftAction m (c • w) = c • frobeniusLeftAction m w := by
  ext a b
  simp only [frobeniusLeftAction_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Structure
