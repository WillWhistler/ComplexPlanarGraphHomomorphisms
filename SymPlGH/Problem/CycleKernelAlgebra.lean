module

public import Mathlib

/-!
# Algebra of the four-cycle phase kernel

The four-cycle used in GH promotion has an entrywise kernel equal to
the entry times the conjugate of a cubic matrix product. The formula
is unchanged by unit-modulus gauges on rows and columns. These are
algebraic statements about finite matrices; a physical cycle gadget
and its query cost are separate constructions.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {L R : Type} [Fintype L] [Fintype R]

/-- Conjugating a finite-order complex phase is a positive Hadamard
power. This is the algebra used to replace a conjugate phase label by
parallel copies of the original label. -/
theorem finiteOrderPhase_conjugate_eq_power
    (value : ℂ) (order : ℕ) (horder : 0 < order)
    (hphase : value ^ order = 1) :
    star value = value ^ (order - 1) := by
  have hsucc : order - 1 + 1 = order :=
    Nat.sub_add_cancel horder
  have hmul : value ^ (order - 1) * value = 1 := by
    rw [← pow_succ, hsucc]
    exact hphase
  have hpow : value ^ (order - 1) = value⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [hpow]
  exact (Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one
      hphase horder.ne')).symm

end SymPlGH.GHStatement
