module

public import SymPlGH.Problem.DoubleDiamondPinching
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# The stochastic entry kernel of the double diamond

The all-ones return becomes a scalar identity under one
diamond. The reverse diamond returns the all-ones table,
with the same cubic factor used in the entry normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Matrix BigOperators

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Orthogonality sends the constant return to the diagonal. -/
theorem realOppositeDiamond_constOne (H : Matrix C C ℂ) (hadamard : H.IsHadamard) :
    realOppositeDiamond H (fun _ _ => 1) = ((Fintype.card C : ℝ)^2) • (1 : Matrix C C ℝ) := by
  ext j l
  let z (a : C) := star (H a j) * H a l
  have orthogonal : (∑ a, z a) = (Fintype.card C : ℂ) * (if j = l then 1 else 0) := by
    have read := congrArg (fun M : Matrix C C ℂ => M j l) hadamard.conjTranspose_mul
    simpa only [z,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using read
  have quadratic : oppositeDiamond H (fun _ _ => 1) j l = star (∑ a, z a) * ∑ a, z a := by
    let J : Matrix C C ℝ := fun _ _ => 1
    change oppositeDiamond H J j l = _
    rw [oppositeDiamond_eq_dotProduct_mulVec H J j l]
    change (∑ a, star (z a) * (∑ b, (1 : ℂ) * z b)) = _
    rw [star_sum,Finset.sum_mul]
    simp only [one_mul]
  change (oppositeDiamond H (fun _ _ => 1) j l).re = _
  rw [quadratic,orthogonal,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases same : j = l
  · rw [ite_eq_left same,ite_eq_left same]
    simp [pow_two,Complex.mul_re]
  · rw [ite_eq_right same,ite_eq_right same]
    simp

/-- On a scalar identity the unit edge phases cancel at the two
endpoints of every retained diagonal chord. -/
theorem realOppositeDiamond_scalarIdentity (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (s : ℝ) (i j : C) :
    realOppositeDiamond H (s • (1 : Matrix C C ℝ)) i j = (Fintype.card C : ℝ) * s := by
  change (oppositeDiamond H (s • (1 : Matrix C C ℝ)) i j).re = _
  rw [oppositeDiamond_apply]
  have sumRow (a : C) :
      (∑ b, (((s • (1 : Matrix C C ℝ)) a b : ℝ) : ℂ) * (H a i * star (H b i)) *
        star (H a j * star (H b j))) = (s : ℂ) := by
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem a i),
        Unitary.mul_star_self_of_mem (hadamard.apply_mem a j),star_one,mul_one,mul_one]
    · intro b _ different
      simp [different.symm]
    · simp
  simp only [sumRow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_re,zero_mul,sub_zero]

/-- The normalized double diamond has nonnegative entries and both
stochastic sums on the complete ordered entry carrier. -/
theorem doubleDiamondPinching_doublyStochastic (H : Matrix C C ℂ) (hadamard : H.IsHadamard) :
    doubleDiamondPinching H ∈ doublyStochastic ℝ (C × C) := by
  let J : Matrix C C ℝ := fun _ _ => 1
  have positive : J.PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : C => (1 : ℝ)) using 1
    ext i j
    simp [J,Matrix.vecMulVec_apply]
  have row (a : C × C) : ∑ b, doubleDiamondPinching H a b = 1 := by
    let _ : Nonempty C := ⟨a.1⟩
    have live : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have read := congrFun (doubleDiamondPinching_mulVec H J positive (fun _ _ => zero_le_one)) a
    change (∑ b, doubleDiamondPinching H a b * 1) = ((Fintype.card C : ℝ)^3)⁻¹ *
      realOppositeDiamond Hᵀ (realOppositeDiamond H J) a.1 a.2 at read
    rw [show realOppositeDiamond H J = ((Fintype.card C : ℝ)^2) • (1 : Matrix C C ℝ) from
      realOppositeDiamond_constOne H hadamard,
      realOppositeDiamond_scalarIdentity Hᵀ hadamard.transpose] at read
    simp only [mul_one] at read
    rw [read]
    field_simp
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨doubleDiamondPinching_nonnegative H,row,fun a => ?_⟩
  have symmetric := (doubleDiamondPinching_posSemidef H).isHermitian.isSymm
  rw [← row a]
  exact Finset.sum_congr rfl (fun b _ => symmetric.apply a b)

end SymPlGH.TwoSorted
