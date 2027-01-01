module

public import SymPlGH.Core.KrausChannelIntertwining
public import SymPlGH.Core.RotatedGramChannel
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Left multiplication on a matrix host

Postcomposing a channel by unitary conjugation multiplies its
Kraus matrices on the left. The adjacent Choi rotation reads
the coefficient-conjugated left multiplication on the host.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Kronecker Classical

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]

omit [Fintype Z] [DecidableEq I] in
/-- Multiply each Kraus matrix on the left in its actual host
indexing. -/
noncomputable def leftKrausFactor (W : Matrix I I ℂ) (U : Matrix (I×I) Z ℂ) :
    Matrix (I×I) Z ℂ :=
  Matrix.of fun p z => (W * adjacentKraus U z) p.2 p.1

omit [DecidableEq I] in
/-- The channel of the left Kraus factor applies the original channel and then conjugates by `W`,
    sending `X` to `W * Φ(X) * Wᴴ`. -/
theorem apply_leftKrausFactor (W : Matrix I I ℂ) (U : Matrix (I×I) Z ℂ)
    (mass : ℕ) (X : Matrix I I ℂ) :
    applyNormalizedGramChannel (leftKrausFactor W U) mass X =
      W * applyNormalizedGramChannel U mass X * Wᴴ := by
  rw [applyNormalizedGramChannel_kraus,applyNormalizedGramChannel_kraus,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  change (W * adjacentKraus U z) * (X * (W * adjacentKraus U z)ᴴ) =
    W * (adjacentKraus U z * (X * (adjacentKraus U z)ᴴ)) * Wᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [Fintype Z] in
/-- The operator representing left multiplication on matrix
entries in row-column order. -/
def leftHostMultiplier (W : Matrix I I ℂ) : Matrix (I×I) (I×I) ℂ :=
  W ⊗ₖ (1 : Matrix I I ℂ)

omit [Fintype Z] in
/-- The left host multiplier sends the entries of `X` to the entries of `W X`. -/
theorem leftHostMultiplier_mulVec (W X : Matrix I I ℂ) :
    leftHostMultiplier W *ᵥ entries X = entries (W*X) := by
  funext ⟨i,j⟩
  simp only [leftHostMultiplier,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,entries,Matrix.mul_apply,mul_ite,ite_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [Fintype I] [Fintype Z] in
/-- The adjoint of the left host multiplier is the multiplier of the adjoint. -/
theorem leftHostMultiplier_paired (W : Matrix I I ℂ) : (leftHostMultiplier W)ᴴ = leftHostMultiplier Wᴴ := by
  simp only [leftHostMultiplier,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

omit [Fintype Z] in
/-- The left host multiplier of a unitary is unitary. -/
theorem leftHostMultiplier_unitary (W : Matrix I I ℂ) (iso : Wᴴ*W=1) (coiso : W*Wᴴ=1) :
    (leftHostMultiplier W)ᴴ * leftHostMultiplier W = 1 ∧
      leftHostMultiplier W * (leftHostMultiplier W)ᴴ = 1 := by
  rw [leftHostMultiplier_paired]
  unfold leftHostMultiplier
  simp only [← Matrix.mul_kronecker_mul,iso,coiso,Matrix.one_mul,Matrix.one_kronecker_one,and_self]

omit [Fintype Z] in
/-- The rotated left Kraus factor is the conjugate host multiplier times the rotated factor. -/
theorem leftHostMultiplier_rotated_factor (W : Matrix I I ℂ) (U : Matrix (I×I) Z ℂ) :
    adjointAdjacentFactor (leftKrausFactor W U) =
      leftHostMultiplier (W.map (starRingEnd ℂ)) * adjointAdjacentFactor U := by
  ext ⟨i,j⟩ z
  simp only [adjointAdjacentFactor,leftKrausFactor,leftHostMultiplier,Matrix.mul_apply,Matrix.of_apply,
    starRingEnd_apply,star_sum,star_mul,Matrix.kronecker_apply,Fintype.sum_prod_type,Matrix.map_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    adjacentKraus,mul_comm]

/-- Rotating the channel after postcomposition gives the
conjugated left-host transport of its original Choi matrix. -/
theorem adjacentChoiOperator_leftKrausFactor (W : Matrix I I ℂ) (U : Matrix (I×I) Z ℂ) :
    adjacentChoiOperator (normalizedGramChannel (leftKrausFactor W U) 1) =
      let L := leftHostMultiplier (W.map (starRingEnd ℂ))
      L * adjacentChoiOperator (normalizedGramChannel U 1) * Lᴴ := by
  simp only [adjacentChoiOperator_normalizedGramChannel,Nat.cast_one,inv_one,one_smul,
    leftHostMultiplier_rotated_factor,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end SymPlGH
