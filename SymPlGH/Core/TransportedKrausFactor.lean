module

public import SymPlGH.Core.KrausChannelIntertwining
public import SymPlGH.Core.RotatedGramChannel
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Transporting Kraus matrices through isometric coordinates

The coordinate isometry is applied to each Kraus matrix. The
Choi column Gram is unchanged by this transport, and the
operator on matrices is conjugated in the corresponding chart.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {H I Z : Type*} [Fintype H] [Fintype I] [Fintype Z]

/-- Carry the verification coordinates of a Kraus factor to the
physical matrix host. -/
noncomputable def transportedKrausFactor (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ) :
    Matrix (I × I) Z ℂ :=
  Matrix.of fun p z => (W * adjacentKraus U z * Wᴴ) p.2 p.1

omit [Fintype I] [Fintype Z] in
/-- The adjacent Kraus operator of the transported factor at `z` is `W * K z * Wᴴ`, where `K z` is
    that of `U`. -/
theorem adjacentKraus_transportedKrausFactor
    (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ) (z : Z) :
    adjacentKraus (transportedKrausFactor W U) z = W * adjacentKraus U z * Wᴴ := rfl

omit [Fintype I] [Fintype Z] in
/-- The adjoint adjacent factor of a transported factor is the transport of the adjoint adjacent
    factor. -/
theorem adjointAdjacentFactor_transportedKrausFactor
    (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ) :
    adjointAdjacentFactor (transportedKrausFactor W U) =
      transportedKrausFactor W (adjointAdjacentFactor U) := by
  ext ⟨x,y⟩ z
  change (W * adjacentKraus U z * Wᴴ)ᴴ y x = (W * (adjacentKraus U z)ᴴ * Wᴴ) y x
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The channel of the transported Kraus factor sends `Y` to `W * Φ (Wᴴ * Y * W) * Wᴴ`, where `Φ`
    is the original channel. -/
theorem apply_transportedKrausFactor
    (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ) (mass : ℕ) (Y : Matrix I I ℂ) :
    applyNormalizedGramChannel (transportedKrausFactor W U) mass Y =
      W * applyNormalizedGramChannel U mass (Wᴴ * Y * W) * Wᴴ := by
  rw [applyNormalizedGramChannel_kraus,applyNormalizedGramChannel_kraus,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [adjacentKraus_transportedKrausFactor,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype Z] in
/-- Entry `(a, b)` of the column Gram matrix of the adjoint adjacent factor is the trace of `(K b)ᴴ
    * K a` for the adjacent Kraus operators `K`. -/
theorem adjointAdjacentFactor_columnGram_entry (U : Matrix (I × I) Z ℂ) (a b : Z) :
    ((adjointAdjacentFactor U)ᴴ * adjointAdjacentFactor U) a b =
      ((adjacentKraus U b)ᴴ * adjacentKraus U a).trace := by
  simp only [adjointAdjacentFactor,adjacentKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.of_apply,starRingEnd_apply,star_star,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

variable [DecidableEq H]

omit [Fintype Z] in
/-- The rotated Choi-column norm and orthogonality are preserved
under isometric changes of coordinates of the physical host. -/
theorem transportedKrausFactor_rotated_columnGram (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ)
    (iso : Wᴴ * W = 1) :
    (adjointAdjacentFactor (transportedKrausFactor W U))ᴴ *
      adjointAdjacentFactor (transportedKrausFactor W U) =
        (adjointAdjacentFactor U)ᴴ * adjointAdjacentFactor U := by
  ext a b
  rw [adjointAdjacentFactor_columnGram_entry,adjointAdjacentFactor_columnGram_entry,
    adjacentKraus_transportedKrausFactor,adjacentKraus_transportedKrausFactor,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  let K := adjacentKraus U
  calc
    _ = (W * (K b)ᴴ * (Wᴴ*W) * K a * Wᴴ).trace := by simp only [K,Matrix.mul_assoc]
    _ = (W * ((K b)ᴴ * K a) * Wᴴ).trace := by rw [iso,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm _ Wᴴ,← Matrix.mul_assoc Wᴴ W,iso,Matrix.one_mul]

end SymPlGH
