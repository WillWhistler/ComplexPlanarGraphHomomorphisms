module

public import SymPlGH.Problem.Ordinary.OrdinaryUnitaryHostChannel
public import SymPlGH.Core.SupportedAdjacentChoi

/-!
# Host channels through occupied isometries

The contraction removes the two ancillary inclusions. The
remaining real host chart is unchanged, and the normalized
channel uses the occupied ancillary dimension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open Matrix
open scoped Matrix Classical Kronecker

variable {A B I Z : Type} [Fintype I] [Fintype Z]

private theorem unitaryHostKraus_supported (J : Matrix A I ℂ) (K : Matrix B Z ℂ)
    (T : Matrix (I × Z) (I × Z) ℂ) :
    unitaryHostKraus ((J ⊗ₖ K) * T * (J ⊗ₖ K)ᴴ) =
      (J.map (starRingEnd ℂ) ⊗ₖ J) * unitaryHostKraus T * (Kᵀ ⊗ₖ Kᴴ) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  change ((J ⊗ₖ K) * T * (J ⊗ₖ K)ᴴ) (y,a) (x,b) = _
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [← Fintype.sum_prod_type (fun p : (I × Z) × (I × Z) =>
      ((J ⊗ₖ K) (y,a) p.2 * T p.2 p.1) * (J ⊗ₖ K)ᴴ p.1 (x,b)),
    ← Fintype.sum_prod_type (fun p : (Z × Z) × (I × I) =>
      ((J.map (starRingEnd ℂ) ⊗ₖ J) (x,y) p.2 * unitaryHostKraus T p.2 p.1) *
        (Kᵀ ⊗ₖ Kᴴ) p.1 (a,b))]
  let shuffle : ((I × Z) × (I × Z)) ≃ (Z × Z) × (I × I) :=
    ⟨fun p => ((p.2.2,p.1.2),(p.1.1,p.2.1)),
      fun p => ((p.2.1,p.1.2),(p.2.2,p.1.1)),fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv shuffle
  rintro ⟨⟨i,v⟩,⟨j,u⟩⟩
  change ((J y j * K a u) * T (j,u) (i,v)) * star (J x i * K b v) =
    ((star (J x i) * J y j) * T (j,u) (i,v)) * (K a u * star (K b v))
  rw [star_mul]
  ring

variable [Fintype B]

/-- Before normalization, the two included ancillary charts
contract to the identity on their occupied coordinates. -/
theorem unitaryHostChannel_supported [Nonempty B] [Nonempty Z]
    (J : Matrix A I ℂ) (K : Matrix B Z ℂ)
    (real : ∀ a i, star (J a i) = J a i) (iso : Kᴴ * K = 1)
    (T : Matrix (I × Z) (I × Z) ℂ) :
    (Fintype.card B : ℂ) • unitaryHostChannel ((J ⊗ₖ K) * T * (J ⊗ₖ K)ᴴ) =
      (Fintype.card Z : ℂ) • ((J ⊗ₖ J) * unitaryHostChannel T * (J ⊗ₖ J)ᴴ) := by
  have jReal : J.map (starRingEnd ℂ) = J := Matrix.ext real
  have kIso : Kᵀ * (Kᵀ)ᴴ = 1 := by
    change Kᵀ * (Kᴴ)ᵀ = 1
    rw [← Matrix.transpose_mul,iso,Matrix.transpose_one]
  have returnIso : (Kᵀ ⊗ₖ Kᴴ) * (Kᵀ ⊗ₖ Kᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,kIso,
      Matrix.conjTranspose_conjTranspose,iso,Matrix.one_kronecker_one]
  let U := unitaryHostKraus T
  let W := J ⊗ₖ J
  let V := Kᵀ ⊗ₖ Kᴴ
  have gram : (W * U * V) * (W * U * V)ᴴ = W * (U * Uᴴ) * Wᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc (W * U) V,
      ← Matrix.mul_assoc V Vᴴ,returnIso,Matrix.one_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold unitaryHostChannel normalizedGramChannel
  rw [unitaryHostKraus_supported,jReal,show (W*U*V) * (W*U*V)ᴴ = _ from gram,
    adjacentChoiOperator_realPairChart J real,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := B))),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Z))),one_smul]

end SymPlGH
