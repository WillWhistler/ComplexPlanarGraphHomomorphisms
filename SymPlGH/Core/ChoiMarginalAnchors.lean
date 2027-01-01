module

public import SymPlGH.Core.AdjacentGramChoi

/-!
# Anchors of a normalized Gram Choi map

The identity is sent to the opposite marginal. Transpose and
conjugation exchange the two marginals for the adjoint map.
Normalizing by the square roots of the marginal ranks preserves the
corresponding unit anchors in both directions.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexConjugate

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The Gram factor for the adjoint Choi map exchanges the two
boundary indices and conjugates the entries. -/
def adjointAdjacentFactor (U : Matrix (X × Y) Z ℂ) : Matrix (Y × X) Z ℂ :=
  Matrix.of fun p z => conj (U (p.2,p.1) z)

omit [Fintype X] [Fintype Y] in
/-- The adjoint of the adjacent Choi operator of a Gram matrix is the Choi operator of the Gram
    matrix of the adjoint factor. -/
theorem adjacentChoiOperator_gram_adjoint (U : Matrix (X × Y) Z ℂ) :
    (adjacentChoiOperator (U * Uᴴ))ᴴ =
      adjacentChoiOperator (adjointAdjacentFactor U * (adjointAdjacentFactor U)ᴴ) := by
  ext i j
  simp only [adjacentChoiOperator, adjointAdjacentFactor, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.mul_apply, starRingEnd_apply, star_sum, star_mul,
    star_star, mul_comm]

omit [Fintype Y] in
private theorem adjacentLeftGram_adjoint (U : Matrix (X × Y) Z ℂ) :
    adjacentLeftFactor (adjointAdjacentFactor U) *
      (adjacentLeftFactor (adjointAdjacentFactor U))ᴴ =
      (adjacentRightFactor U * (adjacentRightFactor U)ᴴ)ᵀ := by
  ext i j
  simp only [adjointAdjacentFactor, adjacentLeftFactor, adjacentRightFactor, Matrix.mul_apply,
    Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, starRingEnd_apply,
    star_star, mul_comm]

omit [Fintype X] in
private theorem adjacentRightGram_adjoint (U : Matrix (X × Y) Z ℂ) :
    adjacentRightFactor (adjointAdjacentFactor U) *
      (adjacentRightFactor (adjointAdjacentFactor U))ᴴ =
      (adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ)ᵀ := by
  ext i j
  simp only [adjointAdjacentFactor, adjacentLeftFactor, adjacentRightFactor, Matrix.mul_apply,
    Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, starRingEnd_apply,
    star_star, mul_comm]

omit [Fintype Y] in
/-- The identity input of the Gram channel gives its target marginal. -/
theorem applyAdjacentChoi_gram_one [DecidableEq X] (U : Matrix (X × Y) Z ℂ) :
    applyAdjacentChoi (U * Uᴴ) 1 =
      adjacentRightFactor U * (adjacentRightFactor U)ᴴ := by
  rw [applyAdjacentChoi_gram_eq_kraus_sum]
  ext y y'
  simp only [Matrix.one_mul, Matrix.sum_apply, Matrix.mul_apply, adjacentKraus,
    adjacentRightFactor, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype Y] in
private theorem applyAdjacentChoi_input_smul (R : Matrix (X × Y) (X × Y) ℂ)
    (c : ℂ) (A : Matrix X X ℂ) :
    applyAdjacentChoi R (c • A) = c • applyAdjacentChoi R A := by
  ext i j
  change (adjacentChoiOperator R *ᵥ (c • fun p => A p.1 p.2)) (i,j) =
    c * (adjacentChoiOperator R *ᵥ fun p => A p.1 p.2) (i,j)
  rw [Matrix.mulVec_smul]
  rfl

private theorem applyAdjacentChoi_gram_sourceProjection
    [DecidableEq X] [DecidableEq Y] (U : Matrix (X × Y) Z ℂ)
    (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ)
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (ip : IsIdempotentElem P) (iq : IsIdempotentElem Q) (a b : ℂ)
    (left : adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ = a • P)
    (right : adjacentRightFactor U * (adjacentRightFactor U)ᴴ = b • Q) :
    applyAdjacentChoi (U * Uᴴ) Pᵀ = b • Q := by
  have idem : Pᵀ * Pᵀ = Pᵀ := by
    rw [← Matrix.transpose_mul, ip.eq]
  have h := (applyAdjacentChoi_gram_compressions U P 1 Q hp hq ip iq a b left right).1
  rw [Matrix.mul_one, idem, applyAdjacentChoi_gram_one, right] at h
  exact h

/-- Exact anchors of the normalized Choi map and its Gram-factor
adjoint, given the positive square roots of both ranks. -/
theorem scaledGramChoi_anchors
    [DecidableEq X] [DecidableEq Y] (U : Matrix (X × Y) Z ℂ)
    (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ)
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (ip : IsIdempotentElem P) (iq : IsIdempotentElem Q)
    (a b : ℝ) (apos : 0 < a) (bpos : 0 < b)
    (left : adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ =
      ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) • P)
    (right : adjacentRightFactor U * (adjacentRightFactor U)ᴴ =
      ((b : ℂ)⁻¹ * (b : ℂ)⁻¹) • Q) :
    (((a : ℂ) * (b : ℂ)) • applyAdjacentChoi (U * Uᴴ) ((a : ℂ)⁻¹ • Pᵀ) = (b : ℂ)⁻¹ • Q) ∧
      (((a : ℂ) * (b : ℂ)) • applyAdjacentChoi
        (adjointAdjacentFactor U * (adjointAdjacentFactor U)ᴴ) ((b : ℂ)⁻¹ • Q) =
        (a : ℂ)⁻¹ • Pᵀ) := by
  have an : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr apos.ne'
  have bn : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr bpos.ne'
  have forward := applyAdjacentChoi_gram_sourceProjection U P Q hp hq ip iq _ _ left right
  have ip' : IsIdempotentElem Pᵀ := by
    change Pᵀ * Pᵀ = Pᵀ
    rw [← Matrix.transpose_mul, ip.eq]
  have iq' : IsIdempotentElem Qᵀ := by
    change Qᵀ * Qᵀ = Qᵀ
    rw [← Matrix.transpose_mul, iq.eq]
  have leftAdj : adjacentLeftFactor (adjointAdjacentFactor U) *
      (adjacentLeftFactor (adjointAdjacentFactor U))ᴴ =
      ((b : ℂ)⁻¹ * (b : ℂ)⁻¹) • Qᵀ := by
    rw [adjacentLeftGram_adjoint, right, Matrix.transpose_smul]
  have rightAdj : adjacentRightFactor (adjointAdjacentFactor U) *
      (adjacentRightFactor (adjointAdjacentFactor U))ᴴ =
      ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) • Pᵀ := by
    rw [adjacentRightGram_adjoint, left, Matrix.transpose_smul]
  have backward := applyAdjacentChoi_gram_sourceProjection (adjointAdjacentFactor U) Qᵀ Pᵀ
    hq.transpose hp.transpose iq' ip' _ _ leftAdj rightAdj
  rw [Matrix.transpose_transpose] at backward
  constructor
  · rw [applyAdjacentChoi_input_smul, forward, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [applyAdjacentChoi_input_smul, backward, smul_smul, smul_smul]
    congr 1
    field_simp

end SymPlGH
