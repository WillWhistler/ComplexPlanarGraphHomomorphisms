module

public import SymPlGH.Core.ChannelReadoutProjection

/-!
# Anchored operators on projected matrix spaces

The matrix-unit coordinates use the Hilbert–Schmidt basis. A
normalized Gram channel keeps the projection at each endpoint and
sends its source anchor to its target anchor. The adjoint does the
same in reverse. These equations pass to series products.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- A nonzero orthogonal projection with its positive square root of
the trace. -/
structure ChannelProjection (I : Type*) [Fintype I] where
  matrix : Matrix I I ℂ
  hermitian : matrix.IsHermitian
  idempotent : IsIdempotentElem matrix
  scale : ℝ
  scale_pos : 0 < scale
  scale_sq : (scale : ℂ) ^ 2 = matrix.trace

namespace ChannelProjection

variable {I : Type*} [Fintype I]

/-- The projection itself, read in the matrix-unit basis. -/
def entries (P : Matrix I I ℂ) : I × I → ℂ := fun x => P x.1 x.2

/-- Hilbert–Schmidt normalization of the object projection. -/
noncomputable def anchor (P : ChannelProjection I) : I × I → ℂ :=
  (P.scale : ℂ)⁻¹ • entries P.matrix

/-- The operator (M \mapsto PMP), in the matrix-unit basis. -/
def compression (P : ChannelProjection I) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun x y => P.matrix x.1 y.1 * P.matrix y.2 x.2

/-- The scale of a channel projection is nonzero. -/
theorem scale_ne_zero (P : ChannelProjection I) : (P.scale : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr P.scale_pos.ne'

/-- A channel projection has a nonzero diagonal entry. -/
theorem exists_diagonal_ne_zero (P : ChannelProjection I) : ∃ i, P.matrix i i ≠ 0 := by
  by_contra! none
  have h : P.matrix.trace = 0 := Finset.sum_eq_zero fun i _ => none i
  rw [← P.scale_sq] at h
  exact pow_ne_zero _ P.scale_ne_zero h

/-- The compression by a channel projection `P` applied to the entries of `N` gives the entries of
    `P N P`. -/
theorem compression_mulVec (P : ChannelProjection I) (N : Matrix I I ℂ) :
    P.compression *ᵥ entries N = entries (P.matrix * N * P.matrix) := by
  funext ⟨i,j⟩
  simp only [compression, entries, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b a =>
    P.matrix i a * N a b * P.matrix b j)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The compression is Hermitian. -/
theorem compression_hermitian (P : ChannelProjection I) : P.compression.IsHermitian := by
  have flip (i j : I) : star (P.matrix j i) = P.matrix i j :=
    congrArg (fun A : Matrix I I ℂ => A i j) P.hermitian
  ext i j
  simp only [compression, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, flip, mul_comm]

/-- The compression is idempotent. -/
theorem compression_idempotent (P : ChannelProjection I) : IsIdempotentElem P.compression := by
  apply Matrix.mulVec_injective
  funext v
  let N := Matrix.of fun i j => v (i,j)
  change (P.compression * P.compression) *ᵥ entries N = P.compression *ᵥ entries N
  rw [← Matrix.mulVec_mulVec, compression_mulVec, compression_mulVec]
  congr 1
  calc
    _ = (P.matrix * P.matrix) * N * (P.matrix * P.matrix) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [P.idempotent.eq]

/-- The compression fixes the anchor. -/
theorem compression_anchor (P : ChannelProjection I) : P.compression *ᵥ P.anchor = P.anchor := by
  rw [anchor, Matrix.mulVec_smul, compression_mulVec, P.idempotent.eq, P.idempotent.eq]

end ChannelProjection

/-- The identities preserved by the generators, adjoints, and
composites of the projected channel category. -/
structure ChannelAnchorLaws (P : ChannelProjection X) (Q : ChannelProjection Y)
    (T : Matrix (Y × Y) (X × X) ℂ) : Prop where
  source : T * P.compression = T
  target : Q.compression * T = T
  forward : T *ᵥ P.anchor = Q.anchor
  backward : Tᴴ *ᵥ Q.anchor = P.anchor

namespace ChannelAnchorLaws

omit [DecidableEq X] in
/-- The compression by a channel projection satisfies the anchor laws from the projection to
    itself. -/
theorem compression (P : ChannelProjection X) : ChannelAnchorLaws P P P.compression := by
  have adjoint : P.compressionᴴ = P.compression := P.compression_hermitian
  refine ⟨P.compression_idempotent.eq, P.compression_idempotent.eq,
    P.compression_anchor, ?_⟩
  rw [adjoint, P.compression_anchor]

variable {P : ChannelProjection X} {Q : ChannelProjection Y}
variable {T : Matrix (Y × Y) (X × X) ℂ}

omit [DecidableEq X] [DecidableEq Y] in
/-- The adjoint of an anchored operator is anchored in the reverse direction. -/
theorem adjoint (h : ChannelAnchorLaws P Q T) : ChannelAnchorLaws Q P Tᴴ := by
  have hp : P.compressionᴴ = P.compression := P.compression_hermitian
  have hq : Q.compressionᴴ = Q.compression := Q.compression_hermitian
  refine ⟨?_,?_,h.backward,?_⟩
  · simpa only [Matrix.conjTranspose_mul, hq] using congrArg Matrix.conjTranspose h.target
  · simpa only [Matrix.conjTranspose_mul, hp] using congrArg Matrix.conjTranspose h.source
  · simpa only [Matrix.conjTranspose_conjTranspose] using h.forward

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
/-- The composite of two anchored operators is anchored. -/
theorem comp (h : ChannelAnchorLaws P Q T) {R : ChannelProjection Z}
    {U : Matrix (Z × Z) (Y × Y) ℂ} (g : ChannelAnchorLaws Q R U) :
    ChannelAnchorLaws P R (U * T) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Matrix.mul_assoc, h.source]
  · rw [← Matrix.mul_assoc, g.target]
  · rw [← Matrix.mulVec_mulVec, h.forward, g.forward]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, g.backward, h.backward]

/-- The compression sends the identity to the matrix of the projection. -/
theorem compression_one (P : ChannelProjection X) :
    P.compression *ᵥ ChannelProjection.entries (1 : Matrix X X ℂ) =
      ChannelProjection.entries P.matrix := by
  rw [P.compression_mulVec, Matrix.mul_one, P.idempotent.eq]

omit [DecidableEq X] [DecidableEq Y] in
/-- The adjoint transfer sends one projection to a scalar multiple of the other. -/
theorem backward_projection_eq (h : ChannelAnchorLaws P Q T) :
    Tᴴ *ᵥ ChannelProjection.entries Q.matrix =
      ((P.scale : ℂ)⁻¹ * (Q.scale : ℂ)) • ChannelProjection.entries P.matrix := by
  have equation := congrArg (fun u : X × X → ℂ => (Q.scale : ℂ) • u) h.backward
  simpa only [ChannelProjection.anchor, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ Q.scale_ne_zero, one_smul, mul_comm (Q.scale : ℂ)] using equation

omit [DecidableEq X] in
/-- The adjoint transfer sends the identity to a scalar multiple of the projection. -/
theorem adjoint_identity (h : ChannelAnchorLaws P Q T) :
    Tᴴ *ᵥ ChannelProjection.entries (1 : Matrix Y Y ℂ) =
      ((P.scale : ℂ)⁻¹ * (Q.scale : ℂ)) • ChannelProjection.entries P.matrix := by
  rw [← h.backward_projection_eq, ← compression_one Q]
  rw [Matrix.mulVec_mulVec, h.adjoint.source]

/-- At an endomorphism, a row of the reported diagonal readout sums
to the corresponding diagonal entry of the object projection. -/
theorem diagonalReadout_row (A : Matrix (X × X) (X × X) ℂ)
    (h : ChannelAnchorLaws P P A) (x : X) :
    ∑ y, channelDiagonalReadout A x y = P.matrix x x := by
  have eq := h.adjoint_identity
  rw [inv_mul_cancel₀ P.scale_ne_zero, one_smul] at eq
  have real : star (P.matrix x x) = P.matrix x x :=
    congrArg (fun M : Matrix X X ℂ => M x x) P.hermitian
  have read : ∑ y, star (A (y,y) (x,x)) = P.matrix x x := by
    have entry := congrFun eq (x,x)
    simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      ChannelProjection.entries, Fintype.sum_prod_type, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using entry
  simpa only [star_sum, star_star, channelDiagonalReadout, Matrix.of_apply, real]
    using congrArg star read

end ChannelAnchorLaws
end SymPlGH
