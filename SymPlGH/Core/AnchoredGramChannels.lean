module

public import SymPlGH.Core.ChannelAnchoredOperator
public import SymPlGH.Core.ChoiMarginalAnchors

/-!
# Exact anchors for Gram channels

The adjacent Gram generators satisfy the channel laws. The
transpose on the source projection comes from the placement of
the two input indices in the Choi tensor.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix

namespace ChannelProjection

variable {I : Type*} [Fintype I]

/-- The conjugate object of a Hermitian projection. -/
def transpose (P : ChannelProjection I) : ChannelProjection I where
  matrix := P.matrixᵀ
  hermitian := P.hermitian.transpose
  idempotent := by
    change P.matrixᵀ * P.matrixᵀ = P.matrixᵀ
    rw [← Matrix.transpose_mul, P.idempotent.eq]
  scale := P.scale
  scale_pos := P.scale_pos
  scale_sq := by rw [Matrix.trace_transpose, P.scale_sq]

end ChannelProjection

open ChannelProjection (entries)

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem entries_applyAdjacentChoi (R : Matrix (X × Y) (X × Y) ℂ) (N : Matrix X X ℂ) :
    entries (applyAdjacentChoi R N) = adjacentChoiOperator R *ᵥ entries N := by
  funext p
  rcases p with ⟨x,y⟩
  rfl

private theorem entries_smul {I : Type*} (c : ℂ) (N : Matrix I I ℂ) :
    entries (c • N) = c • entries N := rfl

/-- The normalization of the Choi operator preserves the two
projected spaces and both unit anchors. The Gram factor has
trace-one marginals proportional to the supplied projections. -/
theorem scaledGramChoi_anchorLaws
    (U : Matrix (X × Y) Z ℂ) (P : ChannelProjection X) (Q : ChannelProjection Y)
    (left : adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ =
      ((P.scale : ℂ)⁻¹ * (P.scale : ℂ)⁻¹) • P.matrix)
    (right : adjacentRightFactor U * (adjacentRightFactor U)ᴴ =
      ((Q.scale : ℂ)⁻¹ * (Q.scale : ℂ)⁻¹) • Q.matrix) :
    ChannelAnchorLaws P.transpose Q
      (((P.scale : ℂ) * (Q.scale : ℂ)) • adjacentChoiOperator (U * Uᴴ)) := by
  let R := U * Uᴴ
  let scalar : ℂ := (P.scale : ℂ) * (Q.scale : ℂ)
  have laws (N : Matrix X X ℂ) :
      applyAdjacentChoi R (P.matrixᵀ * N * P.matrixᵀ) = applyAdjacentChoi R N ∧
        Q.matrix * applyAdjacentChoi R N * Q.matrix = applyAdjacentChoi R N :=
    applyAdjacentChoi_gram_compressions U P.matrix N Q.matrix P.hermitian Q.hermitian
      P.idempotent Q.idempotent _ _ left right
  refine ⟨?_,?_,?_,?_⟩
  · apply Matrix.mulVec_injective
    funext v
    let N : Matrix X X ℂ := Matrix.of (fun i j => v (i,j))
    change ((scalar • adjacentChoiOperator R) * P.transpose.compression) *ᵥ entries N =
      (scalar • adjacentChoiOperator R) *ᵥ entries N
    rw [← Matrix.mulVec_mulVec, ChannelProjection.compression_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, ← entries_applyAdjacentChoi, ← entries_applyAdjacentChoi]
    exact congrArg (fun A => scalar • entries A) (laws N).1
  · apply Matrix.mulVec_injective
    funext v
    let N : Matrix X X ℂ := Matrix.of (fun i j => v (i,j))
    change (Q.compression * (scalar • adjacentChoiOperator R)) *ᵥ entries N =
      (scalar • adjacentChoiOperator R) *ᵥ entries N
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, ← entries_applyAdjacentChoi,
      ChannelProjection.compression_mulVec]
    exact congrArg (fun A => scalar • entries A) (laws N).2
  · have a := (scaledGramChoi_anchors U P.matrix Q.matrix P.hermitian Q.hermitian
      P.idempotent Q.idempotent P.scale Q.scale P.scale_pos Q.scale_pos left right).1
    have h := congrArg entries a
    simpa only [entries_smul, entries_applyAdjacentChoi, ChannelProjection.anchor,
      ChannelProjection.transpose, Matrix.smul_mulVec] using h
  · have a := (scaledGramChoi_anchors U P.matrix Q.matrix P.hermitian Q.hermitian
      P.idempotent Q.idempotent P.scale Q.scale P.scale_pos Q.scale_pos left right).2
    have h := congrArg entries a
    simp only [Matrix.conjTranspose_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
      adjacentChoiOperator_gram_adjoint, Matrix.smul_mulVec, mul_comm (Q.scale : ℂ)]
    simpa only [entries_smul, entries_applyAdjacentChoi, ChannelProjection.anchor,
      ChannelProjection.transpose] using h

end SymPlGH
