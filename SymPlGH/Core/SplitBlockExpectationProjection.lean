module

public import SymPlGH.Core.SplitBlockKrausChannel

/-!
# The split-block conditional expectation

The block partial trace is a Hermitian idempotent. Its fixed
operators are exactly the block matrices acting on the defining
factor and as the identity on each multiplicity factor.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
private theorem normalizedSecondPartialTrace_kronecker_one (Y : Matrix I I ℂ)
    (nonempty : Fintype.card J ≠ 0) :
    normalizedSecondPartialTrace (Y ⊗ₖ (1 : Matrix J J ℂ)) = Y ⊗ₖ (1 : Matrix J J ℂ) := by
  have live : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr nonempty
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [normalizedSecondPartialTrace,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,
    Matrix.of_apply,Matrix.one_apply_eq,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ live,one_mul]

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

omit [Fintype A] in
/-- The expectation's range, in displayed split coordinates. -/
theorem splitBlockExpectation_fixed_iff (m_pos : ∀ a, 0 < m a)
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    splitBlockExpectation d m Y = Y ↔
      ∃ B : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ, Y =
        Matrix.blockDiagonal' (fun a => B a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) := by
  constructor
  · intro same
    let B (a : A) := (m a : ℂ)⁻¹ • Matrix.of
      (fun i j : Fin (d a) => ∑ z : Fin (m a), Y ⟨a,i,z⟩ ⟨a,j,z⟩)
    refine ⟨B,same.symm.trans ?_⟩
    simp only [splitBlockExpectation,normalizedSecondPartialTrace,B,
      Matrix.blockDiag'_apply,Fintype.card_fin,Matrix.smul_kronecker]
  · rintro ⟨B,rfl⟩
    unfold splitBlockExpectation
    congr 1
    funext a
    have pullback : (Matrix.blockDiagonal'
        (fun a => B a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ))).blockDiag' a = B a ⊗ₖ 1 := by
      ext i j
      rw [Matrix.blockDiag'_apply,Matrix.blockDiagonal'_apply_eq]
    rw [pullback,normalizedSecondPartialTrace_kronecker_one _ (by simpa using (m_pos a).ne')]

omit [Fintype A] in
private theorem splitBlockKrausMatrix_adjoint (z : SplitBlockKrausLabels m) :
    (splitBlockKrausMatrix d m z)ᴴ = splitBlockKrausMatrix d m ⟨z.1,z.2.swap⟩ := by
  unfold splitBlockKrausMatrix
  rw [Matrix.conjTranspose_smul,star_inv₀,
    show star (Real.sqrt (m z.1 : ℝ) : ℂ) = _ from Complex.conj_ofReal _,
    splitBlockKrausUnit_adjoint]

/-- The labels of every adjoint Kraus matrix are those of the
original family, with its two multiplicity indices exchanged. -/
theorem splitBlockKrausChannel_hermitian :
    (normalizedGramChannel (splitBlockKrausFactor d m) 1).IsHermitian := by
  let U := splitBlockKrausFactor d m
  let rev : SplitBlockKrausLabels m ≃ SplitBlockKrausLabels m :=
    Equiv.sigmaCongrRight fun a => Equiv.prodComm (Fin (m a)) (Fin (m a))
  change (normalizedGramChannel U 1)ᴴ = normalizedGramChannel U 1
  rw [normalizedGramChannel_adjoint]
  apply Matrix.mulVec_injective
  funext w
  let X : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ := Matrix.of fun i j => w (i,j)
  change normalizedGramChannel (adjointAdjacentFactor U) 1 *ᵥ entries X =
    normalizedGramChannel U 1 *ᵥ entries X
  rw [normalizedGramChannel_kraus,normalizedGramChannel_kraus]
  refine congrArg (fun S : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
    entries (((1 : ℕ) : ℂ)⁻¹ • S)) ?_
  exact Fintype.sum_equiv rev _ _ (fun z => by
    rw [adjacentKraus_adjointAdjacentFactor]
    change (splitBlockKrausMatrix d m z)ᴴ * (X * ((splitBlockKrausMatrix d m z)ᴴ)ᴴ) =
      splitBlockKrausMatrix d m (rev z) * (X * (splitBlockKrausMatrix d m (rev z))ᴴ)
    rw [splitBlockKrausMatrix_adjoint]
    rfl)

/-- Projecting the same defining block matrices twice is the
same as projecting once. -/
theorem splitBlockKrausChannel_idempotent (m_pos : ∀ a, 0 < m a) :
    IsIdempotentElem (normalizedGramChannel (splitBlockKrausFactor d m) 1) := by
  let U := splitBlockKrausFactor d m
  let C := SplitBlockCarrier d m
  let T := normalizedGramChannel U 1
  change T*T = T
  apply Matrix.mulVec_injective
  funext w
  rw [← Matrix.mulVec_mulVec]
  let X : Matrix C C ℂ := Matrix.of fun i j => w (i,j)
  let Y := applyNormalizedGramChannel U 1 X
  have read : (T *ᵥ w) = entries Y := rfl
  rw [read]
  have acts : applyNormalizedGramChannel U 1 Y = Y := by
    rw [apply_splitBlockKrausFactor]
    apply (splitBlockExpectation_fixed_iff d m m_pos _).mpr
    refine ⟨(fun a => (m a : ℂ)⁻¹ • Matrix.of (fun i j : Fin (d a) =>
      ∑ z : Fin (m a), X ⟨a,i,z⟩ ⟨a,j,z⟩)),?_⟩
    change applyNormalizedGramChannel U 1 X = _
    simp only [U,apply_splitBlockKrausFactor,splitBlockExpectation,normalizedSecondPartialTrace,
      Matrix.blockDiag'_apply,Fintype.card_fin,Matrix.smul_kronecker]
  exact congrArg entries acts

end SymPlGH
