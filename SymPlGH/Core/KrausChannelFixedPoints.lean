module

public import SymPlGH.Core.NormalizedKrausChannel
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Fixed points of a bistochastic Kraus channel

The trace of the sum of the commutator squares is zero at a
fixed point. This gives the commutant description with both the
Kraus matrices and their adjoints.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Classical ComplexOrder

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

omit [Fintype Z] [DecidableEq I] in
private theorem trace_commutatorSquare (X K : Matrix I I ℂ) :
    ((X*K-K*X)ᴴ * (X*K-K*X)).trace =
      ((Xᴴ*X) * (K*Kᴴ)).trace - (Xᴴ * (K * (X * Kᴴ))).trace -
        ((K * (Xᴴ * Kᴴ)) * X).trace + (Xᴴ * ((Kᴴ*K) * X)).trace := by
  have first : (Kᴴ * Xᴴ * (X*K)).trace = ((Xᴴ*X) * (K*Kᴴ)).trace := by
    rw [Matrix.mul_assoc Kᴴ,Matrix.trace_mul_comm Kᴴ]
    simp only [Matrix.mul_assoc]
  have second : (Kᴴ * Xᴴ * (K*X)).trace = (Xᴴ * (K * (X * Kᴴ))).trace := by
    rw [Matrix.mul_assoc Kᴴ,Matrix.trace_mul_comm Kᴴ]
    simp only [Matrix.mul_assoc]
  have third : (Xᴴ * Kᴴ * (X*K)).trace = ((K * (Xᴴ * Kᴴ)) * X).trace := by
    rw [← Matrix.mul_assoc (Xᴴ*Kᴴ) X K,Matrix.trace_mul_comm _ K]
    simp only [Matrix.mul_assoc]
  have fourth : (Xᴴ * Kᴴ * (K*X)).trace = (Xᴴ * ((Kᴴ*K) * X)).trace := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_sub,first,second,third,fourth]
  ring

omit [DecidableEq I] in
private theorem krausFixed_adjoint
    (U : Matrix (I × I) Z ℂ) (X : Matrix I I ℂ) (mass : ℕ)
    (fixed : (∑ z, adjacentKraus U z * (X * (adjacentKraus U z)ᴴ)) = (mass : ℂ) • X) :
    (∑ z, adjacentKraus U z * (Xᴴ * (adjacentKraus U z)ᴴ)) = (mass : ℂ) • Xᴴ := by
  have h := congrArg Matrix.conjTranspose fixed
  simpa only [Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul,star_natCast,Matrix.mul_assoc] using h

private theorem commute_of_krausFixed
    (U : Matrix (I × I) Z ℂ) (X : Matrix I I ℂ) (mass : ℕ)
    (row : (∑ z, adjacentKraus U z * (adjacentKraus U z)ᴴ) = (mass : ℂ) • 1)
    (column : (∑ z, (adjacentKraus U z)ᴴ * adjacentKraus U z) = (mass : ℂ) • 1)
    (fixed : (∑ z, adjacentKraus U z * (X * (adjacentKraus U z)ᴴ)) = (mass : ℂ) • X) :
    ∀ z, Commute X (adjacentKraus U z) := by
  let K := adjacentKraus U
  have fixedStar := krausFixed_adjoint U X mass fixed
  let D (z : Z) := X * K z - K z * X
  have first : (∑ z, ((Xᴴ*X) * (K z*(K z)ᴴ)).trace) = (mass : ℂ) * (Xᴴ*X).trace := by
    rw [← Matrix.trace_sum,← Matrix.mul_sum,row,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_smul,smul_eq_mul]
  have second : (∑ z, (Xᴴ * (K z * (X * (K z)ᴴ))).trace) = (mass : ℂ) * (Xᴴ*X).trace := by
    rw [← Matrix.trace_sum,← Matrix.mul_sum,fixed,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have third : (∑ z, ((K z * (Xᴴ * (K z)ᴴ)) * X).trace) = (mass : ℂ) * (Xᴴ*X).trace := by
    rw [← Matrix.trace_sum,← Matrix.sum_mul,fixedStar,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  have fourth : (∑ z, (Xᴴ * (((K z)ᴴ*K z) * X)).trace) = (mass : ℂ) * (Xᴴ*X).trace := by
    rw [← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,column,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have zeroTrace : (∑ z, ((D z)ᴴ * D z).trace) = 0 := by
    simp only [D,trace_commutatorSquare,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      first,second,third,fourth,sub_self,zero_sub,neg_add_cancel]
  intro z
  have traceZero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => (Matrix.posSemidef_conjTranspose_mul_self (D k)).trace_nonneg)).mp
      zeroTrace z (Finset.mem_univ z)
  have gramZero := (Matrix.posSemidef_conjTranspose_mul_self (D z)).trace_eq_zero_iff.mp traceZero
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp gramZero)

omit [DecidableEq I] in
/-- Clear the positive mass in a normalized channel fixed point equation. -/
theorem krausFixed_of_normalizedFixed (U : Matrix (I × I) Z ℂ) {mass : ℕ}
    (positive : 0 < mass) (X : Matrix I I ℂ)
    (fixed : normalizedGramChannel U mass *ᵥ entries X = entries X) :
    (∑ z, adjacentKraus U z * (X * (adjacentKraus U z)ᴴ)) = (mass : ℂ) • X := by
  rw [normalizedGramChannel_kraus] at fixed
  have matrix : (mass : ℂ)⁻¹ • (∑ z, adjacentKraus U z * (X * (adjacentKraus U z)ᴴ)) = X := by
    ext i j
    exact congrFun fixed (i,j)
  have h := congrArg ((mass : ℂ) • ·) matrix
  simpa only [smul_smul,mul_inv_cancel₀ (show (mass : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr positive.ne'),
    one_smul] using h

/-- The fixed space of an exact normalized unital, trace-preserving
Kraus map is the commutant of its Kraus matrices and their mates. -/
theorem normalizedGramChannel_fixed_iff_commutes
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (row : (∑ z, adjacentKraus U z * (adjacentKraus U z)ᴴ) = (mass : ℂ) • 1)
    (column : (∑ z, (adjacentKraus U z)ᴴ * adjacentKraus U z) = (mass : ℂ) • 1)
    (X : Matrix I I ℂ) :
    normalizedGramChannel U mass *ᵥ entries X = entries X ↔
      ∀ z, Commute X (adjacentKraus U z) ∧ Commute X (adjacentKraus U z)ᴴ := by
  constructor
  · intro fixed
    have raw := krausFixed_of_normalizedFixed U positive X fixed
    have rawStar := krausFixed_adjoint U X mass raw
    intro z
    refine ⟨commute_of_krausFixed U X mass row column raw z,?_⟩
    have h := congrArg Matrix.conjTranspose
      (commute_of_krausFixed U Xᴴ mass row column rawStar z).eq.symm
    change X * (adjacentKraus U z)ᴴ = (adjacentKraus U z)ᴴ * X
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using h
  · intro commutes
    rw [normalizedGramChannel_kraus]
    have move (z : Z) : adjacentKraus U z * (X * (adjacentKraus U z)ᴴ) =
        X * (adjacentKraus U z * (adjacentKraus U z)ᴴ) := by
      rw [← Matrix.mul_assoc, (commutes z).1.eq.symm, Matrix.mul_assoc]
    simp_rw [move,← Matrix.mul_sum,row,Matrix.mul_smul,Matrix.mul_one,smul_smul,
      inv_mul_cancel₀ (show (mass : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr positive.ne'),one_smul]

/-- Fixed identities of the coefficient map and its adjoint supply
the two Kraus covariances in the fixed-space description. -/
theorem normalizedGramChannel_fixed_iff_commutes_of_identities
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (X : Matrix I I ℂ) :
    normalizedGramChannel U mass *ᵥ entries X = entries X ↔
      ∀ z, Commute X (adjacentKraus U z) ∧ Commute X (adjacentKraus U z)ᴴ := by
  have forwardRaw := krausFixed_of_normalizedFixed U positive 1 forward
  rw [normalizedGramChannel_adjoint] at backward
  have backwardRaw := krausFixed_of_normalizedFixed (adjointAdjacentFactor U) positive 1 backward
  apply normalizedGramChannel_fixed_iff_commutes U positive _ _ X
  · simpa only [Matrix.one_mul] using forwardRaw
  · simpa only [Matrix.one_mul,adjacentKraus_adjointAdjacentFactor,Matrix.conjTranspose_conjTranspose]
      using backwardRaw

end SymPlGH
