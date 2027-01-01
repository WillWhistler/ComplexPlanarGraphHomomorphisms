module

public import SymPlGH.Core.AlgebraicHermitianNormalization
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization

/-!
# Algebraic orthonormal coordinates of a Hermitian projection

A rank factorization over the coefficient field gives a finite
basis of the projected carrier. Its algebraic Gram normalization
does not change the range. Thus the support isometry and both
projection equations hold in exact coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {K X : Type*} [Field K] [IsAlgClosed K] [Fintype X] [DecidableEq X]

/-- The exact projection admits an orthonormal column array over the
algebraically closed coefficient field, with the original complex read
as its range projection. -/
theorem exists_algebraicHermitianProjectionCoordinates
    (P : Matrix X X K) (embed : K →+* ℂ) (conjugate : K →+* K)
    (readConj : ∀ z, embed (conjugate z) = star (embed z))
    (idem : P*P=P) (self : (P.map embed)ᴴ = P.map embed) :
    ∃ E : Matrix X (Fin P.rank) K,
      (E.map embed)ᴴ * E.map embed = 1 ∧ E.map embed * (E.map embed)ᴴ = P.map embed := by
  obtain ⟨A,B,prod,sectionLaw⟩ := SymPlGH.Core.matrixIdempotent_rank_factorization P idem
  have unitMap : (B.map embed) * (A.map embed) = 1 := by
    rw [← Matrix.map_mul,sectionLaw]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have injective : Function.Injective (A.map embed).mulVec := by
    intro x y eq
    have compose := congrArg (B.map embed).mulVec eq
    simpa only [Matrix.mulVec_mulVec,unitMap,Matrix.one_mulVec] using compose
  obtain ⟨T,iso⟩ := exists_algebraicOrthonormalColumns A embed conjugate readConj injective
  let E := A * (T : Matrix (Fin P.rank) (Fin P.rank) K)
  let R := ((↑T⁻¹ : Matrix (Fin P.rank) (Fin P.rank) K) * B)
  have prodE : E * R = P := by
    unfold E R
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (↑T : Matrix (Fin P.rank) (Fin P.rank) K),← Units.val_mul,
      mul_inv_cancel,Units.val_one,Matrix.one_mul,prod]
  have retract : R*E=1 := by
    unfold R E
    rw [Matrix.mul_assoc,← Matrix.mul_assoc B,sectionLaw,Matrix.one_mul,
      ← Units.val_mul,inv_mul_cancel,Units.val_one]
  let W := E.map embed
  let V := R.map embed
  let Q := P.map embed
  have exactProd : W*V=Q := by rw [← show (E*R).map embed = W*V from Matrix.map_mul,prodE]
  have exactRetract : V*W=1 := by
    rw [← show (R*E).map embed = V*W from Matrix.map_mul,retract]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have keep : Q*W=W := by rw [← exactProd,Matrix.mul_assoc,exactRetract,Matrix.mul_one]
  have keepAdjoint : Wᴴ*Q=Wᴴ := by
    simpa only [Matrix.conjTranspose_mul,show Qᴴ=Q from self] using
      congrArg Matrix.conjTranspose keep
  refine ⟨E,iso,?_⟩
  change W*Wᴴ=Q
  calc
    _ = (W*Wᴴ)*Q := by rw [Matrix.mul_assoc,keepAdjoint]
    _ = W * ((Wᴴ*W)*V) := by rw [← exactProd]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [show Wᴴ*W=1 from iso,Matrix.one_mul,exactProd]

end SymPlGH.CopyPartition
