module

public import SymPlGH.Paper.Section15PiecesChartStringFactor
public import SymPlGH.Paper.Section15PiecesDual1572

/-!
# Decomposing an operator on a string into operators on the tail

Pass the numbering through the first wire and take matrix blocks in
that wire. Each block retains the support and commutation laws on the
tail. Conjugating the matrix-unit expansion back gives the decomposition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem string_block_expansion {Y V : Type} [Fintype Y] [DecidableEq Y]
    (M : Matrix (Y × V) (Y × V) ℂ) :
    M = ∑ y, ∑ y', Matrix.single y y' (1 : ℂ) ⊗ₖ blockR M y y' := by
  ext ⟨y, i⟩ ⟨y', j⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply, blockR,
    Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
  simp

variable {Λ Y T : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T]

/-- An operator supported on the carried tail and commuting with its right
actions splits into matrix units on the first wire and operators on the
tail with the same support and commutation laws. -/
theorem chart_string_decompose (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : cᴴ * c = 1 ∧ c * cᴴ = 1)
    (S : Matrix (Λ × T) (Λ × T) ℂ) (R : (Λ → ℂ) → Matrix (Λ × T) (Λ × T) ℂ)
    (X : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ)
    (h1 : afterD c S * X = X) (h2 : X * afterD c S = X)
    (hr : ∀ z, X * afterD c (R z) = afterD c (R z) * X) :
    ∃ K : Y → Y → Matrix (Λ × T) (Λ × T) ℂ,
      (∀ y y', S * K y y' = K y y' ∧ K y y' * S = K y y' ∧
        ∀ z, K y y' * R z = R z * K y y') ∧
      X = ∑ y, ∑ y', chartStringBlock c (Matrix.single y y' 1) (K y y') := by
  let U := c ⊗ₖ (1 : Matrix T T ℂ)
  let V := cᴴ ⊗ₖ (1 : Matrix T T ℂ)
  have hu : U * V = 1 := by
    unfold U V
    rw [← Matrix.mul_kronecker_mul, hc.2, Matrix.one_mul, Matrix.one_kronecker_one]
  have hv : V * U = 1 := by
    unfold U V
    rw [← Matrix.mul_kronecker_mul, hc.1, Matrix.one_mul, Matrix.one_kronecker_one]
  let e := Equiv.prodAssoc Y Λ T
  let Φ := fun N : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ => (U * N * V).submatrix e.symm e.symm
  let Ψ := fun N : Matrix (Y × (Λ × T)) (Y × (Λ × T)) ℂ => V * N.submatrix e e * U
  have hin (N) : Φ (Ψ N) = N := by
    dsimp only [Φ, Ψ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu,
      Matrix.mul_one, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hout (N) : Ψ (Φ N) = N := by
    dsimp only [Φ, Ψ]
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_assoc, hv, Matrix.mul_one]
  have hm (N N') : Φ (N * N') = Φ N * Φ N' := by
    dsimp only [Φ]
    rw [Matrix.submatrix_mul_equiv]
    refine congrArg (fun K : Matrix ((Y × Λ) × T) ((Y × Λ) × T) ℂ => K.submatrix e.symm e.symm) ?_
    calc
      _ = U * N * (V * U) * N' * V := by rw [hv, Matrix.mul_one, Matrix.mul_assoc U N N']
      _ = _ := by simp only [Matrix.mul_assoc]
  have hS : Φ (afterD c S) = (1 : Matrix Y Y ℂ) ⊗ₖ S := hin _
  have hR (z) : Φ (afterD c (R z)) = (1 : Matrix Y Y ℂ) ⊗ₖ R z := hin _
  have hs1 := congrArg Φ h1
  have hs2 := congrArg Φ h2
  rw [hm, hS] at hs1 hs2
  refine ⟨blockR (Φ X), fun y y' => ?_, ?_⟩
  · refine ⟨?_, ?_, fun z => ?_⟩
    · rw [← blockR_one_kron_mul, hs1]
    · rw [← blockR_mul_one_kron, hs2]
    · have hz := congrArg Φ (hr z)
      rw [hm, hm, hR] at hz
      rw [← blockR_mul_one_kron, hz, blockR_one_kron_mul]
  · exact (hout X).symm.trans ((congrArg Ψ (string_block_expansion (Φ X))).trans (by
      simp only [Ψ, submatrix_sum', Matrix.mul_sum, Matrix.sum_mul]
      rfl))

end SymPlGH.Paper.Section15Steps
