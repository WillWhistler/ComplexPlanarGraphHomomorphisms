module

public import SymPlGH.Paper.Section15PiecesChartStepSingle

/-!
# The two split actions commute with the closed Gram
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder


variable {U H Y J : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

omit [DecidableEq U] in
/-- A self-adjoint action intertwined by the open chart commutes with the closed Gram. -/
theorem chart_summand_gram_one
    (G : Matrix (U × Y) (U × Y) ℂ) (X : Matrix J J ℂ) (F : Matrix (U × Y) (U × Y) ℂ)
    (T : Matrix (U × Y) (J × Y) ℂ)
    (hX : T * (X ⊗ₖ (1 : Matrix Y Y ℂ)) = F * T) (hhX : Xᴴ = X)
    (hF : Fᴴ = F) (hgc : G * F = F * G) :
    ptrR (Tᴴ * G * T) * X = X * ptrR (Tᴴ * G * T) := by
  have h := congrArg Matrix.conjTranspose hX
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hhX, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, hF] at h
  rw [← ptrR_mul_kron_one, ← ptrR_kron_one_mul, Matrix.mul_assoc _ T, hX,
    Matrix.mul_assoc Tᴴ G, ← Matrix.mul_assoc G, hgc, ← Matrix.mul_assoc Tᴴ (F * G), ← Matrix.mul_assoc Tᴴ F,
    ← h, Matrix.mul_assoc _ Tᴴ, Matrix.mul_assoc _ (Tᴴ * G)]

/-- Conjugate the Gram into the split basis and apply each intertwiner separately.
The splitting only needs to be isometric. -/
theorem chart_summand_gram_split
    (B : Matrix Y (H × Y) ℂ) (G : Matrix (U × Y) (U × Y) ℂ)
    (W : Matrix J (U × H) ℂ) (X X' : Matrix J J ℂ)
    (F F' : Matrix (U × Y) (U × Y) ℂ) (T : Matrix (U × Y) (J × Y) ℂ)
    (hw : Wᴴ * W = 1) (hT : chartActBeside U B * (Wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = T)
    (hX : T * (X ⊗ₖ (1 : Matrix Y Y ℂ)) = F * T) (hX' : T * (X' ⊗ₖ (1 : Matrix Y Y ℂ)) = F' * T)
    (hhX : Xᴴ = X) (hhX' : X'ᴴ = X') (hF : Fᴴ = F) (hF' : F'ᴴ = F')
    (hgc : G * F = F * G) (hgc' : G * F' = F' * G) :
    chartClosedGram B G * (Wᴴ * (X * X') * W) = (Wᴴ * (X * X') * W) * chartClosedGram B G := by
  have h1 := chart_summand_gram_one G X F T hX hhX hF hgc
  have h2 := chart_summand_gram_one G X' F' T hX' hhX' hF' hgc'
  have hs : ptrR (Tᴴ * G * T) = W * chartClosedGram B G * Wᴴ := by
    rw [← hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_assoc,
      ptrR_mul_kron_one, Matrix.mul_assoc _ _ G, Matrix.mul_assoc _ _ (chartActBeside U B),
      ptrR_kron_one_mul]
    rfl
  have h12 : ptrR (Tᴴ * G * T) * (X * X') = (X * X') * ptrR (Tᴴ * G * T) := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc X, h2, Matrix.mul_assoc X X']
  rw [hs] at h12
  have he := congrArg (fun M => Wᴴ * M * W) h12
  simp only [Matrix.mul_assoc, hw, Matrix.mul_one] at he ⊢
  rw [← Matrix.mul_assoc Wᴴ W, hw, Matrix.one_mul] at he
  exact he

end SymPlGH.Paper.Section15Steps

