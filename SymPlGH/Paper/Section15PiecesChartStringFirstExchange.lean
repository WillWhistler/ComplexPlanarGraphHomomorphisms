module

public import SymPlGH.Paper.Section15PiecesChartUncutInside

/-!
# Lemma 15.75 · Inserting the two first-letter projections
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


/-- The exterior projections use the compression of the first coefficient. -/
theorem chart_first_exchange {A : Type} [Semigroup A] (g G t C B H : A)
    (hgt : g * t = t * g) (hGH : G * H = H * G) (hC : g * C * G = g * B * G) :
    g * t * (C * H) * (G * t) = g * t * (B * H) * (G * t) := by
  rw [hgt]
  have hx (X : A) : t * g * (X * H) * (G * t) = t * (g * X * G) * (H * t) := by
    simp only [mul_assoc]
    rw [← mul_assoc H, ← hGH, mul_assoc G]
  rw [hx C, hx B, hC]

/-- A coefficient in split coordinates can be replaced under the exterior cuts. -/
theorem chart_first_kron {A T : Type} [Fintype A] [Fintype T] [DecidableEq T]
    (g G C B : Matrix A A ℂ) (hC : g * C * G = g * B * G) :
    (g ⊗ₖ (1 : Matrix T T ℂ)) * (C ⊗ₖ (1 : Matrix T T ℂ)) * (G ⊗ₖ (1 : Matrix T T ℂ)) =
      (g ⊗ₖ (1 : Matrix T T ℂ)) * (B ⊗ₖ (1 : Matrix T T ℂ)) * (G ⊗ₖ (1 : Matrix T T ℂ)) := by
  simp only [← Matrix.mul_kronecker_mul, hC]

end SymPlGH.Paper.Section15Steps

