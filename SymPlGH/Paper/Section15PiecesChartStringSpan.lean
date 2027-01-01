module

public import SymPlGH.Paper.Section15PiecesChartStringBlockLaws

/-!
# Spanning a cut block on a string

The outer cuts absorb the placed tail cuts. A left inverse to the passage
blocks then recovers each tail coordinate from a sum of passed operators.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-- A submodule containing the cut products with all passed coordinates
also contains the cut block of every linear combination on the tail. -/
theorem chart_string_span {Λ Y T W I : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W] [Fintype I]
    (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (P : Matrix (Y × W) (W × Y) ℂ) (K : W → Matrix (Λ × T) (Λ × T) ℂ)
    (U : W → W → Matrix Y Y ℂ)
    (hu : ∀ k j, (∑ w, U k w * passageBlock P j w) = if k = j then 1 else 0)
    (L : I → Matrix Λ Λ ℂ)
    (D E : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ)
    (S S' : Matrix (Λ × T) (Λ × T) ℂ)
    (V : Submodule ℂ (Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ))
    (hD : D * afterD c S = D) (hE : afterD c S' * E = E)
    (hv : ∀ B i w, D * ((chartRightFactor c B (L i) ⊗ₖ (1 : Matrix T T ℂ)) * afterP c P w K) * E ∈ V)
    (A : Matrix Y Y ℂ) (v : I × W → ℂ) :
    D * chartStringBlock c A
      (S * (∑ i, ∑ k, v (i,k) • ((L i ⊗ₖ (1 : Matrix T T ℂ)) * K k)) * S') * E ∈ V := by
  rw [chart_string_block_sandwich c hc, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hD,
    Matrix.mul_assoc (D * _), hE]
  simp only [chart_string_block_sum, chart_string_block_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  refine V.sum_mem fun i _ => V.sum_mem fun k _ => V.smul_mem _ ?_
  rw [chart_string_factor c hc P K U hu, Matrix.mul_sum, Matrix.sum_mul]
  exact V.sum_mem fun w _ => hv (A * U k w) i w

end SymPlGH.Paper.Section15Steps
