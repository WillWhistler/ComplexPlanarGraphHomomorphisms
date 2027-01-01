module

public import SymPlGH.Paper.Section15PiecesChartStringDecompose

/-!
# Covering a cut operator by the blocks of its tail

Split the first strand from the rest of the string, decompose the operator
into first-strand matrix units, and apply the two outer cuts to each block.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix

/-- If every cut block of the tail lies in the given submodule, so does
every supported operator commuting with the placed right actions. -/
theorem chart_string_cover {Λ Y T Z : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
    (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : cᴴ * c = 1 ∧ c * cᴴ = 1)
    (S : Matrix (Λ × T) (Λ × T) ℂ) (R : (Λ → ℂ) → Matrix (Λ × T) (Λ × T) ℂ)
    (e : Z ≃ ((Λ × Y) × T))
    (V : Submodule ℂ (Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ))
    (D E : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ)
    (hD : afterD c S * D = D) (hD' : D * afterD c S = D)
    (hv : ∀ A K, (S * K = K ∧ K * S = K ∧ ∀ z, K * R z = R z * K) →
      D * chartStringBlock c A K * E ∈ V)
    (X : Matrix Z Z ℂ) (h1 : D.submatrix e e * X = X) (h2 : X * D.submatrix e e = X)
    (hr : ∀ z, X * (afterD c (R z)).submatrix e e = (afterD c (R z)).submatrix e e * X)
    (h3 : X * E.submatrix e e = X) :
    X.submatrix e.symm e.symm ∈ V := by
  let F := fun B : Matrix Z Z ℂ => B.submatrix e.symm e.symm
  have hm (A B) : F (A * B) = F A * F B := (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
  have he (B : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ) : F (B.submatrix e e) = B := by
    unfold F
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have h1' := congrArg F h1
  have h2' := congrArg F h2
  have h3' := congrArg F h3
  rw [hm, he] at h1' h2' h3'
  have hs : afterD c S * F X = F X := by
    calc _ = afterD c S * (D * F X) := by rw [h1']
      _ = _ := by rw [← Matrix.mul_assoc, hD, h1']
  have hs' : F X * afterD c S = F X := by
    calc _ = F X * D * afterD c S := by rw [h2']
      _ = _ := by rw [Matrix.mul_assoc, hD', h2']
  have hr' (z) : F X * afterD c (R z) = afterD c (R z) * F X := by
    have hz := congrArg F (hr z)
    rwa [hm, hm, he] at hz
  obtain ⟨K, hK, hx⟩ := chart_string_decompose c hc S R (F X) hs hs' hr'
  suffices D * F X * E ∈ V by rwa [h1', h3'] at this
  rw [hx]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact V.sum_mem fun i _ => V.sum_mem fun j _ => hv _ _ (hK i j)

end SymPlGH.Paper.Section15Steps
