module

public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The chart Gram in signed coordinates
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Algebra.SuperStar
open scoped Matrix

variable {B B' : FinSuperStarAlgebra}

local notation "I₀" => Fin B.N × Fin B'.N

/-- An even operator on the graded product that commutes with both multiplications
is scalar. Its eigenspaces are graded two-sided ideals. -/
theorem gradedTensor_op_scalar (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    (T : Matrix I₀ I₀ ℂ)
    (hl : ∀ x y, T * gLeft B B' x y = gLeft B B' x y * T)
    (hr : ∀ x y, T * gRight B B' x y = gRight B B' x y * T)
    (hp : T * gParity B B' = gParity B B' * T) :
    ∃ c : ℂ, T = c • (1 : Matrix I₀ I₀ ℂ) := by
  cases subsingleton_or_nontrivial (I₀ → ℂ) with
  | inl hs => exact ⟨0, Matrix.ext_iff_mulVec.mpr fun _ => hs.elim _ _⟩
  | inr hn =>
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.mulVecLin
    let W := Module.End.eigenspace T.mulVecLin c
    have hw : W ≠ ⊥ := hc
    have inv (U : Matrix I₀ I₀ ℂ) (hu : T * U = U * T) (w) (hw : w ∈ W) :
        U *ᵥ w ∈ W := by
      have he : T *ᵥ w = c • w := Module.End.mem_eigenspace_iff.mp hw
      apply Module.End.mem_eigenspace_iff.mpr
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, he,
        Matrix.mulVec_smul]
    have hall : W = ⊤ :=
      (gradedTensor_gradedSimple hB hB' W
        ⟨fun x y => inv _ (hl x y), fun x y => inv _ (hr x y), inv _ hp⟩).resolve_left hw
    refine ⟨c, Matrix.ext_iff_mulVec.mpr fun w => ?_⟩
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hw' : w ∈ W := by rw [hall]; exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hw'

/-- Unitary normalisation of a chart Gram after passing to signed coordinates.
The signed image of the Gram commutes with the two actions and parity. A scalar
in those coordinates acts by that same scalar on the cut. The unit contraction
then determines its value. -/
theorem gradedTensor_gram_eq_proj (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    {J K L : Type} [Fintype J] [Fintype K]
    (C : Matrix K J ℂ) (D : Matrix J J ℂ) (U : Matrix J L ℂ) (T : Matrix I₀ I₀ ℂ)
    (hl : ∀ x y, T * gLeft B B' x y = gLeft B B' x y * T)
    (hr : ∀ x y, T * gRight B B' x y = gRight B B' x y * T)
    (hp : T * gParity B B' = gParity B B' * T)
    (hcoord : ∀ c : ℂ, T = c • (1 : Matrix I₀ I₀ ℂ) → Cᴴ * C = c • D)
    (hu : Uᴴ * (Cᴴ * C) * U = Uᴴ * D * U)
    (hne : Uᴴ * D * U ≠ 0) :
    Cᴴ * C = D := by
  obtain ⟨c, hc⟩ := gradedTensor_op_scalar hB hB' T hl hr hp
  have h := hcoord c hc
  rw [h, Matrix.mul_smul, Matrix.smul_mul] at hu
  have h1 : c = 1 := by
    apply sub_eq_zero.mp
    have hz : (c - 1) • (Uᴴ * D * U) = 0 := by rw [sub_smul, one_smul, hu, sub_self]
    exact (smul_eq_zero.mp hz).resolve_right hne
  rwa [h1, one_smul] at h

end SymPlGH.Paper.Section15Steps

