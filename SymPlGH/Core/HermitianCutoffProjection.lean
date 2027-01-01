module

public import SymPlGH.Core.HermitianGramPowerCoefficients
public import SymPlGH.Core.GramComponentWeightedProjector

/-!
# Spectral projection at a prescribed real eigenvalue

In an orthonormal eigenbasis, keep exactly the coordinates at
the selected eigenvalue. This agrees with a supported component
projector when its cap is the selected eigenvalue.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Core
open scoped Classical Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {H : Matrix X X ℂ}
    (h : H.IsHermitian) (value : ℝ)

local notation "U" => Unitary.conjStarAlgAut ℂ (Matrix X X ℂ) h.eigenvectorUnitary

def cutoffMask (i : X) : ℂ := if h.eigenvalues i = value then 1 else 0

/-- The orthogonal projector onto a specified real eigenspace. -/
def hermitianCutoffProjection : Matrix X X ℂ :=
  U (Matrix.diagonal (cutoffMask h value))

/-- The cutoff projection as a sum of eigenvector projections. -/
theorem hermitianCutoffProjection_eq_sum :
    hermitianCutoffProjection h value =
      ∑ i : X, if h.eigenvalues i = value then hermitianSpectralLine h i else 0 := by
  unfold hermitianCutoffProjection hermitianSpectralLine
  let E (i : X) : Matrix X X ℂ :=
    if h.eigenvalues i = value then Matrix.diagonal (Pi.single i 1) else 0
  have read (i : X) : U (E i) =
      if h.eigenvalues i = value then U (Matrix.diagonal (Pi.single i 1)) else 0 := by
    by_cases hi : h.eigenvalues i = value <;> simp [E,hi]
  simp only [← read,← map_sum]
  congr 1
  ext x y
  by_cases same : x = y
  · subst y
    have oneTerm (i : X) : E i x x = if i = x then cutoffMask h value x else 0 := by
      by_cases hi : i = x
      · subst i
        by_cases hz : h.eigenvalues x = value <;> simp [E,cutoffMask,hz]
      · by_cases hz : h.eigenvalues i = value <;> simp [E,hz,hi,Ne.symm hi]
    simp only [Matrix.diagonal_apply_eq,Matrix.sum_apply,oneTerm]
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left rfl]
    · intro i _ different
      exact ite_eq_right different
    · simp
  · have off (i : X) : E i x y = 0 := by
      by_cases hz : h.eigenvalues i = value <;> simp [E,hz,Matrix.diagonal_apply_ne _ same]
    simp only [Matrix.diagonal_apply_ne _ same,Matrix.sum_apply,off,Finset.sum_const_zero]

/-- The cutoff projection is self-adjoint. -/
theorem hermitianCutoffProjection_adjoint :
    (hermitianCutoffProjection h value)ᴴ = hermitianCutoffProjection h value := by
  unfold hermitianCutoffProjection
  change star (U (Matrix.diagonal (cutoffMask h value))) = _
  rw [← map_star]
  congr 1
  change (Matrix.diagonal (cutoffMask h value))ᴴ = _
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases live : h.eigenvalues i = value <;> simp [cutoffMask,live]

private theorem cutoffMask_eigen (i : X) :
    (h.eigenvalues i : ℂ) * cutoffMask h value i = (value : ℂ) * cutoffMask h value i := by
  by_cases hi : h.eigenvalues i = value <;> simp [cutoffMask,hi]

/-- The range of the cutoff projection consists of eigenvectors. -/
theorem hermitianCutoffProjection_range (v : X → ℂ) :
    H.mulVec ((hermitianCutoffProjection h value).mulVec v) =
      (value : ℂ) • (hermitianCutoffProjection h value).mulVec v := by
  let diag := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
  let mark := Matrix.diagonal (cutoffMask h value)
  have diagonalizes : H = U diag := h.spectral_theorem
  have product : diag * mark = (value : ℂ) • mark := by
    change Matrix.diagonal _ * Matrix.diagonal _ = (value : ℂ) • Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext (cutoffMask_eigen h value))
  have onMatrix : H * hermitianCutoffProjection h value = (value : ℂ) • hermitianCutoffProjection h value := by
    change H * U mark = _ • U mark
    calc
      _ = U (diag * mark) := by rw [map_mul, ← diagonalizes]
      _ = _ := by rw [product,map_smul]
  rw [Matrix.mulVec_mulVec,onMatrix,Matrix.smul_mulVec]

/-- The cutoff projection fixes eigenvectors of its eigenvalue. -/
theorem hermitianCutoffProjection_fix (v : X → ℂ)
    (eigen : H.mulVec v = (value : ℂ) • v) :
    (hermitianCutoffProjection h value).mulVec v = v := by
  let diag := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
  let mark := Matrix.diagonal (cutoffMask h value)
  let reciprocal (i : X) : ℂ := ((h.eigenvalues i : ℂ) - (value : ℂ))⁻¹
  let aux := Matrix.diagonal reciprocal
  have diagonalizes : H = U diag := h.spectral_theorem
  have product : aux * (diag - (value : ℂ) • 1) = 1 - mark := by
    have scalarId : (value : ℂ) • (1 : Matrix X X ℂ) = Matrix.diagonal (fun _ => (value : ℂ)) := by
      rw [← Matrix.diagonal_one,← Matrix.diagonal_smul]
      congr 1
      funext i
      exact mul_one _
    rw [scalarId]
    change Matrix.diagonal reciprocal *
      (Matrix.diagonal _ - Matrix.diagonal _) = 1 - Matrix.diagonal _
    rw [Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one,Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext i
    change ((h.eigenvalues i : ℂ) - (value : ℂ))⁻¹ * ((h.eigenvalues i : ℂ) - (value : ℂ)) =
      1 - cutoffMask h value i
    by_cases hi : h.eigenvalues i = value
    · simp [hi,cutoffMask]
    · have nonzero : (h.eigenvalues i : ℂ) - (value : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun eq => hi (Complex.ofReal_injective eq))
      rw [inv_mul_cancel₀ nonzero]
      simp [cutoffMask,hi]
  have onMatrix : U aux * (H - (value : ℂ) • 1) = 1 - hermitianCutoffProjection h value := by
    calc
      _ = U (aux * (diag - (value : ℂ) • 1)) := by rw [map_mul,map_sub,map_smul,map_one,← diagonalizes]
      _ = _ := by rw [product,map_sub,map_one]; rfl
  have killed : (H - (value : ℂ) • 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,eigen,sub_self]
  have applyV := congrArg (fun M : Matrix X X ℂ => M.mulVec v) onMatrix
  change (U aux * (H - (value : ℂ) • 1)).mulVec v = (1 - hermitianCutoffProjection h value).mulVec v at applyV
  rw [← Matrix.mulVec_mulVec,killed,Matrix.mulVec_zero,Matrix.sub_mulVec,Matrix.one_mulVec] at applyV
  exact (sub_eq_zero.mp applyV.symm).symm

end SymPlGH
