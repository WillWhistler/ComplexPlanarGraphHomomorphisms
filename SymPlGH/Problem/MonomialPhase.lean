module

public import SymPlGH.Problem.MonomialMatrix

/-!
# Finite-order scales of monomial block factors

The quotient phase tables have roots-of-unity
entries. Comparing one entry of each row or column of a monomial
factorization forces its diagonal scales to have finite order as well.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type*} [Field K] {c : ℕ}

/-- Transpose preserves monomiality and reverses the permutation. -/
theorem IsMonomialMatrix.transpose
    {M : Matrix (Fin c) (Fin c) K}
    (hM : IsMonomialMatrix M) :
    IsMonomialMatrix M.transpose := by
  obtain ⟨permutation, scale, hscale, hentry⟩ := hM
  refine ⟨permutation.symm, fun i => scale (permutation.symm i),
    fun i => hscale _, ?_⟩
  intro i j
  change M j i = if j = permutation.symm i then scale (permutation.symm i) else 0
  rw [hentry j i]
  by_cases h : j = permutation.symm i
  · subst j
    simp
  · have hi : i ≠ permutation j := by
      intro hij
      apply h
      exact (permutation.eq_symm_apply).mpr hij.symm
    simp [h, hi]

/-- Over the complex field, conjugate transpose preserves monomiality. -/
theorem IsMonomialMatrix.conjTranspose
    {M : Matrix (Fin c) (Fin c) ℂ}
    (hM : IsMonomialMatrix M) :
    IsMonomialMatrix M.conjTranspose := by
  obtain ⟨permutation, scale, hscale, hentry⟩ := hM.transpose
  refine ⟨permutation, fun i => star (scale i),
    fun i => star_ne_zero.mpr (hscale i), ?_⟩
  intro i j
  rw [Matrix.conjTranspose_apply]
  change star (M.transpose i j) = _
  rw [hentry i j]
  by_cases h : j = permutation i <;> simp [h]

end SymPlGH.GHStatement
