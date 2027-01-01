module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ProjectionBasis
public import SymPlGH.Algebra.Super.Basic

/-!
# Homogeneous orthonormal bases of even projections

A self-adjoint idempotent with algebraic entries commuting with the grading of `ℂ^N` is the sum of
the rank-one projections onto an orthonormal family of homogeneous vectors with algebraic entries
(`exists_homBasisG`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open scoped BigOperators

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The projection onto the basis vectors of parity `e`. -/
def parProjG (par : N → ZMod 2) (e : ZMod 2) : Matrix N N ℂ :=
  Matrix.diagonal fun y => if par y = e then 1 else 0

variable {par : N → ZMod 2}

/-- Right multiplication by the parity projection keeps the columns of parity `e` and kills the
    others. -/
theorem mul_parProjG_apply (Q : Matrix N N ℂ) (e : ZMod 2)
    (y x : N) :
    (Q * parProjG par e) y x = if par x = e then Q y x else 0 := by
  simp [parProjG, Matrix.mul_diagonal]

/-- Left multiplication by the parity projection keeps the rows of parity `e` and kills the others. -/
theorem parProjG_mul_apply (Q : Matrix N N ℂ) (e : ZMod 2)
    (y x : N) :
    (parProjG par e * Q) y x = if par y = e then Q y x else 0 := by
  simp [parProjG, Matrix.diagonal_mul]

/-- A matrix with entries only between coordinates of equal parity commutes with the parity
    projections. -/
theorem parProjG_comm {Q : Matrix N N ℂ} (hev : ∀ y x, Q y x ≠ 0 → par y = par x)
    (e : ZMod 2) : Q * parProjG par e = parProjG par e * Q := by
  ext y x
  rw [mul_parProjG_apply, parProjG_mul_apply]
  by_cases h : Q y x = 0
  · simp [h]
  · rw [hev _ _ h]

/-- Each parity projection is idempotent. -/
theorem parProjG_idem (e : ZMod 2) :
    (parProjG par e : Matrix N N ℂ) * parProjG par e = parProjG par e := by
  ext y x; rw [mul_parProjG_apply]; simp [parProjG, Matrix.diagonal_apply]
  intro h hyx; rw [hyx]; exact h

omit [Fintype N] in
/-- Each parity projection is self-adjoint. -/
theorem parProjG_herm (e : ZMod 2) :
    (parProjG par e : Matrix N N ℂ)ᴴ = parProjG par e := by
  ext y x; simp [parProjG, Matrix.diagonal_apply]; split_ifs <;> simp_all

omit [Fintype N] in
/-- The even and odd parity projections sum to the identity. -/
theorem parProjG_add :
    (parProjG par 0 : Matrix N N ℂ) + parProjG par 1 = 1 := by
  ext y x
  simp only [parProjG, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  split_ifs <;> rcases two (par y) with h | h <;> simp_all

/-- **A homogeneous orthonormal basis.** An even actual orthogonal projection is the sum of the
rank-one projections onto an orthonormal family of homogeneous vectors with algebraic entries. -/
theorem exists_homBasisG {Q : Matrix N N ℂ} (idem : Q * Q = Q) (herm : Qᴴ = Q)
    (hev : ∀ y x, Q y x ≠ 0 → par y = par x) (alg : ∀ y x, IsAlgebraic ℚ (Q y x)) :
    ∃ (k0 k1 : ℕ) (b : Fin k0 ⊕ Fin k1 → N → ℂ),
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      (∀ i y, b i y ≠ 0 → par y = Sum.elim (fun _ => 0) (fun _ => 1) i) ∧
      (∀ i a, IsAlgebraic ℚ (b i a)) ∧ Q = ∑ i, vecMulVec (b i) (star (b i)) := by
  classical
  have part : ∀ e : ZMod 2, ∃ (k : ℕ) (b : Fin k → N → ℂ),
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      (∀ i y, b i y ≠ 0 → par y = e) ∧ (∀ i a, IsAlgebraic ℚ (b i a)) ∧
      Q * parProjG par e = ∑ i, vecMulVec (b i) (star (b i)) := by
    intro e
    have i1 : (Q * parProjG par e) * (Q * parProjG par e) = Q * parProjG par e := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (parProjG par e), ← parProjG_comm hev, Matrix.mul_assoc,
        parProjG_idem, ← Matrix.mul_assoc, idem]
    have h1 : (Q * parProjG par e)ᴴ = Q * parProjG par e := by
      rw [conjTranspose_mul, parProjG_herm, herm, parProjG_comm hev]
    have a1 : ∀ y x, IsAlgebraic ℚ ((Q * parProjG par e) y x) := by
      intro y x; rw [mul_parProjG_apply]; split_ifs
      · exact alg y x
      · exact isAlgebraic_zero
    obtain ⟨k, b, orth, span, hb, hsum⟩ := exists_projection_basis i1 h1 a1
    refine ⟨k, b, orth, ?_, hb, hsum⟩
    -- the columns are supported on parity `e`
    let W : Submodule ℂ (N → ℂ) :=
      { carrier := {v | ∀ y, v y ≠ 0 → par y = e}
        add_mem' := by
          intro v w hv hw y h
          by_contra hy
          apply h
          simp [show v y = 0 from by_contra fun h' => hy (hv y h'),
            show w y = 0 from by_contra fun h' => hy (hw y h')]
        zero_mem' := by intro y h; simp at h
        smul_mem' := by
          intro c v hv y h
          exact hv y (fun h' => h (by simp [h'])) }
    have cols : Submodule.span ℂ (Set.range fun j => fun i => (Q * parProjG par e) i j) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩ y h
      change (Q * parProjG par e) y x ≠ 0 at h
      rw [parProjG_comm hev, parProjG_mul_apply] at h
      split_ifs at h with hy
      · exact hy
      · exact absurd rfl h
    intro i y h
    exact cols (span ▸ Submodule.subset_span ⟨i, rfl⟩) y h
  obtain ⟨k0, b0, o0, h0, a0, s0⟩ := part 0
  obtain ⟨k1, b1, o1, h1, a1, s1⟩ := part 1
  refine ⟨k0, k1, Sum.elim b0 b1, ?_, ?_, ?_, ?_⟩
  · have cross : ∀ i j, star (b0 i) ⬝ᵥ b1 j = 0 := by
      intro i j
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h : b0 i y = 0
      · simp [h]
      · by_cases h' : b1 j y = 0
        · simp [h']
        · have := (h0 i y h).symm.trans (h1 j y h')
          exact absurd this (by decide)
    rintro (i | i) (j | j)
    · simp [o0]
    · simp [cross]
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
      rw [star_dotProduct, cross, star_zero]
    · simp [o1]
  · rintro (i | i) y h
    · exact h0 i y h
    · exact h1 i y h
  · rintro (i | i) a
    · exact a0 i a
    · exact a1 i a
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← s0, ← s1, ← Matrix.mul_add, parProjG_add, Matrix.mul_one]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
