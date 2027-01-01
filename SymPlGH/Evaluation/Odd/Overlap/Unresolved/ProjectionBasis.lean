module

public import SymPlGH.Algebra.Super.OrthonormalSpan

/-!
# An orthogonal projection as a sum of rank-one projections

An orthogonal projection `Q` (self-adjoint idempotent) with algebraic entries is `∑_i b_i b_i^*`
for an orthonormal family `b_i` with algebraic entries spanning its range
(`exists_projection_basis`). The basis comes from `exists_orthonormal_span` applied
to the columns of `Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A self-adjoint idempotent fixes the orthonormal family spanning its range, and is the sum of
the rank-one projections onto it. -/
theorem projection_eq_sum {Q : Matrix ι ι ℂ} (idem : Q * Q = Q) (herm : Qᴴ = Q) {k : ℕ}
    (b : Fin k → ι → ℂ) (orth : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0)
    (span : Submodule.span ℂ (Set.range b) = Submodule.span ℂ (Set.range fun j => fun i => Q i j)) :
    Q = ∑ i, vecMulVec (b i) (star (b i)) := by
  set P : Matrix ι ι ℂ := ∑ i, vecMulVec (b i) (star (b i)) with hP
  -- `P` fixes every `b j`
  have Pb : ∀ j, P *ᵥ b j = b j := by
    intro j
    rw [hP, Matrix.sum_mulVec]
    simp only [vecMulVec_mulVec, orth]
    simp [Finset.sum_ite_eq']
  -- `Q` fixes its columns, hence every `b j`
  have Qcol : ∀ j, Q *ᵥ (fun i => Q i j) = fun i => Q i j := by
    intro j; funext i
    have := congrFun (congrFun idem i) j
    rw [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct]
    exact this
  have Qfix : ∀ v ∈ Submodule.span ℂ (Set.range fun j => fun i => Q i j), Q *ᵥ v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact Qcol j
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy]
    | smul c x _ hx => rw [Matrix.mulVec_smul, hx]
  have Qb : ∀ j, Q *ᵥ b j = b j := fun j =>
    Qfix _ (span ▸ Submodule.subset_span ⟨j, rfl⟩)
  have Pfix : ∀ v ∈ Submodule.span ℂ (Set.range b), P *ᵥ v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact Pb j
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy]
    | smul c x _ hx => rw [Matrix.mulVec_smul, hx]
  -- `P Q = Q`: the columns of `Q` lie in the span of the `b`
  have PQ : P * Q = Q := by
    ext i j
    have := Pfix (fun i => Q i j) (span ▸ Submodule.subset_span ⟨j, rfl⟩)
    have h := congrFun this i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Matrix.mul_apply]; exact h
  -- `Q P = P`: `Q` fixes the `b`
  have QP : Q * P = P := by
    rw [hP, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a c
    simp only [Matrix.mul_apply, vecMulVec_apply]
    have := congrFun (Qb i) a
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have Pherm : Pᴴ = P := by
    rw [hP, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a c
    simp [vecMulVec_apply, mul_comm]
  calc Q = P * Q := PQ.symm
    _ = (Q * P)ᴴ := by rw [conjTranspose_mul, herm, Pherm]
    _ = P := by rw [QP, Pherm]

/-- **An orthogonal projection with algebraic entries is a sum of rank-one projections onto an
orthonormal family with algebraic entries spanning its range.** -/
theorem exists_projection_basis {Q : Matrix ι ι ℂ} (idem : Q * Q = Q) (herm : Qᴴ = Q)
    (alg : ∀ i j, IsAlgebraic ℚ (Q i j)) :
    ∃ (k : ℕ) (b : Fin k → ι → ℂ), (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range b) = Submodule.span ℂ (Set.range fun j => fun i => Q i j) ∧
      (∀ i a, IsAlgebraic ℚ (b i a)) ∧ Q = ∑ i, vecMulVec (b i) (star (b i)) := by
  obtain ⟨k, b, orth, span, hb⟩ := Algebra.Super.exists_orthonormal_span Algebra.Super.GoodField.algebraic
    (Set.range fun j => fun i => Q i j) (Set.finite_range _)
    (by
      rintro _ ⟨j, rfl⟩ i
      exact Algebra.Super.GoodField.mem_algebraic_iff.mpr (alg i j))
  refine ⟨k, b, orth, span, fun i a => Algebra.Super.GoodField.mem_algebraic_iff.mp (hb i a), ?_⟩
  exact projection_eq_sum idem herm b orth span

end Structure

end SymPlGH.Evaluation.Odd.Overlap
