module

public import Mathlib

/-!
# A finite family with a linear dependence

A nontrivial relation can be solved for one family member as a
combination of the others. The result keeps the chosen pivot and
coefficient function explicit for later matrix calculations.
-/

@[expose] public section

namespace SymPlGH.Core

noncomputable section

/-- A linearly dependent finite family has a nontrivial relation. -/
theorem finiteFamily_relation_of_not_linearIndependent
    {K : Type*} [Field K]
    {ι α : Type*} [Fintype ι]
    (v : ι → α → K)
    (hlin : ¬LinearIndependent K v) :
    ∃ (pivot : ι) (coeff : ι → K),
      coeff pivot = 0 ∧
      ∀ x : α, v pivot x = ∑ i, coeff i * v i x := by
  classical
  obtain ⟨g, hg, pivot, hgpivot⟩ :=
    (Fintype.not_linearIndependent_iff).mp hlin
  have hg_x (x : α) : (∑ i, g i * v i x) = 0 := by
    have hh := congrArg (fun f : α → K => f x) hg
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
  let coeff : ι → K := fun i =>
    -(g pivot)⁻¹ * g i + if i = pivot then 1 else 0
  have hcoeff : coeff pivot = 0 := by
    simp [coeff, inv_mul_cancel₀ hgpivot]
  refine ⟨pivot, coeff, hcoeff, ?_⟩
  intro x
  have hterm (i : ι) : coeff i * v i x =
      -(g pivot)⁻¹ * (g i * v i x) +
        (if i = pivot then v i x else 0) := by
    by_cases hi : i = pivot
    · subst i
      simp [coeff, hgpivot]
    · simp [coeff, hi]
      ring
  calc
    v pivot x = -(g pivot)⁻¹ * (∑ i, g i * v i x) + v pivot x := by
      rw [hg_x]
      simp
    _ = ∑ i, (-(g pivot)⁻¹ * (g i * v i x) +
        (if i = pivot then v i x else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ = ∑ i, coeff i * v i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hterm i).symm

end

end SymPlGH.Core
