module

public import SymPlGH.Algebra.Super.Blocks

/-!
# Common steps of the classification of graded-simple subalgebras

For a graded-simple `A` and a family `g_i ∈ A` with `g_iᴴ g_j = δ_{ij} f` whose span contains `A f`
for an even projection `f ∈ A`, the projection `P = ∑ g_i g_iᴴ` is `1`: `P` fixes `A f`, so it
commutes with `A` (`P y P = y P` and its adjoint), it is even, hence supercentral, hence a scalar,
and `P f = f` (`sum_g_eq_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- **`∑ g_i g_iᴴ = 1`** for a graded-simple `A`. -/
theorem sum_g_eq_one {A : GradedStarSub par} (hA : GradedSimple A) {ι : Type} [Fintype ι]
    {f : Matrix n n ℂ} (hfA : f ∈ A.carrier) (hff : f * f = f) (hf0 : f ≠ 0) (g : ι → Matrix n n ℂ)
    (gA : ∀ i, g i ∈ A.carrier) (ghom : ∀ i, ∃ p, IsHom par p (g i)) (gf : ∀ i, g i * f = g i)
    (fixes : ∀ u, u ∈ A.carrier → u * f = u → (∑ i, g i * (g i)ᴴ) * u = u) :
    ∑ i, g i * (g i)ᴴ = 1 := by
  set P := ∑ i, g i * (g i)ᴴ with hP
  have PA : P ∈ A.carrier :=
    A.carrier.sum_mem fun i _ => A.carrier.mul_mem (gA i) (A.star_mem _ (gA i))
  have Ph : Pᴴ = P := by
    rw [hP, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have PyP : ∀ y ∈ A.carrier, P * y * P = y * P := by
    intro y hy
    rw [hP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := fixes (y * g i) (A.carrier.mul_mem hy (gA i)) (by rw [Matrix.mul_assoc, gf])
    rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc P y, this]
  have comm : ∀ y ∈ A.carrier, P * y = y * P := by
    intro y hy
    have h1 := PyP yᴴ (A.star_mem y hy)
    have h2 := congrArg conjTranspose h1
    simp only [conjTranspose_mul, Ph, conjTranspose_conjTranspose, Matrix.mul_assoc] at h2
    rw [← PyP y hy, Matrix.mul_assoc, h2]
  have even : gradingOp par * P * gradingOp par = P := by
    rw [hP, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨p, hp⟩ := ghom i
    have e1 := hp.conj
    have e2 := hp.conjTranspose.conj
    calc gradingOp par * (g i * (g i)ᴴ) * gradingOp par
        = (gradingOp par * g i * gradingOp par) * (gradingOp par * (g i)ᴴ * gradingOp par) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (gradingOp par) (gradingOp par), gradingOp_mul_self, Matrix.one_mul]
      _ = g i * (g i)ᴴ := by
          rw [e1, e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sgn_mul_self, one_smul]
  obtain ⟨c, hc⟩ := hA P PA (mem_supercentre_iff.mpr ⟨PA, even, fun y hy => comm y hy⟩).2
  have Pf : P * f = f := fixes f hfA hff
  rw [hc, Matrix.smul_mul, Matrix.one_mul] at Pf
  have : (c - 1) • f = 0 := by rw [sub_smul, Pf, one_smul, sub_self]
  rcases smul_eq_zero.mp this with h | h
  · rw [hc, sub_eq_zero.mp h, one_smul]
  · exact absurd h hf0

end SymPlGH.Algebra.Super
