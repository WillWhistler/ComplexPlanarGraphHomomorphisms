module

public import SymPlGH.Evaluation.Odd.Selection.BlockDims

/-!
# Transitive block moves give the factor condition

For a matching cut algebra `C = ⊕_g C_g` with vacuum `B = C_0`, the grades move the blocks of the
vacuum by the permutations `σ_g` (`MatchingCutAlgebra.blockMove`). This file proves the converse of
`MatchingCutAlgebra.blockMove_surjective`: if the moves act transitively on the blocks, then every
element of the vacuum that commutes with all of `C` is a scalar (`MatchingCutAlgebra.Factor`).

The argument: such a `z` is central in `B`, so `z = ∑_a t_a p_a` over the block units. Commuting with
a split of the unit at grade `g` gives `θ_g(z) = z`, while `θ_g(z) = ∑_a t_a p_{σ_g a}`; comparing the
coefficients at `p_{σ_g a}` gives `t_{σ_g a} = t_a`, so `t` is constant on orbits, and by transitivity
`z = t • 1`.

Main results:
* `MatchingCutAlgebra.factor_of_transitive`: transitive block moves imply `Factor`.
* `MatchingCutAlgebra.factor_iff_transitive`: the two conditions are equivalent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- `θ_g` fixes every element of the vacuum that commutes with the grade `C_g`. -/
theorem theta_eq_self_of_commute (g : A.G) {z : Matrix A.ι A.ι ℂ}
    (hz : ∀ c ∈ A.part g, z * c = c * z) :
    (A.split g).theta z = z := by
  rw [Grading.Split.theta]
  calc ∑ k, (A.split g).x k * z * (A.split g).y k
      = ∑ k, z * ((A.split g).x k * (A.split g).y k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hz _ ((A.split g).x_mem k), mul_assoc]
    _ = z := by rw [← Finset.mul_sum, (A.split g).sum, mul_one]

/-- `θ_g` is linear on combinations of block units. -/
theorem theta_sum_smul_blockUnit (g : A.G) (t : Fin A.vacuumChart.r → ℂ) :
    (A.split g).theta (∑ a, t a • A.blockUnit a) = ∑ a, t a • A.blockUnit (A.blockMove g a) := by
  rw [theta_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← theta_blockUnit_eq]
  simp only [Grading.Split.theta, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem blockMove_injective (g : A.G) : Function.Injective (A.blockMove g) := by
  intro a b h
  have ha := A.blockMove_add (-g) g a
  have hb := A.blockMove_add (-g) g b
  rw [neg_add_cancel, blockMove_zero] at ha hb
  rw [← ha, ← hb, h]

theorem sum_smul_blockUnit_mul (t : Fin A.vacuumChart.r → ℂ) (b : Fin A.vacuumChart.r) :
    (∑ a, t a • A.blockUnit a) * A.blockUnit b = t b • A.blockUnit b := by
  rw [Finset.sum_mul, Finset.sum_eq_single b]
  · rw [smul_mul, A.blockUnit_idem]
  · intro c _ hc; rw [smul_mul, A.blockUnit_orth hc, smul_zero]
  · simp

/-- **Transitive block moves give the factor.** If the grades move every block of the vacuum to every
other block, then an element of the vacuum commuting with the whole algebra is a scalar. This is the
converse of `blockMove_surjective`. -/
theorem factor_of_transitive
    (htr : ∀ i j : Fin A.vacuumChart.r, ∃ g, A.blockMove g i = j) : A.Factor := by
  intro z hz0 hzC
  have hpart : ∀ g, ∀ c ∈ A.part g, z * c = c * z := fun g c hc =>
    hzC c (Submodule.mem_iSup_of_mem g hc)
  have cz : A.grading.Central z := ⟨hz0, fun c hc => hpart 0 c hc⟩
  obtain ⟨t, rfl⟩ := A.central_eq_sum cz
  -- the coefficients are invariant under the moves
  have inv (g : A.G) (a : Fin A.vacuumChart.r) : t (A.blockMove g a) = t a := by
    have hθ := A.theta_eq_self_of_commute g (hpart g)
    rw [A.theta_sum_smul_blockUnit] at hθ
    have h := congrArg (· * A.blockUnit (A.blockMove g a)) hθ
    rw [A.sum_smul_blockUnit_mul] at h
    rw [Finset.sum_mul, Finset.sum_eq_single a] at h
    · rw [smul_mul, A.blockUnit_idem] at h
      have h2 : (t a - t (A.blockMove g a)) • A.blockUnit (A.blockMove g a) = 0 := by
        rw [sub_smul, h, sub_self]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · exact (sub_eq_zero.mp h3).symm
      · exact absurd h3 (A.blockUnit_ne_zero _)
    · intro c _ hc
      rw [smul_mul, A.blockUnit_orth (fun e => hc (A.blockMove_injective g e)), smul_zero]
    · simp
  by_cases hne : Nonempty (Fin A.vacuumChart.r)
  · obtain ⟨a₀⟩ := hne
    refine ⟨t a₀, ?_⟩
    have hconst (b : Fin A.vacuumChart.r) : t b = t a₀ := by
      obtain ⟨g, rfl⟩ := htr a₀ b
      exact inv g a₀
    simp only [hconst]
    rw [← Finset.smul_sum, A.sum_blockUnit]
  · refine ⟨0, ?_⟩
    have : IsEmpty (Fin A.vacuumChart.r) := not_nonempty_iff.mp hne
    simp

/-- The factor condition holds exactly when the grades move the blocks of the vacuum transitively. -/
theorem factor_iff_transitive :
    A.Factor ↔ ∀ i j : Fin A.vacuumChart.r, ∃ g, A.blockMove g i = j :=
  ⟨fun h => A.blockMove_surjective h, A.factor_of_transitive⟩

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
