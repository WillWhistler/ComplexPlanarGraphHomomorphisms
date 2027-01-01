module

public import SymPlGH.Core.AdjointCompatibleSplitRepresentation

/-!
# Minimal projections of a commutative star algebra of matrices

A commutative star subalgebra `J` of `M_n(ℂ)` is spanned by pairwise orthogonal nonzero
self-adjoint projections summing to `1` (its minimal projections), read off the
Wedderburn chart `adjointClosedMatrixRepresentation_compatibleSplit`: every block of a commutative
algebra acts by scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix SymPlGH.CopyPartition
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Minimal projections of a commutative star algebra of matrices.** -/
theorem exists_minimalProjections (J : StarSubalgebra ℂ (Matrix n n ℂ))
    (commJ : ∀ x ∈ J, ∀ y ∈ J, x * y = y * x) :
    ∃ (k : ℕ) (P : Fin k → Matrix n n ℂ), (∀ l, P l ∈ J) ∧ (∀ l, (P l)ᴴ = P l) ∧
      (∀ l l', P l * P l' = if l = l' then P l else 0) ∧ (∀ l, P l ≠ 0) ∧ ∑ l, P l = 1 ∧
      ∀ M ∈ J, ∃ c : Fin k → ℂ, M = ∑ l, c l • P l := by
  let incl : J →ₐ[ℂ] Matrix n n ℂ := J.toSubalgebra.val
  obtain ⟨k, d, nonzero, chart, stars⟩ :=
    adjointClosedMatrixRepresentation_compatibleSplit incl Subtype.val_injective
      (fun X => ⟨star X, rfl⟩)
  let P : Fin k → Matrix n n ℂ := fun l => incl (chart.symm (Pi.single l 1))
  have Pmul (l l' : Fin k) : P l * P l' = if l = l' then P l else 0 := by
    simp only [P, ← map_mul]
    split_ifs with h
    · subst h; rw [← Pi.single_mul, one_mul]
    · rw [show (Pi.single l 1 : SplitMatrixProduct d) * Pi.single l' 1 = 0 from by
        funext c
        rcases eq_or_ne c l with rfl | hc
        · simp [Pi.single_eq_of_ne h]
        · simp [Pi.single_eq_of_ne hc], map_zero, map_zero]
  have Pherm (l : Fin k) : (P l)ᴴ = P l := by
    let X := chart.symm (Pi.single l 1)
    have e : chart (star X) = chart X := by
      funext c
      rw [stars X (star X) rfl c]
      change (chart (chart.symm (Pi.single l 1)) c)ᴴ = chart (chart.symm (Pi.single l 1)) c
      rw [chart.apply_symm_apply]
      rcases eq_or_ne c l with rfl | hc
      · simp
      · simp [Pi.single_eq_of_ne hc]
    have := chart.injective e
    exact congrArg Subtype.val this
  have Pne (l : Fin k) : P l ≠ 0 := by
    intro h0
    have h1 : chart.symm (Pi.single l 1) = 0 := Subtype.val_injective h0
    have : (Pi.single l 1 : SplitMatrixProduct d) = 0 := by
      simpa using congrArg chart h1
    have hd : 0 < d l := Nat.pos_of_ne_zero (nonzero l).out
    have := congrFun (congrFun (congrFun this l) ⟨0, hd⟩) ⟨0, hd⟩
    simp at this
  have Psum : ∑ l, P l = 1 := by
    simp only [P, ← map_sum, Finset.univ_sum_single (fun _ => (1 : Matrix _ _ ℂ))]
    change incl (chart.symm 1) = 1
    rw [map_one, map_one]
  have Pspan : ∀ M ∈ J, ∃ c : Fin k → ℂ, M = ∑ l, c l • P l := by
    intro M hM
    let X : J := ⟨M, hM⟩
    have comm (l : Fin k) (Y : Matrix (Fin (d l)) (Fin (d l)) ℂ) : chart X l * Y = Y * chart X l := by
      have h1 : X * chart.symm (Pi.single l Y) = chart.symm (Pi.single l Y) * X :=
        Subtype.val_injective (commJ _ hM _ (chart.symm (Pi.single l Y)).2)
      have h2 := congrArg (fun Z => chart Z l) h1
      simp only [map_mul, chart.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same] at h2
      exact h2
    have scal (l : Fin k) : ∃ t : ℂ, chart X l = t • 1 := by
      obtain ⟨t, ht⟩ := mem_range_scalar_of_commute_single (M := chart X l) fun i j _ => (comm l _).symm
      exact ⟨t, by rw [← ht, scalar_apply, smul_one_eq_diagonal]⟩
    choose t ht using scal
    refine ⟨t, ?_⟩
    have e : chart X = ∑ l, t l • (Pi.single l 1 : SplitMatrixProduct d) := by
      funext c
      rw [ht c, Finset.sum_apply, Finset.sum_eq_single c]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne' hl]
      · simp
    have := congrArg (fun Z => incl (chart.symm Z)) e
    simp only [chart.symm_apply_apply, map_sum, map_smul] at this
    exact this
  exact ⟨k, P, fun l => (chart.symm (Pi.single l 1)).2, Pherm, Pmul, Pne, Psum, Pspan⟩

end SymPlGH.Algebra.Super
