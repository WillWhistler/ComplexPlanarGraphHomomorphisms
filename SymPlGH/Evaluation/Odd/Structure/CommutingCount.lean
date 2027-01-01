module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Eigenvalues of a sum of commuting projections (Lemma 15.17)

See Lemma 15.17.

In a complex algebra, let `E₁, …, E_t` be commuting idempotents and `P ≠ 0` an idempotent commuting with them. If the
sum `N = ∑ E_i` acts on `P` as a scalar, `N P = ρ P`, then `ρ` is a natural number at most `t`
(`eigen_sum_commuting_idempotents`): split `P` by the last idempotent, `P = P E_t + P (1 - E_t)`, and count.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **A sum of commuting idempotents acts on a nonzero idempotent commuting with them by a natural number at most
their count**, when it acts by a scalar. -/
theorem eigen_sum_commuting_idempotents : ∀ (t : ℕ) (E : Fin t → R) (P : R) (ρ : ℂ),
    (∀ i, E i * E i = E i) → (∀ i j, E i * E j = E j * E i) → (∀ i, E i * P = P * E i) → P * P = P → P ≠ 0 →
    (∑ i, E i) * P = ρ • P → ∃ k : ℕ, k ≤ t ∧ ρ = k
  | 0, E, P, ρ, _, _, _, _, hP0, hN => by
    refine ⟨0, le_rfl, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_mul] at hN
    by_contra hρ
    rw [Nat.cast_zero] at hρ
    apply hP0
    rw [← one_smul ℂ P, ← inv_mul_cancel₀ hρ, mul_smul, ← hN, smul_zero]
  | t + 1, E, P, ρ, hE, hEE, hEP, hPP, hP0, hN => by
    rw [Fin.sum_univ_castSucc, add_mul] at hN
    set e := E (Fin.last t) with he
    have heP : e * P = P * e := hEP _
    have hee : e * e = e := hE _
    have heE : ∀ i : Fin t, E (Fin.castSucc i) * e = e * E (Fin.castSucc i) := fun i => hEE _ _
    by_cases hz : P * e = 0
    · have h1 : (∑ i : Fin t, E (Fin.castSucc i)) * P = ρ • P := by
        rw [heP, hz, add_zero] at hN
        exact hN
      obtain ⟨k, hk, hρ⟩ := eigen_sum_commuting_idempotents t (fun i => E (Fin.castSucc i)) P ρ (fun i => hE _)
        (fun i j => hEE _ _) (fun i => hEP _) hPP hP0 h1
      exact ⟨k, hk.trans (Nat.le_succ t), hρ⟩
    · have hQQ : (P * e) * (P * e) = P * e := by
        rw [mul_assoc, ← mul_assoc e P e, heP, mul_assoc P e e, hee, ← mul_assoc, hPP]
      have hEQ : ∀ i : Fin t, E (Fin.castSucc i) * (P * e) = (P * e) * E (Fin.castSucc i) := by
        intro i
        rw [← mul_assoc, hEP, mul_assoc, heE, ← mul_assoc]
      have heQ : e * (P * e) = P * e := by rw [← mul_assoc, heP, mul_assoc, hee]
      have h1 : (∑ i : Fin t, E (Fin.castSucc i)) * (P * e) = (ρ - 1) • (P * e) := by
        have h2 := congrArg (· * e) hN
        simp only [add_mul, mul_assoc] at h2
        rw [heQ, smul_mul_assoc] at h2
        rw [sub_smul, one_smul, ← h2, add_sub_cancel_right]
      obtain ⟨k, hk, hρ⟩ := eigen_sum_commuting_idempotents t (fun i => E (Fin.castSucc i)) (P * e) (ρ - 1)
        (fun i => hE _) (fun i j => hEE _ _) hEQ hQQ hz h1
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      rw [Nat.cast_succ, ← hρ, sub_add_cancel]

end SymPlGH.Evaluation.Odd.Structure
