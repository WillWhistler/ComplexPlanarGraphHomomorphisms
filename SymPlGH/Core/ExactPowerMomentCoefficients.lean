module

public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery

/-!
# Lifting power-moment coefficients to the exact field

With distinct exact nodes and exact values of the first moments,
the Lagrange coefficient rows recover the spectral coefficients
in the same field, even when the expansion was first proved
in an overfield.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical BigOperators

/-- Existence of exact coefficients recovering a value from its power moments. -/
theorem exists_exact_powerMomentCoefficients
    {K L X : Type*} [Field K] [Field L] {r : ℕ}
    (embed : K →+* L) (node : Fin r → K) (distinct : Function.Injective node)
    (moment : ℕ → X → K) (coefficient : Fin r → X → L)
    (read : ∀ n x, embed (moment n x) =
      ∑ j, embed (node j) ^ n * coefficient j x) :
    ∃ exactCoefficient : Fin r → X → K,
      (∀ i x, embed (exactCoefficient i x) = coefficient i x) ∧
      ∀ n x, moment n x = ∑ j, node j ^ n * exactCoefficient j x := by
  let basis (i : Fin r) := Lagrange.basis Finset.univ node i
  let recovered (i : Fin r) (x : X) := ∑ k : Fin r, (basis i).coeff k.val * moment k.val x
  have cardinalBasis (i j : Fin r) :
      (∑ n : Fin r, (basis i).coeff n.val * node j ^ n.val) = if i = j then 1 else 0 := by
    rw [← lagrangeBasis_eval_eq_coeffSum node distinct i j]
    by_cases same : i = j
    · subst j
      simp [Lagrange.eval_basis_self (fun a _ b _ hab => distinct hab) (Finset.mem_univ i)]
    · simp [same, Lagrange.eval_basis_of_ne same (Finset.mem_univ j)]
  have recoveredRead (i : Fin r) (x : X) : embed (recovered i x) = coefficient i x := by
    calc
      embed (recovered i x) = ∑ n : Fin r, ∑ j : Fin r,
          embed ((basis i).coeff n.val) * (embed (node j)^n.val * coefficient j x) := by
        simp only [recovered, map_sum, map_mul, read, Finset.mul_sum]
      _ = ∑ j : Fin r, embed (∑ n : Fin r, (basis i).coeff n.val * node j ^ n.val) * coefficient j x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_sum, map_mul, map_pow, Finset.sum_mul, mul_assoc]
      _ = coefficient i x := by
        simp only [cardinalBasis, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨recovered, recoveredRead, fun n x => embed.injective ?_⟩
  simp only [map_sum, map_mul, map_pow, recoveredRead]
  exact read n x

end SymPlGH
