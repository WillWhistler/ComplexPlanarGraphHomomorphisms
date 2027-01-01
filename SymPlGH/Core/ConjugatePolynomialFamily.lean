module

public import SymPlGH.Core.ConjugatePolynomialIdentity

/-!
# Finite polynomial tests on conjugate coordinates

A common sample from any infinite coordinate box avoids all
nonzero members of a finite polynomial family.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial

/-- A family of nonzero polynomials avoids some point of every large enough box of conjugate pairs. -/
theorem exists_conjugate_box_avoiding {ι κ : Type*} [Fintype κ]
    (P : κ → MvPolynomial (ι ⊕ ι) ℂ) (nonzero : ∀ a, P a ≠ 0)
    (real imag : ι → Set ℝ) (realInfinite : ∀ j, (real j).Infinite)
    (imagInfinite : ∀ j, (imag j).Infinite) :
    ∃ u v : ι → ℝ, (∀ j, u j ∈ real j) ∧ (∀ j, v j ∈ imag j) ∧
      let z (j : ι) := (u j : ℂ) + Complex.I * (v j : ℂ)
      ∀ a, eval (Sum.elim z (star ∘ z)) (P a) ≠ 0 := by
  classical
  by_contra! fails
  have identity : (∏ a, P a) = 0 := by
    apply mvPolynomial_eq_of_eval_conjugate_box _ _ real imag realInfinite imagInfinite
    intro u v hu hv
    have absent := fails u v hu hv
    dsimp only at absent
    push Not at absent
    obtain ⟨a, zero⟩ := absent
    dsimp only
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ a) zero
  exact (Finset.prod_ne_zero_iff.mpr (fun a _ => nonzero a)) identity

end SymPlGH
