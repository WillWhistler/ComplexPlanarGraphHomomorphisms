module

public import SymPlGH.Core.BoundedMonomialFeatures

/-!
# Explicit coefficients in the bounded monomial feature basis

The bounded feature table contains each total-degree at most `n`
monomial exactly once. A polynomial of that degree is therefore the
finite sum of those monomials weighted by its actual coefficient
lookup. This removes the noncomputable span-coordinate choice from
the generator action's algebraic formula.
-/

@[expose] public section

namespace SymPlGH

variable (C F : Type) [Fintype C] [DecidableEq C] [Field F]

/-- Bounded exponents are determined by their finitely supported functions. -/
theorem boundedExponentFinsupp_injective (n : ℕ) :
    Function.Injective
      (boundedExponentFinsupp C n) := by
  intro e f hef
  apply Subtype.ext
  funext c
  apply Fin.ext
  simpa [boundedExponentFinsupp] using
    congrArg (fun g : C →₀ ℕ => g c) hef

/-- The explicit coefficient lookup reconstructs every polynomial
of degree at most `n`. -/
theorem boundedMonomial_coefficient_expansion (n : ℕ)
    (p : MvPolynomial C F) (hp : p.totalDegree ≤ n) :
    ∑ e : BoundedMonomialExponent C n,
        p.coeff (boundedExponentFinsupp C n e) •
          boundedMonomial C F n e = p := by
  classical
  apply MvPolynomial.ext
  intro s
  have hcoeff :
      (∑ e : BoundedMonomialExponent C n,
          p.coeff (boundedExponentFinsupp C n e) •
            boundedMonomial C F n e).coeff s =
        ∑ e : BoundedMonomialExponent C n,
          if boundedExponentFinsupp C n e = s then
            p.coeff (boundedExponentFinsupp C n e)
          else 0 := by
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [boundedMonomial_eq_monomial,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    split <;> simp_all [eq_comm]
  rw [hcoeff]
  by_cases hs : p.coeff s = 0
  · rw [hs]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : boundedExponentFinsupp C n e = s
    · simp [he, hs]
    · simp [he]
  · have hsupport : s ∈ p.support := by
      exact MvPolynomial.mem_support_iff.mpr hs
    have hdegree : s.sum (fun _ k => k) ≤ n :=
      (MvPolynomial.le_totalDegree hsupport).trans hp
    obtain ⟨e, he⟩ :=
      boundedExponentFinsupp_surjective_of_sum_le C n s hdegree
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro f _ hfe
      have hne : boundedExponentFinsupp C n f ≠ s := by
        intro hf
        exact hfe ((boundedExponentFinsupp_injective C n)
          (hf.trans he.symm))
      simp [hne]
    · simp

end SymPlGH
