module

public import SymPlGH.Decision.Arithmetic.CyclotomicTorsion

/-!
# The cyclotomic field `ℚ(ζ_N)` inside `ℂ`

Theorem 41.3 chooses a positive even period `N`. The work is over `K = ℚ(ζ_N)` before external
normalization; Section 42 (the matrices have entries in `K₀ = ℚ(ζ_h)`).

* `zetaC N = exp(2πi/N)`, a primitive `N`-th root of unity (`zetaC_primitive`).
* `cycField N = ℚ(ζ_N)` as an intermediate field of `ℂ/ℚ`, of degree `φ(N)` (`finrank_cycField`), containing every
  `N`-th root of unity (`mem_cycField`) and the subfield they generate (`cyclotomicClosure_le_cycField`).
* `aeval_minpoly_zeta`: two primitive `N`-th roots of unity have one minimal polynomial over `ℚ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Arithmetic

open Polynomial IntermediateField

/-- The primitive root `exp (2πi/N)`. -/
def zetaC (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- **The cyclotomic field `ℚ(ζ_N)` inside `ℂ`.** -/
abbrev cycField (N : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zetaC N}

variable {N : ℕ}

/-- For `0 < N`, `zetaC N = exp(2πi/N)` is a primitive `N`-th root of unity. -/
theorem zetaC_primitive (hN : 0 < N) : IsPrimitiveRoot (zetaC N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

/-- For `0 < N`, `zetaC N` is integral over `ℚ`. -/
theorem zetaC_integral (hN : 0 < N) : IsIntegral ℚ (zetaC N) :=
  ((zetaC_primitive hN).isIntegral hN).tower_top

/-- For `0 < N`, the cyclotomic field `cycField N = ℚ(ζ_N)` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_cycField (hN : 0 < N) : FiniteDimensional ℚ (cycField N) :=
  IntermediateField.adjoin.finiteDimensional (zetaC_integral hN)

/-- Every primitive `n`-th root of unity in `ℂ` is a root of the minimal polynomial over `ℚ` of any other (the
minimal polynomial is the cyclotomic polynomial). -/
theorem aeval_minpoly_zeta {n : ℕ} (hn : 0 < n) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ n) (hz : IsPrimitiveRoot z n) :
    aeval z (minpoly ℚ ζ) = 0 := by
  have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
  rw [← cyclotomic_eq_minpoly_rat hζ hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (isRoot_cyclotomic_iff.mpr hz)

/-- **The degree of `ℚ(ζ_N)` is `φ(N)`.** -/
theorem finrank_cycField (hN : 0 < N) : Module.finrank ℚ (cycField N) = N.totient := by
  rw [IntermediateField.adjoin.finrank (zetaC_integral hN),
    ← Polynomial.cyclotomic_eq_minpoly_rat (zetaC_primitive hN) hN, Polynomial.natDegree_cyclotomic]

/-- The root of unity `zetaC N` lies in the cyclotomic field `cycField N`. -/
theorem zetaC_mem (N : ℕ) : zetaC N ∈ cycField N := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

/-- **Every `N`-th root of unity lies in `ℚ(ζ_N)`.** -/
theorem mem_cycField (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1) : z ∈ cycField N := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨k, -, rfl⟩ := (zetaC_primitive hN).eq_pow_of_pow_eq_one hz
  exact pow_mem (zetaC_mem N) k

/-- A number that is zero or an `N`-th root of unity lies in `ℚ(ζ_N)`. -/
theorem mem_cycField_of_rootOrZero (hN : 0 < N) {z : ℂ} (hz : z = 0 ∨ z ^ N = 1) : z ∈ cycField N := by
  rcases hz with rfl | hz
  · exact zero_mem _
  · exact mem_cycField hN hz

end SymPlGH.Decision.Arithmetic
