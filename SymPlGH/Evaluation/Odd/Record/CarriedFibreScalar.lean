module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The carried fibres of a passage that is scalar on the points (Lemma 15.17)

Lemma 15.17
(the readers of the fused letters, the projections of the points of `J`).

For a code passage `c_D` whose blocks `B_(x'x)` sum to the identity over the input point
(`∑_x B_(x'x) = 1`, the row law of a magic array) and are scalars, the carried fibre `E'_x' = ∑_x B_(x'x) ρ_x` is a
combination `∑_x t_(x'x) ρ_x` with `∑_x t_(x'x) = 1`; so if every `ρ_x` has trace `d`, every carried fibre
has trace `d` (`trace_carriedFibre_of_scalar`, `trace_carriedFibre_of_checkerboard`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X]

/-- **The carried fibres have the common trace of the fibres** when the blocks of the code passage are scalars
summing to the identity over the input point. -/
theorem trace_carriedFibre_of_scalar (cD : Matrix (Y × X) (X × Y) ℂ) (t : X → X → ℂ)
    (hsc : ∀ x' x, codeBlock cD x' x = t x' x • (1 : Matrix Y Y ℂ))
    (hrow : ∀ x', ∑ x, codeBlock cD x' x = 1) (ρ : X → Matrix Y Y ℂ) (d : ℂ) (hρ : ∀ x, (ρ x).trace = d)
    (x' : X) : (carriedFibre cD ρ x').trace = d := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [← hρ x', Matrix.trace, Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
  have ht : ∑ x, t x' x = 1 := by
    have h := hrow x'
    simp only [hsc, ← Finset.sum_smul] at h
    obtain ⟨y⟩ := hY
    have e := congrFun (congrFun h y) y
    simpa using e
  rw [carriedFibre, Matrix.trace_sum]
  simp only [hsc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hρ, smul_eq_mul]
  rw [← Finset.sum_mul, ht, one_mul]

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
