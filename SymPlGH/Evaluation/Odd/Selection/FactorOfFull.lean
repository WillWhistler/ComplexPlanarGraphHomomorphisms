module

public import SymPlGH.Evaluation.Odd.Selection.MatchingCut
public import Mathlib.Data.Matrix.Basis

/-!
# The component hypothesis for a full cut algebra (Lemma 15.16)

Lemma 15.16: `B := L ⊗_A H` is the sum of the endomorphism algebras of the `h_L h_R` columns, copies of `M_m`,
and `S Sᵛ = B`. On one column the cut algebra is a full matrix
algebra; then its centre is the scalars, an element commuting with every matrix being a scalar
(`factor_of_full`), and in particular `MatchingCutAlgebra.Factor` holds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

/-- If the grades span all matrices, the centre of `⊕ C_g` is the scalars. -/
theorem factor_of_full {ι G : Type} [Fintype ι] [DecidableEq ι]
    (part : G → Submodule ℂ (Matrix ι ι ℂ)) (full : ∀ x, x ∈ ⨆ g, part g)
    (z : Matrix ι ι ℂ) (_ : z ∈ ⨆ g, part g) (comm : ∀ c ∈ ⨆ g, part g, z * c = c * z) :
    ∃ t : ℂ, z = t • (1 : Matrix ι ι ℂ) := by
  obtain ⟨t, ht⟩ := mem_range_scalar_of_commute_single (M := z) fun i j _ =>
    (comm _ (full (single i j 1))).symm
  exact ⟨t, by rw [← ht, scalar_apply, smul_one_eq_diagonal]⟩

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
