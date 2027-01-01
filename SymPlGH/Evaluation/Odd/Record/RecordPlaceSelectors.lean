module

public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# Selectors at the places of the centre (Lemma 15.17)

Lemma 15.17 (the positions of `Z`; the `Z` controls are orthogonal projections; on an opened copy the matrix on
centre points is a scalar magic matrix, hence a
permutation; the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`).

For position images `a_i` at the places `i` of the centre, self-adjoint orthogonal idempotents of a record whose sum
is absorbed by `c₀`, and a bijection `σ` from the blocks of a vacuum onto the places, the selectors `g_k := a_(σ k)`
are self-adjoint idempotents whose sum is absorbed by `c₀` (`RecordDatum.placeSelector_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The selectors at the places of the centre are self-adjoint idempotents summing to `c₀` under `c₀`**
(Lemma 15.17). -/
theorem placeSelector_laws {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (a : ι → R.Reg → L.K) (σ : κ → ι)
    (hσ : Function.Bijective σ) (has : ∀ i, R.star (a i) = a i)
    (hao : ∀ i i', R.prod (a i) (a i') = if i = i' then a i else 0) {c₀ : R.Reg → L.K}
    (ha1 : R.prod c₀ (∑ i, a i) = c₀) :
    (∀ k, R.star (a (σ k)) = a (σ k)) ∧ (∀ k, R.prod (a (σ k)) (a (σ k)) = a (σ k)) ∧
      R.prod c₀ (∑ k, a (σ k)) = c₀ := by
  refine ⟨fun k => has (σ k), fun k => by rw [hao]; exact ite_eq_left rfl, ?_⟩
  rw [Function.Bijective.sum_comp hσ a]
  exact ha1

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
