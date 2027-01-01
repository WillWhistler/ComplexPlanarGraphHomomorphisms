module

public import SymPlGH.Evaluation.Odd.Record.StateActPinned

/-!
# StateActContract

The column contraction and the two scales (Lemmas 15.16 and 15.17): the pinned value of the pair action contracted
with a range column of the copy, with the root, turn and chart scales, is the scaled leg in transported
coordinates (`w_contract`, `contract_scale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

/-- Contracting a single pin gives the scaled sum of the pinned terms, reindexed. -/
theorem single_pin_contract {L : ExactFieldPresentation} {R : RecordDatum L}
    {H W : List (Fin R.letters)} {V X : Type} [Fintype V]
    (P : Matrix (WordIdx R.letterDim W) (WordIdx R.letterDim (H ++ W)) ℂ)
    (C : Matrix (WordIdx R.letterDim H) (WordIdx R.letterDim []) ℂ)
    (e : WordIdx R.letterDim H ≃ V) (u : WordIdx R.letterDim W → X)
    (E : V → ℂ) (M : V → Matrix X X ℂ) (r ξ c κ : ℂ)
    (hp : ∀ i a j, P i ((appendEquiv R.letterDim H W).symm (a, j)) = c * M (e a) (u i) (u j))
    (hc : ∀ a, C a () = E (e a)) (hs : r * ξ * c = κ) :
    (r * ξ) • (P * colExt W C) = (κ • ∑ v, E v • M v).submatrix u u := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp (appendEquiv R.letterDim H W).symm, Fintype.sum_prod_type,
    ← Equiv.sum_comp e (fun v => E v * M v (u i) (u j))]
  simp only [colExt, Matrix.of_apply, Equiv.apply_symm_apply, hp, hc, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hs]
  ring

/-- From `ξ r c² = a` with `c ≠ 0`, `r ξ c = a / c`. -/
theorem contract_scale (r ξ c a : ℂ) (hc : c ≠ 0) (h : ξ * r * c ^ 2 = a) :
    r * ξ * c = a / c := by
  rw [eq_div_iff hc, ← h]
  ring

end SymPlGH.Evaluation.Odd.Record.RecordDatum
