module

public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms

/-!
# An atom under a partition of the unit

Lemma 15.17,
Lemma 13.19 (the slot readers of a point are orthogonal projections summing to the identity over the places).

For an atom `c` of an algebra of central elements and a family `p_k` of its self-adjoint idempotents, pairwise
orthogonal and summing to the unit, exactly one `k₁` has `c p_(k₁) = c`, and `c p_k = 0` for the others
(`LetterAlgebra.IsAtom.unique_of_partition`). The same holds for any `c ≠ 0` when each `c p_k` is a scalar multiple
of `c` and the partition laws hold after multiplication by `c` (`RecordDatum.unique_of_scalar_partition`), the form
in which the checking rule gives the coefficients of a structural code map on copies: scalars on
each common unit component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

/-- **One surviving index of a partition at an element, from scalars on its component** (Lemma 15.17, the checking rule:
the coefficients of a structural code map on copies are scalars on each common unit component): for `c ≠ 0` and a
family `p_k` that is idempotent, pairwise orthogonal and complete after multiplication by `c`, with `c p_k = t_k c`
for scalars `t_k`, `c p_(k₁) = c` at exactly one `k₁` and `c p_k = 0` at the others. -/
theorem unique_of_scalar_partition (hR : R.Laws) {c : R.Reg → L.K} (hc0 : c ≠ 0) {κ : Type} [Fintype κ]
    (p : κ → R.Reg → L.K) (hidem : ∀ k, R.prod c (R.prod (p k) (p k)) = R.prod c (p k))
    (horth : ∀ k k', k ≠ k' → R.prod c (R.prod (p k) (p k')) = 0) (hsum : ∑ k, R.prod c (p k) = c)
    (hscal : ∀ k, ∃ t : L.K, R.prod c (p k) = t • c) :
    ∃ k₁, R.prod c (p k₁) = c ∧ ∀ k, k ≠ k₁ → R.prod c (p k) = 0 := by
  choose t ht using hscal
  have hinj : Function.Injective fun s : L.K => s • c := smul_left_injective L.K hc0
  have hprod : ∀ k k', R.prod c (R.prod (p k) (p k')) = (t k * t k') • c := by
    intro k k'
    rw [← R.prod_assoc hR, ht k, R.prod_smul_left, ht k', smul_smul]
  have hsq : ∀ k, t k * t k = t k := by
    intro k
    apply hinj
    simp only
    rw [← hprod, hidem, ht]
  have hpair : ∀ k k', k ≠ k' → t k * t k' = 0 := by
    intro k k' hk
    apply hinj
    simp only
    rw [← hprod, horth k k' hk, zero_smul]
  have hs : (∑ k, t k) • c = c := by
    rw [Finset.sum_smul, ← Finset.sum_congr rfl fun k _ => ht k, hsum]
  have hex : ∃ k₁, t k₁ ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hc0
    rw [← hs, Finset.sum_eq_zero fun k _ => hne k, zero_smul]
  obtain ⟨k₁, hk₁⟩ := hex
  have h1 : t k₁ = 1 := mul_left_cancel₀ hk₁ ((hsq k₁).trans (mul_one _).symm)
  refine ⟨k₁, by rw [ht, h1, one_smul], fun k hk => ?_⟩
  have h0 : t k = 0 := by
    have e := hpair k₁ k (Ne.symm hk)
    rwa [h1, one_mul] at e
  rw [ht, h0, zero_smul]

namespace LetterAlgebra

variable {P : R.LetterAlgebra laws ls}

end LetterAlgebra

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
