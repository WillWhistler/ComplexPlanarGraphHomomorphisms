module

public import SymPlGH.Paper.QuadraticPhaseTypeSymmetric

/-!
# Sums of a function of the form (Q) over one coordinate

Lemma 10.8(b) of the paper. Let `Φ` be a function of the form (Q) on `Ξ × Ξ'`
(zero, or a nonzero number times a quadratic phase on one coset of a subgroup
and zero off it: `IsQuadraticMark`). Then any two nonzero values of
`Ψ(u) = ∑_{u'} Φ(u, u')` differ by a root of unity whose order divides twice the
exponent of `Ξ`.

The proof is the one of the paper: `Ψ` is again of the form (Q)
(`IsQuadraticMark.sum_snd`), and two nonzero values of a function of the form
(Q) on a group killed by `k` differ by a root of unity of order dividing `2k`
(`IsQuadraticMark.div_pow_eq_one`).
-/

@[expose] public section

namespace SymPlGH.Paper.QuadraticPhase

variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

/-- **Lemma 10.8(b)**: for `Φ` of the form (Q) on `Ξ × Ξ'`, the quotient of two
nonzero values of `u ↦ ∑_{u'} Φ(u, u')` is a root of unity whose `2k`th power is
one, `k` the exponent of `Ξ`. -/
theorem IsQuadraticMark.sum_snd_div_pow_eq_one {Φ : A × B → ℂ} (hΦ : IsQuadraticMark Φ)
    {u u' : A} (hu : ∑ v : B, Φ (u, v) ≠ 0) (hu' : ∑ v : B, Φ (u', v) ≠ 0) :
    ((∑ v : B, Φ (u, v)) / ∑ v : B, Φ (u', v)) ^ (2 * AddMonoid.exponent A) = 1 :=
  hΦ.sum_snd.div_pow_eq_one (fun a => AddMonoid.exponent_nsmul_eq_zero a) hu hu'

/-- **Lemma 10.8(b)**, the order: for `Φ` of the form (Q) on `Ξ × Ξ'`, the quotient
of two nonzero values of `u ↦ ∑_{u'} Φ(u, u')` is a root of unity, and its order
divides twice the exponent of `Ξ`. -/
theorem IsQuadraticMark.orderOf_sum_snd_div_dvd {Φ : A × B → ℂ} (hΦ : IsQuadraticMark Φ)
    {u u' : A} (hu : ∑ v : B, Φ (u, v) ≠ 0) (hu' : ∑ v : B, Φ (u', v) ≠ 0) :
    IsOfFinOrder ((∑ v : B, Φ (u, v)) / ∑ v : B, Φ (u', v)) ∧
      orderOf ((∑ v : B, Φ (u, v)) / ∑ v : B, Φ (u', v)) ∣ 2 * AddMonoid.exponent A := by
  have h := hΦ.sum_snd_div_pow_eq_one hu hu'
  refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_, ?_, h⟩, orderOf_dvd_of_pow_eq_one h⟩
  exact Nat.mul_pos two_pos (AddMonoid.exponent_pos_of_exists (Fintype.card A) Fintype.card_pos
    fun a => card_nsmul_eq_zero)

end SymPlGH.Paper.QuadraticPhase
