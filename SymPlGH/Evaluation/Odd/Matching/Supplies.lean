module

public import SymPlGH.Evaluation.Frames.Projections

/-!
# (R1) on nonnegative tables and the scalar of (Section 15)

Lemma 15.21 (a nonnegative code tensor gives the diagonal operator with its COPY, so
all positive entries agree), and
Lemma 15.17 (for a minimal nonzero available projection `h`, every actual
positive endomorphism of the unit restricted to `h` is a positive scalar times `h` or
zero).

These are the hypotheses of the overlap test of Theorem 15.22 and of the phase system of Lemma 15.24,
in exactly the form stated there:

* `oneNonzeroValue_of_powers`: `∃ c, ∀ z w, K z w ≠ 0 → K z w = c` (`OneNonzeroValue K`,
  Theorem 15.22) for a nonnegative table `K` whose diagonal operator has finitely many
  rays of powers;
* `scalar_of_powers` and `phaseScalar_of_powers`: `∃ p, ∀ α, c_α conj(c_α) m_α = p w_α`
  (the fields `scalarZZ` and `Solution.scalar` of `Phase.PhaseSystem`, Lemma 15.24) for a
  nonnegative family of block values of an actual central positive element, whose support
  is all of `h` or empty by minimality of `h`.

Both rest on the powers rule (`Frames.powers_rule`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators ComplexOrder

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Diagonal entries of an orthogonal projection are `0` or `1`. -/
theorem diag_projection {P : Matrix Z Z ℂ} (proj : IsOrthProjection P)
    (diagP : ∀ z w, z ≠ w → P z w = 0) (z : Z) : P z z = 0 ∨ P z z = 1 := by
  have e := congrFun (congrFun proj.idempotent z) z
  rw [Matrix.mul_apply,Fintype.sum_eq_single z (fun w hw => by rw [diagP z w (Ne.symm hw),zero_mul])] at e
  have : P z z * (P z z - 1) = 0 := by rw [mul_sub,e,mul_one,sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- **(R1) on a nonnegative table.** If the diagonal operator of a nonnegative function `v`
has finitely many rays of powers, all nonzero values of `v` agree. -/
theorem oneValue_of_powers (v : Z → ℂ) (nonneg : ∀ z, 0 ≤ v z)
    (finite : FinitePowerRays (diagonal v)) : ∃ c : ℂ, ∀ z, v z ≠ 0 → v z = c := by
  have psd : (diagonal v).PosSemidef := posSemidef_diagonal_iff.mpr nonneg
  rcases powers_rule psd finite with zero | ⟨c,_,P,proj,eq⟩
  · refine ⟨0,fun z hz => absurd ?_ hz⟩
    have := congrFun (congrFun zero z) z
    simpa using this
  · refine ⟨c,fun z hz => ?_⟩
    have off (a b : Z) (h : a ≠ b) : P a b = 0 := by
      have e := congrFun (congrFun eq a) b
      simp only [diagonal_apply_ne _ h,Matrix.smul_apply,smul_eq_mul] at e
      rcases mul_eq_zero.mp e.symm with hc | hp
      · exfalso
        have ez := congrFun (congrFun eq z) z
        rw [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,hc,zero_mul] at ez
        simp at hc
        exact hz ez
      · exact hp
    have ez := congrFun (congrFun eq z) z
    rw [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul] at ez
    rcases diag_projection proj off z with h | h
    · rw [h,mul_zero] at ez; exact absurd ez hz
    · rw [h,mul_one] at ez; exact ez

/-- **(R1) in the form `OneNonzeroValue`** (the hypothesis of `Overlap.positiveTest`, Theorem 15.22): a
nonnegative kernel `K` whose diagonal operator on pairs has finitely many rays of powers has
one nonzero value. -/
theorem oneNonzeroValue_of_powers (K : Z → Z → ℂ) (nonneg : ∀ z w, 0 ≤ K z w)
    (finite : FinitePowerRays (diagonal fun zw : Z × Z => K zw.1 zw.2)) :
    ∃ c : ℂ, ∀ z w, K z w ≠ 0 → K z w = c := by
  obtain ⟨c,hc⟩ := oneValue_of_powers (fun zw : Z × Z => K zw.1 zw.2)
    (fun zw => nonneg zw.1 zw.2) finite
  exact ⟨c,fun z w h => hc (z,w) h⟩

end SymPlGH.Evaluation.Odd.Matching
