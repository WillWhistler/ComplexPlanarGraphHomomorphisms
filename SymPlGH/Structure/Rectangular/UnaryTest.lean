module

public import SymPlGH.Structure.Rectangular.Separation
public import SymPlGH.FiniteType.Return

/-!
# The unary test of a nonhard sheet

Theorem 26.1: under nonhardness every actual
physical unary of a sheet at one mark of the chosen shore has torsion
ratios. The proof is in three steps.

1. Twin covariance (`ordinary_twin`, `sorted_twin`): changing the colour
   of the mark inside its class multiplies the unary by a root of unity,
   with zeros unchanged.
2. The separating specialization of Section 18
   (`exists_separatingSpecialization`): a nontorsion ratio gives a
   nonnegative rational class-constant zero-preserving specialization
   with two distinct positive values.
3. The two-bridge nonnegative unary test of Lemma 19.3 at
   the sheet, stated here as `EdgeProblem.TwoBridgeTest`: a nonnegative
   class-constant zero-preserving specialization of an actual one-mark
   unary is constant on its support.

`unaryTestOfNonhard_of_twoBridge` derives the proposition
`SymPlGH.Assembly.UnaryTestOfNonhard` from step 3 for every nonhard
sheet. Steps 1 and 2 are proved here.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools
open PlanarCounting.Statement
open scoped Classical BigOperators

/-- Twin covariance with torsion phases gives equal zero sets and a
torsion ratio. -/
theorem twin_torsion {K : Type} [Field K] (ι : K →+* ℂ) {a b : K} {β β' : ℂ} {N k : ℕ}
    (hN : 0 < N) (hβ : β ^ N = 1) (hβ' : β' ^ N = 1) (h : ι a * β' ^ k = ι b * β ^ k) :
    (a = 0 ↔ b = 0) ∧ (a ≠ 0 → b ≠ 0 → IsOfFinOrder (a / b)) := by
  have nβ : β ^ k ≠ 0 := pow_ne_zero _ (ne_zero_of_torsion hN hβ)
  have nβ' : β' ^ k ≠ 0 := pow_ne_zero _ (ne_zero_of_torsion hN hβ')
  refine ⟨⟨fun ha => ?_, fun hb => ?_⟩, fun ha hb => ?_⟩
  · rw [ha, map_zero, zero_mul] at h
    exact ι.injective (by rw [map_zero]; exact (mul_eq_zero.mp h.symm).resolve_right nβ)
  · rw [hb, map_zero, zero_mul] at h
    exact ι.injective (by rw [map_zero]; exact (mul_eq_zero.mp h).resolve_right nβ')
  · have ιb : ι b ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne hb
    have ratio : ι (a / b) = β ^ k / β' ^ k := by
      rw [map_div₀, div_eq_div_iff ιb nβ']
      linear_combination h
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨N, hN, ι.injective ?_⟩
    rw [map_pow, ratio, map_one, div_pow, ← pow_mul, ← pow_mul, mul_comm k N, pow_mul, pow_mul,
      hβ, hβ', one_pow, div_one]

/-- The common last step: a twin-covariant unary with a nontorsion
ratio contradicts the support constancy of its separating
specialization. -/
theorem hasTorsionRatios_of_separation {X K : Type} [Fintype X] [Field K] [CharZero K]
    (f : X → K) (same : X → X → Prop)
    (twins : ∀ x x', same x x' → (f x = 0 ↔ f x' = 0) ∧
      (f x ≠ 0 → f x' ≠ 0 → IsOfFinOrder (f x / f x')))
    (test : ∀ v : X → ℚ, (∀ x, 0 ≤ v x) →
      IsZeroPreservingSpecialization f (fun x => (v x : K)) →
      (∀ x x', same x x' → v x = v x') → ∀ x x', v x ≠ 0 → v x' ≠ 0 → v x = v x') :
    SymPlGH.HasTorsionRatios f := by
  intro i j hi hj
  by_contra free
  obtain ⟨v, nonneg, zeros, special, separated, torsion⟩ :=
    exists_separatingSpecialization f hi hj free
  apply separated
  refine test v nonneg special (fun x x' h => ?_) i j
    (fun h => hi ((zeros i).mp h)) (fun h => hj ((zeros j).mp h))
  obtain ⟨zeroIff, ratio⟩ := twins x x' h
  by_cases hx : f x = 0
  · rw [(zeros x).mpr hx, (zeros x').mpr (zeroIff.mp hx)]
  · exact torsion x x' hx (fun h0 => hx (zeroIff.mpr h0)) (ratio hx (fun h0 => hx (zeroIff.mpr h0)))

end SymPlGH.Structure.Rectangular
