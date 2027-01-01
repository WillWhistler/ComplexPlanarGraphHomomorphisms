module

public import SymPlGH.Paper.Section23CommonCharacter

/-!
# Lemma 23.2 for every choice of the Gram phases

Lemma 23.2 of the paper for the factorisation of Theorem 22.8: the phases of that factorisation
are the Gram phases at `z₀`, which fix them up to one constant per index. The conclusion of the
lemma does not depend on that choice: for every family of phases with the Gram phases at `z₀`,
at each degree all indices whose moments do not all vanish have the same bit vector `b_a`.

* `hasCommonCharacter_of_samePhaseProducts`: the conclusion of the lemma passes between two
  families of nonzero phases with the same products `θ_x conj θ_{x'}` on each index.
* `separation_bits_commonCharacter_everyPhases`: Lemma 23.2 for the factorisation of
  Theorem 22.8 with the bit vectors and the number `m` of Lemma 21.3, any sample of Lemma 22.4,
  any numbering of the Gram classes, and every choice of phases with the Gram phases at `z₀`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open SymPlGH.Structure.Cross (complexTable unitPhase cubeWord)
open scoped Matrix BigOperators ComplexConjugate

section Transfer

variable {l m e : ℕ}

/-- Two families of phases with the same products `θ_x conj θ_{x'}` on each index differ by one
nonzero constant per index. -/
theorem exists_indexConstant_of_samePhaseProducts (a : Fin l → Fin m) (θ θ₂ : Fin l → ℂ)
    (hθ : ∀ x, θ x ≠ 0)
    (same : ∀ x x', a x = a x' → θ₂ x * conj (θ₂ x') = θ x * conj (θ x')) :
    ∃ c : Fin m → ℂ, (∀ i, c i ≠ 0) ∧ ∀ x, θ₂ x = c (a x) * θ x := by
  classical
  have hθ₂ : ∀ x, θ₂ x ≠ 0 := by
    intro x h0
    have h := same x x rfl
    rw [h0, zero_mul] at h
    exact mul_ne_zero (hθ x) ((map_ne_zero _).mpr (hθ x)) h.symm
  refine ⟨fun i => if h : ∃ x, a x = i then θ₂ h.choose / θ h.choose else 1, fun i => ?_,
    fun x => ?_⟩
  · dsimp only
    split_ifs with h
    · exact div_ne_zero (hθ₂ _) (hθ _)
    · exact one_ne_zero
  · have hx : ∃ y, a y = a x := ⟨x, rfl⟩
    simp only [hx, dite_true]
    set x0 := hx.choose
    have hx0 : a x0 = a x := hx.choose_spec
    have h1 := same x x0 hx0.symm
    have h00 := same x0 x0 rfl
    have hc : conj (θ x0) ≠ 0 := (map_ne_zero _).mpr (hθ x0)
    rw [div_mul_eq_mul_div, eq_div_iff (hθ x0)]
    apply mul_right_cancel₀ hc
    linear_combination (-θ₂ x) * h00 + θ₂ x0 * h1

/-- **The conclusion of Lemma 23.2 does not depend on the choice of phases**: for two families
of nonzero phases with the same products `θ_x conj θ_{x'}` on each index, the moment profiles of
one have one character for all indices if and only if those of the other do; here one way. -/
theorem hasCommonCharacter_of_samePhaseProducts (a : Fin l → Fin m) (w : Fin l → Word e)
    (θ θ₂ : Fin l → ℂ) (hθ : ∀ x, θ x ≠ 0)
    (same : ∀ x x', a x = a x' → θ₂ x * conj (θ₂ x') = θ x * conj (θ x'))
    (h : HasCommonCharacter (shoreProfile a w θ)) :
    HasCommonCharacter (shoreProfile a w θ₂) := by
  classical
  obtain ⟨c, hc, hθ₂⟩ := exists_indexConstant_of_samePhaseProducts a θ θ₂ hθ same
  have prof : ∀ n i s, shoreProfile a w θ₂ n i s = c i ^ n * shoreProfile a w θ n i s := by
    intro n i s
    unfold shoreProfile
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [hθ₂ x, hx.2.1, mul_pow]
  intro d i i' b b' hi hi' hb hb'
  have nz : ∀ j, shoreProfile a w θ₂ d j ≠ 0 → shoreProfile a w θ d j ≠ 0 := by
    intro j hj h0
    apply hj
    funext s
    rw [prof, congrFun h0 s, Pi.zero_apply, mul_zero]
  have law : ∀ j (k : Fin e → Bool), (∀ s, shoreProfile a w θ₂ d j s =
      chi k s * shoreProfile a w θ₂ d j 0) →
      ∀ s, shoreProfile a w θ d j s = chi k s * shoreProfile a w θ d j 0 := by
    intro j k hk s
    have := hk s
    rw [prof, prof] at this
    apply mul_left_cancel₀ (pow_ne_zero d (hc j))
    rw [this]
    ring
  exact h d i i' b b' (nz i hi) (nz i' hi') (law i b hb) (law i' b' hb')

end Transfer

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open SeparationBits in
open Classical in
/-- **Lemma 23.2 (one character for all indices)**, for the factorisation of Theorem 22.8 as
printed, for every choice of its phases: with the bit vectors and the number `m` of Lemma 21.3,
any sample `z₀` of Lemma 22.4 and any numbering `a`, `a'` of the Gram classes at `z₀` by `[m]`,
the factorisation of Theorem 22.8 exists, and for every family of phases `θ`, `θ'` with the Gram
phases at `z₀` (the phases of that factorisation), writing `M_{s,a}(d)` for the sum of `θ_x^d`
over the colours with the bit vector `s` and the index `a`, at each degree all indices that do
not vanish at `d` have the same bit vector `b_a`; on both sides. -/
theorem separation_bits_commonCharacter_everyPhases_core (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K) (g : ℕ)
      (exponent : Fin l → Fin r → Fin g → ℤ),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
        ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      (∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits) ∧
      (∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        Nonempty (FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)) ∧
      ∀ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits → PrimeSampleBits D exponent leftBits rightBits →
        ∀ (avoid : MvPolynomial (Fin g) ℂ)
          (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid),
        (∃ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y')) ∧
        ∀ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') →
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') →
          (∃ (scale : ℂ) (θ : Fin l → ℂ) (θ' : Fin r → ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
            (κ : Fin e → ℂ) (t t' : ℕ),
            scale ≠ 0 ∧ (∀ x, IsTorsion (θ x)) ∧ (∀ y, IsTorsion (θ' y)) ∧
            (∀ i j, IsTorsion (H i j)) ∧ H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
            (∀ j, κ j ≠ 0 ∧ κ j ≠ 1 ∧ κ j ≠ -1) ∧
            (∀ x y, complexTable F B x y = scale * θ x * θ' y * H (a x) (a' y) *
              cubeCoordinateProduct κ
                (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2
                (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) ∧
            0 < t ∧ 0 < t' ∧
            (∀ i (σ : Cube e), Fintype.card {x // a x = i ∧
              (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = σ} = t) ∧
            (∀ i (σ : Cube e), Fintype.card {y // a' y = i ∧
              (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = σ} = t') ∧
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) ∧
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) ∧
            HasCommonCharacter (shoreProfile a
              (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ) ∧
            HasCommonCharacter (shoreProfile a'
              (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ')) ∧
          ∀ (θ : Fin l → ℂ) (θ' : Fin r → ℂ),
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) →
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) →
            HasCommonCharacter (shoreProfile a
              (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ) ∧
            HasCommonCharacter (shoreProfile a'
              (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ') := by
  obtain ⟨q, D, c, g, exponent, hc, hBlock, complete, bits, samples, rest⟩ :=
    separation_bits_commonCharacter lifted notHard
  refine ⟨q, D, c, g, exponent, hc, hBlock, complete, bits, samples, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  refine ⟨(rest e m leftBits rightBits torus primes avoid X).1, fun a a' ha ha' => ?_⟩
  have fac := (rest e m leftBits rightBits torus primes avoid X).2 a a' ha ha'
  refine ⟨fac, fun θ₂ θ₂' g₂ g₂' => ?_⟩
  obtain ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, cL,
    cR⟩ := fac
  refine ⟨hasCommonCharacter_of_samePhaseProducts a _ θ θ₂ (fun x => (h2 x).ne_zero)
      (fun x x' hxx => ?_) cL,
    hasCommonCharacter_of_samePhaseProducts a' _ θ' θ₂' (fun y => (h3 y).ne_zero)
      (fun y y' hyy => ?_) cR⟩
  · have e1 := g₂ x x'
    rw [h12 x x', ite_cond_eq_true _ _ (eq_true hxx), ite_cond_eq_true _ _ (eq_true hxx)] at e1
    exact e1.symm
  · have e1 := g₂' y y'
    rw [h13 y y', ite_cond_eq_true _ _ (eq_true hyy), ite_cond_eq_true _ _ (eq_true hyy)] at e1
    exact e1.symm

end SymPlGH.Paper
