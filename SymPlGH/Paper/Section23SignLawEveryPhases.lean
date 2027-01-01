module

public import SymPlGH.Paper.Section23CommonCharacterEveryPhases

/-!
# Lemma 23.1 and Theorem 23.3 for the factorisation of Theorem 22.8

Lemma 23.1 (its last sentence) and the sign law, Theorem 23.3, for the factorisation of
Theorem 22.8 as printed: with the bit vectors `s(x)`, `s'(y)` and the number `m` of Lemma 21.3,
any sample `z₀` of Lemma 22.4, any numbering of the Gram classes at `z₀` by `[m]`, and every
choice of phases with the Gram phases at `z₀`.

* `shoreLaw_of_samePhaseProducts`: a character law of the moments passes between two families
  of nonzero phases with the same products `θ_x conj θ_{x'}` on each index.
* `separation_bits_signLaw`: Theorem 22.8 at these data, and for every choice of its phases,
  Lemma 23.1 (each moment `s ↦ M_{s,a}(d)` is zero or a multiple of a character) and
  Theorem 23.3 (`M_{s,a}(d) = (-1)^{b(d)·s} M_{0,a}(d)` with one `b(d)` for all indices) on
  both sides.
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

/-- A character law of the moments passes between two families of nonzero phases with the same
products `θ_x conj θ_{x'}` on each index. -/
theorem shoreLaw_of_samePhaseProducts {l m e : ℕ} (a : Fin l → Fin m) (w : Fin l → Word e)
    (θ θ₂ : Fin l → ℂ) (hθ : ∀ x, θ x ≠ 0)
    (same : ∀ x x', a x = a x' → θ₂ x * conj (θ₂ x') = θ x * conj (θ x'))
    {b : ℕ → Fin e → Bool} (law : ∀ d i s, shoreProfile a w θ d i s =
      shoreProfile a w θ d i 0 * chi (b d) s) :
    ∀ d i s, shoreProfile a w θ₂ d i s = chi (b d) s * shoreProfile a w θ₂ d i 0 := by
  classical
  obtain ⟨c, -, hθ₂⟩ := exists_indexConstant_of_samePhaseProducts a θ θ₂ hθ same
  have prof : ∀ n i s, shoreProfile a w θ₂ n i s = c i ^ n * shoreProfile a w θ n i s := by
    intro n i s
    unfold shoreProfile
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [hθ₂ x, hx.2.1, mul_pow]
  intro d i s
  rw [prof, prof, law]
  ring

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open SeparationBits in
open Classical in
/-- **Lemma 23.1 and the sign law (Theorem 23.3)**, for the factorisation of Theorem 22.8 as
printed: with the bit vectors `s(x)`, `s'(y)` and the number `m` of Lemma 21.3 (any bijections
`leftBits`, `rightBits` of the twin classes with `[m] × 𝔽₂^e` with the conclusions of that
lemma), any sample `z₀` of Lemma 22.4 and any numbering `a`, `a'` of the Gram classes at `z₀`
by `[m]`, the factorisation of Theorem 22.8 exists; and for every family of phases `θ`, `θ'`
with the Gram phases at `z₀` (the phases of that factorisation), writing `M_{s,a}(d)` for the
sum of `θ_x^d` over the colours with the bit vector `s` and the index `a` (`shoreProfile`):
each function `s ↦ M_{s,a}(d)` is zero or a multiple of a character (Lemma 23.1), and for every
degree `d` there is `b(d)` with `M_{s,a}(d) = (-1)^{b(d)·s} M_{0,a}(d)` for every bit vector `s`
and index `a` (Theorem 23.3); likewise on the right with its own `b'(d)`. -/
theorem separation_bits_signLaw_core (lifted : LiftedTable (complexTable F B))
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
            (∀ n, FrameInputs (shoreProfile a
              (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ n)) ∧
            (∀ n, FrameInputs (shoreProfile a'
              (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2)
                θ' n))) ∧
          ∀ (θ : Fin l → ℂ) (θ' : Fin r → ℂ),
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) →
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) →
            (∀ d i, shoreProfile a (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ d i = 0 ∨
              ∃ (b : Fin e → Bool) (c : ℂ), ∀ s, shoreProfile a (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ d i s = c * chi b s) ∧
            (∀ d i, shoreProfile a' (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ' d i = 0 ∨
              ∃ (b : Fin e → Bool) (c : ℂ), ∀ s, shoreProfile a' (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ' d i s = c * chi b s) ∧
            ∃ (b b' : ℕ → Fin e → Bool),
              (∀ d i s, shoreProfile a (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ d i s =
                chi (b d) s * shoreProfile a (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ d i 0) ∧
              (∀ d i s, shoreProfile a' (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ' d i s =
                chi (b' d) s * shoreProfile a' (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ' d i 0) := by
  obtain ⟨q, D, c, g, exponent, hc, hBlock, complete, bits, samples, rest⟩ :=
    separation_bits_probes lifted notHard
  refine ⟨q, D, c, g, exponent, hc, hBlock, complete, bits, samples, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  refine ⟨(rest e m leftBits rightBits torus primes avoid X).1, fun a a' ha ha' => ?_⟩
  have fac := (rest e m leftBits rightBits torus primes avoid X).2 a a' ha ha'
  refine ⟨fac, fun θ₂ θ₂' g₂ g₂' => ?_⟩
  obtain ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, frL,
    frR⟩ := fac
  obtain ⟨bL, lawL⟩ := shoreLaw_of_frames _ _ _ frL
  obtain ⟨bR, lawR⟩ := shoreLaw_of_frames _ _ _ frR
  have sameL : ∀ x x', a x = a x' → θ₂ x * conj (θ₂ x') = θ x * conj (θ x') := by
    intro x x' hxx
    have e1 := g₂ x x'
    rw [h12 x x', ite_cond_eq_true _ _ (eq_true hxx), ite_cond_eq_true _ _ (eq_true hxx)] at e1
    exact e1.symm
  have sameR : ∀ y y', a' y = a' y' → θ₂' y * conj (θ₂' y') = θ' y * conj (θ' y') := by
    intro y y' hyy
    have e1 := g₂' y y'
    rw [h13 y y', ite_cond_eq_true _ _ (eq_true hyy), ite_cond_eq_true _ _ (eq_true hyy)] at e1
    exact e1.symm
  have L := shoreLaw_of_samePhaseProducts a _ θ θ₂ (fun x => (h2 x).ne_zero) sameL lawL
  have R := shoreLaw_of_samePhaseProducts a' _ θ' θ₂' (fun y => (h3 y).ne_zero) sameR lawR
  refine ⟨fun d i => ?_, fun d i => ?_, bL, bR, L, R⟩
  · exact Or.inr ⟨bL d, _, fun s => (L d i s).trans (mul_comm _ _)⟩
  · exact Or.inr ⟨bR d, _, fun s => (R d i s).trans (mul_comm _ _)⟩

end SymPlGH.Paper
