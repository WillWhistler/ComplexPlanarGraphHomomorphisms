module

public import SymPlGH.Paper.Section22SeparationFull
public import SymPlGH.Paper.Section23SignLawEveryPhases
public import SymPlGH.Paper.Section23MomentCharacter

/-!
# Lemmas 23.1, 23.2 and Theorem 23.3 for every parametrisation of the Ising torus

The factorisation of Theorem 22.8 is read along any parametrisation `z ↦ 𝒯(z)` of the Ising torus
by monomials, with the bit vectors and the number `m` of Lemma 21.3, any sample `z₀` of Lemma 22.4,
any numbering of the Gram classes at `z₀`, and every choice of phases with the Gram phases at `z₀`.

* `separation_bits_commonCharacter_everyPhases_full`: **Lemma 23.2** (one character for all
  indices).
* `separation_bits_signLaw_full`: **Lemma 23.1** and **Theorem 23.3** (the sign law).
* `separation_bits_momentCharacter_full`: the last assertion of Lemma 23.1, for the factorisation
  of Theorem 22.8.
* `PrintedFirstD.lemma_23_1_full`: **Lemma 23.1**, both assertions.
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

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open SeparationBits in
open Classical in
/-- **Lemma 23.2 (one character for all indices)**, for the factorisation of Theorem 22.8 as
printed, for every parametrisation `z ↦ 𝒯(z)` of the Ising torus by monomials and every choice of
its phases: with the bit vectors and the number `m` of Lemma 21.3, any sample `z₀` of Lemma 22.4 and
any numbering `a`, `a'` of the Gram classes at `z₀` by `[m]`, the factorisation of Theorem 22.8
exists, and for every family of phases `θ`, `θ'` with the Gram phases at `z₀` (the phases of that
factorisation), writing `M_{s,a}(d)` for the sum of `θ_x^d` over the colours with the bit vector
`s` and the index `a`, at each degree all indices that do not vanish at `d` have the same bit
vector `b_a`; on both sides. -/
theorem separation_bits_commonCharacter_everyPhases_full (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ), ∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) →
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
  obtain ⟨q, D, c, hc, hBlock, param₀, rest⟩ := separation_bits_probes_full lifted notHard
  refine ⟨q, D, c, hc, hBlock, param₀, fun g exponent param => ?_⟩
  obtain ⟨bits, samples, rest⟩ := rest g exponent param
  refine ⟨bits, samples, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  refine ⟨(rest e m leftBits rightBits torus primes avoid X).1, fun a a' ha ha' => ?_⟩
  obtain ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, frL,
    frR⟩ := (rest e m leftBits rightBits torus primes avoid X).2 a a' ha ha'
  refine ⟨⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hasCommonCharacter_of_frames frL, hasCommonCharacter_of_frames frR⟩, fun θ₂ θ₂' g₂ g₂' => ?_⟩
  refine ⟨hasCommonCharacter_of_samePhaseProducts a _ θ θ₂ (fun x => (h2 x).ne_zero)
      (fun x x' hxx => ?_) (hasCommonCharacter_of_frames frL),
    hasCommonCharacter_of_samePhaseProducts a' _ θ' θ₂' (fun y => (h3 y).ne_zero)
      (fun y y' hyy => ?_) (hasCommonCharacter_of_frames frR)⟩
  · have e1 := g₂ x x'
    rw [h12 x x', ite_cond_eq_true _ _ (eq_true hxx), ite_cond_eq_true _ _ (eq_true hxx)] at e1
    exact e1.symm
  · have e1 := g₂' y y'
    rw [h13 y y', ite_cond_eq_true _ _ (eq_true hyy), ite_cond_eq_true _ _ (eq_true hyy)] at e1
    exact e1.symm

/-- **Lemma 23.2 (one character for all indices).** The printed statement: `separation_bits_commonCharacter_everyPhases_full`. -/
alias separation_bits_commonCharacter_everyPhases := separation_bits_commonCharacter_everyPhases_full

open SeparationBits in
open Classical in
/-- **Lemma 23.1 and the sign law (Theorem 23.3)**, for the factorisation of Theorem 22.8 as
printed, for every parametrisation `z ↦ 𝒯(z)` of the Ising torus by monomials: with the bit vectors
`s(x)`, `s'(y)` and the number `m` of Lemma 21.3 (any bijections `leftBits`, `rightBits` of the twin
classes with `[m] × 𝔽₂^e` with the conclusions of that lemma), any sample `z₀` of Lemma 22.4 and any
numbering `a`, `a'` of the Gram classes at `z₀` by `[m]`, the factorisation of Theorem 22.8 exists;
and for every family of phases `θ`, `θ'` with the Gram phases at `z₀` (the phases of that
factorisation), writing `M_{s,a}(d)` for the sum of `θ_x^d` over the colours with the bit vector `s`
and the index `a` (`shoreProfile`): each function `s ↦ M_{s,a}(d)` is zero or a multiple of a
character (Lemma 23.1), and for every degree `d` there is `b(d)` with
`M_{s,a}(d) = (-1)^{b(d)·s} M_{0,a}(d)` for every bit vector `s` and index `a` (Theorem 23.3);
likewise on the right with its own `b'(d)`. -/
theorem separation_bits_signLaw_full (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ), ∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) →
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
  obtain ⟨q, D, c, hc, hBlock, param₀, rest⟩ := separation_bits_probes_full lifted notHard
  refine ⟨q, D, c, hc, hBlock, param₀, fun g exponent param => ?_⟩
  obtain ⟨bits, samples, rest⟩ := rest g exponent param
  refine ⟨bits, samples, ?_⟩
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

/-- **Theorem 23.3 (the sign law).** The printed statement: `separation_bits_signLaw_full`. -/
alias separation_bits_signLaw := separation_bits_signLaw_full

open SeparationBits in
open Classical in
/-- **Lemma 23.1, last assertion**: for a matrix without magnitudes whose bipartite problem is not
`#P`-hard, with the factorisation of Theorem 22.8 (for every parametrisation of the Ising torus by
monomials, the bit vectors and the number `m` of Lemma 21.3, any sample `z₀` of Lemma 22.4, any
numbering `a`, `a'` of the Gram classes at `z₀`, and every family of phases `θ`, `θ'` with the Gram
phases at `z₀`): for each index and degree the moment `s ↦ M_{s,a}(d)` is zero or a multiple of a
character, on both sides. -/
theorem separation_bits_momentCharacter_full (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ), ∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) →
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
              ∃ (b : Fin e → Bool) (c : ℂ), ∀ s, shoreProfile a' (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ' d i s = c * chi b s) := by
  obtain ⟨q, D, c, hc, hBlock, param₀, rest⟩ := separation_bits_signLaw_full lifted notHard
  refine ⟨q, D, c, hc, hBlock, param₀, fun g exponent param => ?_⟩
  obtain ⟨bits, samples, rest⟩ := rest g exponent param
  refine ⟨bits, samples, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  refine ⟨(rest e m leftBits rightBits torus primes avoid X).1, fun a a' ha ha' => ?_⟩
  obtain ⟨fac, law⟩ := (rest e m leftBits rightBits torus primes avoid X).2 a a' ha ha'
  refine ⟨fac, fun θ θ' gL gR => ?_⟩
  obtain ⟨L, R, -⟩ := law θ θ' gL gR
  exact ⟨L, R⟩

end SymPlGH.Paper

namespace SymPlGH.Paper.PrintedFirstD

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools
open SymPlGH.Structure.Rectangular SymPlGH.Structure SymPlGH.Assembly
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.Boolean (Cube tensor W)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles SymPlGH.Core
open SymPlGH.Paper.MomentCharacter SymPlGH.Structure.Characters SymPlGH.Structure.Grid
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Paper.SeparationBits
open SymPlGH.Structure.Cross (complexTable unitPhase cubeWord)
open scoped BigOperators Classical Matrix ComplexConjugate

/-- **Lemma 23.1 (a moment is a character of the bit vector)**, as printed, both assertions. Let
`B` be a matrix, read with two sides, whose bipartite problem is not `#P`-hard. Let each left
colour `x` have a bit vector `s(x)`, an index `a(x)` and a nonzero number `θ_x`, each pair of a bit
vector and an index carried by the same number `t` of left colours, and let the pullback `Y` of
`W(ρ)`, `0 < ρ_j < 1`, and the binary `Gr = [a(x) = a(x')] θ_x conj θ_x'` on the left colours form
an insertable list (a paid typed language `L` holding both from the left to the left). Then for each
index `b` and degree `d` the function `u ↦ M_{u,b}(d)` is zero or a multiple of a character `χ_β`.
In particular this holds for a matrix without magnitudes whose bipartite problem is not `#P`-hard,
with the factorisation of Theorem 22.8: for every parametrisation of the Ising torus by monomials,
the bit vectors and the number `m` of Lemma 21.3, any sample `z₀` of Lemma 22.4, any numbering of
the Gram classes at `z₀`, and every family of phases with the Gram phases at `z₀` (the phases of
the factorisation), on each side, for each index and degree, the moment is zero or a multiple of a
character. -/
theorem lemma_23_1_full :
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation →
      ∀ {e m : ℕ} (s : Fin l → Cube e) (a : Fin l → Fin m) (θ : Fin l → ℂ), (∀ x, θ x ≠ 0) →
      ∀ (t : ℕ), (∀ u c, (Finset.univ.filter fun x => s x = u ∧ a x = c).card = t) →
      ∀ (ρ : Fin e → ℝ), (∀ j, 0 < ρ j ∧ ρ j < 1) →
      ∀ (E : ExactFieldPresentation)
        (L : PaidLabels (unmarkedPresentation F B).symmetricBlockPresentation E
          (crossDomains l r))
        (Y Gr : Matrix (Fin (l + r)) (Fin (l + r)) E.K), L.Holds Y 0 0 → L.Holds Gr 0 0 →
        (∀ x x', E.complexEmbedding
            (Y (TwinPhaseCompletionData.leftDomainEquiv l r x).val
              (TwinPhaseCompletionData.leftDomainEquiv l r x').val) =
            (tensor ρ (s x) (s x') : ℂ)) →
        (∀ x x', E.complexEmbedding
            (Gr (TwinPhaseCompletionData.leftDomainEquiv l r x).val
              (TwinPhaseCompletionData.leftDomainEquiv l r x').val) =
            if a x = a x' then θ x * conj (θ x') else 0) →
        ∀ (b : Fin m) (d : ℕ), (∀ u, bitIndexMoment s a θ d u b = 0) ∨
          ∃ (β : Cube e) (c : ℂ), ∀ u, bitIndexMoment s a θ d u b = c * booleanCharacter β u) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      LiftedTable (complexTable F B) →
      ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation →
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ), ∀ N : crossDomains l r 0 × crossDomains l r 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ N : crossDomains l r 0 × crossDomains l r 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) →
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
              ∃ (b : Fin e → Bool) (c : ℂ), ∀ s, shoreProfile a' (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) θ' d i s = c * chi b s)) :=
by
  refine ⟨?_, fun F B lifted notHard =>
    SymPlGH.Paper.separation_bits_momentCharacter_full lifted notHard⟩
  intro l r F B notHard e m s a θ hθ t fibre ρ hρ E L Y Gr hY hGr readY readGr b d
  rcases Nat.eq_zero_or_pos t with ht | tpos
  · left
    intro u
    have hempty : (Finset.univ.filter fun x => s x = u ∧ a x = b) = ∅ := by
      rw [← Finset.card_eq_zero, fibre u b, ht]
    simp only [bitIndexMoment, hempty, Finset.sum_empty]
  · exact moment_character F B notHard s a θ hθ tpos fibre ρ hρ E L Y Gr hY hGr readY readGr b d

/-- **Lemma 23.1 (a moment is a character of the bit vector).** The printed statement: `lemma_23_1_full`. -/
alias lemma_23_1_printed := lemma_23_1_full

end SymPlGH.Paper.PrintedFirstD
