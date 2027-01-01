module

public import SymPlGH.Paper.BitVectors.Frame
public import SymPlGH.Paper.IsingFamiliesTorusPrimeSamples

/-!
# The bit vectors of a block at every prime sample (Lemma 21.3)

Lemma 21.3 for a nonhard reduced block with an invertible quotient, with any
number of colours on each side.

* `exists_coreGridFrame_primeSamples`: a frame of bit vectors and a monomial
  parametrisation of the tables satisfying the saturated cross relations such
  that at every prime sample `c` and all `η j` are positive rational numbers,
  the `η j` different from `1`.
* `exists_torusParametrisation_primeSamples`: the same for the monomial
  parametrisation of the Ising torus between the two sides.
* `dimension_eq_zero_of_subsingleton`: when one side has one colour, a frame
  has no bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- **Lemma 21.3, with the last assertion at every prime sample.** For a
nonhard reduced block with an invertible quotient there are a frame of bit
vectors and a monomial parametrisation of the torus such that, at every tuple
of distinct primes, the prime sample is `c ∏ j, η j ^ [s j ≠ s' j]` with `c` and
all `η j` positive rational numbers and the `η j` different from `1`; and in any
such expression of the prime sample, `c` and the `η j` are of this kind. -/
theorem exists_coreGridFrame_primeSamples
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (G : D.DressedCoreGridFrame) (g : ℕ) (exponent : Dom 0 × Dom 1 → Fin g → ℤ),
      IsMonomialParametrisation D exponent ∧
      ∀ (p : Fin g → ℕ) (prime : ∀ t, (p t).Prime), Function.Injective p →
        (∃ (scale : ℚ) (parameter : Fin G.dimension → ℚ),
          0 < scale ∧ (∀ i, 0 < parameter i ∧ parameter i ≠ 1) ∧
          ∀ x y, (monomialPoint exponent (primeTuple p prime) (x, y) : Qbar) =
            algebraMap ℚ Qbar scale *
              cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (parameter h))
                (GridFrame.leftBit G x) (GridFrame.rightBit G y)) ∧
        ∀ (scale : Qbar) (parameter : Fin G.dimension → Qbar),
          (∀ x y, (monomialPoint exponent (primeTuple p prime) (x, y) : Qbar) =
            scale * cubeCoordinateProduct parameter (GridFrame.leftBit G x) (GridFrame.rightBit G y)) →
          (∃ c : ℚ, 0 < c ∧ scale = algebraMap ℚ Qbar c) ∧
            ∀ j, ∃ η : ℚ, 0 < η ∧ η ≠ 1 ∧ parameter j = algebraMap ℚ Qbar η := by
  obtain ⟨G⟩ := D.nonempty_coreGridFrame positiveLeft positiveRight reduced zeroFree invertible notHard
  obtain ⟨g, _, _, _, left, right, base, parameter, complete⟩ :=
    D.exists_actualCrossLaurentExponents positiveLeft positiveRight reduced zeroFree notHard
  let E := pureGridLaurentExponent left right base parameter
  let exponent : Dom 0 × Dom 1 → Fin g → ℤ := fun x =>
    E ((leftDomainEquiv l r).symm x.1) ((rightDomainEquiv l r).symm x.2)
  have dresser (z : Fin g → Qbarˣ) : laurentDresser E z = monomialPoint exponent z := rfl
  have parametrisation : IsMonomialParametrisation D exponent := fun N =>
    (complete N).trans (exists_congr fun z => by rw [dresser])
  refine ⟨G, g, exponent, parametrisation, fun p prime distinct => ⟨?_, ?_⟩⟩
  · exact GridFrame.primeSample_rationalGrid G reduced positiveLeft exponent parametrisation p prime distinct
  · exact fun scale param grid => GridFrame.primeSample_parameters G reduced positiveLeft exponent
      parametrisation p prime distinct scale param grid

/-- When the left side has one colour, a frame of bit vectors has no bit. -/
theorem dimension_eq_zero_of_subsingleton (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (positiveLeft : 0 < l) [Subsingleton (Dom 0)] : G.dimension = 0 := by
  have classes : Fintype.card (Fin q) ≤ 1 :=
    (Fintype.card_le_of_surjective _ (D.quotientClass_surjective reduced 0)).trans
      (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have live : 0 < Fintype.card (Fin q) :=
    Fintype.card_pos_iff.mpr ⟨D.quotientClass (leftDomainEquiv l r ⟨0, positiveLeft⟩).val⟩
  have size := Fintype.card_congr G.leftClass
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at size classes live
  have power : 2 ^ G.dimension ≤ 1 := by
    have countLive : 0 < G.count := Nat.pos_of_mul_pos_right (size ▸ live)
    calc 2 ^ G.dimension ≤ G.count * 2 ^ G.dimension := Nat.le_mul_of_pos_left _ countLive
      _ = q := size.symm
      _ ≤ 1 := classes
  by_contra nonzero
  have : 2 ≤ 2 ^ G.dimension := Nat.le_self_pow nonzero 2
  omega

private theorem cubeCoordinateProduct_of_eq_zero {K : Type} [CommMonoid K] {d : ℕ} (zero : d = 0)
    (parameter : Fin d → K) (s s' : Cube d) : cubeCoordinateProduct parameter s s' = 1 := by
  subst zero
  simp [cubeCoordinateProduct]

/-- **Lemma 21.3 at every prime sample of the Ising torus.** For a nonhard
reduced block with an invertible quotient, the Ising torus between the two
sides has an injective monomial parametrisation onto it, and there is a frame
of bit vectors such that at every tuple of distinct primes the point of the
torus is `c ∏ j, η j ^ [s j ≠ s' j]` with `c` and all `η j` positive rational
numbers and the `η j` different from `1`; in any such expression of that
point, `c` and the `η j` are of this kind. -/
theorem exists_torusParametrisation_primeSamples
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (G : D.DressedCoreGridFrame) (n : ℕ) (ε : Dom 0 × Dom 1 → Fin n → ℤ),
      Function.Injective (monomialMap ε Qbarˣ) ∧
      (monomialMap ε Qbarˣ).range = isingTorus D 0 1 Qbar ∧
      ∀ (p : Fin n → ℕ) (prime : ∀ t, (p t).Prime), Function.Injective p →
        (∃ (scale : ℚ) (parameter : Fin G.dimension → ℚ),
          0 < scale ∧ (∀ i, 0 < parameter i ∧ parameter i ≠ 1) ∧
          ∀ x y, (monomialMap ε Qbarˣ (primeTuple p prime) (x, y) : Qbar) =
            algebraMap ℚ Qbar scale *
              cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (parameter h))
                (GridFrame.leftBit G x) (GridFrame.rightBit G y)) ∧
        ∀ (scale : Qbar) (parameter : Fin G.dimension → Qbar),
          (∀ x y, (monomialMap ε Qbarˣ (primeTuple p prime) (x, y) : Qbar) =
            scale * cubeCoordinateProduct parameter (GridFrame.leftBit G x) (GridFrame.rightBit G y)) →
          (∃ c : ℚ, 0 < c ∧ scale = algebraMap ℚ Qbar c) ∧
            ∀ j, ∃ η : ℚ, 0 < η ∧ η ≠ 1 ∧ parameter j = algebraMap ℚ Qbar η := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)
  · obtain ⟨shore, large⟩ := large
    exact exists_isingTorusParametrisation_primeSamples D positiveLeft positiveRight large reduced
      zeroFree invertible notHard
  have small (shore : Fin 2) : Subsingleton (Dom shore) :=
    Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp fun h => large ⟨shore, h⟩)
  have : Subsingleton (Dom 0) := small 0
  have : Subsingleton (Dom 1) := small 1
  obtain ⟨G⟩ := D.nonempty_coreGridFrame positiveLeft positiveRight reduced zeroFree invertible notHard
  have flat := dimension_eq_zero_of_subsingleton D G reduced positiveLeft
  have : IsEmpty (Fin G.dimension) := by rw [flat]; infer_instance
  obtain ⟨n, ε, param⟩ := isingTorus_monomialParametrisation.{0} D 0 1
  obtain ⟨injective, range, _, _⟩ := param Qbar
  refine ⟨G, n, ε, injective, range, fun p prime _ => ⟨?_, ?_⟩⟩
  · let x₀ := leftDomainEquiv l r ⟨0, positiveLeft⟩
    let y₀ := rightDomainEquiv l r ⟨0, positiveRight⟩
    refine ⟨∏ t, ((p t : ℚ)) ^ ε (x₀, y₀) t, fun i => isEmptyElim i,
      Finset.prod_pos fun t _ => zpow_pos (Nat.cast_pos.mpr (prime t).pos) _,
      fun i => isEmptyElim i, fun x y => ?_⟩
    rw [cubeCoordinateProduct_of_eq_zero flat, mul_one, Subsingleton.elim x x₀, Subsingleton.elim y y₀]
    exact monomialPoint_primeTuple ε p prime (x₀, y₀)
  · intro scale parameter grid
    let x₀ := leftDomainEquiv l r ⟨0, positiveLeft⟩
    let y₀ := rightDomainEquiv l r ⟨0, positiveRight⟩
    refine ⟨⟨∏ t, ((p t : ℚ)) ^ ε (x₀, y₀) t,
      Finset.prod_pos fun t _ => zpow_pos (Nat.cast_pos.mpr (prime t).pos) _, ?_⟩,
      fun j => isEmptyElim j⟩
    have h := grid x₀ y₀
    rw [cubeCoordinateProduct_of_eq_zero flat, mul_one] at h
    rw [← h]
    exact monomialPoint_primeTuple ε p prime (x₀, y₀)

end SymPlGH.Paper.IsingFamilies
