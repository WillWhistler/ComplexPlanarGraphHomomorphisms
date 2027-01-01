module

public import SymPlGH.Paper.IsingFamiliesPrimeSamples
public import SymPlGH.Paper.IsingTorus.Torus

/-!
# Prime samples of the parametrised Ising torus (Lemma 21.3)

The monomial parametrisation of the Ising torus between the two sides
(`isingTorus_monomialParametrisation`) is a monomial parametrisation of the
tables satisfying the saturated cross relations, when one shore has more than
one colour. Hence Lemma 21.3 holds at every prime sample of that
parametrisation.

* `isMonomialParametrisation_of_range_eq_isingTorus`: the bridge.
* `exists_isingTorusParametrisation_primeSamples`: Lemma 21.3 at every prime
  sample of the parametrisation of the Ising torus.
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

/-- A monomial parametrisation of the Ising torus between the two sides, over
the algebraic numbers, is a monomial parametrisation of the tables satisfying
the saturated cross relations. -/
theorem isMonomialParametrisation_of_range_eq_isingTorus
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    {n : ℕ} (ε : Dom 0 × Dom 1 → Fin n → ℤ)
    (range : (monomialMap ε Qbarˣ).range = isingTorus D 0 1 Qbar) :
    IsMonomialParametrisation D ε := by
  intro N
  constructor
  · intro h
    have mem : N ∈ (monomialMap ε Qbarˣ).range := by
      rw [range]
      exact mem_isingTorus_of_respectsActualCrossRelations D h
    obtain ⟨z, hz⟩ := mem
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, rfl⟩
    apply respectsActualCrossRelations_of_mem_isingTorus D large
    rw [← range]
    exact ⟨z, rfl⟩

/-- **Lemma 21.3 at every prime sample of the Ising torus.** For a nonhard
reduced block with an invertible quotient, the Ising torus between the two
sides has an injective monomial parametrisation onto it, and there is a frame
of bit vectors such that at every tuple of distinct primes the point of the
torus is `c ∏ j, η j ^ [s j ≠ s' j]` with `c` and all `η j` positive rational
numbers and the `η j` different from `1`; in any such expression of that
point, `c` and the `η j` are of this kind. -/
theorem exists_isingTorusParametrisation_primeSamples
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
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
  obtain ⟨G⟩ := D.nonempty_dressedCoreGridFrame positiveLeft positiveRight large reduced zeroFree
    invertible notHard
  obtain ⟨n, ε, param⟩ := isingTorus_monomialParametrisation.{0} D 0 1
  obtain ⟨injective, range, _, _⟩ := param Qbar
  have parametrisation := isMonomialParametrisation_of_range_eq_isingTorus D large ε range
  refine ⟨G, n, ε, injective, range, fun p prime distinct => ⟨?_, ?_⟩⟩
  · exact GridFrame.primeSample_rationalGrid G reduced positiveLeft ε parametrisation p prime distinct
  · exact fun scale param grid => GridFrame.primeSample_parameters G reduced positiveLeft ε
      parametrisation p prime distinct scale param grid

end SymPlGH.Paper.IsingFamilies
