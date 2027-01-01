module

public import SymPlGH.Core.Finite.FiniteSUnitEquationHeight

/-!
# The finite-subspace interface for unit equations

ESS Theorem 2.1 (obtained using the absolute Subspace Theorem at §10,
Proposition 10.1, and the small-solution argument) puts all solutions
of a fixed unit equation into finitely many proper linear subspaces.
The theorem is not available in pinned Mathlib.  We record its exact
qualitative specialization as a proposition, with no axiom or proof
claim, and prove elementary consequences of such a cover.
-/

@[expose] public section

namespace SymPlGH
namespace UnitEquation

universe u

variable {K : Type*} [Field K] {ι : Type u} [Fintype ι]

/-- A weighted unit-equation solution with coordinates in one
finitely generated multiplicative group.  The coefficients are units,
and no nondegeneracy is imposed: ESS Theorem 2.1 covers all solutions. -/
def weightedUnitSolutions (H : Subgroup Kˣ) (c : ι → Kˣ) : Set (ι → Kˣ) :=
  {x | (∀ i, x i ∈ H) ∧ (∑ i, (c i : K) * (x i : K)) = 1}

/-- The nondegenerate part of a weighted unit equation: no nonempty
subsum of the weighted coordinates is zero. -/
def nondegenerateWeightedUnitSolutions
    (H : Subgroup Kˣ) (c : ι → Kˣ) : Set (ι → Kˣ) :=
  {x | x ∈ weightedUnitSolutions H c ∧
    ∀ T : Finset ι, T.Nonempty →
      (∑ i ∈ T, (c i : K) * (x i : K)) ≠ 0}

/-- The nondegenerate weighted version of the same unit-to-field
conversion. -/
theorem nondegenerateSolutions_finite_of_nondegenerateWeighted_finite
    (H : Subgroup Kˣ)
    (hfinite : (nondegenerateWeightedUnitSolutions H (fun _ : ι => 1)).Finite) :
    (nondegenerateSolutions (ι := ι) H).Finite := by
  classical
  let coe : (ι → Kˣ) → (ι → K) := fun x i => (x i : K)
  apply (hfinite.image coe).subset
  intro y hy
  let x : ι → Kˣ := fun i => Classical.choose (hy.1 i)
  have hxmem (i : ι) : x i ∈ H := (Classical.choose_spec (hy.1 i)).1
  have hxy (i : ι) : (x i : K) = y i := (Classical.choose_spec (hy.1 i)).2
  refine ⟨x, ?_, ?_⟩
  · refine ⟨⟨hxmem, ?_⟩, ?_⟩
    · simpa [weightedUnitSolutions, hxy] using hy.2.1
    · intro T hT
      simpa [Nondegenerate, hxy] using hy.2.2 T hT
  · funext i
    exact hxy i

end UnitEquation
end SymPlGH
