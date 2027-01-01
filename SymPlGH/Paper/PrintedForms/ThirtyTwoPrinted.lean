module

public import SymPlGH.Paper.OrderEightFamily.FamilyFiniteType

/-!
# Theorem 50.22: the thirty-two matrices

For each of the thirty-two matrices `N = C^{ε,j,k,l}`:

* (a) for every plane multigraph `G`, loops allowed, the value `Z_N(G)` lies in
  `{0} ∪ {u (1 + i)^k : u⁴ = 1}`;
* (b) every gadget of `N` with one or two terminals has a torsion value;
* (c) `N` has finite type.

The value set is read in `ℂ`. Part (a) is the statement over `ℚ(i)` carried into `ℂ` by the
embedding that sends the square root of `-1` of `ℚ(i)` to `i`.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open SymPlGH.Paper.OrderEightFamily

/-- The value set `{0} ∪ {u (1 + i)^k : u⁴ = 1, k ≥ 0}` in `ℂ`. -/
def IsGaussValueComplex (z : ℂ) : Prop :=
  z = 0 ∨ ∃ (u : ℂ) (k : ℕ), u ^ 4 = 1 ∧ z = u * (1 + Complex.I) ^ k

theorem isGaussValueComplex_toComplex {z : GaussianRat} (h : IsGaussValue z) :
    IsGaussValueComplex (toComplex z) := by
  rcases h with rfl | ⟨u, k, hu, rfl⟩
  · exact Or.inl (map_zero _)
  · refine Or.inr ⟨toComplex u, k, ?_, ?_⟩
    · rw [← map_pow, hu, map_one]
    · rw [map_mul, map_pow, map_add, map_one, toComplex_gaussI]

/-- **Theorem 50.22 (the thirty-two matrices).** For each of the thirty-two matrices
`N = C^{ε,j,k,l}`: (a) for every plane multigraph `G`, loops allowed, the value `Z_N(G)` lies in
`{0} ∪ {u (1 + i)^k : u⁴ = 1}`; (b) every gadget of `N` with one or two terminals has a torsion
value; (c) `N` has finite type. -/
theorem thirtyTwo_printed_core (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      IsGaussValueComplex (partitionFunction G (family e j k l))) ∧
    ((∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 1,
        SymPlGH.HasTorsionRatios f) ∧
      (∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 2,
        SymPlGH.HasTorsionRatios f)) ∧
    SymPlGH.Paper.FiniteType (family e j k l) := by
  refine ⟨fun G hG => ?_, ⟨family_oneTerminal_torsion e j k l,
    family_twoTerminal_torsion e j k l⟩, family_finiteType e j k l⟩
  rw [← familyMatrix_map, partitionFunction_map]
  exact isGaussValueComplex_toComplex (family_value G e j k l hG)

end SymPlGH.Paper.PrintedForms
