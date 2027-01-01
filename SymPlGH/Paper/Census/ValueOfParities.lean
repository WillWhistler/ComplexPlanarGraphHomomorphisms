module

public import SymPlGH.Paper.Census.Interfaces

/-!
# The value from the two parities, on one multigraph

The proof of the value set in Theorem 50.1 uses planarity only through the two parities of
Section 50.4. On any multigraph where the two parities hold, the value of `C₈` lies in `Ω`.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example

/-- **The value from the two parities, on one multigraph.** -/
theorem partitionFunction_isGaussValue_of_parities {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] (G : MultiGraph V E) (four : FourCutsEvenAt G) (three : ThreeCutsDivisibleAt G) :
    IsGaussValue (partitionFunction G orderEight) := by
  classical
  obtain ⟨lam₀, h₀⟩ := exists_cutCharacter G
  by_cases hsupp : ∃ y₀, InSupport G y₀
  swap
  · push Not at hsupp
    rw [partitionFunction_eq_zero G h₀ hsupp]
    exact IsGaussValue.zero
  obtain ⟨y₀, hy₀⟩ := hsupp
  rw [partitionFunction_eq_phaseSum G h₀ hy₀]
  refine ((IsGaussValue.pow_two _).mul (cutGaussSum_isGaussValue G lam₀).conj).mul ?_
  refine gaussSum_isGaussValue _ (radical G) rfl _ fun s a b c => ?_
  rw [thirdDiff_restrict]
  have hx : InSupport G (y₀ + s) := (inSupport_add_iff G hy₀ s).mpr s.2
  rw [thirdDiff_phase G h₀ hx a.2 b.2 c.2]
  have h3 := three a b c ((mem_radical_iff G a).mp a.2) ((mem_radical_iff G b).mp b.2)
    ((mem_radical_iff G c).mp c.2)
  have h4 := four (y₀ + s) a b c hx.1 (radical_harmonic G a.2) (radical_harmonic G b.2)
    (radical_harmonic G c.2)
  rw [natCast_zmod_four_eq_zero h3, two_mul_even_cast h4, add_zero]

theorem valueOfParities : ValueOfParitiesStatement :=
  fun G four three => partitionFunction_isGaussValue_of_parities G four three

end SymPlGH.Paper.Census
