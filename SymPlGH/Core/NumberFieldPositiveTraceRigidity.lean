module

public import SymPlGH.Core.AlgebraicPowerSumRigidity

/-!
# The number-field trace form of ESS rigidity

A fixed number field contains the palette entries and all closed values.
The spectral bases can lie in a larger algebraic extension. This
module maps the finitely generated value group through the chosen
complex embedding and then applies the checked positive weighted
power-sum theorem. The external ESS input is only qualitative
finiteness of nondegenerate coordinate unit equations.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open scoped Classical BigOperators

/-- A finitely generated subgroup of the units of a number field
remains finitely generated and algebraic after a complex embedding. -/
theorem numberField_unitGroup_complexImage
    {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (G : Subgroup Kˣ) (hG : G.FG) :
    let H := Subgroup.map (Units.map (φ : K →* ℂ)) G
    H.FG ∧ ∀ u ∈ H, IsAlgebraic ℚ (u : ℂ) := by
  let f : Kˣ →* ℂˣ := Units.map (φ : K →* ℂ)
  let H := Subgroup.map f G
  have hH : H.FG := by
    obtain ⟨s, hsclosure, hsfinite⟩ := (Subgroup.fg_iff G).mp hG
    apply (Subgroup.fg_iff H).mpr
    refine ⟨f '' s, ?_, hsfinite.image f⟩
    calc
      Subgroup.closure (f '' s) = Subgroup.map f (Subgroup.closure s) := by
        rw [MonoidHom.map_closure]
      _ = H := by rw [hsclosure]
  have hHalgebraic : ∀ u ∈ H, IsAlgebraic ℚ (u : ℂ) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hu
    change IsAlgebraic ℚ (φ (v : K))
    exact (NumberField.isAlgebraic K).isAlgebraic (v : K) |>.algHom
      φ.toRatAlgHom
  exact ⟨hH, hHalgebraic⟩

/-- The exact spectral contradiction used by the field-closure trace
argument: if every positive trace belongs to one finitely generated
number-field value group, all positive eigenvalue bases coincide.
Multiplicity is represented by a positive natural number at each
distinct base. -/
theorem numberField_positive_weighted_trace_bases_equal
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι]
    (φ : K →+* ℂ) (G : Subgroup Kˣ) (hG : G.FG)
    (a : ι → ℝ) (d : ι → ℕ)
    (haAlg : ∀ i, IsAlgebraic ℚ (a i : ℂ))
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (htraces : ∀ m : ℕ, 0 < m → ∃ u ∈ G,
      φ (u : K) = ∑ i, (d i : ℂ) * (a i : ℂ) ^ m)
    (i j : ι) : a i = a j := by
  let H := Subgroup.map (Units.map (φ : K →* ℂ)) G
  obtain ⟨hH, hHalgebraic⟩ := numberField_unitGroup_complexImage φ G hG
  have htracesH : ∀ m : ℕ, 0 < m → ∃ u ∈ H,
      (u : ℂ) = ∑ i, (d i : ℂ) * (a i : ℂ) ^ m := by
    intro m hm
    obtain ⟨u, hu, hvalue⟩ := htraces m hm
    refine ⟨Units.map (φ : K →* ℂ) u,
      Subgroup.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    change φ (u : K) = _
    exact hvalue
  exact positive_weighted_algebraic_complex_trace_bases_equal
    H hH hHalgebraic a d haAlg ha hd htracesH i j

/-- A source with two distinct positive eigenvalues cannot have all
its positive traces in one fixed finitely generated number-field
value group. -/
theorem numberField_positive_weighted_trace_not_all_in_group
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι]
    (φ : K →+* ℂ) (G : Subgroup Kˣ) (hG : G.FG)
    (a : ι → ℝ) (d : ι → ℕ)
    (haAlg : ∀ i, IsAlgebraic ℚ (a i : ℂ))
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (i j : ι) (hij : a i ≠ a j) :
    ¬ ∀ m : ℕ, 0 < m → ∃ u ∈ G,
      φ (u : K) = ∑ k, (d k : ℂ) * (a k : ℂ) ^ m := by
  intro htraces
  exact hij (numberField_positive_weighted_trace_bases_equal
    φ G hG a d haAlg ha hd htraces i j)

end SymPlGH.UnitEquation
