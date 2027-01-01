module

public import DiophantineApproximation.UnitEquationSeveral

/-!
# Finitely many ratios in a linear observation

When all the coordinates and a linear observation lie in the same
multiplicative group or vanish, a nonzero observation is a fixed
multiple of some nonzero coordinate. Only finitely many multiples
are needed for a fixed linear form.
-/

@[expose] public section

namespace SymPlGH

open IsDedekindDomain
open scoped Classical NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The values of a multiplicative subgroup together with zero. -/
def unitValuesWithZero (group : Subgroup Kˣ) : Set K :=
  {0} ∪ (fun u : Kˣ => (u : K)) '' (group : Set Kˣ)

private theorem unitSolutions_finite_allow_zero {ι : Type*} [Fintype ι]
    (places : Finset (HeightOneSpectrum (𝓞 K))) (c : ι → K) :
    (NumberField.unitSolutions places c).Finite := by
  by_cases all : ∀ i, c i ≠ 0
  · exact NumberField.finite_unitSolutions places c all
  · obtain ⟨i,zero⟩ := not_forall.mp all
    apply Set.finite_empty.subset
    intro v hv
    have nz := (NumberField.mem_unitSolutions.mp hv).2.2 {i} (Finset.singleton_nonempty i)
    exact (nz (by simp [not_not.mp zero])).elim

/-- A fixed linear observation of unit-or-zero coordinates has a
finite set of possible ratios to at least one coordinate. -/
theorem exists_finite_unit_observation_ratios {ι : Type*} [Fintype ι]
    (group : Subgroup Kˣ) (fg : group.FG) (c : ι → K) :
    ∃ candidates : Set (ι × K), candidates.Finite ∧
      ∀ x : ι → K, (∀ i, x i ∈ unitValuesWithZero group) →
        ∀ y ∈ unitValuesWithZero group, y = ∑ i, c i * x i →
          y = 0 ∨ ∃ p ∈ candidates, y = p.2 * x p.1 := by
  obtain ⟨places,contains⟩ := NumberField.exists_finset_le_unit fg
  choose options finite read using fun J : Finset ι =>
    NumberField.exists_finite_forall_exists_apply_eq places c J
      (fun J' _ => unitSolutions_finite_allow_zero places (fun i : J' => c i))
  let ratio (p : ι × Kˣ) : ι × K := (p.1,(p.2 : K)⁻¹)
  refine ⟨⋃ J : Finset ι, ratio '' options J,
    Set.finite_iUnion (fun J => (finite J).image ratio),?_⟩
  intro x hx y hy sum
  by_cases zero : y = 0
  · exact Or.inl zero
  · right
    obtain ⟨denom,denom_mem,rfl⟩ : ∃ u ∈ group, (u : K) = y := by
      rcases hy with h | h
      · exact (zero h).elim
      · exact h
    let I := Finset.univ.filter (fun i => x i ≠ 0)
    let num (i : ι) : Kˣ := if live : x i ≠ 0 then Units.mk0 (x i) live else 1
    have num_mem (i : ι) : num i ∈ group := by
      by_cases live : x i ≠ 0
      · have ⟨u,hu,eu⟩ : ∃ u ∈ group, (u : K) = x i := by
          rcases hx i with h | h
          · exact (live h).elim
          · exact h
        have eq : num i = u := Units.ext (by simp [num,live,eu])
        rwa [eq]
      · simp only [num,dite_eq_right live]
        exact group.one_mem
    let value (i : ι) : Kˣ := num i / denom
    have mem (i : ι) : value i ∈ (places : Set (HeightOneSpectrum (𝓞 K))).unit K :=
      contains (group.div_mem (num_mem i) denom_mem)
    have value_eq {i : ι} (hi : i ∈ I) : (value i : K) = x i / (denom : K) := by
      have live := (Finset.mem_filter.mp hi).2
      simp [value,num,live]
    have full_sum : (∑ i ∈ I, c i * x i) = (denom : K) := by
      rw [sum]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hz : x i = 0 := by simpa [I] using hi
      simp [hz]
    have target : (∑ i ∈ I, c i * (value i : K)) = 1 := by
      calc
        _ = ∑ i ∈ I, (c i * x i) / (denom : K) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [value_eq hi,mul_div_assoc]
        _ = 1 := by rw [← Finset.sum_div,full_sum,div_self denom.ne_zero]
    obtain ⟨p,hp,hi,hv⟩ := read I value mem target
    refine ⟨ratio p,Set.mem_iUnion_of_mem I ⟨p,hp,rfl⟩,?_⟩
    have eval : (p.2 : K) = x p.1 / (denom : K) := by
      rw [← hv,value_eq hi]
    have live := (Finset.mem_filter.mp hi).2
    change (denom : K) = (p.2 : K)⁻¹ * x p.1
    rw [eval,inv_div,div_mul_cancel₀ _ live]

end SymPlGH
