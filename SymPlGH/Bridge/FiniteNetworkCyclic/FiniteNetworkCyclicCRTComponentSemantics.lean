module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentProgram

/-!
# Semantic component projection for cyclic systems

The printed system at one fixed component modulus records precisely
the original sparse equations reduced modulo that component.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The component solver's numeric solution predicate is exactly
the source row system reduced modulo the component, evaluated on
coordinatewise reduced labels. -/
theorem cyclicComponentSystem_solution_iff
    (sourceModulus componentModulus : ℕ)
    (system : SystemWord)
    (hvalid : SystemValid sourceModulus system)
    (hpositive : 0 < componentModulus)
    (labels : List ℕ) :
    SystemSolution componentModulus
      (cyclicComponentSystem componentModulus system)
      (labels.map fun value => value % componentModulus) ↔
        labels.length = system.1 ∧
          ∀ row ∈ system.2,
            ((row.1.map fun term =>
              term.2 * (labels[term.1]?.getD 0)).sum) %
                componentModulus = row.2 % componentModulus := by
  have hcomponent := cyclicComponentSystem_valid
    sourceModulus componentModulus system hvalid hpositive
  constructor
  · intro hsolution
    refine ⟨by simpa [cyclicComponentSystem] using
      hsolution.2.1, ?_⟩
    intro row hrow
    have hmember :
        (row.1.map fun term =>
          (term.1, term.2 % componentModulus),
          row.2 % componentModulus) ∈
        (cyclicComponentSystem componentModulus system).2 :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    have hresult := hsolution.2.2.2 _ hmember
    rw [componentRow_sum_mod componentModulus row.1 labels]
    simpa only [List.map_map, Function.comp_def] using hresult
  · rintro ⟨hlength, hrows⟩
    refine ⟨hcomponent, by simpa [cyclicComponentSystem] using
      hlength, ?_, ?_⟩
    · intro value hvalue
      obtain ⟨original, _, rfl⟩ := List.mem_map.mp hvalue
      exact Nat.mod_lt _ hpositive
    · intro row hrow
      obtain ⟨original, horiginal, rfl⟩ :=
        List.mem_map.mp hrow
      have hresult := hrows original horiginal
      rw [componentRow_sum_mod componentModulus original.1
        labels] at hresult
      simpa only [List.map_map, Function.comp_def] using hresult

/-- A canonical source label word solves a coprime-product system
exactly when both coordinatewise reductions solve the two printed
component systems. -/
theorem cyclicComponentSystem_pair_solution_iff
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (system : SystemWord)
    (hvalid : SystemValid (m * n) system)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ value ∈ labels, value < m * n) :
    SystemSolution (m * n) system labels ↔
      SystemSolution m (cyclicComponentSystem m system)
        (labels.map fun value => value % m) ∧
      SystemSolution n (cyclicComponentSystem n system)
        (labels.map fun value => value % n) := by
  have hmsemantic := cyclicComponentSystem_solution_iff
    (m * n) m system hvalid hm labels
  have hnsemantic := cyclicComponentSystem_solution_iff
    (m * n) n system hvalid hn labels
  constructor
  · intro hsolution
    refine ⟨hmsemantic.2 ⟨hlength, ?_⟩,
      hnsemantic.2 ⟨hlength, ?_⟩⟩
    · intro row hrow
      have htarget := (hvalid.2 row hrow).1
      have hpair := (mod_product_iff_mod_components
        m n _ row.2 hcoprime).1
        (by simpa [Nat.mod_eq_of_lt htarget] using
          hsolution.2.2.2 row hrow)
      exact hpair.1
    · intro row hrow
      have htarget := (hvalid.2 row hrow).1
      have hpair := (mod_product_iff_mod_components
        m n _ row.2 hcoprime).1
        (by simpa [Nat.mod_eq_of_lt htarget] using
          hsolution.2.2.2 row hrow)
      exact hpair.2
  · rintro ⟨hleft, hright⟩
    have hleftRows := (hmsemantic.1 hleft).2
    have hrightRows := (hnsemantic.1 hright).2
    refine ⟨hvalid, hlength, hbound, ?_⟩
    intro row hrow
    have hpair := (mod_product_iff_mod_components
      m n _ row.2 hcoprime).2
        ⟨hleftRows row hrow, hrightRows row hrow⟩
    simpa [Nat.mod_eq_of_lt (hvalid.2 row hrow).1] using
      hpair

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
