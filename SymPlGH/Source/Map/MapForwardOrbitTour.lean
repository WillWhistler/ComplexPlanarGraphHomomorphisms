module

public import SymPlGH.Source.Map.MapOrbitPortList
public import Mathlib.Data.List.Iterate

/-!
# Exact forward rotation tours of finite-map vertices

The orbit-port list enumerates each vertex without repeated
darts. These lemmas identify its entries with iterates of the numeric
rotation and prove that the final successor returns to the seed.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open scoped Classical

/-- The orbit-port list is exactly the forward iterate list, including
the singleton list at a fixed dart. -/
theorem orbitPortList_eq_range_iterate
    {n : ℕ} (rotation : Equiv.Perm (Fin n))
    (seed : Fin n) :
    orbitPortList rotation seed =
      (List.range (orbitPortList rotation seed).length).map
        (fun j => (rotation^[j]) seed) := by
  by_cases hfixed : rotation seed = seed
  · simp [orbitPortList, hfixed]
  · simp only [orbitPortList, hfixed, ↓reduceIte,
      Equiv.Perm.toList, List.length_iterate]
    exact (List.range_map_iterate _ rotation seed).symm

/-- After exactly one orbit-list length, forward rotation returns to
the starting dart. -/
theorem orbitPortList_iterate_length
    {n : ℕ} (rotation : Equiv.Perm (Fin n))
    (seed : Fin n) :
    (rotation^[(orbitPortList rotation seed).length]) seed =
      seed := by
  by_cases hfixed : rotation seed = seed
  · simp [orbitPortList, hfixed]
  · have hsupport : seed ∈ rotation.supportFinset :=
      Equiv.Perm.mem_supportFinset_iff.mpr hfixed
    have hcycle :
        (rotation.cycleOf seed).IsCycle :=
      Equiv.Perm.isCycle_cycleOf rotation hfixed
    have hlength :
        (orbitPortList rotation seed).length =
          orderOf (rotation.cycleOf seed) := by
      simp only [orbitPortList, hfixed, ↓reduceIte,
        Equiv.Perm.length_toList]
      exact hcycle.orderOf.symm
    rw [rotation.iterate_eq_pow, hlength]
    have hmod := Equiv.Perm.pow_mod_orderOf_cycleOf_apply
      rotation (orderOf (rotation.cycleOf seed)) seed
    simpa using hmod.symm

end SymPlGH.Source.MapCode
